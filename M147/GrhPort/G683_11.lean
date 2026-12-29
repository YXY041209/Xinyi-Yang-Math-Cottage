module

public import GrhPort.G380_9
public import GrhPort.G675_8
public import Lib.General.NumberTheory.PadicLimitsValuation
public import GrhPort.G631_7
public import Lib.CM.Integrality.IsogenyIntegrality
public import Lib.Weil.Construction.ThetaJets
public import New.Derivatives.Vacuum.TightFrames
public import New.Derivatives.Vacuum.IntegralVacuum
public import GrhPort.G404_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Derivatives.Divisibility.NormalForm
section GrhPort0

/-!
# Couplings and the normal form

* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the couplings `Γ_e` and the normal form
  `F(ϖ z) = W exp (c_ϖ Ξ)` with `W` integral, `c_ϖ = ϖ ^ (p + 1) / p` and
  `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, for any rule that assigns partners to places.
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral; so its existence depends only on the valuation of `ϖ`
  (`New.HasNormalForm.exists_of_norm_eq`).
* `New.HasNormalForm.norm_coeff_subst_le_one`: if `F` has the normal form and `Z` is integral
  without constant term, then `F(ϖ Z)` is integral in degrees at most `B` if the couplings `Γ_e(Z)`
  with `e ∈ S`, `e ≤ log_p B` are divisible by some `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`.
* `New.HasNormalForm.of_dvd_sub`: it is enough to know the exponent modulo such a `π`.
* `New.dvd_pderiv_couplingSum_sub`: the derivatives of `Ξ` modulo `p`, if `0 ∉ S`. They are not
  needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

/-- The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where
`τ' = pr e τ` is the partner of `τ`. -/
noncomputable def coupling (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)

/-- The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the
coupling for the partner rule `pr`. -/
noncomputable def couplingSum (S : Set ℕ) (pr : ℕ → Φ → Φ) (l : ℕ → ℕ → valRingCp p) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : S × ℕ, l x.1 x.2 • coupling pr x.1 ^ p ^ x.2

/-- `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`:
`F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
def HasNormalForm (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p)
    (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum S pr l))

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

/-- A substitution `Z` that is allowed (`HasSubst Z`) commutes with the exponential:
`(exp g)(Z) = exp (g(Z))` if `g(0) = 0`. -/
lemma subst_expSubst {σ τ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0)
    {Z : σ → MvPowerSeries τ ℂ_[p]} (hZ : HasSubst Z) :
    (expSubst g).subst Z = expSubst (g.subst Z) :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hg).const hZ _

/-- The coupling after a substitution: `Γ_e(Z) = ∑ Z_(τ,i) ^ p ^ e * Z_(pr e τ, i)`. -/
lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (e : ℕ) : (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x : Φ × c, Z x ^ p ^ e * Z (pr e x.1, x.2) := by
  simp only [coupling, ← coe_substAlgHom hZ, map_sum, map_mul, map_pow, substAlgHom_X]

/-- The coupling `Γ_e` is homogeneous of degree `p ^ e + 1`. -/
lemma rescale_coupling (α : valRingCp p) (e : ℕ) :
    rescale (fun _ : Φ × c ↦ α) (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)) =
      α ^ (p ^ e + 1) • coupling pr e := by
  rw [rescale_eq_subst, subst_coupling (HasSubst.smul_X _), coupling, Finset.smul_sum]
  simp only [Pi.smul_apply', smul_pow, smul_mul_smul_comm, pow_succ]

/-- The coupling `Γ_e` has order at least `p ^ e + 1`. -/
lemma le_order_coupling (e : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).order := by
  refine le_order fun d hd ↦ ?_
  rw [coupling, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ coeff_of_lt_order (hd.trans_le ?_)
  grw [← le_order_mul, ← le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_X x),
    ← one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_X _), Nat.cast_succ]

/-- The sum `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` that defines `couplingSum S pr l` converges, as the
orders of its terms tend to infinity. -/
lemma hasSum_couplingSum :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • coupling pr x.1 ^ p ^ x.2)
      (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) :=
  (summable_smul_pow_pow (Fact.out : p.Prime).one_lt le_order_coupling S l).hasSum

/-- The series `couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  refine ((hasSum_couplingSum (S := S) (pr := pr) (l := l)).map constantCoeff
    (continuous_constantCoeff _)).unique ?_
  simp [Function.comp_def, coupling, (Fact.out : p.Prime).ne_zero]

/-- A substitution of series `Z_x` without constant term into
`couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and
`Γ_e = coupling pr e`, may be carried out term by term. -/
lemma hasSum_subst_couplingSum {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (coupling (p := p) pr x.1).subst Z ^ p ^ x.2)
      ((couplingSum S pr l).subst Z) := by
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  simpa only [Function.comp_def, coe_substAlgHom, subst_smul h_subst, subst_pow h_subst] using
    (hasSum_couplingSum (S := S) (pr := pr) (l := l)).map (substAlgHom h_subst)
      (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. As `Γ_e` is
homogeneous of degree `p ^ e + 1`, the series `Ξ(α z)` is the same sum with `λ_{e j}` multiplied by
`α ^ ((p ^ e + 1) p ^ j)`. -/
lemma rescale_couplingSum (α : valRingCp p) :
    rescale (fun _ : Φ × c ↦ α) (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      couplingSum S pr fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j := by
  let Z : Φ × c → MvPowerSeries (Φ × c) (valRingCp p) := (fun _ : Φ × c ↦ α) • X
  have h_term (x : S × ℕ) : l x.1 x.2 • (coupling (p := p) pr x.1).subst Z ^ p ^ x.2 =
      (α ^ ((p ^ (x.1 : ℕ) + 1) * p ^ x.2) * l x.1 x.2) • coupling pr x.1 ^ p ^ x.2 := by
    rw [← rescale_eq_subst, rescale_coupling, smul_pow, smul_smul, ← pow_mul, mul_comm (l _ _)]
  rw [rescale_eq_subst]
  refine (hasSum_subst_couplingSum (Z := Z) fun x ↦ by simp [Z]).unique ?_
  simpa only [h_term] using hasSum_couplingSum (l := fun e j ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)

/-- If `‖a π‖ ≤ p ^ (-1 / (p - 1))` and the integral series `G` has no constant term and
coefficients divisible by `π` in degrees at most `B`, then `exp (a G)` is integral in these
degrees. -/
lemma norm_coeff_expSubst_smul_le_one {τ : Type} {a : ℂ_[p]} {π : valRingCp p}
    (hπ : ‖a * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {G : MvPowerSeries τ (valRingCp p)}
    (hG : constantCoeff G = 0) {B : ℕ} (h_dvd : ∀ d : τ →₀ ℕ, d.degree ≤ B → π ∣ coeff d G)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) : ‖coeff m (expSubst (a • seriesToCp G))‖ ≤ 1 := by
  refine norm_coeff_expSubst_le_one (by simp [hG]) (fun d hd ↦ ?_) hm
  calc ‖coeff d (a • seriesToCp G)‖ = ‖a * (coeff d G : valRingCp p)‖ := rfl
    _ ≤ p ^ (-(1 / (p - 1)) : ℝ) := by
      grw [← hπ, norm_mul, norm_mul, dvd_iff_norm_le.1 (h_dvd d hd)]

/-- To prove that `F` has the normal form `F(ϖ z) = W exp (c_ϖ Ξ₀)`, where `W` is integral,
`c_ϖ = ϖ ^ (p + 1) / p` and `Ξ₀ = couplingSum S pr l`, it is enough to know the exponent modulo a
`π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`: it suffices that `F(ϖ z) = W exp (c_ϖ Ξ)` with `W`, `Ξ`
integral, `Ξ(0) = 0` and `Ξ ≡ Ξ₀` modulo `π`. -/
lemma HasNormalForm.of_dvd_sub {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {W Ξ : MvPowerSeries (Φ × c) (valRingCp p)} (hΞ : constantCoeff Ξ = 0)
    (h_dvd : C π ∣ Ξ - couplingSum S pr l)
    (hF : F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ)) :
    HasNormalForm S pr ϖ l F := by
  -- The exponential `V` of `c_ϖ` times the difference `G` is integral and is moved into `W`.
  let a : ℂ_[p] := ϖ ^ (p + 1) / p
  set G : MvPowerSeries (Φ × c) (valRingCp p) := Ξ - couplingSum S pr l with hG
  have hG_zero : constantCoeff G = 0 := by simp [hG, hΞ, constantCoeff_couplingSum]
  have h_int (d : Φ × c →₀ ℕ) : ‖coeff d (expSubst (a • seriesToCp G))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ hG_zero
      (fun d' _ ↦ C_dvd_iff_forall_dvd_coeff.1 h_dvd d') le_rfl
  obtain ⟨V, hV⟩ : ∃ V : MvPowerSeries (Φ × c) (valRingCp p),
      seriesToCp V = expSubst (a • seriesToCp G) := ⟨fun d ↦ ⟨_, h_int d⟩, rfl⟩
  have h_exp : expSubst (a • seriesToCp Ξ) =
      seriesToCp V * expSubst (a • seriesToCp (couplingSum S pr l)) := by
    rw [hV, ← expSubst_add _ (by simp [hG_zero]) (by simp [constantCoeff_couplingSum]), ← smul_add,
      ← map_add, hG, sub_add_cancel]
  exact ⟨W * V, by rw [hF, h_exp, map_mul seriesToCp W V, mul_assoc]⟩

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. If the series `Z_x` are integral without constant term, then `F(ϖ Z)` is an integral
series times `exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e(Z) ^ p ^ j)`. -/
lemma HasNormalForm.exists_subst_eq_mul_expSubst (hF : HasNormalForm S pr ϖ l F) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) :
    ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖ • seriesToCp (Z x)) =
        seriesToCp W *
          expSubst ((ϖ ^ (p + 1) / p) • seriesToCp ((couplingSum S pr l).subst Z)) := by
  obtain ⟨W, hW⟩ := hF
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h_subst : HasSubst fun x : Φ × c ↦ seriesToCp (Z x) := hZ_subst.map _
  have h_rescale : F.subst (fun x : Φ × c ↦ ϖ • seriesToCp (Z x)) =
      (F.rescale fun _ ↦ ϖ).subst fun x : Φ × c ↦ seriesToCp (Z x) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) h_subst]
    simp only [Pi.smul_apply', subst_smul h_subst, subst_X h_subst]
  refine ⟨W.subst Z, ?_⟩
  rw [h_rescale, hW, subst_mul h_subst, subst_expSubst (by simp [constantCoeff_couplingSum])
    h_subst, subst_smul h_subst, map_subst hZ_subst, map_subst hZ_subst]

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. Then, for integral `α`, the series `F(α z)` has the normal form with the same `ϖ` and with
`λ_{e j}` multiplied by `α ^ ((p ^ e + 1) p ^ j)`. -/
lemma HasNormalForm.rescale (hF : HasNormalForm S pr ϖ l F) (α : valRingCp p) :
    HasNormalForm S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ (α : ℂ_[p])) := by
  let Z : Φ × c → MvPowerSeries (Φ × c) (valRingCp p) := (fun _ : Φ × c ↦ α) • X
  have h_subst : (F.rescale fun _ ↦ (α : ℂ_[p])).rescale (fun _ ↦ ϖ) =
      F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x) := by
    rw [rescale_rescale, rescale_eq_subst]
    congr! with x
    simp [Z, smul_smul, mul_comm]
  unfold HasNormalForm
  rw [h_subst, ← rescale_couplingSum, rescale_eq_subst _ (couplingSum S pr l)]
  exact hF.exists_subst_eq_mul_expSubst fun x ↦ by simp [Z]

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. The existence of such a form depends only on the valuation of `ϖ`: if `ϖ ≠ 0` and
`‖ϖ'‖ = ‖ϖ‖`, then `F` has it for `ϖ'`, with other numbers `λ'_{e j} = l' e j` in place of the
`λ_{e j}`. -/
lemma HasNormalForm.exists_of_norm_eq (hF : HasNormalForm S pr ϖ l F) (hϖ : ϖ ≠ 0) {ϖ' : ℂ_[p]}
    (h_norm : ‖ϖ'‖ = ‖ϖ‖) : ∃ l' : ℕ → ℕ → valRingCp p, HasNormalForm S pr ϖ' l' F := by
  -- Scale by the unit `ϖ' / ϖ`, and move the unit `c_ϖ / c_ϖ'` into the numbers `λ_{e j}`.
  have hϖ' : ϖ' ≠ 0 := by rwa [← norm_ne_zero_iff, h_norm, norm_ne_zero_iff]
  let α : valRingCp p := ⟨ϖ' / ϖ, (norm_div ϖ' ϖ).trans_le (by simp [h_norm, hϖ])⟩
  let β : valRingCp p := ⟨ϖ / ϖ', (norm_div ϖ ϖ').trans_le (by simp [h_norm, hϖ])⟩
  let l₁ (e j : ℕ) : valRingCp p := α ^ ((p ^ e + 1) * p ^ j) * l e j
  have h_sum : (couplingSum S pr fun e j ↦ β ^ (p + 1) * l₁ e j :
      MvPowerSeries (Φ × c) (valRingCp p)) = β ^ (p + 1) • couplingSum S pr l₁ :=
    hasSum_couplingSum.unique <| by
      simpa only [mul_smul, smul_eq_C_mul] using hasSum_couplingSum.mul_left (C (β ^ (p + 1)))
  have h_scale : (fun _ : Φ × c ↦ ϖ') = (fun _ ↦ (α : ℂ_[p])) * fun _ ↦ ϖ :=
    funext fun _ ↦ (div_mul_cancel₀ ϖ' hϖ).symm
  have h_const : ϖ' ^ (p + 1) / p * (β ^ (p + 1) : valRingCp p) = ϖ ^ (p + 1) / p := by
    simp [β, div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ ϖ hϖ']
  obtain ⟨W, hW⟩ : HasNormalForm S pr ϖ l₁ (F.rescale fun _ ↦ (α : ℂ_[p])) := hF.rescale α
  refine ⟨fun e j ↦ β ^ (p + 1) * l₁ e j, W, ?_⟩
  rw [h_sum, seriesToCp_smul, smul_smul, h_const, ← hW, rescale_rescale, h_scale]

/-- Let `Γ_e = coupling pr e` be the coupling `∑ z_(τ,i) ^ p ^ e * z_(pr e τ, i)`, homogeneous of
degree `p ^ e + 1`. A substitution of series `Z_x` without constant term does not lower orders, so
`Γ_e(Z) ^ p ^ j` has order at least `p ^ e + 1`. -/
lemma le_order_subst_coupling_pow {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)}
    (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) (e j : ℕ) :
    ((p ^ e + 1 : ℕ) : ℕ∞) ≤ ((coupling (p := p) pr e).subst Z ^ p ^ j).order := by
  calc ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (coupling (p := p) (c := c) pr e).order := le_order_coupling e
    _ ≤ ((coupling (p := p) pr e).subst Z).order := by
      grw [← le_order_subst (hasSubst_of_constantCoeff_zero hZ),
        ← le_iInf fun x ↦ one_le_order_iff_constCoeff_eq_zero.2 (hZ x), one_mul]
    _ ≤ ((coupling (p := p) pr e).subst Z ^ p ^ j).order := by
      grw [← le_order_pow, ← Nat.one_le_pow j p (Fact.out : p.Prime).pos, one_nsmul]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If the series
`Z_x` have no constant term and `π` divides `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`, then `π`
divides the coefficients of `Ξ(Z)` in degrees at most `B`. -/
lemma dvd_coeff_subst_couplingSum {π : valRingCp p} {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {d : τ →₀ ℕ} (hd : d.degree ≤ B) : π ∣ coeff d ((couplingSum S pr l).subst Z) := by
  have hp : p.Prime := Fact.out
  refine dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 (hasSum_subst_couplingSum hZ) d) ?_
  rintro ⟨⟨e, he⟩, j⟩
  set G : MvPowerSeries τ (valRingCp p) := (coupling (p := p) pr e).subst Z ^ p ^ j
  suffices h_dvd : π ∣ coeff d G by simpa only [coeff_smul] using h_dvd.mul_left (l e j)
  obtain h_le | h_lt := le_or_gt e (p.log B)
  · exact C_dvd_iff_forall_dvd_coeff.1 ((hΓ e he h_le).pow (pow_ne_zero j hp.ne_zero)) d
  · have h_deg : d.degree < p ^ e + 1 :=
      (hd.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt h_lt)).trans (Nat.lt_succ_self _)
    rw [coeff_of_lt_order ((Nat.cast_lt.2 h_deg).trans_le (le_order_subst_coupling_pow hZ e j))]
    exact dvd_zero π

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. Let
`‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`, and let the series `Z_x` be integral without constant term, with `π`
dividing `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`. Then the coefficients of `F(ϖ Z)` in degrees
at most `B` have norm at most `1`. -/
lemma HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm S pr ϖ l F) {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x))‖ ≤ 1 := by
  classical
  set Ξ : MvPowerSeries τ (valRingCp p) := (couplingSum S pr l).subst Z
  have h_zero : constantCoeff Ξ = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hZ) hZ constantCoeff_couplingSum
  have h_exp (d : τ →₀ ℕ) (hd : d.degree ≤ B) :
      ‖coeff d (expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ))‖ ≤ 1 :=
    norm_coeff_expSubst_smul_le_one hπ h_zero
      (fun _ hd' ↦ dvd_coeff_subst_couplingSum hZ hΓ hd') hd
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries τ (valRingCp p),
      F.subst (fun x : Φ × c ↦ ϖ • seriesToCp (Z x)) =
        seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ) :=
          hF.exists_subst_eq_mul_expSubst hZ
  rw [hW, coeff_mul]
  refine sum_mem (S := valRingCp p) fun ⟨d₁, d₂⟩ hd ↦ ?_
  have h_le : d₂ ≤ m := le_of_add_le_right (Finset.HasAntidiagonal.mem_antidiagonal.1 hd).le
  exact mul_mem (coeff d₁ W).property (h_exp d₂ ((Finsupp.degree_mono h_le).trans hm))

variable [DecidableEq Φ] [DecidableEq c]

open Classical in
/-- The sum of the powers `z_x ^ p ^ e` over the `x = (τ, i)` whose partner `(pr e τ, i)` in the
coupling `Γ_e` is `y`. -/
noncomputable def partnerPowerSum (pr : ℕ → Φ → Φ) (e : ℕ) (y : Φ × c) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c with (pr e x.1, x.2) = y, X x ^ p ^ e

/-- The derivatives of a `p ^ e`-th power vanish modulo `p`, for `e > 0`. -/
lemma dvd_pderiv_pow_pow {σ : Type} (G : MvPowerSeries σ (valRingCp p)) {e : ℕ} (he : e ≠ 0)
    (y : σ) : C (p : valRingCp p) ∣ pderiv y (G ^ p ^ e) := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_pow, map_natCast]
  exact (dvd_pow_self _ he).mul_right _

/-- For `e > 0`, only the linear factors of the coupling
`Γ_e = coupling pr e = ∑_{(τ, i)} z_(τ,i) ^ p ^ e * z_(pr e τ, i)` have a derivative modulo `p`:
`∂Γ_e / ∂z_y` is congruent to `partnerPowerSum pr e y`, the sum of the `z_x ^ p ^ e` over the
`x = (τ, i)` whose partner `(pr e τ, i)` is `y`. -/
lemma dvd_pderiv_coupling_sub {e : ℕ} (he : e ≠ 0) (y : Φ × c) :
    C (p : valRingCp p) ∣ pderiv y (coupling pr e) - partnerPowerSum pr e y := by
  classical
  rw [coupling, map_sum, partnerPowerSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have h_linear : X x ^ p ^ e * pderiv y (X (pr e x.1, x.2)) =
      if (pr e x.1, x.2) = y then X (R := valRingCp p) x ^ p ^ e else 0 := by
        simp [pderiv_X, Pi.single_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_linear, add_sub_cancel_left]
  exact (dvd_pderiv_pow_pow (X x) he y).mul_left _

/-- If `y` is the partner of `x` for `e`, then `z_x ^ p ^ e` has coefficient `1` in
`partnerPowerSum pr e y`. -/
lemma coeff_partnerPowerSum_self (e : ℕ) (x : Φ × c) :
    coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e (pr e x.1, x.2)) = 1 := by
  classical
  simp [partnerPowerSum, coeff_X_pow,
    Finsupp.single_left_inj (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]

/-- The only monomials of `partnerPowerSum pr e y` are the `z_x ^ p ^ e` with `y` the partner of
`x` for `e`. -/
lemma exists_single_of_coeff_partnerPowerSum_ne_zero {e : ℕ} {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : coeff d (partnerPowerSum (p := p) pr e y) ≠ 0) :
    ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  classical
  rw [partnerPowerSum, map_sum] at h_ne
  obtain ⟨x, hx, h_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  exact ⟨x, (Finset.mem_filter.1 hx).2, by simpa [coeff_X_pow] using h_coeff⟩

/-- The series `partnerPowerSum pr e y` has order at least `p ^ e`. -/
lemma le_order_partnerPowerSum (e : ℕ) (y : Φ × c) :
    ((p ^ e : ℕ) : ℕ∞) ≤ (partnerPowerSum (p := p) pr e y).order := by
  refine le_order fun d hd ↦ by_contra fun h_ne ↦ ?_
  obtain ⟨x, -, rfl⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne
  simp at hd

/-- The sum `∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`, where `λ_{e 0} = l e 0` and
`partnerPowerSum pr e y` is the sum of the `z_x ^ p ^ e` over the `x = (τ, i)` with partner
`(pr e τ, i) = y`, converges, as the term `e` has order at least `p ^ e`. -/
lemma summable_smul_partnerPowerSum (y : Φ × c) :
    Summable fun e : S ↦ l e 0 • partnerPowerSum (p := p) pr e y := by
  refine summable_of_finite_order_le fun n ↦ ?_
  refine ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset fun e he ↦ ?_
  have h_le : ((p ^ (e : ℕ) : ℕ) : ℕ∞) ≤ n :=
    ((le_order_partnerPowerSum e y).trans le_order_smul).trans he
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans (Nat.cast_le.1 h_le)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo `p` only the linear factors in the terms `j = 0` count in the derivatives:
`∂Ξ / ∂z_y ≡ ∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma dvd_pderiv_couplingSum_sub (hS : 0 ∉ S) (y : Φ × c) :
    C (p : valRingCp p) ∣
      pderiv y (couplingSum S pr l) - ∑' e : S, l e 0 • partnerPowerSum pr e y := by
  have h_deriv :
      HasSum (fun x : S × ℕ ↦ pderiv y (l x.1 x.2 • coupling pr x.1 ^ p ^ x.2))
        (pderiv y (couplingSum S pr l)) :=
    hasSum_couplingSum.map (pderiv y).toLinearMap (continuous_pderiv y)
  -- The second sum, written over the pairs `(e, j)` with zero terms for `j > 0`.
  have h_main : HasSum (fun x : S × ℕ ↦ if x.2 = 0 then l x.1 0 • partnerPowerSum pr x.1 y else 0)
      (∑' e : S, l e 0 • partnerPowerSum (p := p) pr e y) := by
    refine ((Prod.mk_left_injective 0).hasSum_iff fun x hx ↦ ite_eq_right fun hj : x.2 = 0 ↦
      hx ⟨x.1, Prod.ext rfl hj.symm⟩).1 ?_
    simpa [Function.comp_def] using (summable_smul_partnerPowerSum y).hasSum
  refine C_dvd_of_hasSum (h_deriv.sub h_main) ?_
  rintro ⟨⟨e, he⟩, _ | j⟩
  · simpa [← smul_sub, smul_eq_C_mul, ← mul_sub] using
      (dvd_pderiv_coupling_sub (ne_of_mem_of_not_mem he hS) y).mul_left (C (l e 0))
  · rw [ite_eq_right j.succ_ne_zero, sub_zero, Derivation.map_smul, smul_eq_C_mul]
    exact (dvd_pderiv_pow_pow _ j.succ_ne_zero y).mul_left _

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `valRingCp p` the coefficients of `∂Ξ / ∂z_y` are those of
`∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma residue_coeff_pderiv_couplingSum_eq (hS : 0 ∉ S) (y : Φ × c) (d : Φ × c →₀ ℕ) :
    residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) =
      residue (valRingCp p) (∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y)) := by
  have h_sum : ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) =
      coeff d (∑' e : S, l e 0 • partnerPowerSum pr e y) :=
    (hasSum_iff_hasSum_coeff.1 (summable_smul_partnerPowerSum y).hasSum d).tsum_eq
  obtain ⟨a, ha⟩ : (p : valRingCp p) ∣ coeff d (pderiv y (couplingSum S pr l)) -
      ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) := by
    simpa only [h_sum, ← map_sub] using
      C_dvd_iff_forall_dvd_coeff.1 (dvd_pderiv_couplingSum_sub hS y) d
  rw [sub_eq_iff_eq_add'] at ha
  simp only [ha, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  have h_zero (e' : S) (h_ne : e' ≠ ⟨e, he⟩) :
      coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e' (pr e x.1, x.2)) = 0 := by
    by_contra h_ne_zero
    obtain ⟨x', -, h_eq⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne_zero
    have h_pow : p ^ (e' : ℕ) = p ^ e := by
      rw [← Finsupp.degree_single x (p ^ e), h_eq, Finsupp.degree_single]
    exact h_ne (Subtype.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h_pow))
  rw [residue_coeff_pderiv_couplingSum_eq hS, tsum_eq_single ⟨e, he⟩ fun e' h_ne ↦ by
    simp [h_zero e' h_ne], coeff_partnerPowerSum_self, mul_one]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  by_contra h_none
  have h_zero (e : S) : coeff d (partnerPowerSum (p := p) pr e y) = 0 :=
    by_contra fun he ↦ h_none ⟨e, e.property, exists_single_of_coeff_partnerPowerSum_ne_zero he⟩
  simp [residue_coeff_pderiv_couplingSum_eq hS, h_zero] at h_ne

end New

end GrhPort0

-- Lib.CM.FormalGroup.InseparableDegree
section GrhPort1

/-!
# The inseparable degree

For `α ∈ 𝒪_K` let `o(α)` be the order in `y` of `y(α z) ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`.

* `New.CMLattice.insepDegree_le`: `o(α) ≤ α ᾱ` for `α ≠ 0`, since `x(α z)` is, up to a unit, an
  integral polynomial in `x` with a unit coefficient in a degree at most `α ᾱ`.
* `New.CMLattice.insepDegree_piPrime_le`: `o(π_p) ≤ q_p` for every prime `p`.

## Notation

* `C : CMLattice d` is a lattice `Λ` stable under `𝒪_K = quadInt d`, the ring of integers of
  `K = ℚ(√-d)` in `ℂ`, with a point `t = C.t` of order two modulo `Λ`.
* `ιₚ : ℂ →+* ℂ_[p]` is the chosen place, `𝒪 = valRingCp p` is the valuation ring of `ℂ_[p]`, and
  `seriesToCp` is the inclusion `𝒪[[X]] → ℂ_[p][[X]]`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its coefficients.
* `x` and `y` are the series of `C.translatedX` and `C.translatedY`, the coordinates of the curve
  `y ^ 2 + a₁ x y = x ^ 3 + x` at `z + t`, and `C.integralSeriesRing` is the ring `𝒪[[y]]`; `σ` is
  the sigma function of `Λ` and `θ = C.θ` its normalised twisted translate by `t`, with `θ(0) = 1`
  and `σ ^ 2 = x θ ^ 2`.

## Relation to the literature

Known result: the inseparable degree of the reduction of an isogeny is at most its degree. This
gives the bound on the height of the formal group in Deuring's criterion. Sources: Deuring, Die
Typen der Multiplikatorenringe elliptischer Funktionenkörper; Blake, A Deuring criterion for abelian
varieties, arXiv 1311.5454, Theorem 1.1; Bluher, Formal groups, elliptic curves, and some theorems
of Couveignes, ANTS-III, LNCS 1423 (1998), 3.2 and 6.1 (numbering of arXiv math/9708215).
-/

open PowerSeries IsLocalRing ComplexConjugate

namespace New

/-- Over a field, the order of `f(g)` is the product of the orders of `f` and `g`, for a power
series `g` without constant term. -/
lemma order_subst {k : Type*} [Field k] {g : k⟦X⟧} (hg : constantCoeff g = 0) (f : k⟦X⟧) :
    order (subst g f : k⟦X⟧) = f.order * g.order := by
  have hg_subst : HasSubst g := .of_constantCoeff_zero' hg
  obtain rfl | hf := eq_or_ne f 0
  · rw [← coe_substAlgHom hg_subst, map_zero, order_zero,
      ENat.top_mul (order_ne_zero_iff_constCoeff_eq_zero.2 hg)]
  -- Write `f = X ^ n * u` with `u(0) ≠ 0`; then `f(g) = g ^ n * u(g)`, and `u(g)` is a unit.
  have hu : IsUnit (divXPowOrder f) :=
    isUnit_iff_constantCoeff.2 (Ne.isUnit (mt constantCoeff_divXPowOrder_eq_zero_iff.1 hf))
  have hu_subst : order (subst g (divXPowOrder f) : k⟦X⟧) = 0 := by
    simpa only [← coe_substAlgHom hg_subst] using order_zero_of_isUnit (hu.map _)
  have h_eq : (subst g f : k⟦X⟧) = g ^ f.order.toNat * subst g (divXPowOrder f) := by
    conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
    rw [subst_mul hg_subst, subst_pow hg_subst, subst_X hg_subst]
  rw [h_eq, order_mul, order_pow, hu_subst, add_zero, nsmul_eq_mul, coe_toNat_order hf]

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The order in `y` of a series `f ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`: write `f = g(y)` with
`g ∈ 𝒪[[X]]` and take the order of the reduction of `g`. Here `y` is the Taylor series of
`C.translatedY`. The value for `f` outside `𝒪[[y]]` has no meaning. -/
noncomputable def reducedOrder (f : ℂ_[p]⟦X⟧) : ℕ∞ :=
  let expansion : (valRingCp p)⟦X⟧ :=
    Function.invFun (fun g ↦ subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) f
  (expansion.map (residue (valRingCp p))).order

lemma constantCoeff_taylorVia_translatedY : constantCoeff (taylorVia ιₚ C.translatedY) = 0 :=
  C.isSeriesGenerator_translatedY.constantCoeff_eq_zero

lemma coeff_one_taylorVia_translatedY : coeff 1 (taylorVia ιₚ C.translatedY) = 1 :=
  C.isSeriesGenerator_translatedY.coeff_one

/-- Every element of `C.integralSeriesRing = 𝒪[[y]]` is `g(y)` for an integral series `g`. -/
lemma exists_eq_subst_of_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) :=
  (C.isSeriesGenerator_translatedY.mem_iff f).1 hf

/-- For an integral series `g ∈ 𝒪[[X]]`, viewed in `ℂ_[p][[X]]` by `seriesToCp`, the reduced order
of `g(y)` is the order of the reduction of `g` modulo the maximal ideal of `𝒪`, where `y` is the
Taylor series of `C.translatedY`. -/
lemma reducedOrder_subst_translatedY (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order := by
  have h_inj : Function.Injective fun u : (valRingCp p)⟦X⟧ ↦
      (subst (taylorVia ιₚ C.translatedY) (seriesToCp u) : ℂ_[p]⟦X⟧) :=
    C.isSeriesGenerator_translatedY.subst_injective.comp seriesToCp_injective
  rw [reducedOrder, Function.leftInverse_invFun h_inj g]

/-- The reduced order (the order in `y` modulo the maximal ideal) is additive on products in
`C.integralSeriesRing = 𝒪[[y]]`. -/
lemma reducedOrder_mul {f g : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hg : g ∈ C.integralSeriesRing) :
    C.reducedOrder (f * g) = C.reducedOrder f + C.reducedOrder g := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  obtain ⟨v, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hg
  rw [← subst_mul (.of_constantCoeff_zero' C.constantCoeff_taylorVia_translatedY), ← map_mul,
    reducedOrder_subst_translatedY, map_mul, order_mul, reducedOrder_subst_translatedY,
    reducedOrder_subst_translatedY]

/-- Let `T ∈ C.integralSeriesRing = 𝒪[[y]]` have no constant term and let `g` be an integral series.
The reduced order of `g(T)` (its order in `y` modulo the maximal ideal) is the order of the
reduction of `g` times the reduced order of `T`. -/
lemma reducedOrder_subst {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst T (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order * C.reducedOrder T := by
  -- With `T = u(y)` we have `g(T) = g(u)(y)`, and reduction commutes with substitution.
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hT
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hy₀ : constantCoeff y = 0 := C.constantCoeff_taylorVia_translatedY
  have hu₀ : constantCoeff u = 0 := Subtype.ext (by rwa [constantCoeff_subst_eq hy₀] at hT₀)
  have hu : HasSubst u := .of_constantCoeff_zero' hu₀
  have h_comp : (subst (subst y (seriesToCp u) : ℂ_[p]⟦X⟧) (seriesToCp g) : ℂ_[p]⟦X⟧) =
      subst y (seriesToCp (subst u g)) := by
    rw [show seriesToCp (subst u g) = subst (seriesToCp u) (seriesToCp g) from map_subst hu g,
      subst_comp_subst_apply (.of_constantCoeff_zero (by rwa [constantCoeff_subst_eq hy₀] at hT₀))
        (.of_constantCoeff_zero' hy₀)]
  rw [h_comp, reducedOrder_subst_translatedY, reducedOrder_subst_translatedY,
    show map (residue (valRingCp p)) (subst u g) = subst (u.map _) (g.map _) from map_subst hu g,
    order_subst (by simp [← coeff_zero_eq_constantCoeff_apply, hu₀])]

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` whose constant coefficient has norm one has the
reduced order (the order in `y` modulo the maximal ideal) zero. -/
lemma reducedOrder_eq_zero {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hf₀ : ‖constantCoeff f‖ = 1) : C.reducedOrder f = 0 := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  rw [constantCoeff_subst_eq C.constantCoeff_taylorVia_translatedY] at hf₀
  have hu : IsUnit u := isUnit_iff_constantCoeff.2 (isUnit_integer_iff_norm_eq_one.2 hf₀)
  rw [reducedOrder_subst_translatedY, order_zero_of_isUnit (hu.map _)]

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` without constant term whose linear coefficient has
norm one has the reduced order (the order in `y` modulo the maximal ideal) one. -/
lemma reducedOrder_eq_one {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (hT₁ : ‖coeff 1 T‖ = 1) : C.reducedOrder T = 1 := by
  obtain ⟨u, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hT
  rw [constantCoeff_subst_eq C.constantCoeff_taylorVia_translatedY] at hT₀
  rw [coeff_one_subst C.constantCoeff_taylorVia_translatedY, coeff_one_taylorVia_translatedY,
    mul_one] at hT₁
  rw [reducedOrder_subst_translatedY, ← Nat.cast_one, order_eq_nat]
  have hu₁ : IsUnit (coeff 1 u) := isUnit_integer_iff_norm_eq_one.2 hT₁
  simp [show constantCoeff u = 0 from Subtype.ext hT₀, hu₁]

variable [PrimeSevenModEight d]

/-- The Taylor series `x = y ^ 2 + ⋯` of `C.translatedX` has the reduced order (the order in `y`
modulo the maximal ideal) two. -/
lemma reducedOrder_translatedX : C.reducedOrder (taylorVia ιₚ C.translatedX) = 2 := by
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have hy : y ∈ C.integralSeriesRing := C.isSeriesGenerator_translatedY.generator_mem
  -- The cubic reads `x u = y ^ 2` with the unit `u = 1 + x ^ 2 - a₁ y`.
  let u : ℂ_[p]⟦X⟧ := 1 + x ^ 2 - ιₚ C.a₁ • y
  have hu : u ∈ C.integralSeriesRing := sub_mem (add_mem (one_mem _) (pow_mem hx 2))
    (C.isSeriesGenerator_translatedY.smul_mem C.norm_a₁_le_one hy)
  have h_cubic : x * u = y * y := by
    simp only [u, smul_eq_C_mul]
    linear_combination -C.taylorVia_curve_eq ιₚ
  have hu₀ : C.reducedOrder u = 0 := C.reducedOrder_eq_zero hu
    (by simp [u, x, y, translatedX, constantCoeff_taylorVia, translatedY_zero])
  have hy₁ : C.reducedOrder y = 1 := C.reducedOrder_eq_one hy
    C.constantCoeff_taylorVia_translatedY (by simp [y])
  calc
    C.reducedOrder x = C.reducedOrder (x * u) := by rw [C.reducedOrder_mul hx hu, hu₀, add_zero]
    _ = 2 := by rw [h_cubic, C.reducedOrder_mul hy hy, hy₁, one_add_one_eq_two]

/-- The number `o(α)`: the order in `y` of `y(α z)` modulo the maximal ideal of `𝒪`, where `y` is
the Taylor series of `C.translatedY`. -/
noncomputable def insepDegree (α : ℂ) : ℕ∞ :=
  C.reducedOrder (rescale (ιₚ α) (taylorVia ιₚ C.translatedY))

/-- For `α` in the ring of integers `quadInt d` of `ℚ(√-d)`, the series `y(α z)` lies in
`C.integralSeriesRing = 𝒪[[y]]`, where `y` is the Taylor series of `C.translatedY`. -/
lemma rescale_translatedY_mem_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) :
    rescale (ιₚ α) (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  obtain ⟨ν, hν⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt hα)
  exact C.rescale_translatedY_mem_integralSeriesRing hν

/-- For `α` in the ring of integers `quadInt d` and `f ∈ C.integralSeriesRing = 𝒪[[y]]`, the reduced
order of `f(α z)` is the reduced order of `f` times `o(α) = C.insepDegree α`. -/
lemma reducedOrder_rescale {α : ℂ} (hα : α ∈ quadInt d) {f : ℂ_[p]⟦X⟧}
    (hf : f ∈ C.integralSeriesRing) :
    C.reducedOrder (rescale (ιₚ α) f) = C.reducedOrder f * C.insepDegree α := by
  obtain ⟨g, rfl⟩ := C.exists_eq_subst_of_mem_integralSeriesRing hf
  have hy₀ := C.constantCoeff_taylorVia_translatedY (p := p)
  rw [rescale_subst hy₀, reducedOrder_subst_translatedY, insepDegree,
    C.reducedOrder_subst (C.rescale_translatedY_mem_of_mem_quadInt hα)
      (constantCoeff_rescale.trans hy₀)]

/-- The inseparable degree is multiplicative on the ring of integers `quadInt d`. -/
lemma insepDegree_mul {α β : ℂ} (hα : α ∈ quadInt d) (hβ : β ∈ quadInt d) :
    C.insepDegree (α * β) = C.insepDegree α * C.insepDegree β := by
  rw [insepDegree, map_mul, ← rescale_rescale,
    C.reducedOrder_rescale hβ (C.rescale_translatedY_mem_of_mem_quadInt hα), ← insepDegree]

/-- An element `α` of the ring of integers `quadInt d` that is a unit at the place `ιₚ` has the
inseparable degree one. -/
lemma insepDegree_eq_one {α : ℂ} (hα : α ∈ quadInt d) (hα_unit : ‖ιₚ α‖ = 1) :
    C.insepDegree α = 1 := by
  refine C.reducedOrder_eq_one (C.rescale_translatedY_mem_of_mem_quadInt hα) ?_ ?_
  · simp [constantCoeff_rescale]
  · simp [coeff_rescale, hα_unit]

lemma insepDegree_pow {α : ℂ} (hα : α ∈ quadInt d) (n : ℕ) :
    C.insepDegree (α ^ n) = C.insepDegree α ^ n := by
  induction n with
  | zero => simpa using C.insepDegree_eq_one (one_mem _) (by simp)
  | succ n ih => rw [pow_succ, C.insepDegree_mul (pow_mem hα n) hα, ih, pow_succ]

/-- The torsion value (the value at `0` of the twisted translate) of the square of the sigma
function `σ`, in degree two (the degree of `σ ^ 2` as a section: `σ ^ 2 ∈ C.sections 2`), at the
point `t` of order two is a unit at the place `ιₚ`. Indeed the torsion value at `t` of `θ`, the
normalised twisted translate of `σ` by `t`, vanishes. -/
lemma norm_torsionValue_sigma_sq_t : ‖ιₚ (C.torsionValue 2 (C.σ ^ 2) C.t)‖ = 1 := by
  have hθ : C.torsionValue 1 C.θ C.t = 0 := by
    simp [torsionValue_eq, C.theta_eq_zero_iff.2 C.two_t_mem]
  have hσ : ‖ιₚ (C.torsionValue 1 C.σ C.t)‖ = 1 := by
    simpa [hθ] using C.max_norm_torsionValue (p := p)
      (⟨2, two_ne_zero, by simpa [two_mul] using C.two_t_mem⟩ : C.IsTorsion C.t)
  rw [C.torsionValue_pow 2 1, map_pow, norm_pow, hσ, one_pow]

/-- If `α ≠ 0` lies in the ring of integers `quadInt d` and has the norm `ν`, then `t / α` is a
torsion point: `2 ν · (t / α) = ᾱ · 2 t` lies in the lattice. -/
lemma isTorsion_t_div {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.IsTorsion (C.t / α) := by
  have h_eq : ((2 * ν : ℕ) : ℂ) * (C.t / α) = conj α * (C.t + C.t) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← hν]
    field
  exact ⟨2 * ν, mul_ne_zero two_ne_zero fun hν_zero ↦ by simp [hν_zero, hα₀] at hν,
    by simpa only [h_eq] using C.mul_mem_of_quadInt (conj_mem_quadInt hα) C.two_t_mem⟩

/-- Let `α ≠ 0` lie in the ring of integers `quadInt d` and have the norm `ν`. As Taylor series over
`ℂ_[p]`, `σ(α z) ^ 2 = θ ^ (2 ν) R(x)` with `x` the series of `C.translatedX`, for a polynomial `R`
whose coefficients are integral at the place `ιₚ` and which has a unit coefficient in a degree at
most `ν`. Here `σ` is the sigma function of the lattice and `θ` is its normalised twisted translate
by the point `t` of order two. -/
lemma exists_rescale_sigma_sq_eq {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ R : Polynomial ℂ,
      (∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1) ∧
      (∃ i ≤ ν, ‖ιₚ (R.coeff i)‖ = 1) ∧
      rescale (ιₚ α) (taylorVia ιₚ (C.σ ^ 2)) =
        taylorVia ιₚ C.θ ^ (2 * ν) * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by
  -- `σ(α z) ^ 2` is an even section of degree `2 ν` with integral torsion values; the monomial
  -- section of `(a, b, 0)` is `θ ^ a (σ ^ 2) ^ b`.
  have h_isog : C.IsIsogeny C.periodPair α ν := ⟨C.mul_mem_of_quadInt hα, by rw [hν]⟩
  have h_sec : C.σ ^ 2 ∈ C.sections 2 := by
    simpa [monomialSection] using C.monomialSection_mem (0, 1, 0)
  have h_int : C.HasIntegralValues 2 (C.σ ^ 2) := by
    simpa [monomialSection] using C.hasIntegralValues_monomialSection (0, 1, 0)
  have h_even : Function.Even fun z : ℂ ↦ (C.σ ^ 2) (α * z) := fun z ↦ by simp [sigma_neg]
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ,
      C.IsIntegralEvenExpansion (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) R :=
    C.exists_polynomial_of_even (C.comp_mul_mem_sections h_isog h_sec) (h_int.comp_isogeny h_isog)
      h_even
  refine ⟨R, hR.norm_coeff_le_one, ?_,
    by rw [← hR.taylorVia_eq, taylorVia, taylorVia, taylorAtZero_comp_mul, rescale_map]⟩
  -- At `t / α` the torsion value of `σ(α z) ^ 2` is that of `σ ^ 2` at `t`, which is a unit.
  let m (i : ℕ) : ℂ := C.torsionValue (2 * ν) (C.monomialSection (2 * ν - 2 * i, i, 0)) (C.t / α)
  have h_value : C.torsionValue 2 (C.σ ^ 2) C.t =
      ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := calc
    _ = C.torsionValue (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) (C.t / α) := by
      rw [C.torsionValue_comp_isogeny h_isog, mul_div_cancel₀ C.t hα₀]
    _ = ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := by
      simp only [m, torsionValue_eq, hR.eq_sum, Nat.mul_div_cancel_left ν two_pos,
        Finset.sum_mul, mul_assoc]
  -- The monomials have integral torsion values, so the largest term has a unit coefficient.
  have hm (i : ℕ) (hi : i ≤ ν) : ‖ιₚ (m i)‖ ≤ 1 := by
    have h_deg : monomialDeg (2 * ν - 2 * i, i, 0) = 2 * ν := by grind
    simpa only [h_deg] using C.hasIntegralValues_monomialSection (2 * ν - 2 * i, i, 0) _
      (C.isTorsion_t_div hα hα₀ hν)
  obtain ⟨i, hi, h_le⟩ : ∃ i ∈ Finset.range (ν + 1),
      ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ ≤ ‖ιₚ (R.coeff i * m i)‖ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.nonempty_range_add_one _
  have hi_le : i ≤ ν := Finset.mem_range_succ_iff.1 hi
  refine ⟨i, hi_le, (hR.norm_coeff_le_one i).antisymm ?_⟩
  calc
    1 = ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ := by
      rw [← map_sum, ← h_value, C.norm_torsionValue_sigma_sq_t]
    _ ≤ ‖ιₚ (R.coeff i)‖ * ‖ιₚ (m i)‖ := by rwa [← norm_mul, ← map_mul]
    _ ≤ ‖ιₚ (R.coeff i)‖ := mul_le_of_le_one_right (norm_nonneg _) (hm i hi_le)

omit [PrimeSevenModEight d] in
/-- The Taylor series of `σ ^ 2` is `x θ ^ 2`. Here `σ` is the sigma function of the lattice, `θ`
is its normalised twisted translate by `t`, and `x` is the series of `C.translatedX`. -/
lemma taylorVia_sigma_sq :
    taylorVia ιₚ (C.σ ^ 2) = taylorVia ιₚ C.translatedX * taylorVia ιₚ C.θ ^ 2 := by
  rw [taylorVia, C.taylorAtZero_congr (f := C.σ ^ 2) (g := fun z ↦ C.translatedX z * C.θ z ^ 2)
      fun z hz ↦ C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    taylorAtZero_mul (by fun_prop) (by fun_prop), taylorAtZero_pow (by fun_prop), map_mul, map_pow]

/-- Let `α` in the ring of integers `quadInt d` have the norm `ν`. As Taylor series over `ℂ_[p]`,
`θ(α z) = θ ^ ν v` for a series `v ∈ C.integralSeriesRing = 𝒪[[y]]` with the constant coefficient
`1`. Here `θ` is the normalised twisted translate of `σ` by `t`. -/
lemma exists_rescale_theta_eq_pow_mul_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ v ∈ C.integralSeriesRing, constantCoeff v = 1 ∧
      rescale (ιₚ α) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ ν * v := by
  have h_isog : C.IsIsogeny C.periodPair α ν := ⟨C.mul_mem_of_quadInt hα, by rw [hν]⟩
  obtain ⟨v, hv, hθ⟩ := C.exists_rescale_theta_eq_theta_pow_mul (p := p) h_isog
  refine ⟨v, hv, ?_, hθ⟩
  simpa [constantCoeff_rescale, constantCoeff_taylorVia, theta_zero] using
    (congrArg constantCoeff hθ).symm

/-- Let `R` be a complex polynomial whose coefficients are integral at the place `ιₚ` and whose
coefficient of degree `i` is a unit there. Then `R(x)` has the reduced order (the order in `y`
modulo the maximal ideal) at most `2 i`, where `x` is the series of `C.translatedX`. -/
lemma reducedOrder_aeval_translatedX_le {R : Polynomial ℂ} (hR : ∀ j : ℕ, ‖ιₚ (R.coeff j)‖ ≤ 1)
    {i : ℕ} (hi : ‖ιₚ (R.coeff i)‖ = 1) :
    C.reducedOrder ((R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)) ≤ 2 * i := by
  obtain ⟨S, hS⟩ : ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = (R.map ιₚ : Polynomial ℂ_[p]) :=
    mem_range_seriesToCp.2 (by simpa using hR)
  have h_coeff : ((coeff i S : valRingCp p) : ℂ_[p]) = ιₚ (R.coeff i) :=
    (congrArg (coeff i) hS).trans (by simp)
  have h_unit : IsUnit (coeff i S) := isUnit_integer_iff_norm_eq_one.2 (by rw [h_coeff, hi])
  have h_order : (S.map (residue (valRingCp p))).order ≤ i :=
    order_le i (h_unit.map (residue (valRingCp p))).ne_zero
  have hx₀ : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by
    simp [translatedX, constantCoeff_taylorVia]
  rw [← subst_coe (.of_constantCoeff_zero' hx₀), ← hS,
    C.reducedOrder_subst C.taylorVia_translatedX_mem_integralSeriesRing hx₀,
    C.reducedOrder_translatedX, mul_comm]
  gcongr

/-- **Inseparable degree.** Let `d` be a prime ≡ 7 mod 8 and fix a `p`-adic place of ℂ. Let
`C : CMLattice d` be a CM lattice: a lattice stable under the integers of ℚ(√-d), with a point `t`
of order two scaled so that `℘''(t) = 2` and a square root of `12 ℘(t)`, and with neither `ω t` nor
`ω̄ t` in the lattice, where `ω = (1 + √-d) / 2`. If `α ≠ 0` lies in the ring of integers
`quadInt d` of `ℚ(√-d)` and `α ᾱ = ν`, then `C.insepDegree α` is at most `ν`; this is the order in
`y` of `y(α z)` modulo the maximal ideal of `𝒪` at the chosen place, where `y` is the Taylor series
of `C.translatedY`. -/
lemma insepDegree_le {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.insepDegree (p := p) α ≤ ν := by
  -- We have `x(α z) v ^ 2 = R(x)` with the unit `v = θ(α z) / θ ^ ν`; compare the orders.
  obtain ⟨R, hR_int, ⟨i, hi_le, hi_unit⟩, hR⟩ :=
    C.exists_rescale_sigma_sq_eq (p := p) hα hα₀ hν
  obtain ⟨v, hv, hv₀, hθ⟩ := C.exists_rescale_theta_eq_pow_mul_of_mem_quadInt (p := p) hα hν
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have h_key : rescale (ιₚ α) x * (v * v) = (R.map ιₚ).aeval x := by
    have hθ_unit : IsUnit (taylorVia ιₚ C.θ) :=
      isUnit_iff_constantCoeff.2 (by simp [constantCoeff_taylorVia, theta_zero])
    refine (hθ_unit.pow (2 * ν)).mul_left_cancel ?_
    rw [← hR, taylorVia_sigma_sq, map_mul, map_pow, hθ]
    ring
  have hv_order : C.reducedOrder (v * v) = 0 :=
    C.reducedOrder_eq_zero (mul_mem hv hv) (by simp [hv₀])
  have hx_rescale : rescale (ιₚ α) x ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_mem_quadInt hα) hx
  have h_two : 2 * C.insepDegree α ≤ 2 * ν := calc
    2 * C.insepDegree α = C.reducedOrder (rescale (ιₚ α) x * (v * v)) := by
      rw [C.reducedOrder_mul hx_rescale (mul_mem hv hv), hv_order, add_zero,
        C.reducedOrder_rescale hα hx, C.reducedOrder_translatedX]
    _ ≤ 2 * i := by
      rw [h_key]
      exact C.reducedOrder_aeval_translatedX_le hR_int hi_unit
    _ ≤ 2 * ν := by gcongr
  exact (ENat.mul_le_mul_left_iff two_ne_zero (ENat.ofNat_ne_top 2)).1 h_two

/-- **Inseparable degree of `π_p`.** For every prime `p` the inseparable degree of `π_p` (the order
in `y` of `y(π_p z)` modulo the maximal ideal) is at most `q_p`. Here `π_p = piPrime d p` is `√-d`
for `p = d` and `p` otherwise, and `q_p = primeNorm d p` is the norm of a prime of `ℚ(√-d)` above
`p`. A case of Deuring's criterion: the formal group of the reduction has height at most one at
split primes and at most two at the others. -/
lemma insepDegree_piPrime_le : C.insepDegree (p := p) (piPrime d p) ≤ primeNorm d p := by
  obtain hp | hp := ne_or_eq (chiK d p) 1
  · exact C.insepDegree_le (piPrime_mem_quadInt d) (piPrime_ne_zero d) (piPrime_mul_conj d hp)
  -- For split `p` (`chiK d p = 1`) we have `π_p = q_p = p`, and `p ^ h = α ᾱ` with `‖ιₚ ᾱ‖ = 1`.
  obtain ⟨h, α, h_ne, hα, h_norm, h_unit⟩ : ∃ (h : ℕ) (α : ℂ),
      h ≠ 0 ∧ α ∈ quadInt d ∧ α * conj α = p ^ h ∧ ‖ιₚ (conj α)‖ = 1 :=
    exists_mul_conj_eq_pow hp
  have hα₀ : α ≠ 0 := fun hα_zero ↦ by simp [hα_zero] at h_unit
  have h_pow : C.insepDegree p ^ h ≤ (p : ℕ∞) ^ h := calc
    C.insepDegree p ^ h = C.insepDegree α * C.insepDegree (conj α) := by
      rw [← C.insepDegree_pow (natCast_mem _ p), ← h_norm,
        C.insepDegree_mul hα (conj_mem_quadInt hα)]
    _ = C.insepDegree α := by rw [C.insepDegree_eq_one (conj_mem_quadInt hα) h_unit, mul_one]
    _ ≤ (p : ℕ∞) ^ h := by exact_mod_cast C.insepDegree_le hα hα₀ (by rw [h_norm, Nat.cast_pow])
  have hpd : p ≠ d := by grind [chiK_cases d p]
  rw [show primeNorm d p = p by simp [primeNorm, hp], piPrime, ite_eq_right hpd]
  by_contra! h_lt
  exact (WithTop.pow_lt_pow_left h_lt h_ne).not_ge h_pow

end CMLattice

end New

end GrhPort1

-- Lib.CM.Integrality.LogTheta
section GrhPort2

/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`: `√-d g''(0)` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

section NegLogTheta

open PowerSeries WithPiTopology ComplexConjugate

namespace New

/-- The series `f(a z)` depends continuously on `a`, coefficient by coefficient. -/
lemma continuous_rescale {p : ℕ} [Fact p.Prime] (f : ℂ_[p]⟦X⟧) :
    Continuous fun a : ℂ_[p] ↦ rescale a f := by
  refine continuous_iff_continuousAt.2 fun a ↦ (tendsto_iff_coeff_tendsto _ _ _ _).2 fun n ↦ ?_
  simp only [coeff_rescale]
  exact ((continuous_pow n).mul continuous_const).tendsto a

/-- For a series `g` without constant term, `exp (s g)` depends continuously on `s`. -/
lemma continuous_expSubst_smul {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : Continuous fun s : ℂ_[p] ↦ expSubst (s • g) := by
  simp only [expSubst, ← subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero' hg₀)]
  exact (continuous_subst (.of_constantCoeff_zero' hg₀)).comp (continuous_rescale (exp ℂ_[p]))

/-- If the subring `B` is the ring `𝒪[[T]]` of integral power series in `T`, then it is closed
under coefficientwise limits. -/
lemma IsSeriesGenerator.isClosed {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) : IsClosed (B : Set ℂ_[p]⟦X⟧) := by
  obtain ⟨Z, hZ0, -, -, h_mem⟩ := hB.exists_subst_inverse
  have h_eq : (B : Set ℂ_[p]⟦X⟧) = ⋂ n : ℕ, {f : ℂ_[p]⟦X⟧ | ‖coeff n (subst Z f)‖ ≤ 1} :=
    Set.ext fun f ↦ by simp only [SetLike.mem_coe, h_mem, mem_range_seriesToCp, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_iInter fun n ↦ isClosed_le (Continuous.norm ((continuous_coeff _ n).comp
    (continuous_subst (.of_constantCoeff_zero' hZ0)))) continuous_const

/-- If `T(0) = 0`, then the coefficient of `X²` in `f(T)` is `f₁ T₂ + f₂ T₁²`, where `f_n` and
`T_n` are the coefficients of `X ^ n` in `f` and `T`. -/
lemma coeff_two_subst {p : ℕ} [Fact p.Prime] {T f : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) :
    coeff 2 (f.subst T) = coeff 1 f * coeff 2 T + coeff 2 f * coeff 1 T ^ 2 := by
  -- Only the powers `T` and `T ^ 2` contribute to degree two.
  have h_sq : coeff 2 (T ^ 2) = coeff 1 T ^ 2 := by
    simp [sq, coeff_mul, Finset.Nat.antidiagonal_succ, hT₀]
  have h_pow (n : ℕ) (hn₁ : n ≠ 1) (hn₂ : n ≠ 2) : coeff 2 (T ^ n) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coeff_one]
    · exact X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hT₀) n) 2 (by omega)
  rw [coeff_subst' (.of_constantCoeff_zero' hT₀), finsum_eq_sum_of_support_subset _ (s := {1, 2}),
    Finset.sum_pair (by norm_num), pow_one, h_sq, smul_eq_mul, smul_eq_mul]
  intro n hn
  by_contra h_not
  simp_all

/-- If an element `f` of the ring `B = 𝒪[[T]]` of integral power series in `T = X + ⋯` has no
linear term, then its coefficient of `X²` is its coefficient of `T²`, so it is integral. -/
lemma IsSeriesGenerator.norm_coeff_two_le_one {p : ℕ} [Fact p.Prime] {B : Subring ℂ_[p]⟦X⟧}
    {T f : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) (hf : f ∈ B) (hf₁ : coeff 1 f = 0) : ‖coeff 2 f‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  rw [coeff_one_subst hB.constantCoeff_eq_zero, hB.coeff_one, mul_one] at hf₁
  rw [coeff_two_subst hB.constantCoeff_eq_zero, hf₁, hB.coeff_one, zero_mul, zero_add, one_pow,
    mul_one]
  exact mem_range_seriesToCp.1 ⟨g, rfl⟩ 2

/-- For a series `g` without constant term, `exp g * exp (-g) = 1`. -/
lemma expSubst_mul_expSubst_neg_eq_one {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : expSubst g * expSubst (-g) = 1 := by
  have h_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg₀, neg_zero]
  rw [← expSubst_add _ hg₀ h_neg, add_neg_cancel, expSubst, subst_zero_eq_C_constantCoeff,
    constantCoeff_exp, map_one, map_one]

/-- For a series `g` without constant term and a natural number `n`, `exp (n g) = (exp g) ^ n`. -/
lemma expSubst_natCast_smul_eq_pow {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) (n : ℕ) : expSubst ((n : ℂ_[p]) • g) = expSubst g ^ n := by
  rw [expSubst, ← subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero' hg₀),
    ← exp_pow_eq_rescale_exp, subst_pow (.of_constantCoeff_zero' hg₀)]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- The derivative of the even function `θ` vanishes at `0`. -/
lemma deriv_theta_zero : deriv C.θ 0 = 0 :=
  self_eq_neg.1 <| by simpa only [C.theta_neg, neg_zero] using deriv_comp_neg C.θ 0

/-- Let `Λ` be the lattice of `C`, `t` its 2-torsion point and `θ` its theta function. For
`z + t ∉ Λ`, we have `θ'(z)² = θ(z) θ''(z) + (−θ''(0) + x(z)) θ(z)²`, where `x(z) = ℘(z + t) − ℘(t)`
is `translatedX`. This is the equation `g'' = g''(0) + x(z)` for `g = -log θ`, multiplied by `θ²`;
here `g''(0) = -θ''(0)`. -/
lemma deriv_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) : deriv C.θ z ^ 2 =
    C.θ z * deriv (deriv C.θ) z + (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2 := by
  -- Differentiate the addition formula for `θ(z + w) θ(z - w)` twice in `w`, at `w = 0`.
  have h_left : deriv (fun v ↦ deriv (fun w ↦ C.θ (z + w) * C.θ (z - w)) v) 0 =
      deriv (deriv C.θ) z * C.θ z + -(deriv C.θ z * deriv C.θ z) +
        (C.θ z * deriv (deriv C.θ) z + -(deriv C.θ z * deriv C.θ z)) := by
    simp (disch := fun_prop) [deriv_comp_const_add, deriv_comp_const_sub]
  have h_right : deriv (fun v ↦ deriv
      (fun w ↦ C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2)) v) 0 =
      C.θ z ^ 2 * (2 * deriv (deriv C.θ) 0 - C.translatedX z * 2) := by
    simp (disch := fun_prop) [C.deriv_theta_zero, C.theta_zero, sigma_apply_zero, deriv_sigma_zero]
  rw [funext (C.theta_add_mul_theta_sub hz), h_right] at h_left
  linear_combination (1 / 2 : ℂ) * h_left

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The power series `g = -log θ` with `g(0) = 0`: the negative logarithm of the Taylor series of
`θ`, read in `ℂ_p`. -/
noncomputable def negLogTheta : ℂ_[p]⟦X⟧ := -logOf (taylorVia ιₚ C.θ)

lemma constantCoeff_taylorVia_theta : constantCoeff (taylorVia ιₚ C.θ) = 1 := by
  rw [constantCoeff_taylorVia, C.theta_zero, map_one]

lemma constantCoeff_taylorVia_translatedX : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by
  rw [constantCoeff_taylorVia, translatedX, zero_add, sub_self, map_zero]

lemma constantCoeff_negLogTheta : constantCoeff C.negLogTheta = 0 := by
  rw [negLogTheta, map_neg, constantCoeff_logOf C.constantCoeff_taylorVia_theta, neg_zero]

lemma taylorVia_theta_eq_expSubst : taylorVia ιₚ C.θ = expSubst (-C.negLogTheta) := by
  rw [negLogTheta, neg_neg, expSubst_logOf C.constantCoeff_taylorVia_theta]

lemma derivative_taylorVia_theta :
    d⁄dX (taylorVia ιₚ C.θ) = -(taylorVia ιₚ C.θ * d⁄dX C.negLogTheta) := by
  rw [negLogTheta, map_neg, mul_neg, neg_neg,
    mul_derivative_logOf C.constantCoeff_taylorVia_theta]

/-- The linear coefficient of `g = -log θ` vanishes, since `θ'(0) = 0`. -/
lemma coeff_one_negLogTheta : coeff 1 C.negLogTheta = 0 := by
  have h_deriv : coeff 0 (d⁄dX C.negLogTheta) = 0 := by
    simpa [derivative_taylorVia, C.deriv_theta_zero, C.constantCoeff_taylorVia_theta] using
      congrArg constantCoeff C.derivative_taylorVia_theta
  simpa [coeff_derivative] using h_deriv

/-- The Taylor series `θ` satisfies `θ'² = θ θ'' + (g''(0) + x) θ²`, with `g''(0) = -θ''(0)` and
`x = translatedX`. -/
lemma derivative_taylorVia_theta_sq : d⁄dX (taylorVia ιₚ C.θ) ^ 2 =
    taylorVia ιₚ C.θ * d⁄dX (d⁄dX (taylorVia ιₚ C.θ)) +
      (PowerSeries.C (ιₚ (-deriv (deriv C.θ) 0)) + taylorVia ιₚ C.translatedX) *
        taylorVia ιₚ C.θ ^ 2 := by
  have h_tay : map ιₚ (taylorAtZero fun z : ℂ ↦ deriv C.θ z ^ 2) =
      map ιₚ (taylorAtZero fun z : ℂ ↦ C.θ z * deriv (deriv C.θ) z +
        (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2) :=
    congrArg (map ιₚ) (C.taylorAtZero_congr fun z hz ↦ C.deriv_theta_sq hz)
  simp (disch := fun_prop) only [taylorAtZero_pow, taylorAtZero_add, taylorAtZero_mul,
    taylorAtZero_const] at h_tay
  simpa only [taylorVia, derivative_taylorVia, map_add, map_mul, map_pow, map_C] using h_tay

/-- Let `ιₚ : ℂ → ℂ_[p]` be a `p`-adic place. Let `g = -log θ` be the negative logarithm, normalised
by `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of `C`, read in `ℂ_[p]`. Let
`x` be the Taylor series of `translatedX`, `x(z) = ℘(z + t) − ℘(t)` for the 2-torsion point `t`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. Then `g'' = g''(0) + x` as power series, where the
constant `g''(0)` is twice the second coefficient of `g`. -/
lemma derivative_derivative_negLogTheta : d⁄dX (d⁄dX C.negLogTheta) =
    .C (2 * coeff 2 C.negLogTheta) + taylorVia ιₚ C.translatedX := by
  set θ : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.θ
  set c : ℂ_[p] := ιₚ (-deriv (deriv C.θ) 0)
  have h_ser : d⁄dX θ ^ 2 =
      θ * d⁄dX (d⁄dX θ) + (.C c + taylorVia ιₚ C.translatedX) * θ ^ 2 :=
    C.derivative_taylorVia_theta_sq
  have h_first : d⁄dX θ = -(θ * d⁄dX C.negLogTheta) := C.derivative_taylorVia_theta
  have h_second : d⁄dX (d⁄dX θ) = -(θ * d⁄dX (d⁄dX C.negLogTheta) +
      d⁄dX C.negLogTheta * d⁄dX θ) := by
    conv_lhs => rw [h_first, map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hθ_ne : θ ≠ 0 := fun h_zero ↦ by
    have h_one : constantCoeff θ = 1 := C.constantCoeff_taylorVia_theta
    simp [h_zero] at h_one
  have h_eq : d⁄dX (d⁄dX C.negLogTheta) = .C c + taylorVia ιₚ C.translatedX := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hθ_ne) ?_
    rw [h_second, h_first] at h_ser
    linear_combination h_ser
  -- The constant is read off at `z = 0`, where `x` vanishes.
  have h_const : 2 * coeff 2 C.negLogTheta = c := by
    simpa [coeff_derivative, translatedX, one_add_one_eq_two, mul_comm] using
      congrArg (coeff 0) h_eq
  rw [h_const, h_eq]

/-- The identity `exp (s g(z) - g(δ z)) = exp (s g(z)) θ(δ z)` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_sub_rescale_eq (δ s : ℂ_[p]) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) =
      expSubst (s • C.negLogTheta) * rescale δ (taylorVia ιₚ C.θ) := by
  have h0 : constantCoeff C.negLogTheta = 0 := C.constantCoeff_negLogTheta
  have h_neg : constantCoeff (-C.negLogTheta) = 0 := by rw [map_neg, h0, neg_zero]
  have h_smul : constantCoeff (s • C.negLogTheta) = 0 := by rw [constantCoeff_smul, h0, smul_zero]
  have h_rescale : constantCoeff (rescale δ (-C.negLogTheta)) = 0 := by
    rw [constantCoeff_rescale, h_neg]
  rw [C.taylorVia_theta_eq_expSubst, rescale_subst h_neg, sub_eq_add_neg, ← map_neg]
  exact expSubst_add _ h_smul h_rescale

/-- If `θ(δ z) = θ(z) ^ n u`, then `exp (n g(z) - g(δ z)) = u` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_smul_negLogTheta_sub_rescale_eq {n : ℕ} {δ : ℂ_[p]} {u : ℂ_[p]⟦X⟧}
    (h_rescale : rescale δ (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ n * u) :
    expSubst ((n : ℂ_[p]) • C.negLogTheta - rescale δ C.negLogTheta) = u := by
  have h_inv : expSubst C.negLogTheta * taylorVia ιₚ C.θ = 1 := by
    rw [C.taylorVia_theta_eq_expSubst, expSubst_mul_expSubst_neg_eq_one C.constantCoeff_negLogTheta]
  rw [C.expSubst_sub_rescale_eq, h_rescale,
    expSubst_natCast_smul_eq_pow C.constantCoeff_negLogTheta, ← mul_assoc, ← mul_pow, h_inv,
    one_pow, one_mul]

/-- The Taylor series at `0` of `x = C.translatedX`, i.e. of `℘(z + t) − ℘(t)`, with `ιₚ` applied to
its coefficients, is divisible by `X ^ 2` in `ℂ_p⟦X⟧`: it has no terms of degree below two. -/
lemma X_sq_dvd_taylorVia_translatedX : X ^ 2 ∣ taylorVia ιₚ C.translatedX := by
  -- Compare constant terms in `x' = 2 y + a₁ x`, where both `x` and `y` vanish at `0`.
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 := by
    simpa only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_add, map_mul, mul_zero,
      coeff_zero_eq_constantCoeff_apply, C.constantCoeff_taylorVia_translatedX,
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero] using
      congrArg (coeff 0) (C.derivative_taylorVia_translatedX ιₚ)
  refine X_pow_dvd_iff.2 fun n hn ↦ ?_
  interval_cases n <;> simp [h1, translatedX]

/-- The coefficient of `z²` in the series of `x = translatedX` in `ℂ_p` is `1`. -/
lemma coeff_two_taylorVia_translatedX : coeff 2 (taylorVia ιₚ C.translatedX) = 1 := by
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 :=
    X_pow_dvd_iff.1 C.X_sq_dvd_taylorVia_translatedX 1 one_lt_two
  -- Compare linear coefficients in `x' = 2 y + a₁ x`.
  have h_two : coeff 2 (taylorVia ιₚ C.translatedX) * 2 = 1 * 2 := by
    simpa only [coeff_derivative, Nat.cast_one, one_add_one_eq_two, two_mul, map_add, coeff_C_mul,
      h1, C.isSeriesGenerator_translatedY.coeff_one, mul_zero, add_zero, one_mul] using
      congrArg (coeff 1) (C.derivative_taylorVia_translatedX ιₚ)
  exact mul_right_cancel₀ two_ne_zero h_two

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the series
`exp (a ā g(z) - g(a z)) = θ(a z) / θ(z) ^ (a ā)` lies in `integralSeriesRing`, the ring `𝒪[[y]]` of
integral series in `y = translatedY`. -/
lemma expSubst_sub_rescale_mem_of_mem_quadInt [PrimeSevenModEight d] {a : ℂ} (ha : a ∈ quadInt d) :
    expSubst (ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta) ∈
      C.integralSeriesRing := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.IsIsogeny C.periodPair a N :=
    exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt ha)
  obtain ⟨v, hv, h_eq⟩ : ∃ v ∈ C.integralSeriesRing,
      rescale (ιₚ a) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ N * v :=
    C.exists_rescale_theta_eq_theta_pow_mul hN
  obtain ⟨-, h_area⟩ := hN
  have h_norm : a * conj a = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne') h_area
  rwa [h_norm, map_natCast, C.expSubst_smul_negLogTheta_sub_rescale_eq h_eq]

/-- Let `F δ s` be a series that depends continuously on `(δ, s)` and lies in `integralSeriesRing`,
the ring `𝒪[[y]]` of integral series in `y = translatedY`, at the pairs `(α, α ᾱ)` in `ℂ_p²`, with
`α` an integer of `K = ℚ(√-d)`. Then it lies in this ring at every limit of these pairs. -/
lemma mem_integralSeriesRing_of_mem_normPairClosure {F : ℂ_[p] → ℂ_[p] → ℂ_[p]⟦X⟧}
    (hF : Continuous F.uncurry)
    (h_base : ∀ a ∈ quadInt d, F (ιₚ a) (ιₚ (a * conj a)) ∈ C.integralSeriesRing) {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) : F δ s ∈ C.integralSeriesRing := by
  refine C.isSeriesGenerator_translatedY.isClosed.closure_subset
    (map_mem_closure (f := F.uncurry) hF h_pair ?_)
  rintro x ⟨a, ha, rfl⟩
  exact h_base a ha

variable [PrimeSevenModEight d]

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let `y(X)` be the
`ιₚ`-Taylor series at `0` of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. Then the rescaled series `y(δ X)` lies in `C.integralSeriesRing`, the ring
`𝒪[[y]]` of integral power series in `y(X)`. -/
lemma rescale_translatedY_mem_of_mem_normPairClosure {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) :
    rescale δ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  refine C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ _ ↦ rescale δ (taylorVia ιₚ C.translatedY))
    ((continuous_rescale _).comp continuous_fst) (fun a ha ↦ ?_) h_pair
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt ha)
  exact C.rescale_translatedY_mem_integralSeriesRing hN

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let
`g = C.negLogTheta` be the series `-log θ` over `ℂ_p` with `g(0) = 0`. Then `exp (s g(X) - g(δ X))`
lies in `C.integralSeriesRing`. This is the ring `𝒪[[y]]` of integral power series in the
`ιₚ`-Taylor series of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. -/
lemma expSubst_sub_rescale_mem {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ normPairClosure d) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) ∈ C.integralSeriesRing := by
  refine C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ s ↦ expSubst (s • C.negLogTheta - rescale δ C.negLogTheta)) ?_
    (fun a ha ↦ C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_pair
  simp only [Function.uncurry_def, C.expSubst_sub_rescale_eq]
  exact ((continuous_expSubst_smul C.constantCoeff_negLogTheta).comp continuous_snd).mul
    ((continuous_rescale _).comp continuous_fst)

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the number `a (ā - a) g''(0) / 2` is
integral in `ℂ_p`: it is the coefficient of `y²` in `exp (a ā g(z) - g(a z)) ∈ 𝒪[[y]]`. Here
`g''(0) / 2` is the second coefficient of `g`. -/
lemma mul_coeff_two_negLogTheta_mem_valRingCp {a : ℂ} (ha : a ∈ quadInt d) :
    ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta ∈ valRingCp p := by
  set f : ℂ_[p]⟦X⟧ := ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta with hf
  have h_zero : constantCoeff f = 0 :=
    constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta _ _
  have h_one : coeff 1 f = 0 := by simp [hf, C.coeff_one_negLogTheta]
  have h_two : coeff 2 f = ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta := by
    simp [hf, mul_sub, sub_mul, sq]
  -- As `f` begins in degree two, `exp f = 1 + f + ⋯` has the terms of `f` in degrees one and two.
  have h_exp_one : coeff 1 (expSubst f) = 0 := by
    rw [expSubst, coeff_one_subst h_zero, h_one, mul_zero]
  have h_exp_two : coeff 2 (expSubst f) = coeff 2 f := by
    simp [expSubst, coeff_two_subst h_zero, h_one, coeff_exp]
  have h_norm : ‖coeff 2 (expSubst f)‖ ≤ 1 :=
    C.isSeriesGenerator_translatedY.norm_coeff_two_le_one
      (C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_exp_one
  -- An element of `valRingCp p` is by definition one of norm at most `1`.
  rwa [h_exp_two, h_two] at h_norm

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `g = -log θ` be
the negative logarithm, with `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of
`C`, read in `ℂ_[p]`. Then, for `√-d = i √d`, the number `ιₚ(√-d) g''(0)` has norm at most `1` in
`ℂ_[p]`; here `g''(0)` is twice the second coefficient of `g`. -/
lemma norm_sqrt_mul_coeff_two_negLogTheta_le_one :
    ‖ιₚ (.I * √d) * (2 * coeff 2 C.negLogTheta)‖ ≤ 1 := by
  -- The difference of the numbers `a (ā - a) g''(0) / 2` at `a = β̄` and `a = β`, with `β` the
  -- generator of the integers of `K`, is `√-d g''(0) / 2`.
  set β : ℂ := quadGen d with hβ
  have h_diff : ιₚ (.I * √d) =
      ιₚ (conj β * (conj (conj β) - conj β)) - ιₚ (β * (conj β - β)) := by
    rw [← map_sub, Complex.conj_conj, hβ, conj_quadGen, quadGen]
    congr 1
    ring
  have h_half : ιₚ (.I * √d) * coeff 2 C.negLogTheta ∈ valRingCp p := by
    rw [h_diff, sub_mul]
    exact sub_mem
      (C.mul_coeff_two_negLogTheta_mem_valRingCp (conj_mem_quadInt quadGen_mem_quadInt))
      (C.mul_coeff_two_negLogTheta_mem_valRingCp quadGen_mem_quadInt)
  -- Multiply by `2`, which is integral.
  rw [mul_left_comm]
  exact mul_mem (ofNat_mem _ 2) h_half

end CMLattice

end New

end NegLogTheta

/-! ## The constant coefficient in one variable -/

section LogTheta

open PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The constant coefficient of a series in one variable, read as a multivariate series, is its
constant coefficient as a power series. -/
@[simp] lemma mvPowerSeries_constantCoeff_eq (g : ℂ_[p]⟦X⟧) :
    MvPowerSeries.constantCoeff g = constantCoeff g := rfl

end New

end LogTheta

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open MvPowerSeries Finset Fin

namespace New

section LinearForms
variable {R X : Type} [CommRing R] [Fintype X]

/-- The linear form `linearSeries c = ∑ x, c x • X x` has constant term zero, so it can be
substituted into a power series. -/
lemma hasSubst_linearSeries (c : X → R) : PowerSeries.HasSubst (linearSeries c) :=
  .of_constantCoeff_zero (constantCoeff_linearSeries c)

lemma pderiv_linearSeries (c : X → R) (x : X) : pderiv x (linearSeries c) = C (c x) := by
  classical
  simp [linearSeries, pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- The chain rule for a series `g` at a linear form: the partial derivative of `g(c z)` in the
variable `z_x` is `c x` times `g'(c z)`. -/
lemma pderiv_subst_linearSeries (c : X → R) (g : PowerSeries R) (x : X) :
    pderiv x (g.subst (linearSeries c)) =
      c x • (PowerSeries.derivative g).subst (linearSeries c) := by
  rw [PowerSeries.subst_def, pderiv_subst (hasSubst_linearSeries c).const,
    Fintype.sum_unique, pderiv_linearSeries, smul_eq_C_mul, mul_comm]
  rfl

/-- Scaling the variables of `g(c z)` scales the coefficients of the linear form. -/
lemma rescale_subst_linearSeries_eq_mul (a c : X → R) (g : PowerSeries R) :
    rescale a (g.subst (linearSeries c)) = g.subst (linearSeries (a * c)) := by
  have ha : HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X R)) := .smul_X a
  have h_linear : (linearSeries c).subst (a • MvPowerSeries.X) = linearSeries (a * c) := by
    simp only [linearSeries, ← coe_substAlgHom ha, map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', Pi.mul_apply, smul_smul, mul_comm]
  rw [rescale_eq_subst, PowerSeries.subst_def,
    subst_comp_subst_apply (hasSubst_linearSeries c).const ha, h_linear, PowerSeries.subst_def]

end LinearForms

section AdditionFormula
variable {A : Type} [CommRing A] (a x₀ y₀ x₁ y₁ u : A)

/-- Euler's formula for the `y`-coordinate of the sum of two points `(x₀, y₀)` and `(x₁, y₁)` on
the cubic `y² + a x y = x³ + x` with origin `(0, 0)`; here `u` stands for `1 / (1 - x₀ x₁)`.
The factor `1 + x₀ x₁ u` then equals `u`; in this form the value at `x₀ = y₀ = 0` is `y₁` for every
`u`. -/
def eulerAddition : A :=
  (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
    u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) * (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁))

variable {a x₀ y₀ x₁ y₁ u}

/-- A subring that contains `a`, the coordinates `x₀`, `y₀`, `x₁`, `y₁` and `u` contains the value
of Euler's formula at them. -/
lemma eulerAddition_mem {S : Subring A} (ha : a ∈ S) (hx₀ : x₀ ∈ S) (hy₀ : y₀ ∈ S) (hx₁ : x₁ ∈ S)
    (hy₁ : y₁ ∈ S) (hu : u ∈ S) : eulerAddition a x₀ y₀ x₁ y₁ u ∈ S := by
  unfold eulerAddition
  repeat' apply_rules [add_mem, sub_mem, mul_mem, pow_mem, one_mem, ofNat_mem]

/-- Euler's formula is constant when the two points move on the cubic in opposite directions along
the invariant vector field `x' = 2 y + a x`, `y' = 1 + 3 x² - a y`: a derivation `D` with `D a = 0`
that acts in this way on two points of the cubic kills Euler's formula, if
`u (1 - x₀ x₁) = 1`. -/
lemma derivation_eulerAddition {R : Type} [CommRing R] [Algebra R A] (D : Derivation R A A)
    (h₀ : y₀ ^ 2 + a * x₀ * y₀ = x₀ ^ 3 + x₀) (h₁ : y₁ ^ 2 + a * x₁ * y₁ = x₁ ^ 3 + x₁)
    (hu : u * (1 - x₀ * x₁) = 1) (ha : D a = 0)
    (hx₀ : D x₀ = 2 * y₀ + a * x₀) (hy₀ : D y₀ = 1 + 3 * x₀ ^ 2 - a * y₀)
    (hx₁ : D x₁ = -(2 * y₁ + a * x₁)) (hy₁ : D y₁ = -(1 + 3 * x₁ ^ 2 - a * y₁)) :
    D (eulerAddition a x₀ y₀ x₁ y₁ u) = 0 := by
  simp only [eulerAddition, map_add, map_sub, D.leibniz, D.leibniz_pow, D.map_one_eq_zero,
    show D 3 = 0 from D.map_natCast 3, D.leibniz_of_mul_eq_one hu, ha, hx₀, hy₀, hx₁, hy₁,
    smul_eq_mul, nsmul_eq_mul]
  -- What remains is a polynomial identity modulo `h₀`, `h₁` and `hu`.
  grind

end AdditionFormula

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

/-- For a linear form `c z` (`linearSeries c`), the series `y(c z)` has constant term zero; here
`y(z)` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through `ιₚ`. -/
lemma constantCoeff_translatedY_subst_linearSeries (c : X → ℂ_[p]) :
    constantCoeff ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c) _
    (by rw [constantCoeff_taylorVia, translatedY_zero, map_zero])

/-- The family of series `y(μ_i z)` can be substituted into a power series in the variables indexed
by `I`; here `y` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through
`ιₚ`, and `linearSeries (μ i)` is the linear form `μ_i z`. -/
lemma hasSubst_translatedY_subst (μ : I → X → ℂ_[p]) :
    HasSubst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) :=
  hasSubst_of_constantCoeff_zero fun i : I ↦
    C.constantCoeff_translatedY_subst_linearSeries (μ i)

/-- The ring `𝒪[[y(μ_i z)]]` of integral power series in the series `y(μ_i z)`, for a family of
linear forms `μ_i` and `y = translatedY`: the image of the series over `valRingCp p`, mapped into
`ℂ_[p]` by `seriesToCp`, under the substitution of the `y(μ_i z)`. -/
noncomputable def multiSeriesRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  ((substAlgHom (a := (taylorVia ιₚ C.translatedY).subst ∘ linearSeries ∘ μ)
    (C.hasSubst_translatedY_subst μ)).toRingHom.comp (seriesToCp (p := p))).range

/-- A series lies in `𝒪[[y(μ_i z)]]` if and only if it is `G(y(μ_i z))` for a series `G` with
coefficients in `valRingCp p`, the ring of integers of `ℂ_[p]`; `seriesToCp` is the inclusion of
these series into those over `ℂ_[p]`. -/
lemma mem_multiSeriesRing_iff : H ∈ C.multiSeriesRing μ ↔ ∃ G : MvPowerSeries I (valRingCp p),
    (seriesToCp G).subst
      (fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = H := by
  simp only [multiSeriesRing, RingHom.mem_range, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom, Function.comp_def]

lemma C_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : MvPowerSeries.C c ∈ C.multiSeriesRing μ :=
  C.mem_multiSeriesRing_iff.2 ⟨MvPowerSeries.C ⟨c, hc⟩, by
    rw [map_C, subst_C, Subring.subtype_apply]⟩

lemma smul_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) :
    c • H ∈ C.multiSeriesRing μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C.C_mem_multiSeriesRing hc) hH

/-- Substituting the series `y(μ_i z)`, for `y = translatedY`, into a series `G` does not change its
constant term. -/
lemma constantCoeff_subst_translatedY_subst (μ : I → X → ℂ_[p]) (G : MvPowerSeries I ℂ_[p]) :
    constantCoeff (G.subst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
      constantCoeff G := by
  have hy := C.hasSubst_translatedY_subst μ
  -- The series `G` minus its constant term stays without constant term after the substitution.
  have h_sub : constantCoeff ((G - .C (constantCoeff G)).subst
      fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = 0 :=
    constantCoeff_subst_eq_zero hy
      (fun i : I ↦ C.constantCoeff_translatedY_subst_linearSeries (μ i)) (by simp)
  rwa [subst_sub hy, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub

lemma norm_constantCoeff_le_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ) :
    ‖constantCoeff H‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [constantCoeff_subst_translatedY_subst, constantCoeff_map]
  exact (constantCoeff G).2

/-- An element of `𝒪[[y(μ_i z)]]` whose constant term has norm one is a unit of that ring. -/
lemma exists_mul_eq_one_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ)
    (h_unit : ‖constantCoeff H‖ = 1) : ∃ K ∈ C.multiSeriesRing μ, H * K = 1 := by
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [constantCoeff_subst_translatedY_subst, constantCoeff_map] at h_unit
  obtain ⟨G', hG'⟩ := (isUnit_iff_constantCoeff.2
    (isUnit_integer_iff_norm_eq_one.2 h_unit) : IsUnit G).exists_right_inv
  refine ⟨_, C.mem_multiSeriesRing_iff.2 ⟨G', rfl⟩, ?_⟩
  rw [← coe_substAlgHom (C.hasSubst_translatedY_subst μ), ← map_mul, ← map_mul, hG', map_one,
    map_one]

/-- The series `x(c z)` and `y(c z)`, for the Taylor series `x` of `translatedX` and `y` of
`translatedY`, satisfy the equation `y² + a₁ x y = x³ + x` of the cubic. -/
lemma taylorVia_curve_eq_subst_linearSeries (c : X → ℂ_[p]) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries c) ^ 2 +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c) *
          (taylorVia ιₚ C.translatedY).subst (linearSeries c) =
      (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 3 +
        (taylorVia ιₚ C.translatedX).subst (linearSeries c) := by
  simpa only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_mul, map_pow,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap] using
    congrArg (PowerSeries.substAlgHom (hasSubst_linearSeries c)) (C.taylorVia_curve_eq ιₚ)

/-- The equation `x' = 2 y + a₁ x`, read at a linear form: the partial derivative of `x(c z)` in
the variable `z_j` is `c j` times `2 y(c z) + a₁ x(c z)`. -/
lemma pderiv_translatedX_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedX).subst (linearSeries c)) =
      c j • (2 * (taylorVia ιₚ C.translatedY).subst (linearSeries c) +
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedX).subst (linearSeries c)) := by
  rw [pderiv_subst_linearSeries, derivative_taylorVia_translatedX]
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_mul, map_ofNat,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, MvPowerSeries.c_eq_algebraMap]

/-- The equation `y' = 1 + 3 x² - a₁ y`, read at a linear form: the partial derivative of `y(c z)`
in the variable `z_j` is `c j` times `1 + 3 x(c z)² - a₁ y(c z)`. -/
lemma pderiv_translatedY_subst_linearSeries (c : X → ℂ_[p]) (j : X) :
    pderiv j ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) =
      c j • (1 + 3 * (taylorVia ιₚ C.translatedX).subst (linearSeries c) ^ 2 -
        MvPowerSeries.C (ιₚ C.a₁) * (taylorVia ιₚ C.translatedY).subst (linearSeries c)) := by
  rw [pderiv_subst_linearSeries, derivative_taylorVia_translatedY]
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_add, map_sub, map_mul,
    map_pow, map_one, map_ofNat, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
    MvPowerSeries.c_eq_algebraMap]

variable {C}

/-- An element `v` of `𝒪[[y]]` (the ring `integralSeriesRing` of the lattice), taken at the linear
form `μ_i z` (`linearSeries (μ i)`), lies in the ring `𝒪[[y(μ_j z)]]` of all the forms. The
hypothesis `PrimeSevenModEight d` says that `d` is a prime that is 7 modulo 8. -/
lemma subst_mem_multiSeriesRing (μ : I → X → ℂ_[p]) [PrimeSevenModEight d] {v : PowerSeries ℂ_[p]}
    (hv : v ∈ C.integralSeriesRing) (i : I) :
    v.subst (linearSeries (μ i)) ∈ C.multiSeriesRing μ := by
  -- If `v = g(y)` with `g` integral, then `v(μ i)` is `g(X i)` evaluated at the series `y(μ j)`.
  obtain ⟨g, rfl⟩ : ∃ g : PowerSeries (valRingCp p),
      v = PowerSeries.subst (taylorVia ιₚ C.translatedY) (seriesToCp g) :=
    ((C.isSeriesGenerator_translatedY (p := p)).mem_iff v).1 hv
  set ys : I → MvPowerSeries X ℂ_[p] :=
    fun j ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ j))
  have h_ys : HasSubst ys := C.hasSubst_translatedY_subst μ
  have h_eval (f : PowerSeries ℂ_[p]) :
      (f.subst (MvPowerSeries.X i : MvPowerSeries I ℂ_[p])).subst ys = f.subst (ys i) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      subst_comp_subst_apply (PowerSeries.HasSubst.X i).const h_ys, subst_X h_ys]
  have h_map : seriesToCp (PowerSeries.subst (MvPowerSeries.X i) g) =
      PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries I ℂ_[p]) (seriesToCp g) := by
    rw [PowerSeries.map_subst (.X i), map_X]
    rfl
  refine C.mem_multiSeriesRing_iff.2 ⟨PowerSeries.subst (.X i) g, ?_⟩
  rw [h_map, h_eval, PowerSeries.subst_comp_subst_apply
    (.of_constantCoeff_zero' C.isSeriesGenerator_translatedY.constantCoeff_eq_zero)
    (hasSubst_linearSeries (μ i))]

omit [PadicPlace p] in
/-- A series in two variables is determined by its image under `∂₀ - ∂₁` and its value at
`z₀ = 0`. -/
lemma eq_of_pderiv_sub_eq_of_rescale_eq {E F : MvPowerSeries (Fin 2) ℂ_[p]}
    (h_deriv : E.pderiv 0 - E.pderiv 1 = F.pderiv 0 - F.pderiv 1)
    (h_zero : E.rescale ![0, 1] = F.rescale ![0, 1]) : E = F := by
  -- Compare the coefficients of `z ^ D` by induction on the exponent `D 0` of `z₀`.
  ext D
  induction hD : D 0 generalizing D with
  | zero =>
    simpa [coeff_rescale, Finsupp.prod_pow, hD] using congrArg (coeff D) h_zero
  | succ n ih =>
    -- In the coefficient of `h_deriv` at `D' = D - single 0 1` the terms of `∂₁` agree by `ih`.
    set D' : Fin 2 →₀ ℕ := D - Finsupp.single 0 1 with hD'
    have h_one : coeff (D' + Finsupp.single 1 1) E = coeff (D' + Finsupp.single 1 1) F :=
      ih _ (by simp [hD', hD])
    have h_add : D' + Finsupp.single 0 1 = D := tsub_add_cancel_of_le (by simp [hD])
    simpa [coeff_pderiv, h_one, h_add, Nat.cast_add_one_ne_zero] using congrArg (coeff D') h_deriv

variable (C)

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `y(z)` be the
Taylor series at `0` of `translatedY`, `y(z) = ½(℘′(z + t) − a₁x(z))` with `x(z) = ℘(z + t) − ℘(t)`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. The group law is integral: `y(z₀ + z₁)` lies in
`𝒪[[y(z₀), y(z₁)]]`, the ring `multiSeriesRing` of integral power series in `y(z₀)` and `y(z₁)`;
here `linearSeries 1` is `z₀ + z₁` and the rows of the matrix are the forms `z₀` and `z₁`. This is
the integrality of the formal group law of a Weierstrass curve (Silverman, The Arithmetic of
Elliptic Curves, IV.1 and IV.2) for the cubic of `C`, proved by Euler's addition formula. -/
lemma translatedY_add_mem_multiSeriesRing [PrimeSevenModEight d] :
    (taylorVia ιₚ C.translatedY).subst (linearSeries 1) ∈ C.multiSeriesRing !![1, 0; 0, 1] := by
  -- Euler's formula gives an element of the ring. It equals `y(z₀ + z₁)`, because both series are
  -- killed by `∂₀ - ∂₁` and equal `y(z₁)` at `z₀ = 0`.
  let μ : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
  let x (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] :=
    (taylorVia ιₚ C.translatedX).subst (linearSeries (μ i))
  let y (i : Fin 2) : MvPowerSeries (Fin 2) ℂ_[p] :=
    (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
  let a : MvPowerSeries (Fin 2) ℂ_[p] := .C (ιₚ C.a₁)
  have hx (i : Fin 2) : x i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.taylorVia_translatedX_mem_integralSeriesRing i
  have hy (i : Fin 2) : y i ∈ C.multiSeriesRing μ :=
    subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i
  have hx_zero := C.constantCoeff_taylorVia_translatedX (p := p)
  -- `1 - x₀ x₁` has constant term `1`, so it has an inverse `u` in the ring.
  obtain ⟨u, hu, h_inv⟩ : ∃ u ∈ C.multiSeriesRing μ, (1 - x 0 * x 1) * u = 1 := by
    refine C.exists_mul_eq_one_of_mem_multiSeriesRing (sub_mem (one_mem _) (mul_mem (hx 0) (hx 1)))
      ?_
    simp [x, PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries (μ 0)) _ hx_zero]
  suffices h : (taylorVia ιₚ C.translatedY).subst (linearSeries 1) =
      eulerAddition a (x 0) (y 0) (x 1) (y 1) u by
    rw [h]
    exact eulerAddition_mem (C.C_mem_multiSeriesRing C.norm_a₁_le_one)
      (hx 0) (hy 0) (hx 1) (hy 1) hu
  -- The equation of the cubic and the differential equations of `x` and `y`, in each variable.
  have h_curve (i : Fin 2) : y i ^ 2 + a * x i * y i = x i ^ 3 + x i :=
    C.taylorVia_curve_eq_subst_linearSeries (μ i)
  have hx_deriv (i j : Fin 2) : pderiv j (x i) = μ i j • (2 * y i + a * x i) :=
    C.pderiv_translatedX_subst_linearSeries (μ i) j
  have hy_deriv (i j : Fin 2) : pderiv j (y i) = μ i j • (1 + 3 * x i ^ 2 - a * y i) :=
    C.pderiv_translatedY_subst_linearSeries (μ i) j
  refine eq_of_pderiv_sub_eq_of_rescale_eq ?_ ?_
  · -- Under `∂₀ - ∂₁` the two points move in opposite directions along the vector field.
    let D : Derivation ℂ_[p] (MvPowerSeries (Fin 2) ℂ_[p]) (MvPowerSeries (Fin 2) ℂ_[p]) :=
      pderiv 0 - pderiv 1
    have hDx₀ : D (x 0) = 2 * y 0 + a * x 0 := by simp [D, hx_deriv, μ]
    have hDy₀ : D (y 0) = 1 + 3 * x 0 ^ 2 - a * y 0 := by simp [D, hy_deriv, μ]
    have hDx₁ : D (x 1) = -(2 * y 1 + a * x 1) := by simp [D, hx_deriv, μ]
    have hDy₁ : D (y 1) = -(1 + 3 * x 1 ^ 2 - a * y 1) := by simp [D, hy_deriv, μ]
    have h_euler : D (eulerAddition a (x 0) (y 0) (x 1) (y 1) u) = 0 :=
      derivation_eulerAddition D (h_curve 0) (h_curve 1) (by rwa [mul_comm])
        (by simp [D, a, pderiv_C]) hDx₀ hDy₀ hDx₁ hDy₁
    rw [← Derivation.sub_apply (eulerAddition ..), h_euler]
    simp [pderiv_subst_linearSeries]
  · -- At `z₀ = 0` both `x₀` and `y₀` vanish.
    have h_kill {g : PowerSeries ℂ_[p]} (hg : g.constantCoeff = 0) :
        rescale ![0, 1] (g.subst (linearSeries (μ 0))) = 0 := by
      rw [rescale_subst_linearSeries_eq_mul, show linearSeries (![0, 1] * μ 0) = 0 by
        simp [linearSeries, μ], PowerSeries.subst_zero_of_constantCoeff_zero hg]
    have h_keep : ![0, 1] * μ 1 = ![0, 1] * 1 := by simp [funext_iff, Fin.forall_fin_two, μ]
    simp only [eulerAddition, map_add, map_sub, map_mul, map_pow, map_one, x, y, h_kill hx_zero,
      h_kill C.isSeriesGenerator_translatedY.constantCoeff_eq_zero,
      rescale_subst_linearSeries_eq_mul, h_keep]
    ring

end CMLattice

end New

end EulerAdditionFormula

end GrhPort2

-- Lib.CM.FormalGroup.FormalParameter
section GrhPort3

/-!
# The formal parameter

Let `d ≡ 7` mod `8` be a prime and `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`. Let `p` be a prime, `ιₚ : ℂ →+* ℂ_[p]` a fixed embedding and `𝒪` the valuation ring of
`ℂ_[p]`. Power series are in the variable `z`, which is `X` in the code; so the formal parameter is
written `T`.

* `New.CMLattice.isSeriesGenerator_formalParam`: the part `T` of `y` in degrees `≡ 1` mod `q - 1`
  generates `𝒪[[y]]`.
* `New.CMLattice.exists_scaled_formalParam`: for some `ϖ` of valuation `ρ_p` the series
  `Y = T(ϖ z) / ϖ` is integral, and `Y - Y ^ q ≡ z`, `Y ≡ ∑ z ^ q ^ j` mod `π_p`. The proof writes
  `T(π_p z) = π_p T + b₁ T ^ q + ⋯` with a unit `b₁` and takes `ϖ ^ (q - 1) = -π_p / b₁`.
* `New.CMLattice.rescale_mem_range_seriesToCp`, `New.CMLattice.norm_coeff_le_one_of_lt`: for
  `g ∈ 𝒪[[y]]` the series `g(ϖ z)` is integral, and `g` is integral in the degrees below `q`.

## Notation

* `q = primeNorm d p` is the norm of a prime of `K` above `p`.
* `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise; `piPrimeInt d` is its image in `𝒪`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of the coordinate function
  `C.translatedY`, moved to `ℂ_[p]` by the embedding `ιₚ`.
* `𝒪[[y]] = C.integralSeriesRing` is the ring of the series `g(y)` with `g` a series over `𝒪`.
* `ρ_p = varpiValuation d p` is the valuation of `π_p` divided by `q - 1`.

## Relation to the literature

Known result: multiplication by `π_p` on the formal group of a curve with complex multiplication is
an endomorphism in the sense of Lubin and Tate. That `b₁` is a unit follows from the bound for the
height of the formal group (`New.CMLattice.insepDegree_piPrime_le`), and the scaling is an
elementary consequence. Lubin–Tate, Formal complex multiplication in local fields.
-/

open PowerSeries IsLocalRing

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]

/-- If `ζ ^ (q - 1) = 1`, where `q = primeNorm d p`, then the pair `(ζ, ζ ^ (p + 1))` is a limit in
`ℂ_[p] × ℂ_[p]` of pairs `(α, α ᾱ)` with `α` an integer of `ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  refine mem_normPairClosure_of_pow_eq d
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, hζ⟩).norm_eq_one ?_
  rw [← pow_sub_one_mul (Nat.ne_zero_of_lt (one_lt_primeNorm d p)), hζ, one_mul]

/-- The number `π_p` (`√-d` if `p = d`, and `p` otherwise) is not a unit of the valuation ring of
`ℂ_[p]`. -/
lemma not_isUnit_piPrimeInt : ¬IsUnit (piPrimeInt d : valRingCp p) := by
  rw [isUnit_integer_iff_norm_eq_one, coe_piPrimeInt]
  exact (norm_piPrime_lt_one d).ne

/-- If `ϖ ^ (q - 1) = π_p u` with `q = primeNorm d p`, `π_p = piPrimeInt d` and `u` a unit of the
valuation ring of `ℂ_[p]`, then `ϖ` has valuation `ρ_p = varpiValuation d p`. -/
lemma norm_eq_rpow_neg_varpiValuation_of_pow_eq {ϖ : ℂ_[p]} {u : valRingCp p} (hu : IsUnit u)
    (hϖ : ϖ ^ (primeNorm d p - 1) = (piPrimeInt d * u : valRingCp p)) :
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne (primeNorm d p - 1))]
  simp [← norm_piPrime_eq_rpow_pow, ← norm_pow, hϖ, isUnit_integer_iff_norm_eq_one.1 hu,
    coe_piPrimeInt]

namespace CMLattice
variable (C : CMLattice d)

/-- For a prime `d ≡ 7 (mod 8)` and `q = primeNorm d p` (`p²` if `(p/d) = −1`, else `p`), if
`ζ ^ (q - 1) = 1` then `y(ζ z)` lies in the ring `𝒪[[y]] = C.integralSeriesRing` of integral series
in `y`. Here `y = taylorVia ιₚ C.translatedY` is the `p`-adic Taylor series at `0` of
`C.translatedY`, i.e. of `½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))`. -/
lemma rescale_translatedY_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    rescale ζ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing :=
  C.rescale_translatedY_mem_of_mem_normPairClosure (mem_normPairClosure_of_pow_eq_one hζ)

/-- Let `q = primeNorm d p`, which is `p²` if `(p/d) = -1` and `p` otherwise, and let
`g = C.negLogTheta` be the series `-log θ` with `g(0) = 0`, that is, minus the logarithm of the
Taylor series at `0` of the theta function `C.θ` of the lattice `C`, read in `ℂ_[p]`. If
`ζ ^ (q - 1) = 1`, then `exp (ζ⁻¹ ^ (p + 1) g(ζ X) - g(X))` lies in `C.integralSeriesRing`. That
ring is `𝒪[[y]]`, the integral power series in the `p`-adic Taylor series `y` of `C.translatedY`. -/
lemma expSubst_rescale_sub_mem_of_pow_eq_one {ζ : ℂ_[p]} (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    expSubst (ζ⁻¹ ^ (p + 1) • rescale ζ C.negLogTheta - C.negLogTheta) ∈ C.integralSeriesRing := by
  -- Take the pair `(ζ⁻¹, ζ ^ (-p - 1))`, then replace `z` by `ζ z`.
  have hζ₀ : ζ ≠ 0 := ne_zero_pow (NeZero.ne _) (hζ.trans_ne one_ne_zero)
  set f : ℂ_[p]⟦X⟧ := ζ⁻¹ ^ (p + 1) • C.negLogTheta - rescale ζ⁻¹ C.negLogTheta with hf
  have h_inv : expSubst f ∈ C.integralSeriesRing :=
    C.expSubst_sub_rescale_mem (mem_normPairClosure_of_pow_eq_one (by rw [inv_pow, hζ, inv_one]))
  have h_rescale : rescale ζ (expSubst f) ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_pow_eq_one hζ) h_inv
  have h_eq : rescale ζ f = ζ⁻¹ ^ (p + 1) • rescale ζ C.negLogTheta - C.negLogTheta := by
    simp [hf, rescale_smul, rescale_rescale, inv_mul_cancel₀ hζ₀, rescale_one]
  rwa [rescale_subst (by simp [hf, constantCoeff_rescale, constantCoeff_negLogTheta]), h_eq]
    at h_rescale

/-- The formal parameter `T`: the part in degrees `≡ 1` mod `q - 1` of `y`, the `p`-adic Taylor
series of `C.translatedY`, where `q = primeNorm d p`. -/
noncomputable def formalParam : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) 1 (taylorVia ιₚ C.translatedY)

/-- Let `d` be a prime `≡ 7` mod 8 and `p` a prime with a `p`-adic place `ιₚ`, and set
`q = primeNorm d p` (`p²` if `(p/d) = -1`, otherwise `p`). The formal parameter `T = C.formalParam`
is the part in degrees `≡ 1` mod `q - 1` of `y`, the `p`-adic Taylor series of `C.translatedY`. `T`
generates `C.integralSeriesRing = 𝒪[[y]]`: it has the form `X + ⋯`, and the ring consists exactly of
the series `g(T)` with `g` a power series over the valuation ring `𝒪` of `ℂ_[p]`. -/
lemma isSeriesGenerator_formalParam :
    IsSeriesGenerator C.integralSeriesRing (C.formalParam : ℂ_[p]⟦X⟧) := by
  -- `T` is the mean of the `ζ⁻¹ y(ζ z)` over `ζ ^ (q - 1) = 1`.
  have hy := C.isSeriesGenerator_translatedY (p := p)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (primeNorm d p - 1)
  have h_mem : C.formalParam ∈ C.integralSeriesRing := by
    rw [formalParam, congruencePart_eq_sum hζ]
    refine hy.smul_mem (by simp [(coprime_primeNorm_sub_one d p).norm_natCast_eq_one])
      (sum_mem fun i _ ↦ hy.smul_mem (by simp [(hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one]) ?_)
    exact C.rescale_translatedY_mem_of_pow_eq_one
      (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])
  refine hy.of_mem h_mem ?_ ?_
  · simp [formalParam, ← coeff_zero_eq_constantCoeff_apply, coeff_congruencePart]
  · simp [formalParam, coeff_congruencePart, hy.coeff_one, Nat.ModEq.refl]

lemma constantCoeff_formalParam : constantCoeff (C.formalParam : ℂ_[p]⟦X⟧) = 0 :=
  C.isSeriesGenerator_formalParam.constantCoeff_eq_zero

lemma coeff_one_formalParam : coeff 1 (C.formalParam : ℂ_[p]⟦X⟧) = 1 :=
  C.isSeriesGenerator_formalParam.coeff_one

/-- Let `y` be the `p`-adic Taylor series of `C.translatedY`, let `q = primeNorm d p`, and let
`T = C.formalParam` be the part of `y` in degrees `≡ 1` mod `q - 1`. A series `f` over `ℂ_[p]` lies
in `𝒪[[y]] = C.integralSeriesRing` if and only if `f = g(T)` for some power series `g` with
coefficients in the valuation ring `valRingCp p`. -/
lemma mem_integralSeriesRing_iff_exists_subst_formalParam {f : ℂ_[p]⟦X⟧} :
    f ∈ C.integralSeriesRing ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst C.formalParam (seriesToCp g) :=
  C.isSeriesGenerator_formalParam.mem_iff f

/-- Taking the part of a series in degrees `≡ r` mod `q - 1`, where `q = primeNorm d p`, commutes
with the substitution of the formal parameter. -/
lemma congruencePart_subst_formalParam (r : ℕ) (f : ℂ_[p]⟦X⟧) :
    congruencePart (primeNorm d p - 1) r (f.subst C.formalParam) =
      (congruencePart (primeNorm d p - 1) r f).subst C.formalParam :=
  congruencePart_subst C.constantCoeff_formalParam (congruencePart_congruencePart _) r f

/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime with fixed `p`-adic place `ιₚ`, `q = primeNorm d p`
(`p²` if `(p/d) = -1`, else `p`), `π = piPrime d p` (`√-d` if `p = d`, else `p`; `piPrimeInt d` is
`ιₚ π` in the valuation ring of `ℂ_[p]`), and `T = C.formalParam` the part in degrees `≡ 1` mod
`q - 1` of the `p`-adic Taylor series of `C.translatedY`. If `T(π z) = g(T)` with `g = π z + ⋯` an
integral series (`seriesToCp g` as a series over `ℂ_[p]`) supported in degrees `1 + i (q - 1)`, then
the coefficient of `z ^ q` in `g` is a unit. -/
lemma isUnit_coeff_primeNorm_of_rescale_formalParam_eq {g : (valRingCp p)⟦X⟧}
    (hg : rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g))
    (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1))
    (hg₁ : coeff 1 g = piPrimeInt d) : IsUnit (coeff (primeNorm d p) g) := by
  -- The order of `g` modulo the maximal ideal is `C.insepDegree π ≤ q`, computed with `T` in place
  -- of `y`. If the coefficient were not a unit, this order would exceed `q`.
  by_contra hb₁
  have hq : 1 < primeNorm d p := one_lt_primeNorm d p
  have hT_mem := (C.isSeriesGenerator_formalParam (p := p)).generator_mem
  have hT_order : C.reducedOrder (C.formalParam : ℂ_[p]⟦X⟧) = 1 :=
    C.reducedOrder_eq_one hT_mem C.constantCoeff_formalParam (by simp [coeff_one_formalParam])
  have h_order : (g.map (residue (valRingCp p))).order = C.insepDegree (piPrime d p) := calc
    _ = C.reducedOrder (rescale (ιₚ (piPrime d p)) C.formalParam) := by
      rw [hg, C.reducedOrder_subst hT_mem C.constantCoeff_formalParam, hT_order, mul_one]
    _ = _ := by rw [C.reducedOrder_rescale (piPrime_mem_quadInt d) hT_mem, hT_order, one_mul]
  have h_lt : (primeNorm d p + 1 : ℕ) ≤ (g.map (residue (valRingCp p))).order := by
    refine nat_le_order _ _ fun n hn ↦ ?_
    rw [coeff_map, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro h_unit
    obtain ⟨i, rfl⟩ := h_degree n h_unit.ne_zero
    rcases i with _ | _ | i
    · rw [zero_mul, add_zero, hg₁] at h_unit
      exact not_isUnit_piPrimeInt h_unit
    · rw [zero_add, one_mul, Nat.add_sub_cancel' hq.le] at h_unit
      exact hb₁ h_unit
    · rw [add_mul, add_mul] at hn
      omega
  exact Nat.not_succ_le_self _
    (mod_cast h_lt.trans (h_order.trans_le C.insepDegree_piPrime_le) :
      primeNorm d p + 1 ≤ primeNorm d p)

/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime with fixed `p`-adic place `ιₚ`, `q = primeNorm d p`
(`p²` if `(p/d) = -1`, else `p`), `π = piPrime d p` (`√-d` if `p = d`, else `p`; `piPrimeInt d` is
`ιₚ π` in the valuation ring of `ℂ_[p]`), and `T = C.formalParam` the part in degrees `≡ 1` mod
`q - 1` of the `p`-adic Taylor series of `C.translatedY`. Then `T(π z) = g(T)` for an integral
series `g = π z + b₁ z ^ q + ∑_{i ≥ 2} bᵢ z ^ (1 + i (q - 1))` (`seriesToCp g` as a series over
`ℂ_[p]`) with `b₁` a unit. -/
lemma exists_rescale_piPrime_formalParam_eq : ∃ g : (valRingCp p)⟦X⟧,
    rescale (ιₚ (piPrime d p)) C.formalParam = subst C.formalParam (seriesToCp g) ∧
    (∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1)) ∧
    coeff 1 g = piPrimeInt d ∧
    IsUnit (coeff (primeNorm d p) g) := by
  have hT := C.isSeriesGenerator_formalParam (p := p)
  have h_mem : rescale (ιₚ (piPrime d p)) C.formalParam ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_mem_quadInt (piPrime_mem_quadInt d)) hT.generator_mem
  obtain ⟨g, hg⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 h_mem
  have h_part : congruencePart (primeNorm d p - 1) 1 (seriesToCp g) = seriesToCp g := by
    apply hT.subst_injective
    rw [← congruencePart_subst_formalParam, ← hg, congruencePart_rescale, formalParam,
      congruencePart_congruencePart]
  have hg₀ : coeff 0 g = 0 := by
    simpa [constantCoeff_rescale, constantCoeff_subst_eq C.constantCoeff_formalParam,
      constantCoeff_formalParam, constantCoeff_seriesToCp] using (congrArg constantCoeff hg).symm
  have hg₁ : coeff 1 g = piPrimeInt d := by
    simpa [← Subtype.coe_inj, coe_piPrimeInt, coeff_seriesToCp, coeff_rescale,
      coeff_one_subst C.constantCoeff_formalParam, coeff_one_formalParam]
      using (congrArg (coeff 1) hg).symm
  have h_degree (n : ℕ) (hn : coeff n g ≠ 0) : ∃ i : ℕ, n = 1 + i * (primeNorm d p - 1) := by
    have h_mod : n ≡ 1 [MOD primeNorm d p - 1] := by
      by_contra h_mod
      refine hn ?_
      rw [← ZeroMemClass.coe_eq_zero, ← coeff_seriesToCp, ← h_part, coeff_congruencePart,
        ite_eq_right h_mod]
    have h_pos : 1 ≤ n := Nat.pos_of_ne_zero fun hn₀ ↦ hn (by rw [hn₀, hg₀])
    exact ((Nat.modEq_iff_exists_eq_add h_pos).1 h_mod.symm).imp fun i hi ↦ by simp [hi, mul_comm]
  exact ⟨g, hg, h_degree, hg₁, C.isUnit_coeff_primeNorm_of_rescale_formalParam_eq hg h_degree hg₁⟩

open scoped Classical in
/-- Let `d` be a prime `≡ 7 mod 8`, `p` a prime, and `ιₚ : ℂ → ℂ_p` the fixed `p`-adic place. Let
`q = primeNorm d p` (`p²` if `(p/d) = -1`, else `p`), and let `T = C.formalParam` be the part in
degrees `≡ 1` mod `q - 1` of the `p`-adic Taylor series of `C.translatedY`. There is `ϖ ∈ ℂ_[p]`
with `‖ϖ‖ = p ^ (-ρ_p)`, where `ρ_p = varpiValuation d p` is `1/(p-1)`, `1/(p²-1)`, `1/(2p-2)` for
`p` split, inert, ramified in `ℚ(√-d)`, such that `Y = T(ϖ z) / ϖ` is integral (`seriesToCp Y` is
`Y` as a series over `ℂ_[p]`), and `Y - Y ^ q ≡ z` and `Y ≡ ∑_{j ≥ 0} z ^ q ^ j` modulo
`piPrimeInt d = ιₚ π_p`, where `π_p` is `√-d` if `p = d` and `p` otherwise. -/
lemma exists_scaled_formalParam : ∃ (ϖ : ℂ_[p]) (Y : (valRingCp p)⟦X⟧),
    ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) ∧
    rescale ϖ C.formalParam = ϖ • seriesToCp Y ∧
    PowerSeries.C (piPrimeInt d) ∣ Y - Y ^ primeNorm d p - X ∧
    ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0 := by
  have hT₀ := C.constantCoeff_formalParam (p := p)
  have hq : 1 + (primeNorm d p - 1) = primeNorm d p :=
    Nat.add_sub_cancel' (one_lt_primeNorm d p).le
  -- Write `T(π z) = g(T)` with `g = π z + b₁ z ^ q + ⋯` and take `ϖ ^ (q - 1) = -π / b₁`.
  obtain ⟨g, hg, h_degree, hg₁, b₁, hb₁⟩ := C.exists_rescale_piPrime_formalParam_eq (p := p)
  set π : valRingCp p := piPrimeInt d
  have hπ : (π : ℂ_[p]) = ιₚ (piPrime d p) := coe_piPrimeInt d
  have hπ₀ : π ≠ 0 := by simp [← ZeroMemClass.coe_eq_zero, hπ, piPrime_ne_zero]
  have hπ_norm : ‖(π : ℂ_[p])‖ < 1 := by simpa only [hπ] using norm_piPrime_lt_one d
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : ℂ_[p], ϖ ^ (primeNorm d p - 1) = (π * -b₁⁻¹ : valRingCp p) :=
    IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos (primeNorm d p - 1))
  have hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-varpiValuation d p) :=
    norm_eq_rpow_neg_varpiValuation_of_pow_eq b₁⁻¹.isUnit.neg hϖ
  have hϖ₀ : ϖ ≠ 0 :=
    norm_pos_iff.1 (hϖ_norm.trans_gt (Real.rpow_pos_of_pos (mod_cast NeZero.pos p) _))
  obtain ⟨E, hE, h_scaled⟩ : ∃ E : (valRingCp p)⟦X⟧, X ^ 2 ∣ E ∧ rescale ϖ (seriesToCp g) =
      (ϖ * π) • seriesToCp (X - X ^ (1 + (primeNorm d p - 1)) + .C π * E) :=
    exists_rescale_eq_smul_X_sub_X_pow (NeZero.ne _) hπ₀ h_degree hg₁ (by rw [hq, hb₁]) hϖ
  rw [hq] at h_scaled
  -- The series `Y' = T(ϖ z) / ϖ` satisfies `Y'(π z) / π = Y' - Y' ^ q + π E(Y')`.
  set Y' : ℂ_[p]⟦X⟧ := ϖ⁻¹ • rescale ϖ C.formalParam with hY'
  have hY'₀ : constantCoeff Y' = 0 := by simp [hY', constantCoeff_rescale, hT₀]
  have hY'₁ : coeff 1 Y' = 1 := by simp [hY', coeff_rescale, coeff_one_formalParam, hϖ₀]
  have hTY : rescale ϖ C.formalParam = ϖ • Y' := (smul_inv_smul₀ hϖ₀ _).symm
  have h_eq : rescale (π : ℂ_[p]) Y' =
      (π : ℂ_[p]) • subst Y' (seriesToCp (X - X ^ primeNorm d p + .C π * E)) := by
    have hY'_subst : HasSubst Y' := .of_constantCoeff_zero' hY'₀
    calc rescale (π : ℂ_[p]) Y' = ϖ⁻¹ • rescale ϖ (rescale (π : ℂ_[p]) C.formalParam) := by
          rw [hY', rescale_smul, rescale_rescale, rescale_rescale, mul_comm]
      _ = ϖ⁻¹ • subst Y' (rescale ϖ (seriesToCp g)) := by
          rw [subst_rescale_eq_subst_smul Y' hY'_subst, ← hTY, ← rescale_subst hT₀, ← hg, hπ]
      _ = _ := by rw [h_scaled, subst_smul hY'_subst, mul_smul, inv_smul_smul₀ hϖ₀]
  obtain ⟨Y, hY, h_dvd⟩ : ∃ Y : (valRingCp p)⟦X⟧,
      seriesToCp Y = Y' ∧ .C π ∣ Y - Y ^ primeNorm d p - X :=
    exists_seriesToCp_eq_of_rescale_eq hπ₀ hπ_norm (one_lt_primeNorm d p) hE hY'₀ hY'₁ h_eq
  have hY₀ : constantCoeff Y = 0 := by simpa [← hY, constantCoeff_seriesToCp] using hY'₀
  refine ⟨ϖ, Y, hϖ_norm, by rw [hTY, hY], h_dvd, ?_⟩
  obtain ⟨e, he, hqe⟩ := exists_primeNorm_eq_pow d p
  rw [hqe] at h_dvd ⊢
  exact dvd_coeff_sub_of_C_dvd_sub_pow_sub_X not_isUnit_piPrimeInt (piPrimeInt_dvd_natCast d) he hY₀
    h_dvd

/-- Let `d` be a prime `≡ 7 mod 8` and `p` a prime with fixed `p`-adic place `ιₚ : ℂ → ℂ_p`. Suppose
`g` is an integral power series in `y`, the `p`-adic Taylor series of `C.translatedY` (that is,
`g ∈ C.integralSeriesRing`). Suppose also `‖ϖ‖ ≤ p ^ (-ρ_p)`, with `ρ_p = varpiValuation d p` equal
to `1/(p-1)`, `1/(p²-1)`, `1/(2p-2)` for `p` split, inert, ramified in `ℚ(√-d)`. Then `g(ϖ z)` has
integral coefficients (it lies in the range of `seriesToCp`). -/
lemma rescale_mem_range_seriesToCp {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ (p : ℝ) ^ (-varpiValuation d p))
    {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) : rescale ϖ g ∈ seriesToCp.range := by
  obtain ⟨ϖ₀, Y, hϖ₀ : ‖ϖ₀‖ = (p : ℝ) ^ (-varpiValuation d p),
    hY : rescale ϖ₀ C.formalParam = ϖ₀ • seriesToCp Y, -, -⟩ := C.exists_scaled_formalParam
  have h_le : (p : ℝ) ^ (-varpiValuation d p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (mod_cast (Fact.out : p.Prime).one_le) (neg_nonpos.2 (varpiValuation_nonneg d p))
  obtain ⟨f, rfl⟩ : ∃ f : (valRingCp p)⟦X⟧, g = subst C.formalParam (seriesToCp f) :=
    C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hg
  -- `g(ϖ₀ z)` is an integral series in `ϖ₀ Y`.
  have h_scaled (n : ℕ) : ‖coeff n (rescale ϖ₀ (subst C.formalParam (seriesToCp f)))‖ ≤ 1 := by
    have h_mem : rescale ϖ₀ C.formalParam ∈ integralBelow p (n + 1) := by
      refine mem_integralBelow.2 fun k _ ↦ ?_
      rw [hY, coeff_smul, norm_smul, hϖ₀, coeff_seriesToCp]
      exact (mul_le_of_le_one_left (norm_nonneg _) h_le).trans (coeff k Y).property
    rw [rescale_subst C.constantCoeff_formalParam]
    exact mem_integralBelow.1 (subst_seriesToCp_mem_integralBelow
      (by simp [constantCoeff_rescale, constantCoeff_formalParam]) h_mem f) n n.lt_succ_self
  refine mem_range_seriesToCp.2 fun n ↦ le_trans ?_ (h_scaled n)
  simp only [coeff_rescale, norm_mul, norm_pow, hϖ₀]
  gcongr

/-- If `g` is an integral series in `y`, the `p`-adic Taylor series of `C.translatedY` (that is,
`g ∈ C.integralSeriesRing`), then its coefficients in degrees below `q = primeNorm d p` are
integral. -/
lemma norm_coeff_le_one_of_lt {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) {n : ℕ}
    (hn : n < primeNorm d p) : ‖coeff n g‖ ≤ 1 := by
  -- `g` is an integral series in the formal parameter `T = z + O(z ^ q)`.
  obtain ⟨f, rfl⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hg
  have h_mem : C.formalParam ∈ integralBelow p (primeNorm d p) := by
    refine mem_integralBelow.2 fun k hk ↦ ?_
    rcases k with _ | _ | k
    · simp [constantCoeff_formalParam]
    · simp [coeff_one_formalParam]
    · have h_mod : ¬k + 2 ≡ 1 [MOD primeNorm d p - 1] := fun h_mod ↦ by
        have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 h_mod.symm)
        omega
      simp [formalParam, coeff_congruencePart, h_mod]
  exact mem_integralBelow.1
    (subst_seriesToCp_mem_integralBelow C.constantCoeff_formalParam h_mem f) n hn

end CMLattice

end New

end GrhPort3

-- New.Derivatives.FormalGroup.FrobeniusCongruence
section GrhPort4

/-!
# Frobenius congruence for `θ` and the coefficient of `z ^ (p - 1)` in `x`

Let `d ≡ 7` modulo `8` be a prime, `C` a lattice with complex multiplication by the integers of
`K = ℚ(√-d)`, and `p` a prime that does not split in `K`. This file proves that
`θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`. For `g = -log θ` it follows that
`q_p g(z) - g(π_p z)` lies in `π_p 𝒪[[y]]`. Independently of this congruence, it shows by a
recursion that at an inert prime the coefficient of `z ^ (p - 1)` in `x` is a unit; this is used in
the last step for the exponent on one curve (`New.CMLattice.norm_coeff_exponentSeries_eq_one`).

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`: it is `1`, `-1`, `0` when `p` is split, inert,
  ramified in `K`.
* `π_p = piPrime d p` is `√-d` for `p = d` and `p` otherwise; `q_p = primeNorm d p` is `p ^ 2` for
  inert `p` and `p` otherwise.
* `PadicPlace p` is the choice of a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`, and `taylorVia ιₚ f` is
  the Taylor series of `f` at `0`, with coefficients sent to `ℂ_[p]` by `ιₚ`.
* `θ`, `x`, `y` are the series of the theta function `C.θ`, of `C.translatedX z = ℘(z + t) - ℘(t)`
  and of `C.translatedY z = (℘'(z + t) - a₁ x(z)) / 2`. Here `t = C.t` is the chosen point of order
  two, the lattice is scaled so that `℘''(t) = 2`, and `a₁ = C.a₁` satisfies `a₁ ^ 2 = 12 ℘(t)`;
  moreover `g = C.negLogTheta = -log θ`.
* `C.integralSeriesRing = 𝒪[[y]]` is the ring of power series in `y` with coefficients in the
  valuation ring `𝒪` of `ℂ_[p]`.

## Main definitions and results

* `New.CMLattice.exists_rescale_theta_eq_pow_mul_one_add_smul`: at a non-split prime `p` the
  quotient `θ(π_p z) / θ(z) ^ q_p` is `1` modulo `π_p` in `𝒪[[y]]`.
* `New.CMLattice.exists_negLogTheta_frobenius_congruence`: `q_p g(z) - g(π_p z) ∈ π_p 𝒪[[y]]` for
  `g = -log θ`.
* `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`: at an inert prime `p` the coefficient
  of `z ^ (p - 1)` in the series `x` is a unit.
-/

/-!
## The Frobenius congruence for `θ`

The quotient `θ(π_p z) / θ(z) ^ q_p` is a polynomial in `x` of degree less than `q_p / 2`, so the
congruence can be checked below the degree `q_p`, where `π_p g` is integral.
-/

section FrobeniusCongruence

open PowerSeries IsUltrametricDist

namespace New
variable {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]

/-- A prime `p` with `chiK d p ≠ 1`, that is, with Legendre symbol `(p / d) ≠ 1`, so that `p` does
not split in `ℚ(√-d)`, is odd (`p ≠ 2`), as `2` splits. -/
lemma ne_two_of_chiK_ne_one (hp : chiK d p ≠ 1) : p ≠ 2 := by
  rintro rfl
  exact hp QuadField.chiK_two

/-- Let `d ≡ 7` modulo `8` be a prime. If the prime `p` does not split in `ℚ(√-d)`, that is
`chiK d p ≠ 1`, then `primeNorm d p`, which is `p ^ 2` or `p`, is odd, since the prime `2`
splits. -/
lemma odd_primeNorm (hp : chiK d p ≠ 1) : Odd (primeNorm d p) := by
  obtain ⟨e, -, h_eq⟩ : ∃ e : ℕ, e ≠ 0 ∧ primeNorm d p = p ^ e := exists_primeNorm_eq_pow d p
  rw [h_eq]
  exact ((Fact.out : p.Prime).odd_of_ne_two (ne_two_of_chiK_ne_one hp)).pow

/-- If `p` is inert in `ℚ(√-d)`, then `p < q_p = primeNorm d p = p ^ 2`. -/
lemma lt_primeNorm_of_chiK_eq_neg_one (hp : chiK d p = -1) : p < primeNorm d p := by
  rw [primeNorm, ite_eq_left hp]
  exact lt_self_pow₀ (Fact.out : p.Prime).one_lt one_lt_two

variable [PadicPlace p]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|q_p| = |π_p| ^ 2` in `ℂ_[p]`, as `q_p = ± π_p ^ 2`. -/
lemma norm_primeNorm (hp : chiK d p ≠ 1) : ‖(primeNorm d p : ℂ_[p])‖ = ‖ιₚ (piPrime d p)‖ ^ 2 := by
  obtain ⟨rfl, h_ram⟩ | ⟨hd, h_split | h_inert⟩ := chiK_cases d p
  · rw [piPrime, ite_eq_left rfl, ← norm_pow, map_I_mul_sqrt_sq, norm_neg, primeNorm, h_ram,
      ite_eq_right (by norm_num)]
  · exact absurd h_split hp
  · rw [piPrime, ite_eq_right hd, map_natCast, primeNorm, ite_eq_left h_inert, Nat.cast_pow,
      norm_pow]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|π_p| ≤ p ^ (-1 / (p - 1))` in `ℂ_[p]`, as `p ≥ 3` (the prime `2` splits) and the valuation of
`π_p` is at least `1 / 2`. -/
lemma norm_piPrime_le_rpow (hp : chiK d p ≠ 1) :
    ‖ιₚ (piPrime d p)‖ ≤ p ^ (-(1 / (p - 1)) : ℝ) := by
  have h_three : (3 : ℝ) ≤ p :=
    mod_cast (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
  have h_exponent : 1 / (p - 1 : ℝ) ≤ piPrimeValuation d p :=
    (one_div_le_one_div_of_le two_pos (by linarith)).trans (half_le_piPrimeValuation d p)
  rw [norm_piPrime]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg h_exponent)

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |√-d|` in `ℂ_[p]`, via the homomorphism
`ιₚ : ℂ →+* ℂ_[p]` that `PadicPlace p` chooses. -/
lemma norm_piPrime_le_norm_sqrt_neg : ‖ιₚ (piPrime d p)‖ ≤ ‖ιₚ (.I * √d)‖ := by
  obtain rfl | hd := eq_or_ne p d
  · rw [piPrime, ite_eq_left rfl]
  · have h_sq : ‖ιₚ (.I * √d)‖ ^ 2 = 1 := by
      rw [← norm_pow, map_I_mul_sqrt_sq, norm_neg,
        ((Nat.coprime_primes Fact.out Fact.out).2 hd).norm_natCast_eq_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |n|` in `ℂ_[p]` for `0 < n < q_p`. -/
lemma norm_piPrime_le_norm_natCast {n : ℕ} (hn_ne : n ≠ 0) (hn : n < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖(n : ℂ_[p])‖ := by
  have hp : p.Prime := Fact.out
  by_cases h_inert : chiK d p = -1
  · have hd : p ≠ d := by
      rintro rfl
      simp [chiK, ZMod.natCast_self] at h_inert
    have hn_lt : n < p ^ 2 := by rwa [primeNorm, ite_eq_left h_inert] at hn
    have h_pow_le : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn_ne.bot_lt (by
      simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p n)
    have h_val : padicValNat p n ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1 (h_pow_le.trans_lt hn_lt))
    rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv,
      norm_natCast_eq_inv_pow_padicValNat hn_ne]
    calc (p : ℝ)⁻¹ = (p : ℝ)⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ)⁻¹ ^ padicValNat p n :=
        pow_le_pow_of_le_one (by positivity) p.cast_inv_le_one h_val
  · have hn_lt : n < p := by rwa [primeNorm, ite_eq_right h_inert] at hn
    rw [(Nat.coprime_of_lt_prime hn_ne hn_lt hp).norm_natCast_eq_one]
    exact (norm_piPrime_lt_one d).le

/-- Let `d ≡ 7` modulo `8` and `p` be primes. Then `|π_p| ≤ |(k + 2) (k + 1)|` in `ℂ_[p]` for
`k + 2 < q_p`, as one of the two factors is prime to `p`. -/
lemma norm_piPrime_le_norm_mul_succ {k : ℕ} (hk : k + 2 < primeNorm d p) :
    ‖ιₚ (piPrime d p)‖ ≤ ‖((k + 2 : ℕ) : ℂ_[p]) * (k + 1 : ℕ)‖ := by
  have hp : p.Prime := Fact.out
  rw [norm_mul]
  by_cases h_dvd : p ∣ k + 1
  · have h_coprime : p.Coprime (k + 2) := hp.coprime_iff_not_dvd.2
      fun h_dvd_succ ↦ hp.not_dvd_one ((Nat.dvd_add_right h_dvd).1 h_dvd_succ)
    rw [h_coprime.norm_natCast_eq_one, one_mul]
    exact norm_piPrime_le_norm_natCast k.succ_ne_zero (by omega)
  · rw [(hp.coprime_iff_not_dvd.2 h_dvd).norm_natCast_eq_one, mul_one]
    exact norm_piPrime_le_norm_natCast (k + 1).succ_ne_zero hk

namespace CMLattice
variable (C : CMLattice d)

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`θ(π_p z) = θ(z) ^ q_p * R(x(z))` as power series over `ℂ_[p]`, for a polynomial `R` of degree less
than `q_p / 2`. -/
lemma exists_rescale_theta_eq_pow_mul_aeval (hp : chiK d p ≠ 1) :
    ∃ R : Polynomial ℂ_[p],
      2 * R.natDegree < primeNorm d p ∧
      rescale (ιₚ (piPrime d p)) (taylorVia ιₚ C.θ) =
        taylorVia ιₚ C.θ ^ primeNorm d p * R.aeval (taylorVia ιₚ C.translatedX) := by
  -- `θ(π z)` is an even section of degree `q` with integral torsion values.
  have h_isog : C.IsIsogeny C.periodPair (piPrime d p) (primeNorm d p) :=
    ⟨C.mul_mem_of_quadInt (piPrime_mem_quadInt d), by rw [piPrime_mul_conj d hp]⟩
  let f : ℂ → ℂ := fun z ↦ C.θ (piPrime d p * z)
  have h_mem : f ∈ C.sections (primeNorm d p) := by
    simpa only [one_mul] using C.comp_mul_mem_sections h_isog C.theta_mem
  have h_int : C.HasIntegralValues (primeNorm d p) f := by
    simpa only [one_mul] using C.hasIntegralValues_theta.comp_isogeny h_isog
  have h_even : f.Even := fun z ↦ by simp only [f, mul_neg, theta_neg]
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ, C.IsIntegralEvenExpansion (primeNorm d p) f R :=
    C.exists_polynomial_of_even h_mem h_int h_even
  refine ⟨R.map ιₚ, ?_, ?_⟩
  · obtain ⟨k, hk⟩ : Odd (primeNorm d p) := odd_primeNorm hp
    have h_deg : 2 * R.natDegree ≤ primeNorm d p := hR.two_mul_natDegree_le
    grind [Polynomial.natDegree_map]
  · rw [← hR.taylorVia_eq, taylorVia, taylorVia, taylorAtZero_comp_mul, rescale_map]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. Then
`|π_p| |g_n| ≤ 1` for the `n`-th coefficient `g_n` of `g` and `n < q_p`. -/
lemma norm_piPrime_mul_coeff_negLogTheta_le_one (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < primeNorm d p) : ‖ιₚ (piPrime d p)‖ * ‖coeff n C.negLogTheta‖ ≤ 1 := by
  match n with
  | 0 => simp [constantCoeff_negLogTheta]
  | 1 => simp [coeff_one_negLogTheta]
  | 2 =>
    have h_two : ‖(2 : ℂ_[p])‖ = 1 := mod_cast Nat.Coprime.norm_natCast_eq_one
      ((Nat.coprime_primes Fact.out Nat.prime_two).2 (ne_two_of_chiK_ne_one hp)) ℂ_[p]
    have h_sqrt : ‖ιₚ (.I * √d)‖ * ‖coeff 2 C.negLogTheta‖ ≤ 1 := by
      simpa only [norm_mul, h_two, one_mul] using C.norm_sqrt_mul_coeff_two_negLogTheta_le_one
    exact (mul_le_mul_of_nonneg_right norm_piPrime_le_norm_sqrt_neg (norm_nonneg _)).trans h_sqrt
  | k + 3 =>
    -- Compare the coefficients of `z ^ (k + 1)` in `g'' = g''(0) + x`.
    have h_coeff : ((k + 1 + 2 : ℕ) : ℂ_[p]) * (k + 1 + 1 : ℕ) * coeff (k + 3) C.negLogTheta =
        coeff (k + 1) (taylorVia ιₚ C.translatedX) := by
      have h_coeff_eq : coeff (k + 1) (d⁄dX (d⁄dX C.negLogTheta)) =
          coeff (k + 1) (taylorVia ιₚ C.translatedX) := by
        rw [C.derivative_derivative_negLogTheta, map_add, coeff_succ_C, zero_add]
      rw [← h_coeff_eq, coeff_derivative, coeff_derivative]
      push_cast
      ring
    calc ‖ιₚ (piPrime d p)‖ * ‖coeff (k + 3) C.negLogTheta‖
        ≤ ‖((k + 1 + 2 : ℕ) : ℂ_[p]) * (k + 1 + 1 : ℕ)‖ * ‖coeff (k + 3) C.negLogTheta‖ :=
          mul_le_mul_of_nonneg_right (norm_piPrime_le_norm_mul_succ hn) (norm_nonneg _)
      _ = ‖coeff (k + 1) (taylorVia ιₚ C.translatedX)‖ := by rw [← norm_mul, h_coeff]
      _ ≤ 1 := C.norm_coeff_le_one_of_lt C.taylorVia_translatedX_mem_integralSeriesRing (by omega)

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split in `ℚ(√-d)`. For `n < q_p`
the `n`-th coefficient `(q_p - π_p ^ n) g_n` of `q_p g(z) - g(π_p z)` has norm at most `|π_p|`. -/
lemma norm_coeff_smul_negLogTheta_sub_rescale_le (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < primeNorm d p) :
    ‖coeff n ((primeNorm d p : ℂ_[p]) • C.negLogTheta -
      rescale (ιₚ (piPrime d p)) C.negLogTheta)‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  rw [map_sub, coeff_smul, coeff_rescale, smul_eq_mul, ← sub_mul, norm_mul]
  match n with
  | 0 => simp [constantCoeff_negLogTheta]
  | 1 => simp [coeff_one_negLogTheta]
  | k + 2 =>
    have h_bound : ‖ιₚ (piPrime d p)‖ * ‖coeff (k + 2) C.negLogTheta‖ ≤ 1 :=
      C.norm_piPrime_mul_coeff_negLogTheta_le_one hp hn
    set π : ℂ_[p] := ιₚ (piPrime d p)
    have h_factor : ‖(primeNorm d p : ℂ_[p]) - π ^ (k + 2)‖ ≤ ‖π‖ ^ 2 := by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le (norm_primeNorm hp).le ?_)
      rw [norm_neg, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg π) (norm_piPrime_lt_one d).le (Nat.le_add_left 2 k)
    calc ‖(primeNorm d p : ℂ_[p]) - π ^ (k + 2)‖ * ‖coeff (k + 2) C.negLogTheta‖
        ≤ ‖π‖ ^ 2 * ‖coeff (k + 2) C.negLogTheta‖ := by gcongr
      _ = ‖π‖ * (‖π‖ * ‖coeff (k + 2) C.negLogTheta‖) := by ring
      _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg π) h_bound

/-- The Frobenius congruence. Let `d ≡ 7` modulo `8` be a prime and `p` a prime that does not split
in `ℚ(√-d)`. The Taylor series of `θ` at `0`, mapped by the chosen `ιₚ : ℂ →+* ℂ_[p]`, satisfies
`θ(π_p z) = θ(z) ^ q_p * (1 + π_p H)` for some `H ∈ 𝒪[[y]]`. -/
lemma exists_rescale_theta_eq_pow_mul_one_add_smul (hp : chiK d p ≠ 1) :
    ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      rescale (ιₚ (piPrime d p)) (taylorVia ιₚ C.θ) =
        taylorVia ιₚ C.θ ^ primeNorm d p * (1 + ιₚ (piPrime d p) • H) := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  obtain ⟨R, h_deg, hR⟩ : ∃ R : Polynomial ℂ_[p], 2 * R.natDegree < primeNorm d p ∧
      rescale π (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ primeNorm d p * R.aeval x :=
    C.exists_rescale_theta_eq_pow_mul_aeval hp
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  -- `R(x) = exp (q g(z) - g(π z))` is `1` modulo `π` below the degree `q`.
  have h_low (n : ℕ) (hn : n < primeNorm d p) : ‖coeff n ((R - 1).aeval x)‖ ≤ ‖π‖ := by
    rw [map_sub, map_one, ← C.expSubst_smul_negLogTheta_sub_rescale_eq hR]
    exact norm_coeff_expSubst_sub_one_le (norm_piPrime_le_rpow hp)
      (constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta _ _)
      (fun k hk ↦ C.norm_coeff_smul_negLogTheta_sub_rescale_le hp hk) hn
  -- Hence `π` divides the coefficients of `R - 1`, as `x = z ^ 2 + ⋯` is integral in these degrees.
  have h_dvd (i : ℕ) (hi : 2 * i < primeNorm d p) : ‖(R - 1).coeff i‖ ≤ ‖π‖ :=
    norm_coeff_le_of_aeval C.X_sq_dvd_taylorVia_translatedX C.coeff_two_taylorVia_translatedX
      (fun k hk ↦ C.norm_coeff_le_one_of_lt hx hk) h_low hi
  have h_deg_le : (R - 1).natDegree ≤ R.natDegree := by simpa using R.natDegree_sub_le 1
  refine ⟨π⁻¹ • (R - 1).aeval x, ?_, ?_⟩
  · rw [Polynomial.aeval_eq_sum_range, Finset.smul_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [smul_smul]
    refine C.isSeriesGenerator_translatedY.smul_mem ?_ (pow_mem hx i)
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (h_dvd i (by grind)) (norm_nonneg π)
  · rw [smul_inv_smul₀ ((map_ne_zero ιₚ).2 (piPrime_ne_zero d)), map_sub, map_one, add_sub_cancel,
      hR]

/-- The logarithm of the Frobenius congruence. Let `d ≡ 7` modulo `8` be a prime and `p` a prime
that does not split in `ℚ(√-d)`. Then `q_p g(z) - g(π_p z) = π_p H` for some `H ∈ 𝒪[[y]]`. -/
lemma exists_negLogTheta_frobenius_congruence (hp : chiK d p ≠ 1) :
    ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale (ιₚ (piPrime d p)) C.negLogTheta =
        ιₚ (piPrime d p) • H := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  obtain ⟨H, hH, h_eq⟩ : ∃ H : ℂ_[p]⟦X⟧, H ∈ C.integralSeriesRing ∧
      rescale π (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ primeNorm d p * (1 + π • H) :=
    C.exists_rescale_theta_eq_pow_mul_one_add_smul hp
  have hπ : π ≠ 0 := (map_ne_zero ιₚ).2 (piPrime_ne_zero d)
  let G : ℂ_[p]⟦X⟧ := π⁻¹ • ((primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale π C.negLogTheta)
  have hG : π • G = (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale π C.negLogTheta :=
    smul_inv_smul₀ hπ _
  have hG_zero : constantCoeff G = 0 := by
    rw [constantCoeff_smul, constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta, smul_zero]
  have h_exp : expSubst (π • G) = 1 + π • H := by
    rw [hG, C.expSubst_smul_negLogTheta_sub_rescale_eq h_eq]
  exact ⟨G, C.isSeriesGenerator_translatedY.mem_of_expSubst_smul_eq hπ (norm_piPrime_le_rpow hp)
    hG_zero hH h_exp, hG.symm⟩

end CMLattice

end New

end FrobeniusCongruence

/-!
## The coefficient of `z ^ (p - 1)` in `x` at an inert prime

The numbers `h_n = [z ^ (p - 1)] x ^ n` satisfy a three-term recursion modulo `p` that leads from
`h_0 = 0` and `h_1` to `h_((p - 1) / 2) = 1`.
-/

section SupersingularCoeff

open PowerSeries IsUltrametricDist

namespace New.CMLattice

section Derivatives
variable {d : ℕ} (C : CMLattice d)
variable {K : Type*} [Field K] [CharZero K] (ι : ℂ →+* K)

/-- `x'² = 4 x³ + a₁² x² + 4 x` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients
mapped to `K` by `ι`. -/
lemma derivative_taylorVia_translatedX_sq :
    d⁄dX (taylorVia ι C.translatedX) ^ 2 = 4 * taylorVia ι C.translatedX ^ 3 +
      .C (ι C.a₁) ^ 2 * taylorVia ι C.translatedX ^ 2 + 4 * taylorVia ι C.translatedX := by
  rw [derivative_taylorVia_translatedX]
  linear_combination 4 * C.taylorVia_curve_eq ι

/-- `x'' = 6 x² + a₁² x + 2` for the Taylor series `x` of `℘(z + t) - ℘(t)`, with coefficients
mapped to `K` by `ι`. -/
lemma derivative_derivative_taylorVia_translatedX :
    d⁄dX (d⁄dX (taylorVia ι C.translatedX)) = 6 * taylorVia ι C.translatedX ^ 2 +
      .C (ι C.a₁) ^ 2 * taylorVia ι C.translatedX + 2 := by
  have h_deriv : d⁄dX (d⁄dX (taylorVia ι C.translatedX)) =
      2 * d⁄dX (taylorVia ι C.translatedY) +
        .C (ι C.a₁) * d⁄dX (taylorVia ι C.translatedX) := by
    conv_lhs => rw [derivative_taylorVia_translatedX]
    simp [two_mul, Derivation.leibniz]
  rw [h_deriv, derivative_taylorVia_translatedY, derivative_taylorVia_translatedX]
  ring

/-- `(xⁿ x')' = (4 n + 6) xⁿ⁺² + (n + 1) a₁² xⁿ⁺¹ + (4 n + 2) xⁿ` for the Taylor series `x` of
`℘(z + t) - ℘(t)`, with coefficients mapped to `K` by `ι`. -/
lemma derivative_pow_mul_derivative_taylorVia_translatedX (n : ℕ) :
    d⁄dX (taylorVia ι C.translatedX ^ n * d⁄dX (taylorVia ι C.translatedX)) =
      (4 * n + 6 : K) • taylorVia ι C.translatedX ^ (n + 2) +
      ((n + 1) * ι C.a₁ ^ 2 : K) • taylorVia ι C.translatedX ^ (n + 1) +
      (4 * n + 2 : K) • taylorVia ι C.translatedX ^ n := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivative_derivative_taylorVia_translatedX]
  simp only [smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_ofNat,
    map_natCast, map_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination
      (n + 1) * taylorVia ι C.translatedX ^ n * C.derivative_taylorVia_translatedX_sq ι

end Derivatives

variable {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]
variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. The numbers
`h_n = [z ^ (p - 1)] x ^ n` satisfy a recursion modulo the maximal ideal: `(4 n + 6)
h_(n + 2) + (n + 1) a₁² h_(n + 1) + (4 n + 2) h_n` has norm less than `1`. -/
lemma norm_coeff_pow_taylorVia_translatedX_recursion_lt_one (hp : chiK d p = -1) (n : ℕ) :
    ‖(4 * n + 6) * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 2)) +
      (n + 1) * ιₚ C.a₁ ^ 2 * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 1)) +
      (4 * n + 2) * coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)‖ < 1 := by
  -- This is the coefficient of `z ^ (p - 1)` in `(xⁿ x')'`, so `p` times an integral number.
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX with hx
  have hx_mem : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have h_int : ‖coeff p (x ^ n * d⁄dX x)‖ ≤ 1 := C.norm_coeff_le_one_of_lt
    (mul_mem (pow_mem hx_mem n) (C.derivative_mem_integralSeriesRing hx_mem))
    (lt_primeNorm_of_chiK_eq_neg_one hp)
  have h_deriv : coeff (p - 1) (d⁄dX (x ^ n * d⁄dX x)) =
      coeff p (x ^ n * d⁄dX x) * (p : ℂ_[p]) := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  calc _ = ‖coeff (p - 1) (d⁄dX (x ^ n * d⁄dX x))‖ := by
        simp only [hx, C.derivative_pow_mul_derivative_taylorVia_translatedX ιₚ n, map_add,
          coeff_smul, smul_eq_mul]
    _ = ‖coeff p (x ^ n * d⁄dX x)‖ * ‖(p : ℂ_[p])‖ := by rw [h_deriv, norm_mul]
    _ < 1 := (mul_le_of_le_one_left (norm_nonneg _) h_int).trans_lt norm_p_lt_one

omit [PrimeSevenModEight d] in
/-- The coefficient of `z ^ (2 m)` in `x ^ m` is `1`, as the Taylor series `x` of
`℘(z + t) - ℘(t)`, mapped by `ιₚ : ℂ →+* ℂ_[p]`, is `z² + ⋯`. Here `t = C.t` is the chosen point of
order two, with `℘''(t) = 2`. -/
lemma coeff_two_mul_taylorVia_translatedX_pow (m : ℕ) :
    coeff (2 * m) (taylorVia ιₚ C.translatedX ^ m) = (1 : ℂ_[p]) := by
  obtain ⟨u, hu⟩ : X ^ 2 ∣ taylorVia ιₚ C.translatedX := C.X_sq_dvd_taylorVia_translatedX
  have hu_one : constantCoeff u = 1 := by
    simpa [hu, coeff_X_pow_mul'] using C.coeff_two_taylorVia_translatedX (p := p)
  simp [hu, mul_pow, ← pow_mul, coeff_X_pow_mul', hu_one]

/-- Let `d ≡ 7` modulo `8` be a prime and `p = 2 m + 1` a prime that is inert in `ℚ(√-d)`. If the
coefficient of `z ^ (p - 1)` in `x` has norm less than `1`, then so does that in `x ^ n` for every
`n ≤ m`, by the recursion for these coefficients. -/
lemma norm_coeff_pow_taylorVia_translatedX_lt_one (hp : chiK d p = -1) {m : ℕ}
    (hp_eq : p = 2 * m + 1) (h_lt : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ < 1)
    {n : ℕ} (hn : n ≤ m) :
    ‖coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)‖ < 1 := by
  have hp_prime : p.Prime := Fact.out
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff_one, Nat.sub_ne_zero_of_lt hp_prime.one_lt]
  | one => simpa only [pow_one] using h_lt
  | more n ih₀ ih₁ =>
    set c₀ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ n)
    set c₁ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 1))
    set c₂ : ℂ_[p] := coeff (p - 1) (taylorVia ιₚ C.translatedX ^ (n + 2))
    have h_rec : ‖(4 * n + 6) * c₂ + (n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀‖ < 1 :=
      C.norm_coeff_pow_taylorVia_translatedX_recursion_lt_one hp n
    -- `4 n + 6 = 2 (2 n + 3)` with `p` odd and `2 n + 3 < p`.
    have h_coprime : p.Coprime (2 * (2 * n + 3)) :=
      .mul_right (Nat.coprime_two_right.2 ⟨m, hp_eq⟩)
        (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) (by omega) hp_prime)
    have h_unit : ‖(4 * n + 6 : ℂ_[p])‖ = 1 := by
      rw [← h_coprime.norm_natCast_eq_one ℂ_[p]]
      norm_num [mul_add, ← mul_assoc]
    have h_factor₁ : ‖(n + 1) * ιₚ C.a₁ ^ 2‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans
        (pow_le_one₀ (norm_nonneg _) C.norm_a₁_le_one)
      exact_mod_cast norm_natCast_le_one ℂ_[p] (n + 1)
    have h_lower : ‖(n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀‖ < 1 :=
      norm_lt_one_of_eq_mul_add_mul h_factor₁ (mod_cast norm_natCast_le_one ℂ_[p] (4 * n + 2))
        rfl (ih₁ (by omega)) (ih₀ (by omega))
    calc ‖c₂‖ = ‖(4 * n + 6) * c₂‖ := by rw [norm_mul, h_unit, one_mul]
      _ = ‖((4 * n + 6) * c₂ + (n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀) +
            -((n + 1) * ιₚ C.a₁ ^ 2 * c₁ + (4 * n + 2) * c₀)‖ := by ring_nf
      _ < 1 := (norm_add_le_max _ _).trans_lt (max_lt h_rec (by rwa [norm_neg]))

/-- Let `d ≡ 7` modulo `8` be a prime and `p` a prime that is inert in `ℚ(√-d)`. The coefficient of
`z ^ (p - 1)` in the Taylor series `x` of `℘(z + t) - ℘(t)`, mapped by `ιₚ : ℂ →+* ℂ_[p]`, has norm
`1`. -/
lemma norm_coeff_taylorVia_translatedX_eq_one (hp : chiK d p = -1) :
    ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ = 1 := by
  -- If this coefficient is not a unit, neither is that in `x ^ m` for `p = 2 m + 1`, which is `1`.
  obtain ⟨m, hp_eq⟩ : Odd p :=
    (Fact.out : p.Prime).odd_of_ne_two (ne_two_of_chiK_ne_one (by simp [hp] : chiK d p ≠ 1))
  have h_le : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX)‖ ≤ 1 :=
    C.norm_coeff_le_one_of_lt C.taylorVia_translatedX_mem_integralSeriesRing
      ((Nat.sub_le p 1).trans_lt (lt_primeNorm_of_chiK_eq_neg_one hp))
  refine h_le.eq_of_not_lt fun h_lt ↦ ?_
  have h_last : ‖coeff (p - 1) (taylorVia ιₚ C.translatedX ^ m)‖ < 1 :=
    C.norm_coeff_pow_taylorVia_translatedX_lt_one hp hp_eq h_lt le_rfl
  simp [show p - 1 = 2 * m by omega, C.coeff_two_mul_taylorVia_translatedX_pow m] at h_last

end New.CMLattice

end SupersingularCoeff

end GrhPort4

-- New.Derivatives.FormalGroup.Exponent
section GrhPort5

/-!
# The exponent on one curve

Let `d ≡ 7` mod `8` be a prime (`PrimeSevenModEight d`), let `p` be a prime that does not split in
`ℚ(√-d)`, and let `𝒪` (`valRingCp p`) be the ring of integers of `ℂ_p`; a series is integral if its
coefficients lie in `𝒪`.

* `New.CMLattice.exists_exponent_tsum`: for some `ϖ` of valuation `ρ_p` the series `θ(ϖ z)` is
  integral up to one exponential `exp (c_ϖ Ξ₁)`, where `c_ϖ = ϖ ^ (p + 1) / p`, the series `Ξ₁` is
  integral, and modulo `π_p` it has only terms `(z ^ p ^ e * z) ^ p ^ j` with `e ∈ I_p°`
  (`partnerExponents d p`: the odd numbers, and all numbers if `p = d`).

The proof has four steps.

1. Averaging `ζ ^ (-p - 1) g(ζ z)` over the `(q_p - 1)`-th roots of unity `ζ` replaces `g = -log θ`
   by its part `g^♭` in the degrees `≡ p + 1` mod `q_p - 1`.
2. The Frobenius congruence gives a functional equation for `Ξ₁ = -g^♭(ϖ z) / c_ϖ`.
3. The equation is solved degree by degree. With `Y = T(ϖ z) / ϖ ≡ ∑_j z ^ q_p ^ j` and a number
   `λ ∈ 𝒪` one has `Ξ₁ ≡ λ Y ^ (p + 1)` for inert `p` and `Ξ₁ ≡ λ (Y ^ 2 - z ^ 2 / 2)` for `p = d`.
   The coefficients of the terms are `λ` in the first case, and `λ / 2`, `λ` or `2 λ` in the second.
4. For inert `p` the coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit, and so is `λ`.

Notions from other files:
* `chiK d p` is the Legendre symbol `(p / d)`; the prime `p` is non-split if `chiK d p ≠ 1`.
* `q_p = primeNorm d p` is the norm of a prime above `p`, `π_p = piPrime d p` is `√-d` if `p = d`
  and `p` otherwise, and `ρ_p = varpiValuation d p` is `v(π_p) / (q_p - 1)` with `v(p) = 1`.
* `C : CMLattice d` is a lattice in `ℂ` that is stable under the ring of integers of `ℚ(√-d)`, with
  a chosen point `t` of order two.
* `taylorVia ιₚ C.θ` is the Taylor series over `ℂ_p` of the theta function `θ` of `C`, along the
  embedding `ιₚ : ℂ →+* ℂ_[p]` fixed by `PadicPlace p`, and `C.negLogTheta` is `g = -log θ`.
* `C.integralSeriesRing` is the ring `𝒪[[y]] = 𝒪[[T]]`, where `y` is the Taylor series of
  `C.translatedY` and `T = C.formalParam` is the formal parameter.

## Relation to the literature

Earlier bounds for one curve at inert primes, which are not used: Bannai–Kobayashi, Algebraic theta
functions and the p-adic interpolation of Eisenstein–Kronecker numbers (first arXiv version, Theorem
4.1); Bannai–Kobayashi, Integral structures on p-adic Fourier theory; Bannai–Kobayashi–Yasuda, The
radius of convergence of the p-adic sigma function; Fujiwara, On divisibilities of special values of
real analytic Eisenstein series.
-/

open PowerSeries Finset

namespace New

/-- The least positive degree `i₀ ≡ p + 1` mod `q_p - 1` at a non-split prime: `2` if `p = d`, and
`p + 1` if `p` is inert. -/
def leastFlatDegree (d p : ℕ) : ℕ := if p = d then 2 else p + 1

lemma leastFlatDegree_pos (d p : ℕ) : 0 < leastFlatDegree d p := by
  grind [leastFlatDegree]

/-- Let `G` be a series over the ring of integers `𝒪 = valRingCp p` of `ℂ_p`, read over `ℂ_p` by
`seriesToCp`, and let `i < m`. The part `congruencePart m i` of `G` in the degrees `≡ i` mod `m` is
`l X ^ i + X ^ (i + m) H` with `l ∈ 𝒪` and `H ∈ 𝒪[[X]]`. -/
lemma exists_congruencePart_eq_smul_X_pow_add {p : ℕ} [Fact p.Prime] {m i : ℕ} (hi : i < m)
    (G : (valRingCp p)⟦X⟧) :
    ∃ (l : valRingCp p) (H : (valRingCp p)⟦X⟧),
      congruencePart m i (seriesToCp G) = (l : ℂ_[p]) • X ^ i + X ^ (i + m) * seriesToCp H := by
  refine ⟨coeff i G, mk fun k ↦ if i + m + k ≡ i [MOD m] then coeff (i + m + k) G else 0, ?_⟩
  ext n
  simp only [congruencePart, coeff_mk, map_add, coeff_smul, coeff_X_pow, coeff_X_pow_mul',
    coeff_seriesToCp, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h_large : i + m ≤ n
  · -- From the degree `i + m` on the part agrees with the shifted series.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h_large
    rw [ite_eq_right (by omega : i + m + k ≠ i), ite_eq_left h_large, Nat.add_sub_cancel_left,
      zero_add]
    split_ifs <;> rfl
  · -- Below the degree `i + m` only the degree `i` is congruent to `i`.
    have h_iff : n ≡ i [MOD m] ↔ n = i :=
      ⟨fun h ↦ h.eq_of_abs_lt (abs_lt.2 (by omega)), fun h ↦ by rw [h]⟩
    simp only [h_iff, ite_eq_right h_large, add_zero]
    split_ifs with h_eq <;> simp [h_eq]

/-- A number of norm `p ^ r` is not zero. -/
lemma ne_zero_of_norm_eq_rpow {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} {r : ℝ}
    (hx : ‖x‖ = (p : ℝ) ^ r) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _

/-- Let `𝒪 = valRingCp p` be the ring of integers of `ℂ_p`. A series `F` over `ℂ_p` whose
coefficients are congruent modulo `π ∈ 𝒪` to those of an integral series `G` comes from an integral
series `Ξ` by `seriesToCp`, and `Ξ ≡ G` modulo `π`. -/
lemma exists_seriesToCp_eq_and_C_dvd_sub {p : ℕ} [Fact p.Prime] {π : valRingCp p} {F : ℂ_[p]⟦X⟧}
    {G : (valRingCp p)⟦X⟧} (h : ∀ n : ℕ, ‖coeff n F - (coeff n G).val‖ ≤ ‖π.val‖) :
    ∃ Ξ : (valRingCp p)⟦X⟧, seriesToCp Ξ = F ∧ C π ∣ Ξ - G := by
  obtain ⟨D, hD⟩ : ∃ D : (valRingCp p)⟦X⟧, seriesToCp D = F - seriesToCp G :=
    mem_range_seriesToCp.2 fun n ↦ (h n).trans π.property
  refine ⟨D + G, by rw [map_add, hD, sub_add_cancel], ?_⟩
  rw [add_sub_cancel_right]
  refine C_dvd_iff_dvd_coeff.2 fun n ↦ dvd_iff_norm_le.2 ?_
  rw [← coeff_seriesToCp, hD]
  exact h n

section Numbers
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d]

/-- For a prime `d ≡ 7` mod `8` the Legendre symbol `chiK d p = (p / d)` vanishes at `p = d`. -/
lemma chiK_eq_zero_of_ramified (hd : p = d) : chiK d p = 0 :=
  (chiK_cases d p).elim (·.2) fun h ↦ absurd hd h.1

/-- Let `d ≡ 7` mod `8` be a prime. A prime `p` with Legendre symbol `chiK d p = (p / d) ≠ 1` is
ramified in `ℚ(√-d)`, with norm `q_p = primeNorm d p = p`, or inert, with `(p / d) = -1` and
`q_p = p²`. -/
lemma ramified_or_inert (hp : chiK d p ≠ 1) :
    p = d ∧ primeNorm d p = p ∨ p ≠ d ∧ chiK d p = -1 ∧ primeNorm d p = p ^ 2 := by
  rcases chiK_cases d p with ⟨hd, h_zero⟩ | ⟨hd, h_split | h_inert⟩
  · exact .inl ⟨hd, by simp [primeNorm, h_zero]⟩
  · exact absurd h_split hp
  · exact .inr ⟨hd, h_inert, by rw [primeNorm, ite_eq_left h_inert]⟩

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), the degree `i₀ = leastFlatDegree d p` is
less than `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma leastFlatDegree_lt (hp : chiK d p ≠ 1) : leastFlatDegree d p < primeNorm d p - 1 := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, hq⟩
  · grind [leastFlatDegree, (PrimeSevenModEight.mod_eight : d % 8 = 7)]
  · have h3 : 3 ≤ p := (Fact.out : p.Prime).two_le.lt_of_ne' (ne_two_of_chiK_ne_one hp)
    rw [leastFlatDegree, ite_eq_right hd, hq, Nat.lt_sub_iff_add_lt]
    nlinarith

/-- At a non-split prime `p` (one with `chiK d p ≠ 1`), one has `p + 1 ≡ i₀ = leastFlatDegree d p`
mod `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma add_one_modEq_leastFlatDegree (hp : chiK d p ≠ 1) :
    p + 1 ≡ leastFlatDegree d p [MOD primeNorm d p - 1] := by
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hd, -, -⟩
  · have h_eq : p + 1 = p - 1 + 2 := by grind [(Fact.out : p.Prime).pos]
    rw [leastFlatDegree, ite_eq_left hd, hq, h_eq]
    exact Nat.add_modEq_left
  · rw [leastFlatDegree, ite_eq_right hd]

variable [PadicPlace p]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime with Legendre symbol `chiK d p = (p / d) ≠ 1`.
The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p` are `√-d`, `p`,
`2` if `p = d`, and `p`, `p²`, `p + 1` if `p` is inert; `π_p` is read in `ℂ_p` by the embedding `ιₚ`
that `PadicPlace p` fixes. If `ϖ ≠ 0` and `‖ϖ‖ ^ (q_p - 1) = ‖π_p‖`, then `π_p ϖ ^ i₀ / (q_p c_ϖ)`
has norm one. -/
lemma norm_piPrime_mul_pow_leastFlatDegree_div (hp : chiK d p ≠ 1) {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ^ (primeNorm d p - 1) = ‖ιₚ (piPrime d p)‖) :
    ‖ιₚ (piPrime d p) * ϖ ^ leastFlatDegree d p / (primeNorm d p * (ϖ ^ (p + 1) / p))‖ = 1 := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
  · have h_norm : ‖ιₚ (piPrime d p)‖ = ‖ϖ ^ (p - 1)‖ := by rw [norm_pow, ← hϖ, hq]
    have h_eq : ιₚ (piPrime d p) * ϖ ^ 2 / (p * (ϖ ^ (p + 1) / p)) =
        ιₚ (piPrime d p) / ϖ ^ (p - 1) := by
      rw [pow_succ ϖ p, ← pow_sub_one_mul (Fact.out : p.Prime).ne_zero ϖ]
      field
    rw [leastFlatDegree, ite_eq_left hd, hq, h_eq, norm_div, h_norm,
      div_self (norm_ne_zero_iff.2 (pow_ne_zero _ hϖ0))]
  · have h_eq : (p : ℂ_[p]) * ϖ ^ (p + 1) / (p ^ 2 * (ϖ ^ (p + 1) / p)) = 1 := by field
    rw [leastFlatDegree, piPrime, ite_eq_right hpd_ne, ite_eq_right hpd_ne, hq, map_natCast,
      Nat.cast_pow, h_eq, norm_one]

omit [PrimeSevenModEight d] in
lemma piPrime_sq_of_ramified (hd : p = d) : ιₚ (piPrime d p) ^ 2 = -(p : ℂ_[p]) := by
  rw [piPrime, ite_eq_left hd, map_I_mul_sqrt_sq, ← hd]

/-- Let `d ≡ 7` mod `8` be a prime and `p` a prime that is non-split in `ℚ(√-d)`. Let
`π_p = piPrime d p` be `√-d` if `p = d` and `p` otherwise, mapped to `ℂ_p` by the place `ιₚ`, and
let `q_p = primeNorm d p` be the norm of a prime above `p`. For `n > 2` we have
`‖π_p ^ n / q_p‖ ≤ ‖π_p‖`: the number `π_p ^ n / q_p` is `p ^ (n - 2)` if `p` is inert, and
`-π_p ^ (n - 2)` if `p = d`. -/
lemma norm_piPrime_pow_div_le (hp : chiK d p ≠ 1) {n : ℕ} (hn : 2 < n) :
    ‖ιₚ (piPrime d p) ^ n / primeNorm d p‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 + (k + 1) := ⟨n - 3, by omega⟩
  have h_eq : ‖ιₚ (piPrime d p) ^ (2 + (k + 1)) / primeNorm d p‖ =
      ‖ιₚ (piPrime d p)‖ ^ (k + 1) := by
    rcases ramified_or_inert hp with ⟨hd, hq⟩ | ⟨hpd_ne, -, hq⟩
    · -- Here `π_p ^ 2 = -p`.
      simp [hq, pow_add, piPrime_sq_of_ramified hd, hp0]
    · simp [hq, piPrime, hpd_ne, pow_add, hp0]
  rw [h_eq]
  exact pow_le_of_le_one (norm_nonneg _) (norm_piPrime_lt_one d).le k.succ_ne_zero

end Numbers

namespace CMLattice
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

/-! ## Step 1: averaging -/

/-- The series `g^♭`: the part of `g = -log θ` (`C.negLogTheta`) in the degrees `≡ p + 1` mod
`q_p - 1`, where `q_p = primeNorm d p` and `θ` is the theta function of `C`, a lattice with complex
multiplication by the ring of integers of `ℚ(√-d)`. -/
noncomputable def negLogThetaPart : ℂ_[p]⟦X⟧ :=
  congruencePart (primeNorm d p - 1) (p + 1) C.negLogTheta

/-- The exponent `Ξ₁ = -g^♭(ϖ z) / c_ϖ`, where `g^♭ = C.negLogThetaPart` and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
noncomputable def exponentSeries (ϖ : ℂ_[p]) : ℂ_[p]⟦X⟧ :=
  -(ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ C.negLogThetaPart

lemma constantCoeff_negLogThetaPart : constantCoeff C.negLogThetaPart = (0 : ℂ_[p]) := by
  rw [← coeff_zero_eq_constantCoeff_apply, negLogThetaPart, congruencePart, coeff_mk,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_negLogTheta, ite_self]

/-- Let `g = -log θ` and let `g^♭` be its part in the degrees `≡ p + 1` mod `q_p - 1`. The series
`θ exp g^♭ = exp (g^♭ - g)`, with `exp a` written `expSubst a`, lies in the ring `𝒪[[y]]` of series
with coefficients of norm at most one in the Taylor series of `y = C.translatedY`. -/
lemma expSubst_negLogThetaPart_sub_mem :
    expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ∈ C.integralSeriesRing := by
  -- Its `(q_p - 1)`-th power is the product of the `exp (ζ ^ (-p - 1) g(ζ z) - g(z))` over the
  -- `(q_p - 1)`-th roots of unity `ζ`, and `q_p - 1` is prime to `p`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (primeNorm d p - 1)
  let term (i : ℕ) : ℂ_[p]⟦X⟧ :=
    (ζ ^ i)⁻¹ ^ (p + 1) • rescale (ζ ^ i) C.negLogTheta - C.negLogTheta
  have h_zero : constantCoeff (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta]
  have h_term_zero (i : ℕ) : constantCoeff (term i) = 0 := by
    simp [term, constantCoeff_negLogTheta]
  have h_sum : ∑ _i ∈ range (primeNorm d p - 1), (C.negLogThetaPart - C.negLogTheta) =
      ∑ i ∈ range (primeNorm d p - 1), term i := by
    rw [sum_sub_distrib, sum_sub_distrib, negLogThetaPart, congruencePart_eq_sum hζ, sum_const,
      card_range, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_inv_smul₀ (NeZero.ne _)]
  have h_prod : expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) ^ (primeNorm d p - 1) =
      ∏ i ∈ range (primeNorm d p - 1), expSubst (term i) := by
    rw [← expSubst_sum h_term_zero, ← h_sum, expSubst_sum fun _ ↦ h_zero, prod_const, card_range]
  refine C.isSeriesGenerator_translatedY.expSubst_mem_of_pow_mem
    (coprime_primeNorm_sub_one d p) h_zero ?_
  rw [h_prod]
  exact prod_mem fun i _ ↦ C.expSubst_rescale_sub_mem_of_pow_eq_one
    (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])

/-- For `ϖ ≠ 0` the exponent `Ξ₁ = C.exponentSeries ϖ` satisfies `c_ϖ Ξ₁ = -g^♭(ϖ z)`, where
`c_ϖ = ϖ ^ (p + 1) / p` and `g^♭ = C.negLogThetaPart`. -/
lemma smul_exponentSeries {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0) :
    (ϖ ^ (p + 1) / p) • C.exponentSeries ϖ = -rescale ϖ C.negLogThetaPart := by
  simp [exponentSeries, smul_smul, hϖ0, (Fact.out : p.Prime).ne_zero]

/-- Let `θ` be the Taylor series of `C.θ`, the twisted translate of the sigma function of `C` by the
point `C.t` of order two, normalised to `θ(0) = 1` and read in `ℂ_p` by the embedding `ιₚ`. Let
`ϖ ≠ 0` have valuation at least `ρ_p = v(π_p) / (q_p - 1)`. Then `θ(ϖ z) = W exp (c_ϖ Ξ₁)` for a
series `W` over the integers of `ℂ_p`. -/
lemma exists_rescale_theta_eq_mul_expSubst {ϖ : ℂ_[p]} (hϖ0 : ϖ ≠ 0)
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ W : (valRingCp p)⟦X⟧, rescale ϖ (taylorVia ιₚ C.θ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • C.exponentSeries ϖ) := by
  obtain ⟨W, hW⟩ := C.rescale_mem_range_seriesToCp hϖ C.expSubst_negLogThetaPart_sub_mem
  have h_flat_zero : constantCoeff (-C.negLogThetaPart : ℂ_[p]⟦X⟧) = 0 := by
    simp [constantCoeff_negLogThetaPart]
  have h_theta : taylorVia ιₚ C.θ = expSubst (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) *
      expSubst (-C.negLogThetaPart : ℂ_[p]⟦X⟧) := by
    rw [← expSubst_add _ (by simp [constantCoeff_negLogThetaPart, constantCoeff_negLogTheta])
      h_flat_zero, taylorVia_theta_eq_expSubst, ← sub_eq_add_neg, sub_sub_cancel_left]
  refine ⟨W, ?_⟩
  rw [h_theta, map_mul, hW, smul_exponentSeries C hϖ0, rescale_subst h_flat_zero, map_neg]

/-! ## Step 2: the functional equation -/

/-- Let `T = C.formalParam` be the formal parameter, the part in the degrees `≡ 1` mod `q_p - 1` of
the Taylor series of `C.translatedY`, so that `C.integralSeriesRing = 𝒪[[T]]`. Let `i < q_p - 1`.
For `H ∈ 𝒪[[T]]` the part of `H` in the degrees `≡ i` mod `q_p - 1` has the form
`l T ^ i + T ^ (i + q_p - 1) H'` with `l ∈ 𝒪` and `H' ∈ 𝒪[[T]]`. -/
lemma exists_congruencePart_eq_smul_formalParam_pow_add {i : ℕ} (hi : i < primeNorm d p - 1)
    {H : ℂ_[p]⟦X⟧} (hH : H ∈ C.integralSeriesRing) :
    ∃ l : valRingCp p, ∃ H' ∈ C.integralSeriesRing,
      congruencePart (primeNorm d p - 1) i H =
        (l : ℂ_[p]) • C.formalParam ^ i + C.formalParam ^ (i + (primeNorm d p - 1)) * H' := by
  have h_subst : HasSubst (C.formalParam : ℂ_[p]⟦X⟧) :=
    .of_constantCoeff_zero' C.constantCoeff_formalParam
  obtain ⟨G, rfl⟩ := C.mem_integralSeriesRing_iff_exists_subst_formalParam.1 hH
  -- Split the series `G` in `X` and then substitute `X = T`.
  obtain ⟨l, G', hG⟩ := exists_congruencePart_eq_smul_X_pow_add hi G
  refine ⟨l, subst C.formalParam (seriesToCp G'),
    C.mem_integralSeriesRing_iff_exists_subst_formalParam.2 ⟨G', rfl⟩, ?_⟩
  rw [congruencePart_subst_formalParam, hG, subst_add h_subst, subst_smul h_subst,
    subst_mul h_subst, subst_pow h_subst, subst_pow h_subst, subst_X h_subst]

/-- The Frobenius congruence for `g^♭ = C.negLogThetaPart`, the part of `g = -log θ` in the degrees
`≡ p + 1` mod `q_p - 1`. Let `d ≡ 7` mod `8` be a prime and `p` a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p` are
`√-d`, `p`, `2` if `p = d`, and `p`, `p²`, `p + 1` if `p` is inert. The formal parameter
`T = C.formalParam` is the part in the degrees `≡ 1` mod `q_p - 1` of the Taylor series of the
coordinate function `y = C.translatedY`. Then `q_p g^♭(z) - g^♭(ιₚ π_p z) = ιₚ π_p (l T ^ i₀ + T ^
(i₀ + q_p - 1) H)` for some `l ∈ 𝒪` and `H ∈ 𝒪[[T]]`. -/
lemma exists_smul_negLogThetaPart_sub_rescale_eq (hp : chiK d p ≠ 1) :
    ∃ l : valRingCp p, ∃ H ∈ C.integralSeriesRing,
      (primeNorm d p : ℂ_[p]) • C.negLogThetaPart - rescale (ιₚ (piPrime d p)) C.negLogThetaPart =
        ιₚ (piPrime d p) • ((l : ℂ_[p]) • C.formalParam ^ leastFlatDegree d p +
          C.formalParam ^ (leastFlatDegree d p + (primeNorm d p - 1)) * H) := by
  obtain ⟨G, hG, h_frob⟩ : ∃ G ∈ C.integralSeriesRing,
      (primeNorm d p : ℂ_[p]) • C.negLogTheta - rescale (ιₚ (piPrime d p)) C.negLogTheta =
        ιₚ (piPrime d p) • G :=
    C.exists_negLogTheta_frobenius_congruence hp
  obtain ⟨l, H, hH, h_part⟩ :=
    C.exists_congruencePart_eq_smul_formalParam_pow_add (leastFlatDegree_lt hp) hG
  refine ⟨l, H, hH, ?_⟩
  have h_mod (n : ℕ) :
      n ≡ p + 1 [MOD primeNorm d p - 1] ↔ n ≡ leastFlatDegree d p [MOD primeNorm d p - 1] :=
    ⟨(·.trans (add_one_modEq_leastFlatDegree hp)),
      (·.trans (add_one_modEq_leastFlatDegree hp).symm)⟩
  rw [← h_part]
  ext n
  have h_coeff : primeNorm d p * coeff n C.negLogTheta -
      ιₚ (piPrime d p) ^ n * coeff n C.negLogTheta = ιₚ (piPrime d p) * coeff n G := by
    simpa only [map_sub, coeff_smul, coeff_rescale, smul_eq_mul] using congrArg (coeff n) h_frob
  simp only [negLogThetaPart, congruencePart, map_sub, coeff_smul, coeff_rescale, coeff_mk,
    smul_eq_mul, mul_ite, mul_zero, h_mod]
  split_ifs
  · exact h_coeff
  · exact sub_zero _

/-- The Frobenius congruence for `f(z) = g^♭(ϖ z)`. Let `p` be a prime that does not split in
`ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`, `i₀ = leastFlatDegree d p`,
`ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if `p = d`, and `p`, `p²`, `p + 1`,
`1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ ≤ p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then
`q_p f(z) - f(π_p z) = π_p ϖ ^ i₀ (λ' Y ^ i₀ + ϖ ^ (q_p - 1) R)` for some `λ' ∈ 𝒪` and
`R ∈ 𝒪[[z]]`. -/
lemma exists_smul_rescale_negLogThetaPart_sub_rescale_eq {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ (l : valRingCp p) (R : (valRingCp p)⟦X⟧),
      (primeNorm d p : ℂ_[p]) • rescale ϖ C.negLogThetaPart -
          rescale (ιₚ (piPrime d p)) (rescale ϖ C.negLogThetaPart) =
        (ιₚ (piPrime d p) * ϖ ^ leastFlatDegree d p) •
          ((l : ℂ_[p]) • seriesToCp (Y ^ leastFlatDegree d p) +
            ϖ ^ (primeNorm d p - 1) • seriesToCp R) := by
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastFlatDegree d p
  obtain ⟨l, H, hH, h_frob⟩ : ∃ l : valRingCp p, ∃ H ∈ C.integralSeriesRing,
      (q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart =
        π • ((l : ℂ_[p]) • C.formalParam ^ i + C.formalParam ^ (i + (q - 1)) * H) :=
    C.exists_smul_negLogThetaPart_sub_rescale_eq hp
  obtain ⟨V, hV⟩ : ∃ V : (valRingCp p)⟦X⟧, seriesToCp V = rescale ϖ H :=
    C.rescale_mem_range_seriesToCp hϖ hH
  refine ⟨l, Y ^ (i + (q - 1)) * V, ?_⟩
  calc
    _ = rescale ϖ ((q : ℂ_[p]) • C.negLogThetaPart - rescale π C.negLogThetaPart) := by
      rw [map_sub, rescale_smul, rescale_rescale, rescale_rescale, mul_comm]
    _ = π • ((l : ℂ_[p]) • (ϖ • seriesToCp Y) ^ i +
          (ϖ • seriesToCp Y) ^ (i + (q - 1)) * seriesToCp V) := by
      simp only [h_frob, map_mul, map_add, map_pow, rescale_smul, hY, hV]
    _ = _ := by
      simp only [map_mul, map_pow, smul_pow, smul_mul_assoc]
      module

/-- The functional equation, modulo `π_p`, for the exponent `Ξ₁`. Let `p` be a prime that does not
split in `ℚ(√-d)`. The numbers `π_p = piPrime d p`, `q_p = primeNorm d p`,
`i₀ = leastFlatDegree d p`, `ρ_p = varpiValuation d p` are `√-d`, `p`, `2`, `1 / (2 p - 2)` if
`p = d`, and `p`, `p²`, `p + 1`, `1 / (p² - 1)` if `p` is inert. If `‖ϖ‖ = p ^ (-ρ_p)` and
`T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then there is `λ ∈ 𝒪` with
`(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ λ [z ^ n] Y ^ i₀` modulo `π_p 𝒪` for all `n`. -/
lemma exists_functional_equation_exponentSeries {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hp : chiK d p ≠ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ leastFlatDegree d p)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  -- Divide the Frobenius congruence for `g^♭(ϖ z)` by `-q c_ϖ`. On the right a unit `u` appears,
  -- and the second term has the factor `ϖ ^ (q - 1)`, of norm `‖π‖`.
  set π : ℂ_[p] := ιₚ (piPrime d p)
  set q : ℕ := primeNorm d p
  set i : ℕ := leastFlatDegree d p
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq0 : (q : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_primeNorm d p).ne_bot
  have hϖ0 : ϖ ≠ 0 := ne_zero_of_norm_eq_rpow hϖ
  have hϖπ : ‖ϖ‖ ^ (q - 1) = ‖π‖ := by rw [hϖ, norm_piPrime_eq_rpow_pow]
  obtain ⟨l, R, h_scaled⟩ : ∃ (l : valRingCp p) (R : (valRingCp p)⟦X⟧),
      (q : ℂ_[p]) • rescale ϖ C.negLogThetaPart - rescale π (rescale ϖ C.negLogThetaPart) =
        (π * ϖ ^ i) • ((l : ℂ_[p]) • seriesToCp (Y ^ i) + ϖ ^ (q - 1) • seriesToCp R) :=
    C.exists_smul_rescale_negLogThetaPart_sub_rescale_eq hp hϖ.le hY
  let u : ℂ_[p] := -(π * ϖ ^ i / (q * (ϖ ^ (p + 1) / p)))
  have hu : ‖u‖ = 1 := (norm_neg _).trans (norm_piPrime_mul_pow_leastFlatDegree_div hp hϖ0 hϖπ)
  refine ⟨⟨u, hu.le⟩ * l, fun n ↦ ?_⟩
  have h_scaled_coeff : q * coeff n (rescale ϖ C.negLogThetaPart) -
      π ^ n * coeff n (rescale ϖ C.negLogThetaPart) =
        π * ϖ ^ i * (l * (coeff n (Y ^ i)).val + ϖ ^ (q - 1) * (coeff n R).val) := by
    simpa only [map_sub, map_add, coeff_smul, coeff_rescale _ π, smul_eq_mul, coeff_seriesToCp]
      using congrArg (coeff n) h_scaled
  have h_coeff : (1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val =
      u * ϖ ^ (q - 1) * (coeff n R).val := by
    simp only [exponentSeries, coeff_smul, smul_eq_mul, u]
    rw [← mul_right_inj' hq0]
    linear_combination (norm := field) -(ϖ ^ (p + 1) / p)⁻¹ * h_scaled_coeff
  calc ‖(1 - π ^ n / q) * coeff n (C.exponentSeries ϖ) - u * l * (coeff n (Y ^ i)).val‖
    _ = ‖π‖ * ‖(coeff n R).val‖ := by
      rw [h_coeff, norm_mul, norm_mul, hu, one_mul, norm_pow, hϖπ]
    _ ≤ ‖π‖ := mul_le_of_le_one_right (norm_nonneg π) (coeff n R).property

/-! ## Step 3: solving the functional equation -/

/-- Let `p` be non-split in `ℚ(√-d)`, that is, `chiK d p ≠ 1`, and `q_p = primeNorm d p`. For any
`ϖ`, the exponent `Ξ₁ = C.exponentSeries ϖ` has no terms below the degree
`i₀ = leastFlatDegree d p`, the least positive degree congruent to `p + 1` mod `q_p - 1`. -/
lemma coeff_exponentSeries_eq_zero_of_lt {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastFlatDegree d p) :
    coeff n (C.exponentSeries ϖ) = 0 := by
  have h_degree_lt : leastFlatDegree d p < primeNorm d p - 1 := leastFlatDegree_lt hp
  have h_not : ¬n ≡ p + 1 [MOD primeNorm d p - 1] := fun h ↦ by
    have h_modEq : n ≡ leastFlatDegree d p [MOD primeNorm d p - 1] :=
      h.trans (add_one_modEq_leastFlatDegree hp)
    exact hn.ne (h_modEq.eq_of_lt_of_lt (hn.trans h_degree_lt) h_degree_lt)
  simp [exponentSeries, negLogThetaPart, congruencePart, h_not]

/-- Let `p` be non-split (`chiK d p ≠ 1`), `π_p = piPrime d p`, `q_p = primeNorm d p`, and let
`a ∈ valRingCp p` satisfy `(1 - π_p ^ n / q_p) [z ^ n] Ξ₁ ≡ a` modulo `π_p` (through `ιₚ`) for the
exponent `Ξ₁ = C.exponentSeries ϖ`. Then `[z ^ n] Ξ₁ ≡ a` if `n > 2`, where the factor is `≡ 1`, and
if `n < leastFlatDegree d p`, where `Ξ₁` has no term of degree `n`. -/
lemma norm_coeff_exponentSeries_sub_le {ϖ : ℂ_[p]} (hp : chiK d p ≠ 1) {n : ℕ}
    (hn : n < leastFlatDegree d p ∨ 2 < n) {a : valRingCp p}
    (h_eq : ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) - a.val‖ ≤
      ‖ιₚ (piPrime d p)‖) :
    ‖coeff n (C.exponentSeries ϖ) - a.val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
  rcases hn with hn | hn
  · simpa only [C.coeff_exponentSeries_eq_zero_of_lt hp hn, mul_zero] using h_eq
  · exact norm_sub_le_of_norm_one_sub_mul_sub_le (norm_piPrime_lt_one d)
      (norm_piPrime_pow_div_le hp hn) a.property h_eq

/-- Let `p` be inert in `ℚ(√-d)`, that is, `chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d`
is `p`, `q_p = primeNorm d p` is `p²` and `ρ_p = varpiValuation d p` is `1 / (p² - 1)`. If
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]`, then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]`
by the inclusion `seriesToCp`, and `Ξ ≡ λ Y ^ (p + 1)` modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma exists_seriesToCp_eq_exponentSeries_of_inert {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • Y ^ (p + 1) := by
  have hp : chiK d p ≠ 1 := by simp [h_inert]
  have hpd_ne : p ≠ d := fun hd ↦ by simp [chiK_eq_zero_of_ramified hd] at h_inert
  have hp_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h_degree : leastFlatDegree d p = p + 1 := ite_eq_right hpd_ne
  obtain ⟨l, hl⟩ : ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ leastFlatDegree d p)).val‖ ≤ ‖ιₚ (piPrime d p)‖ :=
    C.exists_functional_equation_exponentSeries hp hϖ hY
  have h_coeff (n : ℕ) : ‖coeff n (C.exponentSeries ϖ) - (coeff n (l • Y ^ (p + 1))).val‖ ≤
      ‖ιₚ (piPrime d p)‖ :=
    C.norm_coeff_exponentSeries_sub_le hp (by omega)
      (by simpa only [h_degree, coeff_smul, smul_eq_mul] using hl n)
  obtain ⟨Ξ, hΞ, h_dvd⟩ := exists_seriesToCp_eq_and_C_dvd_sub (π := piPrimeInt d) h_coeff
  exact ⟨Ξ, l, hΞ, h_dvd⟩

/-- Let `p = d`, so that `π_p = piPrimeInt d` is `√-d`, `q_p = primeNorm d p` is `p` and
`ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `[z ^ 2] Y ^ 2 ≡ 1` modulo `π_p`, and let `half` be the inverse of `2` in `𝒪`. Then
`Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion `seriesToCp`, and `Ξ ≡ λ (Y ^ 2 - z ^ 2 / 2)`
modulo `π_p` for some `λ ∈ 𝒪`. -/
lemma exists_seriesToCp_eq_exponentSeries_of_ramified {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2)) {half : valRingCp p} (h_half : 2 * half = 1) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • (Y ^ 2 - half • X ^ 2) := by
  have h_chi : chiK d p = 0 := chiK_eq_zero_of_ramified hd
  have hp : chiK d p ≠ 1 := by simp [h_chi]
  have hq : primeNorm d p = p := by simp [primeNorm, h_chi]
  have h_degree : leastFlatDegree d p = 2 := ite_eq_left hd
  obtain ⟨l, hl⟩ : ∃ l : valRingCp p, ∀ n : ℕ,
      ‖(1 - ιₚ (piPrime d p) ^ n / primeNorm d p) * coeff n (C.exponentSeries ϖ) -
        (l * coeff n (Y ^ 2)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
    simpa only [h_degree] using C.exists_functional_equation_exponentSeries hp hϖ hY
  suffices h_coeff : ∀ n : ℕ, ‖coeff n (C.exponentSeries ϖ) -
      (coeff n (l • (Y ^ 2 - half • X ^ 2))).val‖ ≤ ‖ιₚ (piPrime d p)‖ by
    obtain ⟨Ξ, hΞ, h_dvd⟩ := exists_seriesToCp_eq_and_C_dvd_sub (π := piPrimeInt d) h_coeff
    exact ⟨Ξ, l, hΞ, h_dvd⟩
  intro n
  rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, smul_eq_mul, smul_eq_mul]
  obtain rfl | hn := eq_or_ne n 2
  · -- In degree `2` the factor is `2`: from `2 x ≡ λ c` and `c ≡ 1` follows `x ≡ λ (c - 1 / 2)`.
    rw [ite_eq_left rfl, mul_one]
    set x : ℂ_[p] := coeff 2 (C.exponentSeries ϖ)
    set c : valRingCp p := coeff 2 (Y ^ 2)
    have h_factor : 1 - ιₚ (piPrime d p) ^ 2 / primeNorm d p = 2 := by
      rw [hq, piPrime_sq_of_ramified hd, neg_div, div_self (NeZero.ne _), sub_neg_eq_add,
        one_add_one_eq_two]
    have h_double : ‖2 * x - (l * c).val‖ ≤ ‖ιₚ (piPrime d p)‖ := by
      simpa only [h_factor] using hl 2
    have h_one : ‖(l * (1 - c)).val‖ ≤ ‖ιₚ (piPrime d p)‖ := dvd_iff_norm_le.1 (hY_two.mul_left l)
    have h_eq : x - (l * (c - half)).val =
        half.val * ((2 * x - (l * c).val) + (l * (1 - c)).val) := by
      have h_coe : 2 * half.val = 1 := congrArg Subtype.val h_half
      push_cast
      linear_combination -(x - l * c) * h_coe
    rw [h_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) half.property).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_double h_one))
  · rw [ite_eq_right hn, mul_zero, sub_zero]
    exact C.norm_coeff_exponentSeries_sub_le hp (by omega) (hl n)

end CMLattice

section Reduction
variable {p : ℕ} [Fact p.Prime] {d : ℕ} [PrimeSevenModEight d] [PadicPlace p]

/-- The reduction map `𝒪 → 𝒪 / π_p`, where `𝒪 = valRingCp p` and `π_p = piPrimeInt d`. -/
noncomputable abbrev reducePiPrime (d : ℕ) [PrimeSevenModEight d] :
    valRingCp p →+* valRingCp p ⧸ Ideal.span {piPrimeInt d} :=
  Ideal.Quotient.mk (Ideal.span {piPrimeInt d})

lemma reducePiPrime_eq_iff {a b : valRingCp p} :
    reducePiPrime d a = reducePiPrime d b ↔ piPrimeInt d ∣ a - b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The ring `𝒪 / π_p` is nontrivial, because `π_p` has norm less than one. -/
instance : Nontrivial (valRingCp p ⧸ Ideal.span {(piPrimeInt d : valRingCp p)}) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top,
    isUnit_integer_iff_norm_eq_one]
  exact (norm_piPrime_lt_one d).ne

/-- The ring `𝒪 / π_p` has characteristic `p`, because `π_p` divides `p`. -/
instance : CharP (valRingCp p ⧸ Ideal.span {(piPrimeInt d : valRingCp p)}) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (reducePiPrime d),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact piPrimeInt_dvd_natCast d

lemma map_reducePiPrime_eq_iff {F G : (valRingCp p)⟦X⟧} :
    F.map (reducePiPrime d) = G.map (reducePiPrime d) ↔ C (piPrimeInt d) ∣ F - G := by
  simp only [PowerSeries.ext_iff, coeff_map, reducePiPrime_eq_iff, C_dvd_iff_dvd_coeff, map_sub]

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If the powers of `q_p` are the `p ^ i` with `i ∈ I`, then `Y` reduces to `∑_{i ∈ I} z ^ p ^ i`. -/
lemma map_reducePiPrime_eq_primePowerSeries {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {I : Set ℕ} (hI : ∀ n : ℕ, (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ I, n = p ^ i) :
    Y.map (reducePiPrime d) = primePowerSeries (valRingCp p ⧸ Ideal.span {piPrimeInt d}) p I := by
  ext n
  rw [coeff_map, reducePiPrime_eq_iff.2 (hY n), primePowerSeries, coeff_mk,
    apply_ite (reducePiPrime d), map_one, map_zero]
  exact if_congr (hI n) rfl rfl

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p ^ 2`, as for inert `p`, then `Y ^ p Y` is congruent to the product of
`∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`. -/
lemma C_dvd_pow_sub_primePowerSeries_odd_mul_even {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p ^ 2) :
    C (piPrimeInt d) ∣ Y ^ (p + 1) - primePowerSeries (valRingCp p) p {i : ℕ | Odd i} *
      primePowerSeries (valRingCp p) p {i : ℕ | Even i} := by
  have h_powers (n : ℕ) :
      (∃ j : ℕ, n = primeNorm d p ^ j) ↔ ∃ i ∈ {i : ℕ | Even i}, n = p ^ i := by
    simp [hq, ← pow_mul, even_iff_exists_two_mul]
  rw [← map_reducePiPrime_eq_iff, map_pow, map_reducePiPrime_eq_primePowerSeries hY h_powers,
    pow_succ, primePowerSeries_even_pow, map_mul, map_primePowerSeries, map_primePowerSeries]

open scoped Classical in
/-- Let `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, where `q_p = primeNorm d p` and `π_p = piPrimeInt d`.
If `q_p = p`, as for `p = d`, then `Y ^ 2` is congruent to the square of `∑_i z ^ p ^ i`. -/
lemma C_dvd_sq_sub_primePowerSeries_univ_sq {Y : (valRingCp p)⟦X⟧}
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    (hq : primeNorm d p = p) :
    C (piPrimeInt d) ∣ Y ^ 2 - primePowerSeries (valRingCp p) p Set.univ ^ 2 := by
  rw [← map_reducePiPrime_eq_iff, map_pow, map_pow, map_primePowerSeries,
    map_reducePiPrime_eq_primePowerSeries (I := Set.univ) hY fun n ↦ by simp [hq]]

/-!
## Step 4: the unit

The coefficient of `z ^ (p + 1)` in `Ξ₁` is a unit multiple of that of `z ^ (p - 1)` in `x`, which
is a unit by `New.CMLattice.norm_coeff_taylorVia_translatedX_eq_one`.
-/

/-- Let `d ≡ 7` mod `8` be a prime, `C` a lattice stable under the ring of integers of `ℚ(√-d)`, and
`p` a prime that is inert there. For `ϖ ≠ 0` the coefficient of `z ^ (p + 1)` in
`Ξ₁ = C.exponentSeries ϖ = -(p / ϖ ^ (p + 1)) g^♭(ϖ z)` has norm one. -/
lemma CMLattice.norm_coeff_exponentSeries_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p] {ϖ : ℂ_[p]}
    (h_inert : chiK d p = -1) (hϖ0 : ϖ ≠ 0) :
    ‖coeff (p + 1) (C.exponentSeries ϖ)‖ = 1 := by
  have h_exponent : coeff (p + 1) (C.exponentSeries ϖ) = -(p * coeff (p + 1) C.negLogTheta) := by
    rw [exponentSeries, coeff_smul, coeff_rescale, negLogThetaPart, congruencePart, coeff_mk,
      ite_eq_left (Nat.ModEq.refl _), smul_eq_mul]
    field
  -- Up to its constant term, `x` is the second derivative of `g`.
  have h_deriv : coeff (p - 1) (taylorVia ιₚ C.translatedX) =
      p * coeff (p + 1) C.negLogTheta * (p + 1 : ℕ) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
    have h_coeff := congrArg (coeff (k + 1)) C.derivative_derivative_negLogTheta
    rw [map_add, coeff_succ_C, zero_add, coeff_derivative, coeff_derivative] at h_coeff
    simp only [Nat.add_one_sub_one, ← h_coeff]
    push_cast
    ring
  have h_unit : ‖((p + 1 : ℕ) : ℂ_[p])‖ = 1 :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)).norm_natCast_eq_one ℂ_[p]
  calc ‖coeff (p + 1) (C.exponentSeries ϖ)‖
    _ = ‖p * coeff (p + 1) C.negLogTheta * ((p + 1 : ℕ) : ℂ_[p])‖ := by
      rw [h_exponent, norm_neg, norm_mul _ ((p + 1 : ℕ) : ℂ_[p]), h_unit, mul_one]
    _ = 1 := by rw [← h_deriv, C.norm_coeff_taylorVia_translatedX_eq_one h_inert]

lemma isUnit_of_piPrimeInt_dvd_sub {a b : valRingCp p} (ha : IsUnit a)
    (h_dvd : piPrimeInt d ∣ a - b) : IsUnit b := by
  have h_local : IsLocalHom (reducePiPrime (p := p) d) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← isUnit_map_iff (reducePiPrime d), ← reducePiPrime_eq_iff.2 h_dvd]
  exact ha.map _

end Reduction

open WithPiTopology

variable {p : ℕ} [Fact p.Prime]

/-- For any set `S` of exponents and any coefficients `λ_{e j}` in the valuation ring of `ℂ_p`, the
family `λ_{e j} (X ^ p ^ e X) ^ p ^ j` over `e ∈ S` and `j ∈ ℕ` is summable in the topology of
coefficientwise convergence. -/
lemma summable_smul_X_pow_mul_X_pow (S : Set ℕ) (l : ℕ → ℕ → valRingCp p) :
    Summable fun x : S × ℕ ↦
      l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : (valRingCp p)⟦X⟧) ^ p ^ x.2 := by
  have h_order (e : ℕ) :
      ((p ^ e + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (X ^ p ^ e * X : (valRingCp p)⟦X⟧) := by
    rw [← pow_succ]
    exact MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero _ constantCoeff_X
  exact summable_smul_pow_pow (Fact.out : p.Prime).one_lt h_order S l

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) [PadicPlace p]

open scoped Classical in
/-- The exponent modulo `π_p` at an inert prime. Let `p` be inert in `ℚ(√-d)`, that is,
`chiK d p = (p / d) = -1`, so that `π_p = piPrimeInt d` is `p`, `q_p = primeNorm d p` is `p²` and
`ρ_p = varpiValuation d p` is `1 / (p² - 1)`. Let `‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with
`Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by
the inclusion `seriesToCp`, and `Ξ ≡ ∑_{e odd} ∑_j λ (z ^ p ^ e z) ^ p ^ j` modulo `π_p` for a unit
`λ` of `𝒪`. -/
lemma CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (h_inert : chiK d p = -1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣
        Ξ - ∑' x : {e : ℕ | Odd e} × ℕ, l • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      IsUnit l := by
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one (d := d) (by simp [h_inert])
  obtain ⟨Ξ, l, hΞ, hΞ_congr⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • Y ^ (p + 1) :=
    C.exists_seriesToCp_eq_exponentSeries_of_inert h_inert hϖ hTY
  set P : (valRingCp p)⟦X⟧ := primePowerSeries (valRingCp p) p {i : ℕ | Odd i} *
    primePowerSeries (valRingCp p) p {i : ℕ | Even i}
  have hY_pow_congr : PowerSeries.C (piPrimeInt d) ∣ Y ^ (p + 1) - P :=
    C_dvd_pow_sub_primePowerSeries_odd_mul_even hY (by rw [primeNorm, ite_eq_left h_inert])
  have h_dvd : PowerSeries.C (piPrimeInt d) ∣ Ξ - l • P :=
    dvd_sub_smul_of_dvd_sub hΞ_congr hY_pow_congr
  refine ⟨Ξ, l, hΞ, ?_, ?_⟩
  · rwa [(hasSum_primePowerSeries_odd_mul_even hp_ne_two l).tsum_eq]
  · -- The number `λ` is congruent to the coefficient of `z ^ (p + 1)` in `Ξ`.
    have h_coeff : coeff (p + 1) P = 1 := by
      simpa using coeff_primePowerSeries_odd_mul_even (R := valRingCp p) hp_ne_two odd_one 0
    have h_unit : IsUnit (coeff (p + 1) Ξ) := by
      rw [isUnit_integer_iff_norm_eq_one, ← coeff_seriesToCp, hΞ]
      exact C.norm_coeff_exponentSeries_eq_one h_inert (ne_zero_of_norm_eq_rpow hϖ)
    refine isUnit_of_piPrimeInt_dvd_sub (d := d) h_unit ?_
    simpa only [map_sub, coeff_smul, h_coeff, smul_eq_mul, mul_one]
      using C_dvd_iff_dvd_coeff.1 h_dvd (p + 1)

open scoped Classical in
/-- The exponent modulo `π_p` at the ramified prime. Let `p = d`, so that `π_p = piPrimeInt d` is
`√-d`, `q_p = primeNorm d p` is `p` and `ρ_p = varpiValuation d p` is `1 / (2 p - 2)`. Let
`‖ϖ‖ = p ^ (-ρ_p)` and `T(ϖ z) = ϖ Y` with `Y ∈ 𝒪[[z]]` and `Y ≡ ∑_j z ^ q_p ^ j` modulo `π_p`, and
let `half` be the inverse of `2` in `𝒪`. Then `Ξ₁` comes from a series `Ξ ∈ 𝒪[[z]]` by the inclusion
`seriesToCp`, and there is `λ ∈ 𝒪` with `Ξ ≡ ∑_e ∑_j λ_{e j} (z ^ p ^ e z) ^ p ^ j` modulo `π_p`,
where `λ_{0 0} = λ / 2`, `λ_{0 j} = λ` for `j ≥ 1`, and `λ_{e j} = 2 λ` for `e ≥ 1`. -/
lemma CMLattice.exists_exponentSeries_tsum_of_ramified {ϖ : ℂ_[p]} {Y : (valRingCp p)⟦X⟧}
    (hd : p = d) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hTY : rescale ϖ C.formalParam = ϖ • seriesToCp Y)
    (hY : ∀ n : ℕ, piPrimeInt d ∣ coeff n Y - if ∃ j : ℕ, n = primeNorm d p ^ j then 1 else 0)
    {half : valRingCp p} (h_half : 2 * half = 1) :
    ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 := by
  have h_chi : chiK d p = 0 := chiK_eq_zero_of_ramified hd
  have hp : chiK d p ≠ 1 := by simp [h_chi]
  have hq : primeNorm d p = p := by simp [primeNorm, h_chi]
  have hp_ne_two : p ≠ 2 := ne_two_of_chiK_ne_one hp
  set P : (valRingCp p)⟦X⟧ := primePowerSeries (valRingCp p) p Set.univ
  have hY_sq_congr : PowerSeries.C (piPrimeInt d) ∣ Y ^ 2 - P ^ 2 :=
    C_dvd_sq_sub_primePowerSeries_univ_sq hY hq
  have h_coeff : coeff 2 (P ^ 2) = 1 := by
    simpa using coeff_primePowerSeries_univ_sq (R := valRingCp p) hp_ne_two 0 0
  have hY_two : piPrimeInt d ∣ 1 - coeff 2 (Y ^ 2) := by
    rw [dvd_sub_comm, ← h_coeff, ← map_sub]
    exact C_dvd_iff_dvd_coeff.1 hY_sq_congr 2
  obtain ⟨Ξ, l, hΞ, hΞ_congr⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
      seriesToCp Ξ = C.exponentSeries ϖ ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - l • (Y ^ 2 - half • X ^ 2) :=
    C.exists_seriesToCp_eq_exponentSeries_of_ramified hd hϖ hTY hY_two h_half
  refine ⟨Ξ, l, hΞ, ?_⟩
  rw [(hasSum_primePowerSeries_univ_sq_sub hp_ne_two h_half l).tsum_eq]
  exact dvd_sub_smul_of_dvd_sub hΞ_congr (by rwa [sub_sub_sub_cancel_right])

/-- Let `d ≡ 7` mod `8` be a prime, `C` a lattice with complex multiplication by the ring of
integers of `ℚ(√-d)`, and `p` a prime that does not split there. There are `ϖ ∈ ℂ_p` with
`‖ϖ‖ = p ^ (-ρ_p)` (where `‖p‖ = p⁻¹`), series `Ξ`, `W` over the ring `𝒪 = valRingCp p` of integers
of `ℂ_p` with `Ξ(0) = 0`, and numbers `λ_{e j} ∈ 𝒪` such that `θ(ϖ z) = W exp (c_ϖ Ξ)` and
`Ξ ≡ ∑_e ∑_j λ_{e j} (z ^ p ^ e z) ^ p ^ j` modulo `π_p`. Here `θ` is the Taylor series of the theta
function of `C`, read in `ℂ_p` by the embedding `ιₚ` that `PadicPlace p` fixes,
`c_ϖ = ϖ ^ (p + 1) / p`, `exp a` is written `expSubst a`, and `e` runs over
`I_p° = partnerExponents d p`: the odd numbers, or all if `p = d`. If `p` is inert, the `λ_{e 0}`
with `e` odd are units. -/
theorem CMLattice.exists_exponent_tsum (hp : chiK d p ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (Ξ W : (valRingCp p)⟦X⟧) (l : ℕ → ℕ → valRingCp p),
      ‖ϖ‖ = p ^ (-varpiValuation d p) ∧
      constantCoeff Ξ = 0 ∧
      rescale ϖ (taylorVia ιₚ C.θ) = seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp Ξ) ∧
      PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : partnerExponents d p × ℕ,
        l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
      (chiK d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) := by
  -- Scale by `ϖ` so that `Y = T(ϖ z) / ϖ` is integral, and split `exp (c_ϖ Ξ₁)` off `θ(ϖ z)`.
  obtain ⟨ϖ, Y, hϖ, hTY, -, hY⟩ := C.exists_scaled_formalParam (p := p)
  obtain ⟨W, hW⟩ : ∃ W : (valRingCp p)⟦X⟧, rescale ϖ (taylorVia ιₚ C.θ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • C.exponentSeries ϖ) :=
    C.exists_rescale_theta_eq_mul_expSubst (ne_zero_of_norm_eq_rpow hϖ) hϖ.le
  have h_zero {Ξ : (valRingCp p)⟦X⟧} (hΞ : seriesToCp Ξ = C.exponentSeries ϖ) :
      constantCoeff Ξ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← ZeroMemClass.coe_eq_zero, ← coeff_seriesToCp, hΞ,
      C.coeff_exponentSeries_eq_zero_of_lt hp (leastFlatDegree_pos d p)]
  rcases ramified_or_inert hp with ⟨hd, -⟩ | ⟨-, h_inert, -⟩
  · -- Take `λ_{0 0} = λ / 2`, `λ_{0 j} = λ` for `j ≥ 1`, and `λ_{e j} = 2 λ` for `e ≥ 1`.
    have h_all : partnerExponents d p = Set.univ := by simp [partnerExponents, hd]
    have h_not_inert : chiK d p ≠ -1 := by simp [chiK_eq_zero_of_ramified hd]
    have h_coprime : p.Coprime 2 :=
      (Nat.coprime_primes Fact.out Nat.prime_two).2 (ne_two_of_chiK_ne_one hp)
    have h_two : IsUnit ((2 : ℕ) : valRingCp p) :=
      isUnit_integer_iff_norm_eq_one.2 (h_coprime.norm_natCast_eq_one ℂ_[p])
    obtain ⟨half, h_half⟩ : ∃ half : valRingCp p, 2 * half = 1 := h_two.exists_right_inv
    obtain ⟨Ξ, l, hΞ, h_dvd⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
        seriesToCp Ξ = C.exponentSeries ϖ ∧
        PowerSeries.C (piPrimeInt d) ∣ Ξ - ∑' x : ↥(Set.univ : Set ℕ) × ℕ,
          (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
            (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 :=
      C.exists_exponentSeries_tsum_of_ramified hd hϖ hTY hY h_half
    let coef (e j : ℕ) : valRingCp p := if e = 0 then if j = 0 then l * half else l else 2 * l
    rw [← hΞ] at hW
    refine ⟨ϖ, Ξ, W, coef, hϖ, h_zero hΞ, hW, ?_, fun h_inert ↦ absurd h_inert h_not_inert⟩
    rwa [h_all]
  · -- Take `λ_{e j} = λ`.
    obtain ⟨Ξ, l, hΞ, h_dvd, h_unit⟩ : ∃ (Ξ : (valRingCp p)⟦X⟧) (l : valRingCp p),
        seriesToCp Ξ = C.exponentSeries ϖ ∧
        PowerSeries.C (piPrimeInt d) ∣
          Ξ - ∑' x : {e : ℕ | Odd e} × ℕ, l • (X ^ p ^ (x.1 : ℕ) * X) ^ p ^ x.2 ∧
        IsUnit l :=
      C.exists_eq_exponentSeries_dvd_sub_tsum_of_inert h_inert hϖ hTY hY
    rw [← hΞ] at hW
    refine ⟨ϖ, Ξ, W, fun _ _ ↦ l, hϖ, h_zero hΞ, hW, ?_, fun _ _ _ ↦ h_unit⟩
    rwa [partnerExponents_of_inert h_inert]

end New

end GrhPort5

-- New.Derivatives.FormalGroup.Resolution
section GrhPort6

/-!
# Resolutions of the identity and power series in the compositions `y(μ_i z)`

This file is about families of vectors `u j` in `Eⁿ`, taken `m j` times, with
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by `InfinitePlace E × n`, where `u j`
is read as such a vector through the CM type, and about power series composed with linear forms
`μ_i z`: products of the series `θ(μ_i z)`, for the theta function `θ` of a lattice `C`, and
integral series in the `y(μ_i z)`, for the parameter `y` of the elliptic curve of `C`.

The following imported notions occur in the statements.

* `Φ w` is the complex embedding of the CM type at the infinite place `w` of `E`.
* `ιₚ` is a fixed embedding of `ℂ` into `ℂ_p`, and `valRingCp p` is the closed unit ball of `ℂ_p`.
* `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the series
  `y(μ_i z)`, where `y` is the Taylor series of the parameter `C.translatedY` of the curve.

## Main definitions and results

* `New.dagger`: the coefficients of the linear form `y† z` of a vector `y` in `Eⁿ`;
  `New.daggerForms`: the same for a family of vectors, read in `ℂ_p`.
* `New.IsResolution`: families of vectors `u j`, taken `m j` times, with
  `z = ∑ m j (u j† z) u j` (Parseval frames).
* `New.IsIntegralAbove`: elements of `E` that are integral at all places above `p`; they are
  quotients of elements of `𝓞 E` by natural numbers prime to `p`
  (`New.IsIntegralAbove.exists_mul_eq`).
* `New.CMLattice.thetaProd`: the product of copies of `θ` along linear forms.
* `New.CMLattice.rescale_thetaProd`, `New.CMLattice.rescale_mem_multiSeriesRing`: scaling the
  variables scales the linear forms in a product of copies of `θ` and in an integral series in
  copies of the parameter.
* `New.CMLattice.pderiv_mem_multiSeriesRing`: for integral linear forms, partial derivatives
  preserve the ring of such series.

## Relation to the literature

A resolution of the identity is a Parseval frame.
-/

/-! ## Resolutions of the identity, integrality above a prime, and products of theta series -/

section Resolution

open NumberField ComplexConjugate IsDedekindDomain

namespace New
variable {E n J : Type} [DecidableEq n] [Field E] [CMType E] [Fintype J]

/-- The coefficient at the coordinate `x = (w, c)` of the linear form
`y† z = ∑ conj (Φ w (y c)) z (w, c)`, where `Φ w` is the embedding of the CM type at the infinite
place `w` and the sum is over all pairs `(w, c)`. -/
def dagger (y : n → E) (x : InfinitePlace E × n) : ℂ := conj (Φ x.1 (y x.2))

/-- The vectors `u j` of `Eⁿ`, taken `m j` times, are a resolution of the identity:
`z = ∑ m j (u j† z) u j` for all complex vectors `z` indexed by the pairs `(w, c)`, written in
coordinates. Here `u j` is read as the vector with coordinates `Φ w (u j c)`, where `Φ w` is the
embedding of the CM type at the infinite place `w`, and `dagger (u j)` gives the coefficients of
the linear form `u j† z`. -/
def IsResolution (u : J → n → E) (m : J → ℕ) : Prop :=
  ∀ x y : InfinitePlace E × n,
    ∑ j : J, m j * (Φ x.1 (u j x.2) * dagger (u j) y) = if x = y then 1 else 0

/-- Parseval's identity. If `∑ m_j u_j u_j† = 1` (`IsResolution u m`), then
`∑ m_j conj (u_j† z') (u_j† z) = ∑ conj z'_x z_x` for all complex vectors `z` and `z'`. -/
lemma IsResolution.sum_conj_mul [Fintype n] {u : J → n → E} {m : J → ℕ}
    (hu : IsResolution u m) (z z' : InfinitePlace E × n → ℂ) :
    ∑ j : J, m j * (conj (∑ x : InfinitePlace E × n, dagger (u j) x * z' x) *
        ∑ y : InfinitePlace E × n, dagger (u j) y * z y) =
      ∑ x : InfinitePlace E × n, conj (z' x) * z x := by
  calc ∑ j, m j * (conj (∑ x, dagger (u j) x * z' x) * ∑ y, dagger (u j) y * z y)
      = ∑ j, ∑ x, ∑ y, m j * (Φ x.1 (u j x.2) * dagger (u j) y) * (conj (z' x) * z y) := by
        simp only [map_sum, map_mul, dagger, Complex.conj_conj, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        congr! 3
        ring
    _ = ∑ x, ∑ y, ∑ j, m j * (Φ x.1 (u j x.2) * dagger (u j) y) * (conj (z' x) * z y) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    _ = ∑ x, conj (z' x) * z x := by simp [← Finset.sum_mul, hu _ _]

/-- The element `y` of the number field `E` is integral at all places above `p`. A finite place
`w : FinPlace E` is a nonzero prime of `𝓞 E` (a point of `HeightOneSpectrum (𝓞 E)`), `w.asIdeal` is
its underlying ideal and `w.valuation E` is its adic valuation on `E`. -/
def IsIntegralAbove (p : ℕ) (y : E) : Prop :=
  ∀ w : FinPlace E, ↑p ∈ w.asIdeal → w.valuation E y ≤ 1

variable {p : ℕ} [Fact p.Prime]

/-- Let `E` be a CM number field with a CM type (`CMType E`) and `p` a prime number. An element `y`
of `E` that is integral at all primes of `𝓞 E` above `p` is the quotient of an integer `α` of `E`
by a natural number `N` prime to `p`. -/
lemma IsIntegralAbove.exists_mul_eq {p : ℕ} [Fact p.Prime] {y : E} (hy : IsIntegralAbove p y) :
    ∃ (N : ℕ) (α : 𝓞 E), p.Coprime N ∧ (N : E) * y = (α : E) := by
  have hp : p.Prime := Fact.out
  -- Write a denominator of `y` as `p ^ k * N` with `N` prime to `p`.
  obtain ⟨D, β, hD, hβ⟩ : ∃ (D : ℕ) (β : 𝓞 E), D ≠ 0 ∧ D • y = (β : E) :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
      (Algebra.IsAlgebraic.isAlgebraic y)).exists_nsmul_eq (𝓞 E)
  obtain ⟨k, N, hN, rfl⟩ : ∃ k N : ℕ, ¬p ∣ N ∧ D = p ^ k * N :=
    Nat.exists_eq_pow_mul_and_not_dvd hD p hp.ne_one
  have h_mul_denom (w : FinPlace E) : w.valuation E ((p : E) ^ k * (N * y)) ≤ 1 := by
    rw [← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← nsmul_eq_mul, hβ]
    exact w.valuation_le_one β
  -- `N y` is integral above `p` because `y` is, and elsewhere because `p ^ k N y` is and `p` is a
  -- unit there.
  have h_val (w : FinPlace E) : w.valuation E (N * y) ≤ 1 := by
    by_cases hw : ↑p ∈ w.asIdeal
    · simpa only [map_mul] using
        mul_le_one' (by simpa using w.valuation_le_one (N : 𝓞 E)) (hy w hw)
    · have h_unit : w.valuation E (p : E) = 1 := (w.valuation_eq_one_iff_notMem (K := E)).2 hw
      simpa only [map_mul, map_pow, h_unit, one_pow, one_mul] using h_mul_denom w
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 E, (α : E) = N * y :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one E (N * y : E) h_val
  exact ⟨N, α, hp.coprime_iff_not_dvd.2 hN, hα.symm⟩

/-- An element integral above `p` is integral under every embedding into `ℂ_p`. -/
lemma IsIntegralAbove.norm_le_one {y : E} (hy : IsIntegralAbove p y) (σ : E →+* ℂ_[p]) :
    ‖σ y‖ ≤ 1 :=
  (isEquiv_placeOfEmb σ).le_one_iff_le_one.2 (hy _ (natCast_mem_placeOfEmb σ))

/-- If `y` is integral above `p`, then the complex conjugate of its image under any complex
embedding `τ` has norm at most one in `ℂ_p`, read there by `ιₚ`. -/
lemma IsIntegralAbove.norm_conj_le_one [PadicPlace p] {y : E} (hy : IsIntegralAbove p y)
    (τ : E →+* ℂ) : ‖ιₚ (conj (τ y))‖ ≤ 1 :=
  hy.norm_le_one (ιₚ.comp ((starRingEnd ℂ).comp τ))

/-- The coefficients of the linear forms `u_j† z` of a family of vectors, read in `ℂ_p` by `ιₚ`. -/
noncomputable def daggerForms [PadicPlace p] (u : J → n → E) (j : J) (x : InfinitePlace E × n) :
    ℂ_[p] :=
  ιₚ (dagger (u j) x)

/-- Let `∑ m_j u_j u_j† = 1` (`IsResolution u m`), where `u j` in `Eⁿ` is read as the complex vector
with coordinates `Φ w (u j c)`, and fix `x = (w, c)`. Suppose the integral elements `ν j` of `ℂ_p`
are the images of `Φ w (u j c)` under the embedding `ιₚ` of `ℂ`, and the integral vectors `μ j` are
the coefficients `daggerForms u j` of the forms `u_j† z`, read in `ℂ_p` by `ιₚ`. Then
`∑ m_j ν_j (μ_j z) = z_x` as power series over the valuation ring `valRingCp p` of `ℂ_p`. -/
lemma IsResolution.sum_smul_linearSeries [PadicPlace p] [Fintype n] {u : J → n → E} {m : J → ℕ}
    (hu : IsResolution u m) (x : InfinitePlace E × n) {ν : J → valRingCp p}
    {μ : J → InfinitePlace E × n → valRingCp p}
    (hν : ∀ j : J, (ν j : ℂ_[p]) = ιₚ (Φ x.1 (u j x.2)))
    (hμ : ∀ (j : J) (y : InfinitePlace E × n), (μ j y : ℂ_[p]) = daggerForms u j y) :
    ∑ j : J, (m j * ν j) • linearSeries (μ j) = MvPowerSeries.X x := by
  have h_entry (y : InfinitePlace E × n) : ∑ j, m j * ν j * μ j y = if x = y then 1 else 0 := by
    ext
    simpa [hν, hμ, daggerForms, mul_assoc, apply_ite] using congrArg ιₚ (hu x y)
  simp [linearSeries, Finset.smul_sum, smul_smul, Finset.sum_comm (γ := J), ← Finset.sum_smul,
    h_entry]

/-- The product `∏ θ(μ_j z) ^ m j` of copies of the theta function `C.θ` along linear forms `μ_j`,
as a power series with coefficients in `ℂ_p`. Here `C` is a lattice in `ℂ` with a point `t` of
order two, stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`; `C.θ` is the twisted
translate by `t` of its sigma function, normalized by `θ(0) = 1`; `taylorVia ιₚ f` is the Taylor
series of `f` at `0`, its coefficients read in `ℂ_p` by the embedding `ιₚ` of `ℂ`; and
`linearSeries (μ j)` is the linear form `μ_j z = ∑ μ j x * z x`. -/
noncomputable def CMLattice.thetaProd [PadicPlace p] {d : ℕ} (C : CMLattice d) {X : Type}
    [Fintype X] (μ : J → X → ℂ_[p]) (m : J → ℕ) : MvPowerSeries X ℂ_[p] :=
  ∏ j : J, (taylorVia ιₚ C.θ).subst (linearSeries (μ j)) ^ m j

end New

end Resolution

/-! ## Scaling and derivatives of series composed with linear forms -/

section ThetaRing

open MvPowerSeries

namespace New

section LinearForms
variable {R X : Type} [CommRing R]

/-- Scaling every variable by `a` in the power series `g.subst (linearSeries c)`, i.e. `g` evaluated
at the linear form `∑ c_i z_i`, gives `g.subst (linearSeries (a • c))`. -/
lemma rescale_subst_linearSeries_eq_subst_smul [Fintype X] (a : R) (c : X → R) (g : PowerSeries R) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = g.subst (linearSeries (a • c)) := by
  rw [rescale_subst_linearSeries_eq_mul]
  rfl

/-- Applying a ring homomorphism `φ` to the coefficients turns a scaling of the variables by `a`
into a scaling by `φ a`. -/
lemma map_rescale {S : Type} [CommRing S] (φ : R →+* S) (a : R) (F : MvPowerSeries X R) :
    map φ (rescale (fun _ : X ↦ a) F) = rescale (fun _ : X ↦ φ a) (map φ F) := by
  ext α
  simp [Finsupp.prod]

end LinearForms

/-- Multiplying the scale `b` of the series `V.jetSeries b f` by `a` scales its variables by `a`.
The coefficient of `z ^ α` in `V.jetSeries b f` is `b ^ |α| / α!` times the theta functional of
`v ⊗ f`, where `v` is the Fock vector of `z ^ α`. -/
lemma Space.jetSeries_mul_eq_rescale {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) (a b : ℂ) (f : 𝒮 V) :
    V.jetSeries (a * b) f =
      rescale (fun _ : NumberField.InfinitePlace E × n ↦ a) (V.jetSeries b f) := by
  ext α
  rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  simp only [coeff_apply, jetSeries_apply]
  ring

namespace CMLattice

/-- Scaling all variables of the product by `a` multiplies each linear form `μ_i` by `a`. -/
lemma rescale_thetaProd {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I X : Type} [Fintype I] [Fintype X] (a : ℂ_[p]) (μ : I → X → ℂ_[p]) (m : I → ℕ) :
    rescale (fun _ : X ↦ a) (C.thetaProd μ m) = C.thetaProd (a • μ) m := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X]

/-- Let `d` be any natural number and `C` a lattice in `ℂ` that is stable under the ring of integers
of `ℚ(√-d)`, with a point `t` of order two. Let `y` be the Taylor series at `0`, read in `ℂ_p`, of
the function `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁ ^ 2 = 12 ℘(t)`,
so that `C.multiSeriesRing μ` is the ring of power series with integral coefficients in the
`y(μ_i z)`. If `H(z)` is such a series in the `y(μ_i z)`, then `H(a z)` is such a series in the
`y((a μ_i) z)`. -/
lemma rescale_mem_multiSeriesRing {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]} (a : ℂ_[p])
    (hH : H ∈ C.multiSeriesRing μ) :
    rescale (fun _ : X ↦ a) H ∈ C.multiSeriesRing (a • μ) := by
  -- Write `H` as `G(y(μ_i z))`; then `H(a z)` is `G(y((a μ_i) z))`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  refine C.mem_multiSeriesRing_iff.2 ⟨G, ?_⟩
  have h_rescale (i : I) : rescale (fun _ : X ↦ a)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
        (taylorVia ιₚ C.translatedY).subst (linearSeries ((a • μ) i)) := by
    rw [rescale_subst_linearSeries_eq_subst_smul, Pi.smul_apply]
  rw [rescale_eq_subst, subst_comp_subst_apply (C.hasSubst_translatedY_subst μ) (.smul_X _)]
  simp only [← rescale_eq_subst, h_rescale]

/-- For linear forms `μ_i` with coefficients of norm at most one, partial derivatives preserve the
ring `C.multiSeriesRing μ` of power series with integral coefficients in the `y(μ_i z)`. Here `d`
is a prime congruent to `7` modulo `8`, the lattice `C` is stable under the ring of integers of
`ℚ(√-d)`, and `y` is the Taylor series of the parameter `C.translatedY` of its elliptic curve. -/
lemma pderiv_mem_multiSeriesRing [PrimeSevenModEight d]
    {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}
    (hμ : ∀ (i : I) (x : X), ‖μ i x‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) (x : X) :
    pderiv x H ∈ C.multiSeriesRing μ := by
  -- Write `H` as `G(y(μ_i z))` for an integral series `G`. By the chain rule it is enough to
  -- treat the derivatives of `G` and of each `y(μ_i z)`.
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  rw [pderiv_subst (C.hasSubst_translatedY_subst μ)]
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · exact C.mem_multiSeriesRing_iff.2 ⟨pderiv i G, by rw [map_pderiv]⟩
  · -- The derivative of `y` lies in the ring `C.integralSeriesRing` of integral series in `y`.
    rw [pderiv_subst_linearSeries]
    exact C.smul_mem_multiSeriesRing (hμ i x) (subst_mem_multiSeriesRing μ
      (C.derivative_mem_integralSeriesRing C.isSeriesGenerator_translatedY.generator_mem) i)

end CMLattice

end New

end ThetaRing

end GrhPort6

-- New.Derivatives.FormalGroup.ThetaProducts
section GrhPort7

/-!
# The normal form of theta products at non-split primes

The file treats products of theta functions at a prime `p` that is not split in `K = ℚ(√-d)`. Here
`θ` is the theta function of the CM curve, `y` the parameter `C.translatedY` of the curve, composed
with the forms `u† z`, and `E` is `K` with a root of unity adjoined.

The vectors `u` of `Eⁿ` form a resolution of the identity and are integral above `p`. The partner of
an infinite place `τ` of `E` is `-p ^ e τ`, and `Γ_e` is the coupling of the places with their
partners. Congruences modulo `π_p` between powers at a place and conjugation at its partner lead to
a normal form for `∏ θ(u_j† z) ^ m j` times an integral series in the `y(u† z)`.

## Main definitions and results

* `New.Parameters.norm_pow_sub_conj_partner_le`: for `e` in `I_p°`, modulo `π_p`, the `p ^ e`-th
  power at a place `τ` is complex conjugation at its partner `-p ^ e τ`.
* `New.Parameters.piPrimeInt_dvd_sum_linearSeries_sub_coupling`: at a non-split `p`, for a
  resolution of the identity by vectors `u` integral above `p`, the sum
  `∑ m j * (u_j† z) ^ p ^ e * (u_j† z)` is the coupling `Γ_e` modulo `π_p` for `e` in `I_p°`.
* `New.Parameters.exists_hasNormalForm`: at a non-split prime `p`, for a resolution of the identity
  by vectors `u` integral above `p`, the product `∏ θ(u_j† z) ^ m j` times an integral series in the
  `y(u† z)` has the normal form.

Notions from other files:
* `New.piPrime`, `New.piPrimeInt`: the number `π_p`, which is `√-d` if `p = d` and `p` otherwise, in
  `ℂ` and in the valuation ring (through the embedding `ιₚ : ℂ → ℂ_p`).
* `New.chiK`, `New.partnerExponents`: the character `χ_K`, with `χ_K(p) ≠ 1` at non-split `p`, and
  the set `I_p°` of exponents `e`: the odd ones if `p` is inert, all if `p = d`, none if `p` splits.
* `New.IsResolution`: the vectors `u` with multiplicities `m` satisfy `z = ∑ m j (u_j† z) u_j`,
  where `u† z = ∑ conj (τ(u_c)) z_(τ,c)`.
* `New.coupling`, `New.HasNormalForm`: `Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` with `τ'` the partner
  of `τ`, and `F(ϖ z) = W exp (c_ϖ ∑ λ_{e j} Γ_e ^ p ^ j)` with `W` integral.
-/

/-! ## Substitution of a linear form -/

section LinearForm

open Finset MvPowerSeries Nat Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jet ℂ_[p] (monomial D 1) (g.subst (linearSeries c)) =
      jet ℂ_[p] (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field,
    -subst_rescale_eq_subst_smul]

end New

end LinearForm

/-!
## Partners of places and couplings

The congruence for powers at partners compares two ring maps on generators of `𝓞 E`. It turns the
identity `∑ m_j τ(u_{j,c}) (u_j† z) = z_(τ,c)` into the congruence for the coupling.
-/

section Partner

open MvPowerSeries ComplexConjugate NumberField Finset

namespace New

/-- An element of the valuation ring of `ℂ_p` is divisible by `π_p` (`√-d` if `p = d`, else `p`)
exactly when its norm is at most that of `π_p`. -/
lemma piPrimeInt_dvd_iff {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    {x : valRingCp p} : piPrimeInt d ∣ x ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime d p)‖ :=
  dvd_iff_norm_le

namespace Parameters

/-- The partner `-p ^ e τ` of an infinite place `τ` of `E`. Here `P` fixes the prime `d` and the
modulus `q₀`, and `E = P.E s` is `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined,
`s` being the level in the tower of these fields. The infinite places `P.Φ s` of `E` form the group
`Gal(E/K) = (ℤ/q₁)ˣ`, and the partner is the product of `τ` with `P.placeOfInt s (-p ^ e)`, the
place of the class of `-p ^ e` modulo `q₁` (the identity if this class is not a unit). -/
noncomputable def partner (P : Parameters) (s p e : ℕ) (τ : P.Φ s) : P.Φ s :=
  P.placeOfInt s (-p ^ e) * τ

/-- Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation
`ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if
`p = d`. Then `c_ϖ π_p` has valuation `1 / (p - 1)`, where `c_ϖ = ϖ ^ (p + 1) / p` and `π_p` is
`√-d` if `p = d` and `p` otherwise. -/
lemma norm_pow_succ_div_mul_piPrimeInt (P : Parameters) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : chiK P.d p ≠ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p)) :
    ‖ϖ ^ (p + 1) / p * (piPrimeInt P.d : valRingCp p)‖ = p ^ (-(1 / (p - 1)) : ℝ) := by
  -- The valuations of `ϖ ^ (p + 1)`, `1 / p` and `π_p` add up to `1 / (p - 1)`.
  have hp_gt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_exponent :
      -varpiValuation P.d p * (p + 1) + 1 + -piPrimeValuation P.d p = -(1 / (p - 1)) := by
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
    obtain ⟨rfl, -⟩ | ⟨h_ne, h_split | h_inert⟩ := chiK_cases P.d p
    · grind [varpiValuation_self, piPrimeValuation_self]
    · exact absurd h_split hp
    · have hp_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      rw [varpiValuation_of_inert h_inert, piPrimeValuation_of_ne h_ne]
      field
  rw [norm_mul, norm_div, norm_pow, hϖ, norm_p_eq_inv, norm_piPrimeInt, ← h_exponent,
    Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one, div_inv_eq_mul,
    ← Real.rpow_mul_natCast (by positivity), Nat.cast_add, Nat.cast_one]

/-- Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s`
adjoined, `s` being the level in the tower of these fields. Let `e` be in
`I_p° = partnerExponents P.d p`. Let `τ : P.Φ s` be an infinite place of `E`, and
`τ' = -p ^ e τ = P.partner s p e τ` its partner: the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. Then `τ(α) ^ p ^ e ≡ conj (τ'(α))` modulo `π_p` for `α` in
`𝓞 E`. -/
lemma norm_pow_sub_conj_partner_le {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {e : ℕ}
    (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  classical
  -- Both sides are ring maps to `𝒪 / π_p`. By `forall_map_galOfPlaceInt_eq_pow_iff` it suffices
  -- that they agree at the root of unity, which holds by the choice of the partner, and at `√-d`.
  let toValRing : 𝓞 (P.E s) →+* valRingCp p :=
    ((ιₚ.comp (Φ τ)).comp (algebraMap (𝓞 (P.E s)) (P.E s))).codRestrict (valRingCp p)
      fun x ↦ (norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) x :)
  have h_coe (x : 𝓞 (P.E s)) : (toValRing x : ℂ_[p]) = ιₚ (Φ τ x) := rfl
  let modPiPrime : valRingCp p →+* valRingCp p ⧸ Ideal.span {piPrimeInt P.d} := reducePiPrime P.d
  have h_mod_eq_zero (x : valRingCp p) :
      modPiPrime x = 0 ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
    rw [Ideal.Quotient.eq_zero_iff_dvd, piPrimeInt_dvd_iff]
  have h_sqrt :
      (chiK P.d p : valRingCp p ⧸ Ideal.span {piPrimeInt P.d}) ^ e * (-1 : ℤ) *
        modPiPrime (toValRing (P.sqrtNegDInE s)) = modPiPrime (toValRing (P.sqrtNegDInE s)) := by
    obtain h_eq | ⟨h_inert, h_odd⟩ := mem_partnerExponents.1 he
    · -- For `p = d` the image of `√-d` is `π_p`; for inert `p` the symbol is `-1` and `e` is odd.
      have h_zero : modPiPrime (toValRing (P.sqrtNegDInE s)) = 0 := by
        rw [h_mod_eq_zero, h_coe, coe_sqrtNegDInE, phi_algebraMap, QuadField.sqrtNegD_coe, piPrime,
          ite_eq_left h_eq]
      rw [h_zero, mul_zero]
    · simp [h_inert, h_odd.neg_one_pow]
  have h_frob : modPiPrime (toValRing (galOfPlaceInt (P.placeOfInt s (-p ^ e)) (star α))) =
      modPiPrime (toValRing α) ^ p ^ e := by
    have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
      chiK_ne_one_of_mem_partnerExponents he (P.chiK_eq_one_of_dvd Fact.out h_dvd)
    simpa using (forall_map_galOfPlaceInt_eq_pow_iff hp_not_dvd (modPiPrime.comp toValRing) e
      (.inr ⟨rfl, rfl⟩ : IsIdOrConjWithSign (starRingAut (R := 𝓞 (P.E s))) (-1))).2
      ⟨by rw [neg_one_mul], h_sqrt⟩ (star α)
  have h_partner : (toValRing (galOfPlaceInt (P.placeOfInt s (-p ^ e)) (star α)) : ℂ_[p]) =
      ιₚ (conj (Φ (P.partner s p e τ) α)) := by
    rw [h_coe, coe_galOfPlaceInt, ← phi_mul, coe_star_ringOfIntegers, map_star_complex, partner,
      mul_comm τ, starRingEnd_apply]
  rw [← h_partner]
  exact (h_mod_eq_zero (toValRing α ^ p ^ e - _)).1 (by rw [map_sub, map_pow, h_frob, sub_self])

/-- Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s`
adjoined, `s` being the level in the tower of these fields. Let `e` be in
`I_p° = partnerExponents P.d p`. Let `τ : P.Φ s` be an infinite place of `E`, and
`τ' = -p ^ e τ = P.partner s p e τ` its partner: the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. Then `conj (τ(y)) ^ p ^ e ≡ τ'(y)` modulo `π_p` for `y` in
`E` integral at all primes above `p`. -/
lemma norm_conj_pow_sub_partner_le {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {e : ℕ}
    (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) {y : P.E s} (hy : IsIntegralAbove p y) :
    ‖ιₚ (conj (Φ τ y)) ^ p ^ e - ιₚ (Φ (P.partner s p e τ) y)‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  -- Write `y = α / N` with `N` prime to `p`, use the congruence for `conj α`, and cancel the unit
  -- `N ^ p ^ e ≡ N`.
  obtain ⟨N, α, hN, hα⟩ : ∃ (N : ℕ) (α : 𝓞 (P.E s)), p.Coprime N ∧ N * y = α := hy.exists_mul_eq
  let a : valRingCp p := ⟨ιₚ (conj (Φ τ y)), hy.norm_conj_le_one _⟩
  let b : valRingCp p := ⟨ιₚ (Φ (P.partner s p e τ) y), hy.norm_le_one (ιₚ.comp _)⟩
  have h_int : piPrimeInt P.d ∣ (N * a) ^ p ^ e - N * b := by
    simpa [piPrimeInt_dvd_iff, a, b, ← hα, coe_star_ringOfIntegers, map_star_complex] using
      norm_pow_sub_conj_partner_le he τ (star α)
  have h_fermat : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e - N := by
    have h_mod : (p : ℤ) ∣ (N : ℤ) ^ p ^ e - N :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [ZMod.pow_card_pow])
    have h_cast : ((p : ℤ) : valRingCp p) ∣
        ((N : ℤ) : valRingCp p) ^ p ^ e - ((N : ℤ) : valRingCp p) := by
      have h := map_dvd (Int.castRingHom (valRingCp p)) h_mod
      rwa [map_sub, map_pow] at h
    exact (piPrimeInt_dvd_natCast P.d).trans (by simpa only [Int.cast_natCast] using h_cast)
  have h_unit : IsUnit ((N : valRingCp p) ^ p ^ e) :=
    (isUnit_integer_iff_norm_eq_one.2 (hN.norm_natCast_eq_one ℂ_[p])).pow _
  have h_mul : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) := by
    have h_split : (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) =
        (N * a) ^ p ^ e - N * b - (N ^ p ^ e - N) * b := by ring
    rw [h_split]
    exact h_int.sub (h_fermat.mul_right b)
  exact (piPrimeInt_dvd_iff (x := a ^ p ^ e - b)).1 (h_unit.dvd_mul_left.1 h_mul)

/-- Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `e` in
`I_p° = partnerExponents P.d p` and `y` a vector over `E` integral above `p`. Then the `p ^ e`-th
power of the linear form `y† z = ∑ conj (τ(y_c)) z_(τ,c)` is `∑ τ'(y_c) z_(τ,c) ^ p ^ e` modulo
`π_p`; the sum runs over infinite places `τ` in `P.Φ s` and coordinates `c`.
`τ' = -p ^ e τ = P.partner s p e τ` is the product of `τ` with the class of `-p ^ e` in the group
`Gal(E/K) = (ℤ/q₁)ˣ` of places. `μ`, `ν` are the coefficients of the form and of the sum, read as
integers of `ℂ_p` through the embedding `ιₚ : ℂ → ℂ_p`. -/
lemma dvd_pow_sub_sum_partner {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {e : ℕ}
    {n : Type} [Fintype n] (he : e ∈ partnerExponents P.d p)
    {y : n → P.E s} (hy : ∀ i : n, IsIntegralAbove p (y i))
    {μ ν : P.Φ s × n → valRingCp p} (hμ : ∀ x : P.Φ s × n, (μ x : ℂ_[p]) = ιₚ (dagger y x))
    (hν : ∀ x : P.Φ s × n, (ν x : ℂ_[p]) = ιₚ (Φ (P.partner s p e x.1) (y x.2))) :
    C (piPrimeInt P.d) ∣ linearSeries μ ^ p ^ e - ∑ x : P.Φ s × n, ν x • X x ^ p ^ e := by
  have h_add : C (piPrimeInt P.d) ∣ linearSeries μ ^ p ^ e - ∑ x, (μ x • X x) ^ p ^ e :=
    dvd_sum_pow_sub_sum (mod_cast map_dvd C (piPrimeInt_dvd_natCast P.d)) _ _ e
  have h_coeff (x : P.Φ s × n) : piPrimeInt P.d ∣ μ x ^ p ^ e - ν x := by
    rw [piPrimeInt_dvd_iff, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, hμ, hν]
    exact norm_conj_pow_sub_partner_le he x.1 (hy x.2)
  rw [← sub_add_sub_cancel _ (∑ x, (μ x • X x) ^ p ^ e), ← sum_sub_distrib]
  refine h_add.add (dvd_sum fun x _ ↦ ?_)
  rw [smul_pow, ← sub_smul, smul_eq_C_mul]
  exact (map_dvd C (h_coeff x)).mul_right _

/-- For vectors `u_j` over `E = P.E s` integral above `p`, the linear forms `u_j† z`, whose
coefficient at `z_(τ,c)` is `conj (τ(u_{j,c}))` read in `ℂ_p` through the embedding `ιₚ` of `ℂ`,
have integral coefficients. -/
lemma norm_daggerForms_le_one (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n J : Type} {u : J → n → P.E s}
    (hu : ∀ (j : J) (i : n), IsIntegralAbove p (u j i)) (j : J) (x : P.Φ s × n) :
    ‖(daggerForms u j x : ℂ_[p])‖ ≤ 1 :=
  (hu j x.2).norm_conj_le_one _

/-- Let `E = P.E s` be `K = ℚ(√-d)` (`d = P.d`) with a root of unity of order `q₁ = P.q₁ s`
adjoined, `s` being the tower level, and let `e` be in `I_p° = partnerExponents P.d p`. Let the
vectors `u_j` of `Eⁿ`, integral above `p` and each taken `m_j` times, be a resolution of the
identity: `z = ∑ m_j (u_j† z) u_j`. Then `∑ m_j (u_j† z) ^ p ^ e * (u_j† z)` is the coupling
`Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` modulo `π_p`. -/
lemma piPrimeInt_dvd_sum_linearSeries_sub_coupling (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p]
    {n J : Type} [Fintype n] [Fintype J] {u : J → n → P.E s} {m : J → ℕ} [DecidableEq n]
    {e : ℕ} (he : e ∈ partnerExponents P.d p)
    (h_res : IsResolution u m) (hu : ∀ (j : J) (i : n), IsIntegralAbove p (u j i))
    {μ : J → P.Φ s × n → valRingCp p}
    (hμ : ∀ (j : J) (x : P.Φ s × n), (μ j x : ℂ_[p]) = daggerForms u j x) :
    C (piPrimeInt P.d) ∣
      ∑ j : J, m j * (linearSeries (μ j) ^ p ^ e * linearSeries (μ j)) -
        coupling (P.partner s p) e := by
  -- `ν j (τ, c)` is the coordinate `c` of `u j` at the partner of `τ`.
  let ν (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨ιₚ (Φ (P.partner s p e x.1) (u j x.2)), (hu j x.2).norm_le_one (ιₚ.comp _)⟩
  have h_pow (j : J) :
      C (piPrimeInt P.d) ∣ linearSeries (μ j) ^ p ^ e - ∑ x, ν j x • X x ^ p ^ e :=
    dvd_pow_sub_sum_partner he (hu j) (hμ j) fun _ ↦ rfl
  have h_identity (x : P.Φ s × n) :
      ∑ j, (m j * ν j x) • linearSeries (μ j) = X (P.partner s p e x.1, x.2) :=
    h_res.sum_smul_linearSeries (P.partner s p e x.1, x.2) (fun _ ↦ rfl) hμ
  have h_coupling : coupling (P.partner s p) e =
      ∑ j, (m j : MvPowerSeries (P.Φ s × n) (valRingCp p)) *
        ((∑ x, ν j x • X x ^ p ^ e) * linearSeries (μ j)) := by
    simp only [coupling, ← h_identity, mul_sum, sum_mul, smul_eq_C_mul, map_mul, map_natCast]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ by ring
  rw [h_coupling, ← sum_sub_distrib]
  refine dvd_sum fun j _ ↦ ?_
  rw [← mul_sub, ← sub_mul]
  exact ((h_pow j).mul_right _).mul_left _

end Parameters

end New

end Partner

/-!
## The normal form of products of theta functions

Each theta factor at `ϖ z` is an integral series times `exp (c_ϖ Ξ(u† z))`. Modulo `π_p` the
`p`-th power is additive, so the exponents add up to a combination of powers of the couplings.
-/

section NormalForm

open MvPowerSeries WithPiTopology

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- Let `π ∣ p`, let `Ξ` be a series in one variable congruent to
`∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`, the sum over `e ∈ S` and `j` with
`λ_{e j} = l e j`, and let `partner e` be a self-map of the set `Φ` of places, with
`Γ_e = coupling partner e = ∑ z_(τ,c) ^ p ^ e * z_(partner e τ,c)` summed over `(τ, c)` in `Φ × n`.
If series `L_i` without constant term are such that `∑ m_i L_i ^ p ^ e * L_i` is `Γ_e` modulo `π`
for `e ∈ S`, then the `Ξ(L_i)`, each taken `m_i` times, add up to
`couplingSum S partner l = ∑ λ_{e j} Γ_e ^ p ^ j` modulo `π`. -/
lemma dvd_sum_subst_sub_couplingSum {Φ n J : Type} [Fintype Φ] [Fintype n] [Fintype J]
    {S : Set ℕ} {partner : ℕ → Φ → Φ} {l : ℕ → ℕ → valRingCp p} {π : valRingCp p} (hπ : π ∣ p)
    {Ξ : PowerSeries (valRingCp p)}
    (hΞ : C π ∣ Ξ -
      ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2)
    {L : J → MvPowerSeries (Φ × n) (valRingCp p)} (hL : ∀ i : J, constantCoeff (L i) = 0)
    {m : J → ℕ} (hΓ : ∀ e ∈ S, C π ∣ ∑ i : J, m i * (L i ^ p ^ e * L i) - coupling partner e) :
    C π ∣ ∑ i : J, m i • Ξ.subst (L i) - couplingSum S partner l := by
  classical
  have h_subst (i : J) : PowerSeries.HasSubst (L i) := .of_constantCoeff_zero (hL i)
  set T : PowerSeries (valRingCp p) :=
    ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2
  have h_replace (i : J) : C π ∣ Ξ.subst (L i) - T.subst (L i) := by
    obtain ⟨G, hG⟩ : C π ∣ Ξ - T := hΞ
    exact ⟨PowerSeries.subst (L i) G, by rw [← PowerSeries.subst_sub (h_subst i), hG,
      ← smul_eq_C_mul, ← smul_eq_C_mul, PowerSeries.subst_smul (h_subst i)]⟩
  have h_sum (i : J) :
      HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (L i ^ p ^ (x.1 : ℕ) * L i) ^ p ^ x.2)
        (T.subst (L i)) := by
    -- Substitution is continuous, so it maps the sum `T` term by term.
    have h_cont : Continuous (PowerSeries.substAlgHom (R := valRingCp p) (h_subst i)) := by
      rw [PowerSeries.coe_substAlgHom]
      exact continuous_subst_of_constantCoeff_eq_zero fun _ ↦ hL i
    rw [← PowerSeries.coe_substAlgHom (h_subst i)]
    simpa only [Function.comp_def, map_smul, map_pow, map_mul, PowerSeries.substAlgHom_X] using
      (summable_smul_X_pow_mul_X_pow S l).hasSum.map _ h_cont
  -- Term by term: `p ^ j`-th powers are additive modulo `π`.
  have h_tsum_congr : C π ∣ ∑ i, m i * T.subst (L i) - couplingSum S partner l := by
    refine C_dvd_of_hasSum ((hasSum_sum fun i _ ↦ (h_sum i).mul_left _).sub hasSum_couplingSum) ?_
    rintro ⟨⟨e, he⟩, j⟩
    -- A sum with multiplicities is a sum over the pairs `(i, k)` with `k < m i`.
    have h_add : C π ∣
        (∑ i, m i * (L i ^ p ^ e * L i)) ^ p ^ j - ∑ i, m i * (L i ^ p ^ e * L i) ^ p ^ j := by
      simpa [Fintype.sum_sigma] using dvd_sum_pow_sub_sum (mod_cast map_dvd C hπ) .univ
        (fun x : Σ i, Fin (m i) ↦ L x.1 ^ p ^ e * L x.1) j
    have h_diff : C π ∣ ∑ i, m i * (L i ^ p ^ e * L i) ^ p ^ j - coupling partner e ^ p ^ j := by
      simpa only [sub_sub_sub_cancel_left] using
        ((hΓ e he).trans (sub_dvd_pow_sub_pow _ _ (p ^ j))).sub h_add
    -- The common factor `λ_{e j}` comes out of the sum.
    simp only [smul_eq_C_mul, mul_left_comm _ (C (l e j)), ← Finset.mul_sum, ← mul_sub]
    exact h_diff.mul_left _
  have h_sum_replace : C π ∣
      ∑ i, (m i : MvPowerSeries (Φ × n) (valRingCp p)) * (Ξ.subst (L i) - T.subst (L i)) :=
    Finset.dvd_sum fun i _ ↦ (h_replace i).mul_left _
  simpa only [nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using
    h_sum_replace.add h_tsum_congr

/-- For a series `g` without constant term, `exp (n g) = exp(g) ^ n`. -/
lemma expSubst_nsmul {σ : Type} {g : MvPowerSeries σ ℂ_[p]} (hg : constantCoeff g = 0) (n : ℕ) :
    expSubst (n • g) = expSubst g ^ n := by
  simpa using expSubst_sum (t := Finset.range n) (a := fun _ ↦ g) fun _ ↦ hg

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] {I X : Type} [Fintype I]
  [Fintype X] {μ : I → X → valRingCp p} {ϖ : ℂ_[p]}

/-- Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of
`ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read
in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`. Let `μ_i` be
integral linear forms and `v(ϖ) ≥ ρ_p = varpiValuation d p`. Then a series `H` in
`C.multiSeriesRing`, the ring of integral series in the `y(μ_i z)`, is integral at `ϖ z`: `H(ϖ z)`
is in the range of `seriesToCp`, the inclusion of series over the integers of `ℂ_p`. -/
lemma rescale_mem_range_of_mem_multiSeriesRing [PrimeSevenModEight d]
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  -- `y(ϖ w) = Y(w)` with `Y` integral, so `G(y(μ z))` at `ϖ z` is `G(Y(μ z))`.
  obtain ⟨G, rfl⟩ := hH
  obtain ⟨Y, hY⟩ : PowerSeries.rescale ϖ (taylorVia ιₚ C.translatedY) ∈ seriesToCp.range :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  have hY_zero : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  let Z (i : I) : MvPowerSeries X (valRingCp p) := PowerSeries.subst (linearSeries (μ i)) Y
  have hZ (i : I) : seriesToCp (Z i) = rescale (fun _ ↦ ϖ)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))) := by
    rw [rescale_subst_linearSeries_coe, ← hY, seriesToCp_subst (constantCoeff_linearSeries _)]
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) Y hY_zero
  refine ⟨G.subst Z, ?_⟩
  -- Scaling is a substitution, and substitutions compose.
  simp only [map_subst h_subst, hZ, rescale_eq_subst]
  rw [← subst_comp_subst_apply (C.hasSubst_translatedY_subst _) (HasSubst.smul_X _)]
  simp [Function.comp_def]

/-- Let `C` be a lattice with complex multiplication by the integers of `ℚ(√-d)` and a point of
order two, and `θ = taylorVia ιₚ C.θ` the Taylor series of its theta function, read in `ℂ_p` by the
embedding `ιₚ` of `ℂ`. Let `θ(ϖ z) = W exp (κ Ξ)` with integral series `W`, `Ξ` and `Ξ(0) = 0`. Then
`C.thetaProd`, the product `∏ θ(μ_i z) ^ m_i` for integral linear forms `μ_i`, is at `ϖ z` the
integral series `∏ W(μ_i z) ^ m_i` times `exp (κ ∑ m_i Ξ(μ_i z))`. -/
lemma rescale_thetaProd_eq_mul_expSubst {κ : ℂ_[p]} {W Ξ : PowerSeries (valRingCp p)}
    (hΞ : PowerSeries.constantCoeff Ξ = 0)
    (h_theta : (taylorVia ιₚ C.θ).rescale ϖ = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    (m : I → ℕ) :
    (C.thetaProd (fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) m).rescale (fun _ : X ↦ ϖ) =
      seriesToCp (∏ i : I, W.subst (linearSeries (μ i)) ^ m i) *
        expSubst (κ • seriesToCp (∑ i : I, m i • Ξ.subst (linearSeries (μ i)))) := by
  have hL (i : I) : constantCoeff (linearSeries (μ i)) = 0 := constantCoeff_linearSeries _
  have h_zero (i : I) : constantCoeff (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) = 0 := by
    simp [PowerSeries.constantCoeff_subst_eq_zero (hL i) Ξ hΞ]
  have h_factor (i : I) :
      ((taylorVia ιₚ C.θ).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))).rescale (fun _ ↦ ϖ) =
        seriesToCp (W.subst (linearSeries (μ i))) *
          expSubst (κ • seriesToCp (Ξ.subst (linearSeries (μ i)))) := by
    have h_subst : PowerSeries.HasSubst (seriesToCp (linearSeries (μ i))) :=
      .of_constantCoeff_zero (by simp [hL])
    rw [rescale_subst_linearSeries_coe, h_theta, PowerSeries.subst_mul h_subst,
      seriesToCp_subst (hL i), seriesToCp_subst (hL i), ← PowerSeries.subst_smul h_subst]
    -- It remains that substitution into an exponential is substitution into the exponent.
    exact congrArg _ (subst_expSubst (by simpa using .inr hΞ) h_subst.const)
  rw [thetaProd, map_prod, map_prod, map_sum, Finset.smul_sum, expSubst_sum fun i ↦ ?_,
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, h_factor, mul_pow, map_pow, map_nsmul, smul_comm κ, expSubst_nsmul (h_zero i)]
  · rw [map_nsmul, smul_comm κ, map_nsmul, h_zero i, smul_zero]

end CMLattice

namespace Parameters

/-- Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a
prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite
place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. There are `ϖ` of valuation `ρ_p = varpiValuation P.d p`
and integers `λ_{e j}` of `ℂ_p`, with the `λ_{e 0}` for odd `e` units if `p` is inert, such that the
following holds. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and
integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)`
has the normal form. -/
lemma exists_hasNormalForm (P : Parameters) (s : ℕ) [PadicPlace p] (hp : chiK P.d p ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p),
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
    (chiK P.d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) ∧
    ∀ {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m → (∀ (j : J) (i : n), IsIntegralAbove p (u j i)) →
        ∀ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
          HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
            (P.cmCurve.thetaProd (daggerForms u) m * H) := by
  -- On one curve: `θ(ϖ z) = W exp (c_ϖ Ξ)` with `Ξ ≡ ∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j`.
  obtain ⟨ϖ, Ξ, W, l, hϖ, hΞ_zero, h_theta, hΞ, h_unit⟩ := P.cmCurve.exists_exponent_tsum hp
  refine ⟨ϖ, l, hϖ, h_unit, ?_⟩
  intro n J _ _ _ u m h_res hu H hH
  -- The linear forms `u† z` are integral, so at `ϖ z` the series is an integral series times
  -- the exponential of `c_ϖ ∑ m_j Ξ(u_j† z)`.
  let μ (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨daggerForms u j x, P.norm_daggerForms_le_one s hu j x⟩
  have hL (j : J) : constantCoeff (linearSeries (μ j)) = 0 := constantCoeff_linearSeries _
  obtain ⟨V, hV⟩ : H.rescale (fun _ : P.Φ s × n ↦ ϖ) ∈ seriesToCp.range :=
    P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing (μ := μ) hϖ.le hH
  have h_prod : (P.cmCurve.thetaProd (daggerForms u) m * H).rescale (fun _ ↦ ϖ) =
      seriesToCp ((∏ j, W.subst (linearSeries (μ j)) ^ m j) * V) *
        expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (∑ j, m j • Ξ.subst (linearSeries (μ j)))) := by
    rw [map_mul, map_mul, hV, mul_right_comm,
      ← P.cmCurve.rescale_thetaProd_eq_mul_expSubst hΞ_zero h_theta m]
  have h_congr : C (piPrimeInt P.d) ∣ ∑ j, m j • Ξ.subst (linearSeries (μ j)) -
      couplingSum (partnerExponents P.d p) (P.partner s p) l :=
    dvd_sum_subst_sub_couplingSum (piPrimeInt_dvd_natCast P.d) hΞ hL fun e he ↦
      P.piPrimeInt_dvd_sum_linearSeries_sub_coupling s he h_res hu fun _ _ ↦ rfl
  refine .of_dvd_sub (P.norm_pow_succ_div_mul_piPrimeInt hp hϖ).le ?_ h_congr h_prod
  simp [PowerSeries.constantCoeff_subst_eq_zero (hL _) Ξ hΞ_zero]

end Parameters

end New

end NormalForm

end GrhPort7

-- New.Derivatives.Divisibility.Count
section GrhPort8

/-!
# Divisibility of the jets of a series with the normal form along products of minors

* `New.norm_jet_le_of_isHomogeneous`: Legendre's bound for the jet of an integral series along a
  homogeneous integral polynomial.
* `New.minorProd`, `New.predictedDivisibility`: products of minors, and the divisibility predicted
  by their shape.
* `New.Parameters.norm_jet_minorProd_le_of_hasNormalForm`: the count. The jet of a series with the
  normal form along a product of minors has the predicted divisibility, up to an error term.
* `New.Parameters.norm_jet_minorProd_le_of_charges`: the count with charges. The columns of height
  one at a set of marked places are removed from the prediction, and powers `p ^ w` of `p` on the
  rows, the charges, pay for them. The exponents `w` satisfy the condition of `New.IsChargeExponent`
  for pairs of columns that occur in `κ`, and `New.fillingCharge` is their sum over the boxes.
* `New.exists_norm_schurJet_le_norm_jet_minorProd`: an entry of the Schur matrix may be replaced by
  a product of minors of `z y` with `y` integral.

A linear substitution makes the couplings that matter in the degree of the jet divisible by `π_p`,
so that the series becomes integral in that degree. Legendre's bound applies, and the chain rule
gives the factor whose valuation is deducted. Each box gains about `γ_p`, and the deduction is
`v(π_p)` times a sum of numbers `New.deductionTerm`. The argument is carried out once, with charges
(`New.Parameters.norm_jet_minorProd_le_of_isChargeExponent`); the count itself is the case without
marked places and with all charges equal to one.

Notions from other files:
* `valRingCp p`: the valuation ring of `ℂ_[p]`; its elements are called integral, and a lower bound
  for a valuation is written as an upper bound for the norm.
* `New.jet R Q F`: the number `(Q(∂) F)(0)`, for a polynomial `Q` and a power series `F`.
* `New.WeylIndex n κ`, `New.schur`, `New.schurJet`: `κ τ h` is the number of columns of height `h`
  of a diagram at the place `τ`. The standard fillings of these diagrams index the Schur matrix of a
  family of matrices `z_τ`, and `schurJet κ F` is the matrix of jets of `F` along its entries.
* `New.coupling pr e`: the series `Γ_e = ∑ z_(τ, c) ^ p ^ e * z_(pr e τ, c)`, where `pr e τ` is the
  partner of the place `τ`. `New.deductionTerm p κ N marked τ τ' e` is the real number
  `min (t / p ^ e) (r' + t') + r / p ^ e + min (B / p ^ e) B'`. Only heights below `N` count: `t`
  is the number of columns of height one at `τ` (zero if `τ ∈ marked`), `r` that of the low columns
  (the other ones) and `B` that of their boxes. The primed letters refer to `τ'`.
* For `K = ℚ(√-d)`: `χ_K = New.chiK d`, `π_p = New.piPrimeInt d` has valuation
  `v(π_p) = New.piPrimeValuation d p`, `ρ_p = New.varpiValuation d p`, and
  `γ_p = New.gammaPrime d p = 1 / (p - 1) - ρ_p`. The set `I_p° = New.partnerExponents d p` consists
  of the odd numbers if `p` is inert and of all numbers if `p = d`, and
  `I_p = New.positivePartnerExponents d p` of its positive elements. `New.Parameters.partner` is the
  partner `-p ^ e τ` of `τ`.
* `New.HasNormalForm`: `F(ϖ z)` is an integral series times the exponential of `ϖ ^ (p + 1) / p`
  times an integral combination of the powers `Γ_e ^ p ^ j`.

## Relation to the literature

One- and two-variable divisibility at inert `p` over an imaginary quadratic field is known in the
literature.

Related work: Katz, Divisibilities, congruences, and Cartier duality, 1981; Chellali, Congruences
entre nombres de Bernoulli–Hurwitz dans le cas supersingulier, 1990; Fujiwara, On divisibilities of
special values of real analytic Eisenstein series, 1988; Bannai–Kobayashi–Yasuda, Radius of
convergence of the p-adic sigma function, 2017.
-/

open Finset MvPolynomial Matrix Fintype

namespace New

section Factorials
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

/-- Legendre's bound for a multi-index `d`, of degree `l = d.degree`: the valuation of `∏ (d x)!`
is at least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`. -/
lemma norm_prod_factorial_le (d : σ →₀ ℕ) :
    ‖d.prod fun (_ : σ) (k : ℕ) ↦ (k.factorial : ℂ_[p])‖ ≤
      p ^ (card σ * (p.log d.degree + 1) - d.degree / (p - 1) : ℝ) := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have h_legendre (x : σ) :
      (d x / (p - 1) - padicValNat p (d x).factorial : ℝ) ≤ p.log d.degree + 1 := by
    have h_mem : (d x / (p - 1) - (p.log d.degree + 1 : ℕ) : ℝ) ≤ padicValNat p (d x).factorial :=
      (padicValNat_factorial_mem_Icc
        ((d.le_degree x).trans_lt (p.lt_pow_succ_log_self hp _))).1
    push_cast at h_mem
    linarith
  have h_sum : ∑ x, (d x / (p - 1) - padicValNat p (d x).factorial : ℝ) ≤
      card σ • (p.log d.degree + 1 : ℝ) := sum_le_card_nsmul univ _ _ fun x _ ↦ h_legendre x
  rw [sum_sub_distrib, ← sum_div, ← Nat.cast_sum, ← d.degree_eq_sum, nsmul_eq_mul] at h_sum
  calc
    _ = ∏ x, (p : ℝ)⁻¹ ^ padicValNat p (d x).factorial := by
      rw [d.prod_fintype _ (by simp), norm_prod]
      exact prod_congr rfl fun x _ ↦ norm_natCast_eq_inv_pow_padicValNat (d x).factorial_ne_zero
    _ = (p : ℝ) ^ (-∑ x, (padicValNat p (d x).factorial : ℝ)) := by
      rw [← Nat.cast_sum, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow,
        prod_pow_eq_pow_sum]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (mod_cast hp.le) (by linarith)

/-- If the coefficients of degree `l` of the series `G` are integral and `Q` is a homogeneous
polynomial of degree `l` with integral coefficients, then the jet `(Q(∂) G)(0)` has valuation at
least `l / (p - 1) - card σ * (1 + ⌊log_p l⌋)`.

A consequence of the lower bound `v(m!) ≥ m / (p - 1) - (1 + ⌊log_p m⌋)` given by Legendre's
formula, applied to each exponent of each monomial of `Q`. -/
lemma norm_jet_le_of_isHomogeneous {G : MvPowerSeries σ ℂ_[p]} {l : ℕ}
    (hG : ∀ d : σ →₀ ℕ, d.degree = l → ‖G.coeff d‖ ≤ 1) {Q : MvPolynomial σ (valRingCp p)}
    (hQ : Q.IsHomogeneous l) :
    ‖jet ℂ_[p] (Q.map (valRingCp p).subtype) G‖ ≤
      p ^ (card σ * (p.log l + 1) - l / (p - 1) : ℝ) := by
  rw [Q.as_sum, map_sum, map_sum, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd ↦ ?_
  have h_deg : d.degree = l := by_contra fun h_ne ↦ mem_support_iff.1 hd (hQ.coeff_eq_zero h_ne)
  rw [map_monomial, jet_monomial, norm_mul, norm_mul, ← h_deg]
  grw [show ‖(valRingCp p).subtype (Q.coeff d)‖ ≤ 1 from (Q.coeff d).property, hG d h_deg,
    norm_prod_factorial_le, one_mul, mul_one]

end Factorials

section Minors
variable {Φ n n' R : Type} [Fintype Φ] [Fintype n] [Fintype n'] [DecidableEq n'] [CommRing R]
  {κ : Φ → ℕ → ℕ}

/-- The polynomial `P_y(z)` in the entries `X (τ, b, a)` of matrices `z_τ` of size `n' × n`. It is
the product, over the places `τ` and the columns `j` of height `h < card n'` of the diagram `κ τ`,
of the minor of `z_τ y_τ` on the rows `(i' τ).1 h j b` that the filling `i'` puts into the column
and on the first `h` columns. -/
noncomputable def minorProd (i' : WeylIndex n' κ) (y : Φ → n → ℕ → R) :
    MvPolynomial (Φ × n' × n) R :=
  ∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ ∑ a : n, y τ a k • X (τ, (i' τ).1 h j b, a)).det

end Minors

section Directions
variable {Φ n n' R : Type} [Fintype Φ] [Fintype n] [Fintype n'] [DecidableEq n']
  [CommRing R] {κ : Φ → ℕ → ℕ}

/-- The index type of the new variables `s_(τ h k b)`: an index `(⟨h, k⟩, τ, b)` consists of a
height `h < N`, a direction `k < h` of that height, a place `τ` and a row `b`. -/
abbrev DirectionVar (Φ n' : Type) (N : ℕ) : Type := (Σ h : Fin N, Fin h) × Φ × n'

omit [DecidableEq n'] in
lemma card_directionVar_le : card (DirectionVar Φ n' (card n')) ≤ card Φ * card n' ^ 3 := by
  have h_pairs : card (Σ h : Fin (card n'), Fin h) ≤ card n' * card n' := by
    simpa using sum_le_card_nsmul univ (fun h : Fin (card n') ↦ (h : ℕ)) _ fun h _ ↦ h.isLt.le
  rw [card_prod, card_prod]
  exact (Nat.mul_le_mul_right _ h_pairs).trans_eq (by ring)

/-- The matrix of the linear substitution `z(s)` with row factors `c` and directions `β`: row `b`
of `z_τ(s)` is `∑_(h, k) c_(τ h b) s_(τ h k b) β_(τ h k)`. So the entry at `x = (τ, b, a)` and
`o = (⟨h, k⟩, τ', b')` is `c τ h b * β τ h k a` if `(τ', b') = (τ, b)`, and zero otherwise. -/
noncomputable def directionSubst [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R) :
    Matrix (Φ × n' × n) (DirectionVar Φ n' N) R := open Classical in
  of fun (x : Φ × n' × n) (o : DirectionVar Φ n' N) ↦
    if o.2 = (x.1, x.2.1) then c x.1 o.1.1 x.2.1 * β x.1 o.1.1 o.1.2 x.2.2 else 0

/-- The map `linSubst M` sends each variable `X o` to `∑_x M x o • X x`. For the matrix `M` of the
substitution `z(s)` it sends `s_(τ h k b)` to `c_(τ h b)` times the linear form
`∑_a β_(τ h k a) z_(τ b a)`. -/
lemma linSubst_directionSubst_X [DecidableEq Φ]
    {N : ℕ} (c : Φ → ℕ → n' → R) (β : Φ → ∀ h : ℕ, Fin h → n → R)
    (h : Fin N) (k : Fin h) (τ : Φ) (b : n') :
    linSubst (directionSubst c β) (X (⟨h, k⟩, τ, b)) =
      C (c τ h b) * ∑ a : n, C (β τ h k a) * X (τ, b, a) := by
  simp [directionSubst, linSubst, sum_prod_type, smul_eq_C_mul, mul_sum, ite_and,
    mul_assoc]

variable (R) in
/-- The polynomial `P_*` in the new variables: the product, over the places `τ` and the columns `j`
of height `h < card n'` of the diagram `κ τ`, of the determinants `det (s_(τ h k b))`, with `k < h`
and `b` among the rows that the filling `i'` puts into the column. -/
noncomputable def columnDetProd (i' : WeylIndex n' κ) :
    MvPolynomial (DirectionVar Φ n' (card n')) R :=
  ∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
    (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, (i' τ).1 h j b)).det

/-- The polynomial `columnDetProd R i'` is compatible with change of the coefficient ring. -/
lemma map_columnDetProd {R' : Type} [CommRing R'] (φ : R →+* R') (i' : WeylIndex n' κ) :
    (columnDetProd R i').map φ = columnDetProd R' i' := by
  simp [columnDetProd, RingHom.map_det, Matrix.map]

omit [Fintype Φ] [Fintype n'] [DecidableEq n'] in
/-- The determinant of the `h × h` matrix of the variables `s_(τ h k b) = X (⟨h, k⟩, τ, I b)` of
`MvPolynomial (DirectionVar Φ n' N) R`, with rows `I b` and directions `k < h`, is homogeneous of
degree `h`. -/
lemma isHomogeneous_det_directionVar {N : ℕ} (τ : Φ) (h : Fin N) (I : Fin h → n') :
    IsHomogeneous (of fun b k : Fin h ↦
      (X (⟨h, k⟩, τ, I b) : MvPolynomial (DirectionVar Φ n' N) R)).det h := by
  have h_term (σ : Equiv.Perm (Fin h)) : IsHomogeneous
      (∏ k : Fin h, (X (⟨h, k⟩, τ, I (σ k)) : MvPolynomial (DirectionVar Φ n' N) R)) h := by
    simpa using IsHomogeneous.prod univ _ (fun _ ↦ 1) fun k _ ↦
      isHomogeneous_X R ((⟨h, k⟩, τ, I (σ k)) : DirectionVar Φ n' N)
  rw [det_apply']
  refine IsHomogeneous.sum univ _ h fun σ _ ↦ ?_
  simpa only [map_intCast, of_apply] using (h_term σ).C_mul ((Equiv.Perm.sign σ : ℤ) : R)

/-- The product `columnDetProd R i'` of the determinants of the columns of `κ` is homogeneous. Its
degree `boxes κ (card n')` is the number of boxes in the columns of height below `card n'`. -/
lemma isHomogeneous_columnDetProd (i' : WeylIndex n' κ) :
    (columnDetProd R i').IsHomogeneous (boxes κ (card n')) := by
  have h_boxes : boxes κ (card n') = ∑ τ : Φ, ∑ h : Fin (card n'), ∑ _ : Fin (κ τ h), (h : ℕ) := by
    simp [boxes, sum_range, mul_comm]
  rw [h_boxes, columnDetProd]
  exact .prod univ _ _ fun τ _ ↦ .prod univ _ _ fun h _ ↦ .prod univ _ _ fun j _ ↦
    isHomogeneous_det_directionVar τ h ((i' τ).1 h j)

/-- The chain rule for the substitution `z(s)` along the polynomial `P_* = columnDetProd R i'`. The
filling `i'` puts the row `(i' τ).1 h j b` into box `b` of column `j` of height `h` at the place
`τ`. With new variables `s_(τ h k r)`, `P_*` is the product over all `τ`, `h`, `j` of the
determinants `det (s_(τ h k r))`, with `k < h` and `r` among the rows of the column. The matrix
`directionSubst c (newDirection g y)` defines the substitution `z_(τ r a) = ∑_(h, k) c_(τ h r) *
β_(τ h k a) * s_(τ h k r)`, where `β_(τ h k a)` is the new direction
`∑_k' (g τ h)_(k k') y_(τ a k')`. The jet of `F(z(s))` along `P_*` is the jet of `F` along the
product of minors `minorProd i' y`, times `det (g τ h)` for each column and `c_(τ h r)` for each
box, `r` being its row. -/
lemma jet_columnDetProd_subst [DecidableEq Φ] (i' : WeylIndex n' κ) (c : Φ → ℕ → n' → R)
    (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R) (y : Φ → n → ℕ → R)
    (F : MvPowerSeries (Φ × n' × n) R) :
    jet R (columnDetProd R i')
        (F.subst fun x : Φ × n' × n ↦ linearSeries (directionSubst c (newDirection g y) x)) =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) *
        jet R (minorProd i' y) F := by
  -- For one column, the matrix of derivatives along the `β` is that along the `y` times `gᵀ`,
  -- with the rows scaled by the `c`.
  have h_column (τ : Φ) (h : Fin (card n')) (I : Fin h → n') :
      (linSubst (directionSubst c (newDirection g y))).mapMatrix
          (of fun b k : Fin h ↦ X (⟨h, k⟩, τ, I b)) =
        diagonal (fun b ↦ C (c τ h (I b))) *
          (of fun b k : Fin h ↦ ∑ a : n, y τ a k • X (τ, I b, a)) * C.mapMatrix (g τ h)ᵀ := by
    ext b k : 1
    rw [Matrix.mul_assoc, diagonal_mul, AlgHom.mapMatrix_apply, map_apply, of_apply,
      linSubst_directionSubst_X]
    simp only [newDirection, dotProduct, Matrix.mul_apply, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply, map_sum, map_mul,
      smul_eq_C_mul, sum_mul]
    exact congrArg _ (sum_comm.trans (sum_congr rfl fun k' _ ↦ sum_congr rfl fun a _ ↦ by ring))
  have h_poly : linSubst (directionSubst c (newDirection g y)) (columnDetProd R i') =
      (∏ τ : Φ, ∏ h : Fin (card n'), ∏ j : Fin (κ τ h),
        ((g τ h).det * ∏ b : Fin h, c τ h ((i' τ).1 h j b))) • minorProd i' y := by
    rw [columnDetProd, minorProd, smul_eq_C_mul]
    simp only [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun τ _ ↦ prod_congr rfl fun h _ ↦ prod_congr rfl fun j _ ↦ ?_
    rw [AlgHom.map_det, h_column, det_mul, det_mul, det_diagonal, ← RingHom.map_det, det_transpose,
      map_mul, map_prod]
    ring
  rw [jet_subst_linearSeries, h_poly, LinearMap.map_smul₂, smul_eq_mul]

end Directions

section Couplings
variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [Fintype n']
  [DecidableEq n'] {π : valRingCp p} {pr : ℕ → Φ → Φ} {e : ℕ}

omit [DecidableEq Φ] in
/-- Let `π` divide `p`, let `α` be the index type of the entries at one place, and substitute linear
forms `∑_o z x o * s_o` for the variables `X_x`, `x = (τ, a) ∈ Φ × α`, of the coupling
`Γ_e = ∑ X_(τ, a) ^ p ^ e * X_(pr e τ, a)`. Modulo `p` the result is a combination of the
`s_o ^ p ^ e * s_q`. If `π` divides all coefficients of this combination, it divides the result. -/
lemma dvd_subst_coupling {α ι : Type} [Fintype α] [Fintype ι] (hπ : π ∣ p)
    {z : Φ × α → ι → valRingCp p}
    (hz : ∀ o q : ι, π ∣ ∑ x : Φ × α, z x o ^ p ^ e * z (pr e x.1, x.2) q) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × α) (valRingCp p)).subst
      fun x : Φ × α ↦ linearSeries (z x) := by
  classical
  have hp : MvPowerSeries.C π ∣ (p : MvPowerSeries ι (valRingCp p)) := by
    simpa using map_dvd MvPowerSeries.C hπ
  have h_pow (x : Φ × α) : MvPowerSeries.C π ∣
      linearSeries (z x) ^ p ^ e - ∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e :=
    dvd_sum_pow_sub_sum hp _ _ e
  have h_expand :
      ∑ x, (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (pr e x.1, x.2)) =
        ∑ o, ∑ q, (∑ x, z x o ^ p ^ e * z (pr e x.1, x.2) q) •
          (MvPowerSeries.X o ^ p ^ e * MvPowerSeries.X q) := by
    simp only [linearSeries, Finset.sum_mul_sum, smul_pow, smul_mul_smul_comm, sum_smul]
    exact sum_comm.trans (sum_congr rfl fun o _ ↦ sum_comm)
  have h_comb : MvPowerSeries.C π ∣
      ∑ x, (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (pr e x.1, x.2)) := by
    rw [h_expand]
    exact dvd_sum fun o _ ↦ dvd_sum fun q _ ↦ by
      simpa only [MvPowerSeries.smul_eq_C_mul] using (map_dvd _ (hz o q)).mul_right _
  rw [subst_coupling (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [linearSeries])),
    ← dvd_sub_left h_comb, ← sum_sub_distrib]
  simpa only [← sub_mul] using dvd_sum fun x (_ : x ∈ univ) ↦ (h_pow x).mul_right _

/-- Let `π` divide `p`. The source variables `s_(τ h k b)` are indexed by a height `h < N`, a
direction `k < h`, a place `τ` and a row `b`. The matrix `directionSubst c β` defines the
substitution `z_(τ b a) = ∑_(h, k) c_(τ h b) * β_(τ h k a) * s_(τ h k b)`, with row factors `c` and
directions `β`. If `π` divides `c ^ p ^ e * c'` times the pairing `[β, β']_e = ∑ β_a ^ p ^ e * β'_a`
for each place `τ` and its partner `pr e τ`, each row and all directions `β` at `τ` and `β'` at the
partner, then `π` divides `Γ_e(z(s))`. -/
lemma dvd_subst_coupling_directionSubst (hπ : π ∣ p) {N : ℕ} {c : Φ → ℕ → n' → valRingCp p}
    {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (h_pair : ∀ (τ : Φ) (b : n') (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      π ∣ c τ h b ^ p ^ e * c (pr e τ) h' b * ∑ a : n, β τ h k a ^ p ^ e * β (pr e τ) h' k' a) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N) c β x) := by
  classical
  refine dvd_subst_coupling hπ fun ⟨⟨h, k⟩, τ, b⟩ ⟨⟨h', k'⟩, τ', b'⟩ ↦ ?_
  -- The coefficient vanishes unless `τ'` is the partner of `τ` and `b' = b`.
  have h_coeff : ∑ x : Φ × n' × n, directionSubst c β x (⟨h, k⟩, τ, b) ^ p ^ e *
      directionSubst c β (pr e x.1, x.2) (⟨h', k'⟩, τ', b') =
      if τ' = pr e τ ∧ b' = b then
        c τ h b ^ p ^ e * c (pr e τ) h' b * ∑ a, β τ h k a ^ p ^ e * β (pr e τ) h' k' a
      else 0 := by
    simp only [directionSubst, of_apply, ite_pow, zero_pow (NeZero.ne (p ^ e)), ite_mul, zero_mul,
      Prod.mk.injEq, sum_prod_type, ite_and (τ = _), sum_ite_irrel, sum_const_zero,
      Fintype.sum_ite_eq]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, mul_pow, mul_sum,
      mul_mul_mul_comm _ (β τ h k _ ^ p ^ e)]
  rw [h_coeff]
  split_ifs
  exacts [h_pair τ b h k h' k', dvd_zero π]

/-- The charges `p ^ w τ h b` (place, height, row) cover the exempt pairs for the set `ev` of marked
places and the map `partner` on places. A pair consists of the height one at `τ` and a height `h` at
`partner τ`. It is exempt if `τ ∈ ev`, or if `h = 1` and `partner τ ∈ ev`. In each exempt pair and
each row `b`, one of the two exponents is not zero, so that `p` divides the product of the
charges. -/
def IsChargeExponent (partner : Φ → Φ) (ev : Finset Φ) (w : Φ → ℕ → n' → ℕ) : Prop :=
  ∀ (τ : Φ) (h : ℕ) (b : n'),
    τ ∈ ev ∨ h = 1 ∧ partner τ ∈ ev → w τ 1 b ≠ 0 ∨ w (partner τ) h b ≠ 0

/-- The sum of the exponents `w τ h r` over the boxes in the columns of height `h < card n'` of the
diagrams `κ τ`, where `r` is the row that the filling `i'` puts into the box. -/
def fillingCharge {κ : Φ → ℕ → ℕ} (w : Φ → ℕ → n' → ℕ) (i' : WeylIndex n' κ) : ℕ :=
  ∑ τ : Φ, ∑ h : Fin (card n'), ∑ j : Fin (κ τ h), ∑ b : Fin h, w τ h ((i' τ).val h j b)

omit [DecidableEq Φ] in
lemma fillingCharge_zero {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ) :
    fillingCharge (0 : Φ → ℕ → n' → ℕ) i' = 0 := by simp [fillingCharge]

omit [DecidableEq Φ] in
/-- The sum `fillingCharge w i'` of the exponents `w` over the filling `i'` depends only on the
values `w τ h b` at the heights `h` that occur in `κ τ` (those with `κ τ h ≠ 0`). -/
lemma fillingCharge_congr {κ : Φ → ℕ → ℕ} {w w' : Φ → ℕ → n' → ℕ}
    (h_eq : ∀ (τ : Φ) (h : ℕ) (b : n'), κ τ h ≠ 0 → w τ h b = w' τ h b) (i' : WeylIndex n' κ) :
    fillingCharge w i' = fillingCharge w' i' :=
  sum_congr rfl fun τ _ ↦ sum_congr rfl fun h _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun b _ ↦ h_eq τ h ((i' τ).val h j b) j.pos.ne'

/-- Let `π` divide `p` and let `marked` be a set of places. A pair of heights `h` at `τ` and `h'` at
the partner `τ' = pr e τ` is exempt (`IsExemptPair`) if `h = 1`, and `τ ∈ marked` or both `h' = 1`
and `τ' ∈ marked`. Suppose that `π` divides the pairings `∑ β_a ^ p ^ e * β'_a` of directions `β` at
`τ` and `β'` at `τ'`, except for the exempt pairs. If one of the two exponents `w` is positive in
each exempt pair (`IsChargeExponent`), then `π` divides the coupling
`Γ_e = ∑ z_(τ b a) ^ p ^ e * z_(pr e τ, b a)` after the substitution `directionSubst`. -/
lemma dvd_subst_coupling_directionSubst_of_charges (hπ : π ∣ p) {N : ℕ} {marked : Finset Φ}
    {w : Φ → ℕ → n' → ℕ} {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (hw : IsChargeExponent (pr e) marked w)
    (h_pair : ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      ¬IsExemptPair marked τ (pr e τ) h h' →
        π ∣ ∑ a : n, β τ h k a ^ p ^ e * β (pr e τ) h' k' a) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N)
        (fun (τ : Φ) (h : ℕ) (b : n') ↦ (p : valRingCp p) ^ w τ h b) β x) := by
  refine dvd_subst_coupling_directionSubst hπ fun τ b h k h' k' ↦ ?_
  by_cases h_exempt : IsExemptPair marked τ (pr e τ) h h'
  · obtain ⟨rfl, h_place⟩ := h_exempt
    have h_factor : (p : valRingCp p) ∣ (p ^ w τ 1 b) ^ p ^ e * p ^ w (pr e τ) h' b := by
      obtain h_left | h_right := hw τ h' b h_place
      · exact (dvd_pow (dvd_pow_self _ h_left) (pow_ne_zero e (Nat.Prime.ne_zero Fact.out))
          ).mul_right _
      · exact (dvd_pow_self _ h_right).mul_left _
    exact (hπ.trans h_factor).mul_right _
  · exact (h_pair τ h k h' k' h_exempt).mul_left _

/-- The chain rule in norms for `F(ϖ z)`. Here `z` is the linear substitution `directionSubst`, that
is `z_(τ r a) = ∑_(h, k) p ^ (w τ h r) * β_(τ h k a) * s_(τ h k r)` with the new directions
`β_(τ h k a) = ∑_k' (g τ h)_(k k') y_(τ a k')`, and `seriesToCp` reads an integral series as one
over `ℂ_[p]`. The filling `i'` puts a row `r` into each box of the `κ τ h` columns of height `h` at
the place `τ`. The polynomial `columnDetProd` is the product over the columns with `h < card n'` of
the determinants `det (s_(τ h k r))`, with `k < h` and `r` among the rows of the column, and
`minorProd` is the product of the corresponding minors of `z_τ y_τ`. The norm of the jet along the
former is that of the jet of `F` along the latter up to factors: each box gives `ϖ` and its row
factor, and each column gives `det (g τ h)`. -/
lemma norm_jet_columnDetProd_subst {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ) (w : Φ → ℕ → n' → ℕ)
    (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p)) (y : Φ → n → ℕ → valRingCp p)
    (ϖ : ℂ_[p]) (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) :
    ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') (F.subst fun x : Φ × n' × n ↦ ϖ • seriesToCp
        (linearSeries (directionSubst (fun (τ : Φ) (h : ℕ) (b : n') ↦ p ^ w τ h b)
          (newDirection g y) x)))‖ =
      ‖ϖ‖ ^ boxes κ (card n') * (p : ℝ)⁻¹ ^ fillingCharge w i' *
        (∏ τ : Φ, ∏ h : Fin (card n'), ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h) *
        ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ := by
  let g' (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) ℂ_[p] := (valRingCp p).subtype.mapMatrix (g τ h)
  have h_subst (x : Φ × n' × n) : ϖ • seriesToCp
      (linearSeries (directionSubst (fun τ h b ↦ p ^ w τ h b) (newDirection g y) x)) =
      linearSeries (directionSubst (N := card n') (fun τ h b ↦ ϖ * p ^ w τ h b)
        (newDirection g' fun τ a k ↦ (y τ a k : ℂ_[p])) x) := by
    simp only [linearSeries, map_sum, seriesToCp_smul, MvPowerSeries.map_X, smul_sum, smul_smul]
    refine sum_congr rfl fun o _ ↦ congrArg (· • _) ?_
    simp only [directionSubst, of_apply]
    split_ifs <;> simp [g', newDirection, dotProduct, mul_assoc]
  simp only [h_subst, jet_columnDetProd_subst, g', ← RingHom.map_det, Subring.subtype_apply, boxes,
    sum_range, fillingCharge, norm_prod, norm_mul, norm_pow, norm_p_eq_inv, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum]
  ring

end Couplings

section Predicted

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (d p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)

/-- The number `a_τ` of columns of height one at `τ`, among the heights below `N`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. -/
def heightOneColumns (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then κ τ h else 0

/-- The number `a'_τ` of low columns at `τ`, those whose height is below `N` and is not one. (A
diagram has no column of height zero; if `κ τ 0 ≠ 0`, these columns count here.) -/
def lowColumnCount (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then 0 else κ τ h

/-- The number `l_τ` of boxes in the low columns at `τ`, those whose height is below `N` and is not
one. -/
def lowBoxCount (τ : Φ) : ℕ := ∑ h ∈ range N, h * if h = 1 then 0 else κ τ h

/-- The diagrams `κ` without their columns of height one at the places of the set `ev`, the marked
places. -/
def eraseHeightOne (ev : Finset Φ) (τ : Φ) (h : ℕ) : ℕ :=
  if h = 1 ∧ τ ∈ ev then 0 else κ τ h

/-- The predicted divisibility at a prime `p`. Let `a_τ` be the number of columns of
height one, `a'_τ` the number of the other columns and `l_τ` the number of boxes in these, all
among the heights below `N`. With `τ' = pr e τ` the predicted divisibility is
`v(π_p) ∑_e ∑_τ ((a_τ / p ^ e - a_τ' - a'_τ')₊ + (l_τ / p ^ e - l_τ')₊ - a'_τ / p ^ e)`. Here
`v(π_p) = piPrimeValuation d p`, and `e` runs over `I_p = positivePartnerExponents d p` (the odd
numbers if `p` is inert, all `e ≥ 1` if `p = d`, none if `p` splits). If `p = d`, half the sum of
`min (a_τ, a_τ' + a'_τ') + a'_τ + min (l_τ, l_τ')` with `τ' = pr 0 τ` is subtracted. -/
noncomputable def predictedDivisibility [Fact d.Prime] : ℝ :=
  let a (τ : Φ) : ℝ := heightOneColumns κ N τ
  let a' (τ : Φ) : ℝ := lowColumnCount κ N τ
  let l (τ : Φ) : ℝ := lowBoxCount κ N τ
  piPrimeValuation d p * (∑' e : ℕ, if e ∈ positivePartnerExponents d p then
      ∑ τ : Φ,
        ((a τ / p ^ e - a (pr e τ) - a' (pr e τ))⁺ + (l τ / p ^ e - l (pr e τ))⁺ - a' τ / p ^ e)
    else 0) -
  if p = d then
    1 / 2 * ∑ τ : Φ, (min (a τ) (a (pr 0 τ) + a' (pr 0 τ)) + a' τ + min (l τ) (l (pr 0 τ)))
  else 0

/-- The sum of the deduction terms for the couplings of the places `τ` with their partners `pr e τ`,
without marked places; it is zero unless `e` lies in `I_p° = partnerExponents d p`. -/
noncomputable def deductionAt [Fact d.Prime] (e : ℕ) : ℝ :=
  if e ∈ partnerExponents d p then ∑ τ : Φ, deductionTerm p κ N ∅ τ (pr e τ) e else 0

omit [Fintype Φ] in
lemma eraseHeightOne_empty : eraseHeightOne κ ∅ = κ := by
  ext τ h
  simp [eraseHeightOne]

omit [Fintype Φ] in
/-- The deduction term without marked places, in terms of the numbers of columns of height one, of
low columns (those of other height) and of boxes in the low columns. -/
lemma deductionTerm_empty (τ τ' : Φ) (e : ℕ) :
    deductionTerm p κ N ∅ τ τ' e =
      min (heightOneColumns κ N τ / p ^ e : ℝ) (heightOneColumns κ N τ' + lowColumnCount κ N τ') +
        lowColumnCount κ N τ / p ^ e +
        min (lowBoxCount κ N τ / p ^ e : ℝ) (lowBoxCount κ N τ') := by
  simp only [deductionTerm, heightOneColumns, lowColumnCount, lowBoxCount, notMem_empty,
    not_false_eq_true, and_true, add_comm]

omit [Fintype Φ] in
/-- Marking the places of `marked` has the same effect on the deduction terms as removing their
columns of height one. -/
lemma deductionTerm_eraseHeightOne (marked : Finset Φ) (τ τ' : Φ) (e : ℕ) :
    deductionTerm p (eraseHeightOne κ marked) N ∅ τ τ' e = deductionTerm p κ N marked τ τ' e := by
  have h_one (σ : Φ) (h : ℕ) :
      (if h = 1 ∧ σ ∉ (∅ : Finset Φ) then eraseHeightOne κ marked σ h else 0) =
        if h = 1 ∧ σ ∉ marked then κ σ h else 0 := by grind [eraseHeightOne]
  have h_low (σ : Φ) (h : ℕ) : (if h = 1 then 0 else eraseHeightOne κ marked σ h) =
      if h = 1 then 0 else κ σ h := by grind [eraseHeightOne]
  simp only [deductionTerm, h_one, h_low]

omit [DecidableEq Φ] in
/-- The number `boxes κ N` of boxes in the columns of height below `N` is the sum over the places
`τ` of `heightOneColumns κ N τ`, the columns of height one, and `lowBoxCount κ N τ`, the boxes in
the columns of other height below `N`. -/
lemma boxes_eq_sum :
    (boxes κ N : ℝ) = ∑ τ : Φ, (heightOneColumns κ N τ + lowBoxCount κ N τ : ℝ) := by
  have h_split (τ : Φ) (h : ℕ) :
      h * κ τ h = (if h = 1 then κ τ h else 0) + h * if h = 1 then 0 else κ τ h := by grind
  simp only [boxes, heightOneColumns, lowBoxCount, ← Nat.cast_add, ← Nat.cast_sum,
    ← sum_add_distrib, ← h_split]

lemma deductionAt_nonneg [Fact d.Prime] (e : ℕ) : 0 ≤ deductionAt d p pr κ N e := by
  simp only [deductionAt, deductionTerm_empty]
  positivity

/-- The sums of deduction terms are summable over `e`: they are bounded by a constant times `p⁻ᵉ`.
The term `deductionAt d p pr κ N e` is the sum over `τ` of `deductionTerm p κ N ∅ τ (pr e τ) e` if
`e ∈ partnerExponents d p` (odd if `p` is inert in `ℚ(√-d)`, arbitrary if `p = d`, none if `p`
splits), and zero otherwise. -/
lemma summable_deductionAt [Fact p.Prime] [Fact d.Prime] :
    Summable (deductionAt d p pr κ N) := by
  have hp : (1 : ℝ) < p := mod_cast Nat.Prime.one_lt Fact.out
  let c : ℝ := ∑ τ : Φ, (heightOneColumns κ N τ + lowColumnCount κ N τ + lowBoxCount κ N τ : ℝ)
  -- Term by term the count at `e` is at most `c / p ^ e`, a geometric series.
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left c
    ).of_nonneg_of_le (deductionAt_nonneg d p pr κ N) fun e ↦ ?_
  rw [deductionAt]
  split_ifs
  · rw [inv_pow, ← div_eq_mul_inv, sum_div]
    refine sum_le_sum fun τ _ ↦ ?_
    rw [deductionTerm_empty, add_div, add_div]
    gcongr <;> exact min_le_left _ _
  · positivity

/-- The deduction is `γ_p B` less the predicted divisibility. Here `d` is the prime of `ℚ(√-d)`, `p`
the prime at which one counts, `pr e τ` the partner of the place `τ`, `κ τ h` the number of columns
of height `h` at `τ`, `B` the number of boxes in the columns of height below `N`, and as usual
`v(π_p) = piPrimeValuation d p`, `γ_p = gammaPrime d p`. -/
lemma mul_tsum_deductionAt [Fact p.Prime] [Fact d.Prime] :
    piPrimeValuation d p * ∑' e : ℕ, deductionAt d p pr κ N e =
      gammaPrime d p * boxes κ N - predictedDivisibility d p pr κ N := by
  unfold predictedDivisibility
  extract_lets a a' l
  -- `a`, `a'`, `l` count columns of height one, low columns and their boxes. `zerothTerm` is the
  -- count at `e = 0`. Term by term, `u - min (u, u') = (u - u')₊`.
  let zerothTerm : ℝ := if p = d then
    ∑ τ : Φ, (min (a τ) (a (pr 0 τ) + a' (pr 0 τ)) + a' τ + min (l τ) (l (pr 0 τ))) else 0
  have h_posPart (u u' : ℝ) : (u - u')⁺ = u - min u u' := by
    rw [posPart_def, ← max_sub_sub_left, sub_self, max_comm]
  have h_term (e : ℕ) : (if e ∈ positivePartnerExponents d p then ∑ τ : Φ,
      ((a τ / p ^ e - a (pr e τ) - a' (pr e τ))⁺ + (l τ / p ^ e - l (pr e τ))⁺ - a' τ / p ^ e)
      else 0) =
      (if e ∈ positivePartnerExponents d p then (boxes κ N / p ^ e : ℝ) else 0) +
        (if e = 0 then zerothTerm else 0) - deductionAt d p pr κ N e := by
    simp only [deductionAt, deductionTerm_empty, boxes_eq_sum, sum_div, sub_sub, h_posPart,
      mem_positivePartnerExponents]
    obtain rfl | he := e.eq_zero_or_pos
    · simp [zerothTerm, a, a', l, mem_partnerExponents]
    · simp only [he, he.ne', true_and, ite_false, add_zero]
      split_ifs
      · rw [← sum_sub_distrib]
        exact sum_congr rfl fun τ _ ↦ by ring
      · rw [sub_zero]
  have h_sum : HasSum (fun e : ℕ ↦
      (if e ∈ positivePartnerExponents d p then (boxes κ N / p ^ e : ℝ) else 0) +
        (if e = 0 then zerothTerm else 0) - deductionAt d p pr κ N e)
      (boxes κ N * gammaPrime d p / piPrimeValuation d p + zerothTerm -
        ∑' e : ℕ, deductionAt d p pr κ N e) :=
    ((hasSum_div_pow_positivePartnerExponents d p (boxes κ N)).add (hasSum_ite_eq 0 zerothTerm)).sub
      (summable_deductionAt d p pr κ N).hasSum
  rw [tsum_congr h_term, h_sum.tsum_eq]
  simp only [zerothTerm, piPrimeValuation]
  split_ifs <;> ring

/-- Let `d` and `p` be primes, `pr e τ` the partner of the place `τ` and `κ τ h` the number of
columns of height `h` at `τ`; only heights below `N` count. The deduction for the set `marked` of
places is `v(π_p) = piPrimeValuation d p` times the sum of `deductionTerm p κ N marked τ (pr e τ) e`
over all `τ` and the `e ≤ e₀` in `I_p° = partnerExponents d p`. It is at most `γ_p B°` less the
predicted divisibility of `κ° = eraseHeightOne κ marked`, which is `κ` without its columns of height
one at the marked places. Here `B°` is the number of boxes of `κ°` and `γ_p = gammaPrime d p`. -/
lemma mul_sum_deductionTerm_le [Fact p.Prime] [Fact d.Prime] (marked : Finset Φ) (e₀ : ℕ) :
    piPrimeValuation d p *
        ∑ e ≤ e₀ with e ∈ partnerExponents d p, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
      gammaPrime d p * boxes (eraseHeightOne κ marked) N -
        predictedDivisibility d p pr (eraseHeightOne κ marked) N := by
  rw [← mul_tsum_deductionAt]
  refine mul_le_mul_of_nonneg_left ?_ (piPrimeValuation_pos d p).le
  calc
    _ = ∑ e ≤ e₀, deductionAt d p pr (eraseHeightOne κ marked) N e := by
      simp only [sum_filter, deductionAt, deductionTerm_eraseHeightOne]
    _ ≤ _ := (summable_deductionAt d p pr _ N).sum_le_tsum (Iic e₀)
      fun e _ ↦ deductionAt_nonneg d p pr _ N e

end Predicted

namespace Parameters
variable (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p] {n n' : Type} [Fintype n]
  [Fintype n'] {κ : P.Φ s → ℕ → ℕ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (P.Φ s × n' × n) ℂ_[p]}

/-- The count with charges, with the deduction cut at `⌊log_p B⌋`. Here `P` fixes the prime `d` of
`K = ℚ(√-d)`, `P.Φ s` is the set of infinite places of the field of level `s`, the instance
`PadicPlace p` is an embedding of `ℂ` into `ℂ_[p]`, and `κ τ h` is the number of columns of height
`h` at the place `τ`. Let `p` be non-split (`chiK P.d p ≠ 1`), let `v(ϖ) = ρ_p`, where
`ρ_p = varpiValuation P.d p = v(π_p) / (q_p - 1)` for the norm `q_p` of a prime above `p`, and let
`F` have the normal form for the exponents `e ∈ I_p°` (odd; all `e` if `p = d`): `F(ϖ z)` is an
integral series times the exponential of the product of `ϖ ^ (p + 1) / p` with a combination of
powers `Γ_e ^ p ^ j` of couplings, whose integral coefficients are given by `l`. Mark a set `marked`
of places, and give row `b` of the columns of height `h` at `τ` a charge `p ^ w τ h b`. For a
partner `τ'` of `τ`, one of `w τ 1 b` and `w τ' h b` is positive if `τ ∈ marked`, or if `h = 1` and
`τ' ∈ marked` (`IsChargeExponent`). The filling `i'` puts a row into each box of `κ`, and with the
integral matrices `y_τ` it defines the product of minors `P_y = minorProd i' y`: over the columns,
the minor of `z_τ y_τ` on the rows of the column and the first `h` columns. Let `B` be the number of
boxes. Then the valuation of `jet` of `F` along `P_y`, plus the sum `fillingCharge w i'` of the
exponents over the boxes, is at least `gammaPrime P.d p * B`, less `v(π_p) = piPrimeValuation P.d p`
times the sum of `deductionTerm` over all places and the exponents `e ∈ I_p°` with `e ≤ ⌊log_p B⌋`,
and less `f N ^ 3 (1 + ⌊log_p B⌋)`. Here `f` is the number of infinite places, `N` the number of
rows, and only columns of height below `N` are counted. -/
theorem norm_jet_minorProd_le_of_isChargeExponent [DecidableEq n'] (hp : chiK P.d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))
    (hF : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ partnerExponents P.d p, IsChargeExponent (P.partner s p e) marked w)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' - (gammaPrime P.d p * B -
        piPrimeValuation P.d p * ∑ e ≤ p.log B with e ∈ partnerExponents P.d p,
          ∑ τ : P.Φ s, deductionTerm p κ N marked τ (P.partner s p e τ) e -
        card (P.Φ s) * N ^ 3 * (p.log B + 1)) : ℝ) := by
  classical
  intro N B
  set m : ℕ := fillingCharge w i'
  have hp_pos : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
  let π : valRingCp p := piPrimeInt P.d
  have hπ_dvd : π ∣ p := piPrimeInt_dvd_natCast P.d
  have hπ : ‖(π : ℂ_[p])‖ = p ^ (-piPrimeValuation P.d p) := norm_piPrimeInt P.d
  -- Step 1: new directions, and the chain rule.
  let S : Finset ℕ := {e ≤ p.log B | e ∈ partnerExponents P.d p}
  let D : ℝ := ∑ e ∈ S, ∑ τ : P.Φ s, deductionTerm p κ N marked τ (P.partner s p e τ) e
  obtain ⟨g, h_pair, h_det : ‖(π : ℂ_[p])‖ ^ D ≤
      ∏ τ : P.Φ s, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h⟩ :=
    exists_newDirection_dvd hπ_dvd (P.partner s p) S N κ marked y
  let z := directionSubst (N := N) (fun τ h b ↦ (p : valRingCp p) ^ w τ h b) (newDirection g y)
  let G : MvPowerSeries (DirectionVar (P.Φ s) n' N) ℂ_[p] :=
    F.subst fun x ↦ ϖ • seriesToCp (linearSeries (z x))
  let c : ℝ := ‖ϖ‖ ^ B * (p : ℝ)⁻¹ ^ m * ∏ τ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h
  have h_chain : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ =
      c * ‖jet ℂ_[p] (minorProd i' fun τ a k ↦ (y τ a k : ℂ_[p])) F‖ :=
    norm_jet_columnDetProd_subst i' w g y ϖ F
  -- Step 2: `G` is integral in degree `B`, as `π` divides the couplings of `z` for `e ∈ S`.
  have hG (d : DirectionVar (P.Φ s) n' N →₀ ℕ) (hd : d.degree = B) : ‖G.coeff d‖ ≤ 1 :=
    hF.norm_coeff_subst_le_one (P.norm_pow_succ_div_mul_piPrimeInt hp hϖ).le
      (by simp [linearSeries]) (fun e he he_le ↦ dvd_subst_coupling_directionSubst_of_charges
        hπ_dvd (hw e he) (h_pair e (by simpa [S] using And.intro he_le he))) hd.le
  -- Step 3: Legendre's bound for `G`, divided by the factor `c` of the chain rule.
  have h_legendre : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ ≤
      p ^ (card (P.Φ s) * N ^ 3 * (p.log B + 1) - B / (p - 1) : ℝ) := by
    rw [← map_columnDetProd (valRingCp p).subtype]
    refine (norm_jet_le_of_isHomogeneous hG (isHomogeneous_columnDetProd i')).trans ?_
    gcongr
    exacts [mod_cast Nat.Prime.one_le Fact.out, mod_cast card_directionVar_le]
  have h_factor : p ^ (-varpiValuation P.d p * B - m + -piPrimeValuation P.d p * D : ℝ) ≤ c := by
    rw [Real.rpow_add hp_pos, Real.rpow_sub hp_pos, Real.rpow_mul_natCast hp_pos.le, ← hϖ,
      Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, Real.rpow_mul hp_pos.le, ← hπ]
    exact mul_le_mul_of_nonneg_left h_det (by positivity)
  refine le_of_mul_le_mul_left ?_ (h_factor.trans_lt' (by positivity))
  calc
    _ ≤ (p : ℝ) ^ (card (P.Φ s) * N ^ 3 * (p.log B + 1) - B / (p - 1) : ℝ) :=
      h_chain.symm.trans_le h_legendre
    _ = p ^ (-varpiValuation P.d p * B - m + -piPrimeValuation P.d p * D : ℝ) *
        p ^ (m - (gammaPrime P.d p * B - piPrimeValuation P.d p * D -
          card (P.Φ s) * N ^ 3 * (p.log B + 1)) : ℝ) := by
      rw [← Real.rpow_add hp_pos, gammaPrime]
      ring_nf
    _ ≤ _ := by gcongr

/-- **The count with charges.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of
infinite places of the field of level `s`, the instance `PadicPlace p` is an embedding of `ℂ` into
`ℂ_[p]`, and `κ τ h` is the number of columns of height `h` at the place `τ`. Let `p` be non-split,
let `v(ϖ) = ρ_p`, where `ρ_p = varpiValuation P.d p = v(π_p) / (q_p - 1)` for the norm `q_p` of a
prime above `p`, let `F` have the normal form for the exponents `e ∈ I_p°` (odd; all `e` if
`p = d`): `F(ϖ z)` is an integral series times the exponential of `ϖ ^ (p + 1) / p` times a
combination of powers `Γ_e ^ p ^ j` of couplings, with integral coefficients `l`. The filling `i'`
puts a row into each box of `κ` and, with the integral matrices `y_τ`, defines
`P_y = minorProd i' y`: the product over the columns of the minor of `z_τ y_τ` on the rows of the
column and the first `h` columns, `h` being its height. Let `κ°` arise from `κ` by removing the
columns of height one at the places of `marked`. Let charges `p ^ w` be given such that one of
`w τ 1 b` and `w τ' h b` is positive whenever `τ'` is a partner of `τ`, the heights `1` at `τ` and
`h` at `τ'` occur, and either `τ ∈ marked`, or `h = 1` and `τ' ∈ marked`. Then the valuation of the
jet of `F` along `P_y`, plus the sum `fillingCharge w i'` of the exponents over the boxes, is at
least the predicted divisibility of `κ°`, plus `γ_p = gammaPrime P.d p` for each removed box, less
`f N ^ 3 (1 + log_p max (B, 1))`. Here `f` is the number of infinite places, `N` the number of rows
and `B` the number of boxes of `κ` in columns of height below `N`. -/
theorem norm_jet_minorProd_le_of_charges [DecidableEq n'] (hp : chiK P.d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))
    (hF : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ partnerExponents P.d p, ∀ (τ : P.Φ s) (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (P.partner s p e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ P.partner s p e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (P.partner s p e τ) h b ≠ 0)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ marked) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ marked) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by
  intro N B
  -- Heights that do not occur may carry any charge.
  let w' (τ : P.Φ s) (h : ℕ) (b : n') : ℕ := if κ τ h = 0 then 1 else w τ h b
  have hw' (e : ℕ) (he : e ∈ partnerExponents P.d p) :
      IsChargeExponent (P.partner s p e) marked w' := fun τ h b h_exempt ↦ by grind [hw e he τ h b]
  have h_error : (card (P.Φ s) * N ^ 3 * (p.log B + 1) : ℝ) ≤
      card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ)) := by
    grw [Nat.log_mono_right (le_max_left B 1), Real.natLog_le_logb, add_comm]
  refine (P.norm_jet_minorProd_le_of_isChargeExponent s hp hϖ hF marked w' hw' i' y).trans
    (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  rw [fillingCharge_congr (w := w') (fun τ h b h_occurs ↦ ite_eq_right h_occurs) i']
  linarith [h_error, mul_sum_deductionTerm_le P.d p (P.partner s p) κ N marked (p.log B)]

/-- **The count.** Here `P` fixes the prime `d` of `K = ℚ(√-d)`, `P.Φ s` is the set of infinite
places of the field of level `s`, and the instance `PadicPlace p` is an embedding of `ℂ` into
`ℂ_[p]`. Let `p` be non-split (`chiK P.d p ≠ 1`), and let `v(ϖ) = ρ_p`, where
`ρ_p = varpiValuation P.d p = v(π_p) / (q_p - 1)` for the norm `q_p` of a prime above `p`. Let `F`
have the normal form (`HasNormalForm`) for the exponents `e ∈ I_p°` (odd; all `e` if `p = d`):
`F(ϖ z)` is an integral series times the exponential of `ϖ ^ (p + 1) / p` times a combination of
powers `Γ_e ^ p ^ j` of couplings, with integral coefficients `l`. The filling `i'` puts a row into
each box of `κ` and, with the integral matrices `y_τ`, defines `P_y = minorProd i' y`, the product
over the columns of the minor of `z_τ y_τ` on the rows of the column and the first `h` columns, `h`
being its height. Then the valuation of the jet `P_y(∂)F(0)` of `F` along `P_y` is at least the
predicted divisibility of `κ`, less `f N ^ 3 (1 + log_p max (B, 1))`. Here `f` is the number of
infinite places, `N` the number of rows and `B` the number of boxes of `κ` in columns of height
below `N`. The predicted divisibility is
`v(π_p) ∑_e ∑_τ ((a_τ / p ^ e - a_τ' - a'_τ')₊ + (l_τ / p ^ e - l_τ')₊ - a'_τ / p ^ e)` over
positive `e ∈ I_p°`, where `τ' = P.partner s p e τ = -p ^ e τ` is the partner
of `τ` and `a`, `a'`, `l` count the columns of height one, the other columns and the boxes in these;
for `p = d` half a term for `e = 0` is subtracted (`predictedDivisibility`). -/
theorem norm_jet_minorProd_le_of_hasNormalForm [DecidableEq n'] (hp : chiK P.d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))
    (hF : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l F)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ) := by
  -- With no marked places and all charges equal to one, no column is removed.
  simpa [eraseHeightOne_empty, fillingCharge_zero] using
    P.norm_jet_minorProd_le_of_charges s hp hϖ hF ∅ 0 (by simp) i' y

end Parameters

/-! ## From entries of the Schur matrix to products of minors -/

section SchurEntries
variable {p : ℕ} [Fact p.Prime] {Φ n n' R : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [CommRing R] {κ : Φ → ℕ → ℕ}

/-- If polynomials `b t` over the valuation ring of `ℂ_[p]` stay linearly independent over the
residue field, then for all numbers `α t` there is an integral point `y` at which
`∑ α t * b t (y)` has norm at least that of a given `α t₁`. -/
lemma exists_norm_le_norm_sum_mul_eval {ι σ : Type} [Fintype ι]
    {b : ι → MvPolynomial σ (valRingCp p)}
    (hb : LinearIndependent (IsLocalRing.ResidueField (valRingCp p))
      fun t : ι ↦ (b t).map (IsLocalRing.residue (valRingCp p)))
    (α : ι → ℂ_[p]) (t₁ : ι) :
    ∃ y : σ → valRingCp p, ‖α t₁‖ ≤ ‖∑ t : ι, α t * (eval y (b t) : valRingCp p)‖ := by
  have : Nonempty ι := ⟨t₁⟩
  obtain ⟨t₀, h_max⟩ := Finite.exists_max fun t ↦ ‖α t‖
  by_cases h_zero : α t₀ = 0
  · exact ⟨0, (h_max t₁).trans (by simp [h_zero])⟩
  -- Divide by `α t₀` and reduce: the polynomial is not zero, so it has a non-zero value over the
  -- residue field, which is algebraically closed and hence infinite.
  let β (t : ι) : valRingCp p :=
    ⟨α t / α t₀, (norm_div _ _).trans_le (div_le_one_of_le₀ (h_max t) (norm_nonneg _))⟩
  have hβ : β t₀ = 1 := Subtype.ext (div_self h_zero)
  have h_ne : (∑ t, β t • b t).map (IsLocalRing.residue (valRingCp p)) ≠ 0 := fun h_map ↦ by
    simpa [hβ] using Fintype.linearIndependent_iff.1 hb
      (fun t ↦ IsLocalRing.residue (valRingCp p) (β t))
      (by simpa only [map_sum, smul_eq_C_mul, map_mul, map_C] using h_map) t₀
  have : IsAlgClosed (IsLocalRing.ResidueField (valRingCp p)) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).of_surjective
      IsLocalRing.residue_surjective).isAlgClosed
  obtain ⟨x, hx⟩ : ∃ x : σ → IsLocalRing.ResidueField (valRingCp p),
      eval x ((∑ t, β t • b t).map (IsLocalRing.residue (valRingCp p))) ≠ 0 := by
    contrapose! h_ne
    exact MvPolynomial.funext fun x ↦ by rw [h_ne x, map_zero]
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective.comp_left x
  have h_unit : IsUnit (eval y (∑ t, β t • b t)) := by
    rwa [← IsLocalRing.residue_ne_zero_iff_isUnit, map_eval]
  have h_eq : ∑ t, α t * (eval y (b t) : valRingCp p) =
      α t₀ * (eval y (∑ t, β t • b t) : valRingCp p) := by
    simp [β, mul_sum, smul_eval, ← mul_assoc, mul_div_cancel₀ _ h_zero]
  refine ⟨y, (h_max t₁).trans_eq ?_⟩
  rw [h_eq, norm_mul, isUnit_integer_iff_norm_eq_one.1 h_unit, mul_one]

/-- Expansion of the product of minors `P_y(z) = minorProd i' y`: the entries of row `i'` of the
Schur matrix of the variables `z_τ` are its coefficients in the family `nablaBasis i * detPow`
evaluated at `y`. Here `nablaBasis i` is the product of minors for the filling `i`, and `detPow` is
the product, over the places `τ`, of the determinant of the first `card n` columns of `y_τ`, each to
the power `schurDetExp`: the number `κ τ (card n)` if `card n < card n'`, and zero otherwise. The
hypothesis `FitsRanks` says `card n ≤ card n'` and that `κ` has no column of height strictly between
the two. -/
lemma minorProd_eq_sum (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) (i' : WeylIndex n' κ)
    (y : (Σ _ : Φ, n) × ℕ → R) :
    minorProd i' (fun (τ : Φ) (a : n) (k : ℕ) ↦ y (⟨τ, a⟩, k)) =
      ∑ i : WeylIndex n κ, eval y (nablaBasis R (fun _ : Φ ↦ n) κ i *
          detPow R (fun _ : Φ ↦ n) (schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)) •
        schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by
  -- Evaluate at `y` the defining expansion of the Schur matrix of the variables `z`.
  let z (τ : Φ) : Matrix n' n (MvPolynomial (Φ × n' × n) R) := of fun b a ↦ X (τ, b, a)
  calc
    minorProd i' (fun τ a k ↦ y (⟨τ, a⟩, k))
      = eval (C ∘ y) (rowSubst z (nablaBasis _ (fun _ : Φ ↦ n') κ i')) := by
      simp only [minorProd, nablaBasis, tableauPoly, minor, map_prod, AlgHom.map_det,
        RingHom.map_det]
      congr! 4
      ext b k : 1
      simp [z, rowSubst, smul_eq_C_mul, mul_comm]
    _ = _ := by
      rw [← sum_schur_smul_nablaBasis hκ z i', map_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_eval, ← map_nablaBasis C, ← map_detPow C, ← map_mul, ← map_eval, smul_eq_C_mul,
        mul_comm]

/-- An entry of the Schur matrix `schur κ z` may be replaced by a product of minors. Suppose
`card n ≤ card n'` and that `κ` has no column of height strictly between the two (`FitsRanks`). Take
a power series `F` and standard fillings `i'`, `i`. Let `P` be the polynomial entry of `schur κ z`
at `(i', i)`. Then there are matrices `y_τ` with entries in `valRingCp p` such that
`schurJet κ F i' i = (P(∂) F)(0)` has norm at most that of `(P_y(∂) F)(0)`, where
`P_y = minorProd i' y`. -/
lemma exists_norm_schurJet_le_norm_jet_minorProd
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    ∃ y : Φ → n → ℕ → valRingCp p,
      ‖schurJet κ F i' i‖ ≤ ‖jet ℂ_[p]
        (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ := by
  let b (t : WeylIndex n κ) : MatrixPoly (Σ _ : Φ, n) (valRingCp p) :=
    nablaBasis (valRingCp p) (fun _ ↦ n) κ t *
      detPow (valRingCp p) (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  have hb : LinearIndependent (IsLocalRing.ResidueField (valRingCp p))
      fun t ↦ (b t).map (IsLocalRing.residue (valRingCp p)) := by
    simpa only [b, map_mul, map_nablaBasis, map_detPow] using
      GL.linearIndependent_nablaBasis_mul_detPow (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  obtain ⟨y, hy⟩ : ∃ y : (Σ _ : Φ, n) × ℕ → valRingCp p,
      ‖schurJet κ F i' i‖ ≤ ‖∑ t, schurJet κ F i' t * (eval y (b t) : valRingCp p)‖ :=
    exists_norm_le_norm_sum_mul_eval hb (schurJet κ F i') i
  have h_eval (t : WeylIndex n κ) : ((eval y (b t) : valRingCp p) : ℂ_[p]) =
      eval (fun x ↦ (y x : ℂ_[p])) ((b t).map (valRingCp p).subtype) :=
    map_eval (valRingCp p).subtype y (b t)
  have h_entry (t : WeylIndex n κ) : schurJet κ F i' t =
      jet ℂ_[p] (schur κ (fun τ : Φ ↦ of fun (r : n') (a : n) ↦ X (τ, r, a)) i' t) F := rfl
  refine ⟨fun τ a k ↦ y (⟨τ, a⟩, k), hy.trans_eq ?_⟩
  rw [minorProd_eq_sum hκ i' fun x ↦ (y x : ℂ_[p]), map_sum, LinearMap.sum_apply]
  refine congrArg norm (sum_congr rfl fun t _ ↦ ?_)
  rw [LinearMap.map_smul₂, smul_eq_mul, mul_comm, h_entry, h_eval, map_mul, map_nablaBasis,
    map_detPow]

end SchurEntries

end New

end GrhPort8

-- New.Derivatives.Vacuum.Scale
section GrhPort9

/-!
# The scale of the Taylor series of a vector

* `New.Space.jet_jetSeries_of_isHomogeneous`: the derivative of the Taylor series along a
  homogeneous polynomial is a theta value times a power of the scale.
* `New.Parameters.norm_periodFactor_mul_daggerForms_le_one`: the scaled linear form of a vector `y`
  is integral at `p` if `α⁻¹ y` is integral above `p`.
* `New.Parameters.norm_jetScale_sq`: the modulus of `jetScale`, from the area of the CM lattice and
  the formula of Chowla and Selberg.

The period scale is `jetScale` times an integer `π_M` of `K` of norm `M`. The statements with this
factor are `New.Data.norm_conj_piMBar_mul_jetScale_sq` and
`New.Data.norm_taylorScale_eq_one_of_not_dvd`.

The statements use these notions:
* `jetSeries a f`: the Taylor series of the theta function of `f`, with variables scaled by `a`;
  `jet R Q F` is the derivative at zero of the series `F` along the polynomial `Q`.
* `daggerForms u j`: the coefficients in `ℂ_p` of the linear form `z ↦ y† z` of the vector
  `y = u j`; at a pair `(v, i)` of an infinite place and a coordinate the coefficient is the image
  in `ℂ_p` of the complex conjugate of `Φ_v (y i)`, with `Φ_v` the embedding chosen at `v`.
* `periodFactor`: the complex number `vacuumRoot / chowlaSelbergUnit`, where `vacuumRoot` is a root
  of the inverse of the value `chiFin α` of a character at the idele `α` and the denominator is a
  unit at every `p`-adic place; `jetScale` is `periodFactor * √(2π / √d) / cmPeriod`, where
  `cmPeriod * 𝓞_K` is the lattice of the CM curve of the field `K = ℚ(i√d)`.

## Relation to the literature

The modulus of `jetScale` is computed from the formula of Chowla and Selberg,
`New.CMLattice.chowla_selberg`.
-/

open NumberField ComplexConjugate MvPolynomial

namespace New

/-- Scaling all variables of a power series `F` by `a` multiplies the derivative `jet R Q F` at
zero along a homogeneous polynomial `Q` of degree `l` by `a ^ l`. -/
lemma jet_rescale {R X : Type} [CommRing R] {Q : MvPolynomial X R} {l : ℕ}
    (hQ : Q.IsHomogeneous l) (a : R) (F : MvPowerSeries X R) :
    jet R Q (MvPowerSeries.rescale (fun (_ : X) ↦ a) F) = a ^ l * jet R Q F := by
  rw [jet_eq_sum, jet_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have h_degree : α.degree = l := by
    by_contra h_ne
    exact mem_support_iff.1 hα (hQ.coeff_eq_zero h_ne)
  rw [MvPowerSeries.coeff_rescale, ← h_degree, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod]
  ring

/-- Let `E` be a CM number field with a chosen CM type (`CMType`) and the data of its Weil
representation (`WeilData`). For a homogeneous polynomial `Q` of degree `l` and a vector `f` of
the Weil representation `𝒮 V` of the hermitian space `V` with signs `ε`, the derivative at zero
along `Q` of the series `V.jetSeries a f` is `a ^ l θ(v_Q ⊗ f)`. Here `θ` is the theta functional,
`realSigns E ε` gives each pair (infinite place, coordinate) the sign of the coordinate,
`v_Q = polyVector Q` is the Fock vector of `Q` for these signs, and `⊗` is `V.integrated`, the
bilinear map that integrates the action of the real Heisenberg group on `f` against `v_Q`. The
series `V.jetSeries a f` has one variable for each such pair; its coefficient at the monomial
`z ^ α` is `a ^ |α| / α! * θ(v_{z ^ α} ⊗ f)`. -/
lemma Space.jet_jetSeries_of_isHomogeneous {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {l : ℕ} (hQ : Q.IsHomogeneous l) (a : ℂ) (f : 𝒮 V) :
    jet ℂ Q (V.jetSeries a f) =
      a ^ l * V.θ (V.integrated (Fock.polyVector (realSigns E ε) Q) f) := by
  -- Write the scale as `a * 1`, take out `a ^ l` and use the formula at the scale `1`.
  rw [← mul_one a, jetSeries_mul_eq_rescale, jet_rescale hQ, jet_jetSeries_eq_theta, mul_one]
  simp only [one_smul, aeval_X_left_apply]

/-- Let `σ` be an embedding of the number field `E` into a `p`-adic field `F`, that is, a normed
algebra over `ℚ_p` that is a field, here ultrametric and not necessarily complete. The image of a
finite adele `x` under the extension of `σ` to finite adeles has norm at most one if and only if
the component of `x` at the place induced by `σ` is integral. -/
lemma norm_adeleExtension_le_one_iff {E F : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)
    {x : 𝔸f E} : ‖adeleExtension σ x‖ ≤ 1 ↔ Valued.v (evalAt (placeOfEmb σ) x) ≤ 1 := by
  -- `adeleExtension σ` is by definition the component at the place, mapped by the extension of `σ`.
  change ‖placeOfEmbExtension σ (evalAt (placeOfEmb σ) x)‖ ≤ 1 ↔ _
  exact (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one

/-- Let `d` be a prime that is `7` modulo `8`. Two CM lattices for `d` with the same invariant
`a₁` (a square root of `12 ℘(t)` for the marked point `t` of order two) have the same area. -/
lemma CMLattice.area_eq_of_a₁_eq {d : ℕ} [PrimeSevenModEight d] {C D : CMLattice d}
    (h_a₁ : C.a₁ = D.a₁) : C.area = D.area := by
  -- Each lattice contains the other, so each area is an integral multiple of the other.
  have h_multiple (C' D' : CMLattice d) (h_a₁' : C'.a₁ = D'.a₁) :
      ∃ N : ℕ, (C'.area : ℂ) = N * D'.area := by
    have h_id : D'.IsIsogeny D'.periodPair 1 1 :=
      ⟨fun x hx ↦ by rwa [one_mul], by rw [map_one, one_mul, Nat.cast_one]⟩
    obtain ⟨N, -, hN⟩ := exists_isIsogeny_of_mul_mem_lattice
      fun _ ↦ conj_isogeny_mul_mem_lattice 1 (C' := C') (D' := D') h_a₁' rfl h_id
    rw [AlgEquiv.one_apply, map_one, one_mul, one_mul] at hN
    exact ⟨N, hN⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (C.area : ℂ) = N * D.area := h_multiple C D h_a₁
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (D.area : ℂ) = N' * C.area := h_multiple D C h_a₁.symm
  have h_prod : N * N' = 1 := by
    have h_ne : (C.area : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne'
    rw [hN', ← mul_assoc, eq_comm, mul_eq_right₀ h_ne] at hN
    exact_mod_cast hN
  rw [Nat.eq_one_of_mul_eq_one_left h_prod, Nat.cast_one, one_mul] at hN'
  exact_mod_cast hN'.symm

namespace Parameters

/-- Let `y = u j` be a vector over the field `E = P.E s` of the parameters at the index `s`, a
cyclotomic extension of `K = P.K = ℚ(i√d)`, and `α = P.α s` their idele. Let `ιₚ : ℂ → ℂ_p` be the
ring homomorphism chosen by `PadicPlace p`. For a pair `x = (v, i)` of an infinite place of `E` and
a coordinate, `daggerForms u j x` is the image under `ιₚ` of the complex conjugate of `Φ_v (y i)`,
with `Φ_v : E → ℂ` the embedding that the CM type chooses at `v`. If the finite adelic vector
`α⁻¹ y` (`finiteImage (u j)`) is integral at all places above `p` (`integralAfter 1`), then the
product of `ιₚ periodFactor` and this coefficient has norm at most one. -/
lemma norm_periodFactor_mul_daggerForms_le_one {P : Parameters} {s : ℕ} {n : Type} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {J : Type} {u : J → n → P.E s} {j : J}
    (h_integral :
      finiteImage (u j) ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (x : InfinitePlace (P.E s) × n) :
    ‖ιₚ (P.periodFactor s) * daggerForms u j x‖ ≤ 1 := by
  -- The norm in question is that of the coordinate `x.2` of `α⁻¹ y` at the place given by `x.1`.
  let σ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ x.1
  have h_int : ‖adeleExtension σ (finiteImage (u j) x.2)‖ ≤ 1 := by
    have h_val : Valued.v (evalAt (placeOfEmb σ)
        (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) ((1 : 𝓞 P.K) : P.K)) *
          finiteImage (u j) x.2)) ≤ 1 := h_integral x.2 _ (natCast_mem_placeOfEmb σ)
    rw [RingOfIntegers.coe_eq_algebraMap, map_one, map_one, map_one, one_mul] at h_val
    exact (norm_adeleExtension_le_one_iff σ).2 h_val
  have h_image : finiteImage (u j) x.2 =
      ((P.α s)⁻¹).val * algebraMap (P.E s) (𝔸f (P.E s)) (u j x.2) := rfl
  have h_form : daggerForms u j x = σ (u j x.2) := by
    rw [daggerForms, dagger, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
      starRingEnd_apply, map_star_complex]
  rw [h_image, map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h_int
  rwa [norm_mul, norm_iota_periodFactor x.1, h_form]

/-- Let `P` be the fixed parameters, and `E = P.E s` the field at the index `s`, a cyclotomic
extension of `K = ℚ(i√d)`. The squared modulus of `jetScale = periodFactor * √(2π / √d) / cmPeriod`,
the scale of the Taylor series at the index `s`, is the inverse of
`bigOmega = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`. Here `γ` is Euler's constant, `χ_K` the
quadratic character of `K` and `rd_E` the root discriminant of `E`. -/
lemma norm_jetScale_sq (P : Parameters) (s : ℕ) : ‖P.jetScale s‖ ^ 2 = (P.bigOmega s)⁻¹ := by
  -- This is the formula of Chowla and Selberg for `σ = 1`: the lattice chosen as the conjugate by
  -- `1` has the invariant `a₁`, hence the area, of `cmPeriod * 𝓞_K`.
  have h_area : (P.cmCurve.galConjugate 1).area = ‖(P.cmPeriod : ℂ)‖ ^ 2 * √P.d / 2 := by
    have h_a₁ : (P.cmCurve.galConjugate 1).a₁ = P.cmCurve.a₁ :=
      P.cmCurve.galConjugate_a₁ 1
    rw [CMLattice.area_eq_of_a₁_eq h_a₁,
      QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve]
    simp only [Units.val_one, map_one, Rat.cast_one, mul_one]
  rw [← P.norm_gal_periodFactor_div_mul_areaScale_sq s h_area, jetScale, AlgEquiv.one_apply,
    div_mul_eq_mul_div]

end Parameters

end New

end GrhPort9

-- New.Derivatives.Vacuum.JetIntegrality
section GrhPort10

/-!
# Integrality of jets of theta products and stability of standard data

This file proves two facts. Let `μ_i` be linear forms that are `d` times integral forms, and let `y`
be the parameter described below. Then the derivatives at `0` of a product of series `θ(μ_i z)`,
times an integral series in the `y(μ_i z)`, are integral.
Standard data of level `δ` are stable under the Heisenberg operators of finite points that `δ`
makes integral above `p`, and under the Weil operators of finite points that are integral above
`p`. An element of `ℂ_[p]` is integral if its norm is at most `1`.

* `New.jet`: the pairing `(Q(∂) F)(0)` of a polynomial `Q` with a power series `F`.
* `New.taylorVia ιₚ C.θ`: the Taylor series at `0` of the function `θ` of the CM lattice `C`, with
  coefficients sent to `ℂ_[p]` by `ιₚ`; and `New.linearSeries c`, the linear form `∑ c_x z_x`.
* `New.CMLattice.multiSeriesRing`: the integral power series in the `y(μ_i z)`, where the parameter
  `y` is the Taylor series of `C.translatedY`.
* `New.Parameters.integralAfter δ S`: the finite adelic vectors `x` with `δ x` integral at the
  places in `S`.
* `New.Parameters.standardData V δ`: the module over `New.embValRing` spanned by the translates of
  the integral vacuum by the points that `δ` makes integral above `p`.

## Main definitions and results

* `New.CMLattice.jetRing`: the ring generated by the integral series in the `y(μ_i z)` and by the
  `θ(μ_i z)` and `(-log θ)'(μ_i z)`.
* `New.Parameters.finHeisenbergOp_mem_standardData`: standard data of level `δ` are stable under the
  Heisenberg operators of finite points that `δ` makes integral above `p`.
* `New.Parameters.omega_mem_standardData`: they are stable under the Weil operators of finite
  points integral above `p`.
-/

/-!
## Integrality of the derivatives of products of copies of `θ`

The series of `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` lies in the ring
`New.CMLattice.jetRing`.
-/

section ProductJetIntegrality

open MvPowerSeries

namespace New

/-- Let `S` be a ring of power series that is preserved by partial derivatives and whose elements
have integral constant terms, and let `φ : R →+* ℂ_[p]` have integral values. Then the jet
`(φ(Q)(∂) F)(0)` is integral for `F` in `S` and every polynomial `Q` over `R`. -/
lemma norm_jet_le_one_of_pderiv_mem {p : ℕ} [Fact p.Prime] {X : Type}
    {S : Subring (MvPowerSeries X ℂ_[p])} (h_const : ∀ F ∈ S, ‖constantCoeff F‖ ≤ 1)
    (h_deriv : ∀ F ∈ S, ∀ x : X, pderiv x F ∈ S)
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R)
    {F : MvPowerSeries X ℂ_[p]} (hF : F ∈ S) : ‖jet ℂ_[p] (Q.map φ) F‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on generalizing F with
  | C a =>
    simpa [← MvPolynomial.monomial_zero', jet_monomial] using
      (mul_le_of_le_one_left (norm_nonneg _) (hφ a)).trans (h_const F hF)
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hQ hF) (hQ' hF))
  | mul_X Q x hQ =>
    rw [map_mul, MvPolynomial.map_X, jet_mul_X]
    exact hQ (h_deriv F hF x)

namespace CMLattice

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype I] [Fintype X]
  {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`, and fix a
`p`-adic place `ιₚ` of `ℂ`. Let `θ` be the twisted translate of the sigma function of `C` by `t`,
normalised to `θ(0) = 1`, and let `g = -log θ` (`negLogTheta`), a power series over `ℂ_[p]`. Let `y`
be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of the function `C.translatedY`. Then
`d g''` lies in `integralSeriesRing`, the ring of power series in `y` with coefficients of norm at
most `1`. -/
lemma smul_derivative_derivative_negLogTheta_mem [PrimeSevenModEight d] :
    (d : ℂ_[p]) • PowerSeries.derivative (PowerSeries.derivative C.negLogTheta) ∈
      C.integralSeriesRing := by
  -- Multiplication by `√-d` maps the lattice to itself, so `√-d` is integral.
  have h_sqrt : ‖ιₚ (.I * √d)‖ ≤ 1 :=
    C.norm_le_one_of_mapsTo_lattice (C.mul_mem_of_quadInt (I_mul_sqrt_mem_quadInt d))
  have hd : (d : ℂ_[p]) = -ιₚ (.I * √d) * ιₚ (.I * √d) := by
    rw [neg_mul, ← sq, map_I_mul_sqrt_sq, neg_neg]
  have h_const : ‖(d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)‖ ≤ 1 := by
    rw [hd, mul_assoc, norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) h_sqrt).trans
      C.norm_sqrt_mul_coeff_two_negLogTheta_le_one
  have h_eq : (d : ℂ_[p]) •
      PowerSeries.derivative (PowerSeries.derivative C.negLogTheta) =
        ((d : ℂ_[p]) * (2 * PowerSeries.coeff 2 C.negLogTheta)) • (1 : PowerSeries ℂ_[p]) +
          (d : ℂ_[p]) • taylorVia ιₚ C.translatedX := by
    simp [derivative_derivative_negLogTheta, PowerSeries.smul_eq_C_mul]
  rw [h_eq]
  exact add_mem (C.isSeriesGenerator_translatedY.smul_mem h_const (one_mem _))
    (C.isSeriesGenerator_translatedY.smul_mem (IsUltrametricDist.norm_natCast_le_one _ d)
      C.taylorVia_translatedX_mem_integralSeriesRing)

/-- For a family of linear forms `μ_i`, the ring generated by `multiSeriesRing`, the integral power
series in the `y(μ_i z)`, and by the `θ(μ_i z)` and `g'(μ_i z)`, where `g = -log θ`. Here `y` is the
Taylor series of `C.translatedY`, the function `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2` for the
`2`-torsion point `t` of `C` and the square root `a₁` of `12 ℘(t)`. -/
noncomputable def jetRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  .closure (C.multiSeriesRing μ ∪
    (Set.range fun i : I ↦ (taylorVia ιₚ C.θ).subst (linearSeries (μ i))) ∪
    Set.range fun i : I ↦ (PowerSeries.derivative C.negLogTheta).subst (linearSeries (μ i)))

section Generators

variable {μ : I → X → ℂ_[p]} {F : MvPowerSeries X ℂ_[p]}

/-- The integral series in the `y(μ_i z)` lie in `jetRing`. -/
lemma mem_jetRing_of_mem_multiSeriesRing (hF : F ∈ C.multiSeriesRing μ) : F ∈ C.jetRing μ :=
  Subring.subset_closure (.inl (.inl hF))

/-- The series `θ(μ_i z)` lies in `jetRing`. -/
lemma theta_mem_jetRing (i : I) :
    (taylorVia ιₚ C.θ).subst (linearSeries (μ i)) ∈ C.jetRing μ :=
  Subring.subset_closure (.inl (.inr ⟨i, rfl⟩))

/-- The series `g'(μ_i z)`, where `g = -log θ`, lies in `jetRing`. -/
lemma derivative_negLogTheta_mem_jetRing (i : I) :
    (PowerSeries.derivative C.negLogTheta).subst (linearSeries (μ i)) ∈ C.jetRing μ :=
  Subring.subset_closure (.inr ⟨i, rfl⟩)

/-- The ring `jetRing` is stable under multiplication by integral constants. -/
lemma smul_mem_jetRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hF : F ∈ C.jetRing μ) :
    c • F ∈ C.jetRing μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C.mem_jetRing_of_mem_multiSeriesRing (C.C_mem_multiSeriesRing hc)) hF

/-- The product `∏ θ(μ_i z) ^ m i` lies in `jetRing`. -/
lemma thetaProd_mem_jetRing (m : I → ℕ) : C.thetaProd μ m ∈ C.jetRing μ :=
  prod_mem fun i _ ↦ pow_mem (C.theta_mem_jetRing i) (m i)

end Generators

/-- Let `C` be a CM lattice, and let `θ` and `y` be the Taylor series at `0` of `C.θ` and of
`C.translatedY`, read in `ℂ_[p]` through `ιₚ`. Let `μ_i z = ∑ μ i x * z_x` be linear forms, for
`i : I` and `x : X`. The ring `C.jetRing μ` is generated by the integral power series in the
`y(μ_i z)` and by the `θ(μ_i z)` and `(-log θ)'(μ_i z)`. Its elements have constant term of norm at
most `1`, because `y(0) = 0`, `θ(0) = 1` and `(-log θ)'(0) = 0`. -/
lemma norm_constantCoeff_le_of_mem_jetRing {μ : I → X → ℂ_[p]} {F : MvPowerSeries X ℂ_[p]}
    (hF : F ∈ C.jetRing μ) : ‖constantCoeff F‖ ≤ 1 := by
  suffices h_le : C.jetRing μ ≤ (valRingCp p).comap constantCoeff from h_le hF
  rw [jetRing, Subring.closure_le]
  rintro G ((hG | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact C.norm_constantCoeff_le_of_mem_multiSeriesRing hG
  · simp [constantCoeff_subst_of_constantCoeff_eq_zero, constantCoeff_linearSeries]
  · -- The constant term of `g'` is the coefficient of `z` in `g`, which vanishes.
    simp [constantCoeff_subst_of_constantCoeff_eq_zero, constantCoeff_linearSeries,
      PowerSeries.coeff_derivative,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_one_negLogTheta]

variable [PrimeSevenModEight d]

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let the
linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with coefficients of norm at most `1`. If `F`
lies in `jetRing`, then so does each partial derivative `pderiv x F`. -/
lemma pderiv_mem_jetRing {F : MvPowerSeries X ℂ_[p]} {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (hF : F ∈ C.jetRing ((d : ℂ_[p]) • ν)) (x : X) :
    pderiv x F ∈ C.jetRing ((d : ℂ_[p]) • ν) := by
  set μ : I → X → ℂ_[p] := (d : ℂ_[p]) • ν
  have hμ (i : I) (x : X) : μ i x = ν i x * d := mul_comm _ _
  have h_int (i : I) (x : X) : ‖μ i x‖ ≤ 1 := by
    simpa [hμ] using (mul_le_of_le_one_left (norm_nonneg _) (hν i x)).trans
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] d)
  induction hF using Subring.closure_induction with
  | mem G hG =>
    obtain (hG | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hG
    · exact C.mem_jetRing_of_mem_multiSeriesRing (C.pderiv_mem_multiSeriesRing h_int hG x)
    · -- With `g = -log θ` one has `θ' = -θ g'`.
      have h_eq : pderiv x ((taylorVia ιₚ C.θ).subst (linearSeries (μ i))) =
          μ i x • -((taylorVia ιₚ C.θ).subst (linearSeries (μ i)) *
            (PowerSeries.derivative C.negLogTheta).subst (linearSeries (μ i))) := by
        rw [pderiv_subst_linearSeries, derivative_taylorVia_theta,
          ← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), map_neg, map_mul]
      rw [h_eq]
      exact C.smul_mem_jetRing (h_int i x)
        (neg_mem (mul_mem (C.theta_mem_jetRing i) (C.derivative_negLogTheta_mem_jetRing i)))
    · -- The derivative is `ν_i x` times `(d g'')(μ_i z)`: the factor `d` of the linear form clears
      -- the denominator of `g''`.
      rw [pderiv_subst_linearSeries, hμ i x, mul_smul,
        ← PowerSeries.subst_smul (hasSubst_linearSeries _)]
      exact C.smul_mem_jetRing (hν i x) (C.mem_jetRing_of_mem_multiSeriesRing
        (subst_mem_multiSeriesRing μ C.smul_derivative_derivative_negLogTheta_mem i))
  | zero => simp
  | one => simp
  | add G G' _ _ hG hG' => simpa using add_mem hG hG'
  | neg G _ hG => simpa using neg_mem hG
  | mul G G' hG_mem hG'_mem hG hG' =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem hG_mem hG') (mul_mem hG'_mem hG)

/-- Let `C` be a CM lattice for a prime `d ≡ 7` modulo `8`, with `2`-torsion point `t`. Let `θ` and
`y` be the Taylor series at `0`, read in `ℂ_[p]` through `ιₚ`, of `C.θ` and of `C.translatedY`. Let
the linear forms `μ_i = d ν_i` be `d` times forms `ν_i` with integral coefficients, and let `H` be
an integral series in the `y(μ_i z)`. If `φ : R →+* ℂ_[p]` has integral values, then the jet
`(φ(Q)(∂) F)(0)` of `F = (∏ θ(μ_i z) ^ m i) ^ N * H` is integral for every polynomial `Q` over
`R`. -/
lemma norm_jet_thetaProd_pow_mul_le_one {ν : I → X → ℂ_[p]}
    (hν : ∀ (i : I) (x : X), ‖ν i x‖ ≤ 1) (m : I → ℕ) (N : ℕ)
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing ((d : ℂ_[p]) • ν))
    {R : Type} [CommRing R] {φ : R →+* ℂ_[p]} (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial X R) :
    ‖jet ℂ_[p] (Q.map φ) (C.thetaProd ((d : ℂ_[p]) • ν) m ^ N * H)‖ ≤ 1 :=
  norm_jet_le_one_of_pderiv_mem (fun _ ↦ C.norm_constantCoeff_le_of_mem_jetRing)
    (fun _ ↦ C.pderiv_mem_jetRing hν) hφ Q
    (mul_mem (pow_mem (C.thetaProd_mem_jetRing m) N) (C.mem_jetRing_of_mem_multiSeriesRing hH))

end CMLattice

end New

end ProductJetIntegrality

/-! ## Stability of standard data -/

namespace New.Parameters

open Finset Complex Matrix Space Submodule NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

/-- The standard lattice `Ôⁿ` is contained in `integralAfter δ S`: its vectors stay integral at the
places of `S` after multiplication by the integer `δ`. -/
lemma integralAfter.stdLattice_le {S : FinPlace (P.E s) → Prop} :
    stdLattice (P.E s) n ≤ integralAfter δ S := by
  intro x hx i w _
  exact mem_Ô.1 (mul_mem (coe_mem_Ô (algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ)) (hx i)) w

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} [Fact p.Prime]
  [PadicPlace p] {f : 𝒮 V}

/-- Standard data are a submodule of the space `𝒮 V` of the Weil representation of the hermitian
space `V` over `embValRing`, the ring of complex numbers whose image under `ιₚ` has norm at most
`1`. So they are stable under multiplication by such numbers. -/
lemma smul_mem_standardData_of_norm_le_one {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (hf : f ∈ standardData V δ) : c • f ∈ standardData V δ :=
  smul_mem _ (⟨c, hc⟩ : embValRing) hf

/-- Let `V` be a hermitian space over the cyclotomic extension `P.E s` of the imaginary quadratic
field `P.K`, and let `δ` be an integer of `P.K`. The integral vacuum `intVacuum V` is the vacuum
vector of `𝒮 V` times the power `vacuumScale ^ card n` of a fixed nonzero scalar. Its translate by
the Heisenberg operator of a finite adelic vector `x` with `δ x` integral above `p` is one of the
generators of the standard data of level `δ`. -/
lemma finHeisenbergOp_intVacuum_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    V.finHeisenbergOp x (intVacuum V) ∈ standardData V δ :=
  subset_span ⟨x, hx, rfl⟩

/-- The standard data `standardData V δ` are the span of the translates of the integral vacuum by
the points that `δ` makes integral above `p`. The integral vacuum is the vacuum of `𝒮 V` times
`vacuumScale ^ card n`. These data are stable under the Heisenberg operator `V.finHeisenbergOp x` of
a finite adelic vector `x` such that `δ x` is integral at the places above `p`. -/
lemma finHeisenbergOp_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (hf : f ∈ standardData V δ) : V.finHeisenbergOp x f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    -- The operators of `x` and `y` compose to that of `x + y` up to a root of unity.
    obtain ⟨y, hy, rfl⟩ := h_gen
    rw [finHeisenbergOp_finHeisenbergOp]
    exact smul_mem_standardData_of_norm_le_one (norm_map_selfDualAddChar ιₚ _).le
      (finHeisenbergOp_intVacuum_mem_standardData (add_mem hx hy))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

omit [Fact p.Prime] [PadicPlace p] in
/-- Let `g` be a finite unitary point in `integralAbove n p`, that is, integral at the places above
`p`. If `δ x` is integral above `p`, then so is `δ g x`. -/
lemma mulVec_mem_integralAfter {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal) :
    (g : Matrix n n (𝔸f (P.E s))) *ᵥ x ∈
      integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal := by
  intro i w hw
  -- At the place `w`, the vector `δ g x` is the integral matrix `g` applied to `δ x`.
  let a : 𝔸f (P.E s) := algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.K (P.E s) δ)
  have h_eq : evalAt w (a * ((g : Matrix n n (𝔸f (P.E s))) *ᵥ x) i) =
      ((Gf.atPlace w g).val *ᵥ fun j : n ↦ evalAt w (a * x j)) i := by
    have h_entry (j : n) :
        (Gf.atPlace w g).val i j = evalAt w ((g : Matrix n n (𝔸f (P.E s))) i j) := rfl
    simp [mulVec, dotProduct, mul_sum, mul_left_comm a, h_entry]
  rw [h_eq]
  exact (mulVec_mem_intVectors_iff (hg w hw)).2 (fun j ↦ hx j w hw) i

/-- The Weil operator `ω(1, g)` takes the translate by `x` of the integral vacuum `intVacuum V` to
`(finMultiplier g⁻¹)⁻¹` times the translate by `g x` of the sum of the translates of the integral
vacuum by the `g y`, where `y` runs over integral vectors modulo those that `g` keeps integral. Here
`finMultiplier` is the finite part of the scalar factor `weilMultiplier` in the definition of the
Weil operators. -/
lemma omega_finHeisenbergOp_intVacuum (g : Gf (P.E s) n) (x : n → 𝔸f (P.E s)) :
    let L : AddSubgroup (n → 𝔸f (P.E s)) := stdLattice (P.E s) n
    let M : Matrix n n (𝔸f (P.E s)) := g
    V.ω (1, g) (V.finHeisenbergOp x (intVacuum V)) =
      (finMultiplier g⁻¹)⁻¹ • V.finHeisenbergOp (M *ᵥ x)
        (∑ᶠ y : L ⧸ (L.comap M.mulVecLin).addSubgroupOf L,
          V.finHeisenbergOp (M *ᵥ y.out.val) (intVacuum V)) := by
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  simp [← h_coeff, intVacuum, omega_vacElem_sum, ← smul_finsum,
    smul_comm (P.vacuumScale s ^ Fintype.card n)]

/-- Standard data of level `δ` are stable under the Weil operator `ω(1, g)` of a finite unitary
point `g` in `integralAbove n p`. -/
lemma omega_mem_standardData {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    (hf : f ∈ standardData V δ) : V.ω (1, g) f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, hx, rfl⟩ := h_gen
    -- The image is a multiple of the translate by `g x` of a sum of translates of the vacuum by the
    -- `g y`, with `y` integral. The factor is a unit, as `g⁻¹` is integral above `p` too.
    have h_unit : ‖ιₚ (finMultiplier g⁻¹)⁻¹‖ = 1 := by
      simp [norm_finMultiplier_eq_one (inv_mem hg)]
    rw [omega_finHeisenbergOp_intVacuum]
    refine smul_mem_standardData_of_norm_le_one h_unit.le
      (finHeisenbergOp_mem_standardData (mulVec_mem_integralAfter hg hx) ?_)
    exact finsum_induction (· ∈ standardData V δ) (zero_mem _) (fun _ _ ↦ add_mem) fun y ↦
      finHeisenbergOp_intVacuum_mem_standardData
        (mulVec_mem_integralAfter hg (integralAfter.stdLattice_le y.out.property))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

end New.Parameters

end GrhPort10
