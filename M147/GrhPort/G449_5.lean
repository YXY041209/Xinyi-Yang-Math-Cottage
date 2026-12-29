module

public import Lib.PadicHodge.Kisin.PeriodMatrixBasis
public import GrhPort.G441_8
public import Lib.PadicHodge.ArtinSchreierSequence
public import Lib.PadicHodge.Kisin.PeriodMatrixFrame
public import Lib.PadicHodge.RadiusLemma
public import Lib.General.LinearAlgebra.MatrixNormBounds

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.PadicHodge.Kisin.KummerChartDeRham
section GrhPort0

/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open Period Polynomial FrobGroup ValuationRing NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

/-- The submonoid of ℤ × Γ consisting of the elements (0,g) with g in the subgroup Γ' of the
Kummer chart. -/
def galMonoid : Submonoid (FrobGroup Γ) := MonoidHom.mrange (inr.comp k.subgroup.subtype)

/-- The element δ = zτ of A_inf, where z is the coordinate of the Kummer chart. -/
def zTau : Ainf := tau * k.z

lemma val_frobE : (k.frobE a).val = φ ^ a • k.E := by
  rw [phi_pow_smul]
  exact k.coe_phi_pow a k.E

/-- The prime p does not divide p_a = φ^a E in A_inf. -/
lemma not_p_dvd_val_frobE : ¬↑p ∣ (k.frobE a).val := by
  -- Undoing `φ ^ a` would give `p ∣ E`, and `E` divides `ξ`.
  rintro ⟨y, hy⟩
  have h_E : k.E.val = ↑p * ((φ ^ a)⁻¹ • y) := by
    simpa [val_frobE, ← eq_inv_smul_iff] using hy
  exact not_p_dvd_xi ((Dvd.intro _ h_E.symm).trans k.associated_E_xi.dvd)

/-- The image in W(C^♭) of p_a = φ^a(E), as a unit; it is invertible because p does not divide
p_a in A_inf. -/
def frobEUnit : WittCFlatˣ := (isUnit_algebraMap_wittCFlat_of_not_p_dvd
  (not_p_dvd_val_frobE a)).unit

/-- The image in W(C^♭) of δ = zτ, as a unit; it is invertible because p divides neither z nor τ
in A_inf. -/
def zTauUnit : WittCFlatˣ :=
  (isUnit_algebraMap_wittCFlat_of_not_p_dvd
    (Ainf.prime_p.not_dvd_mul not_p_dvd_tau k.not_p_dvd_z)).unit

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

@[simp high]
lemma frobE_ne_zero : (k.frobE a).val ≠ 0 := fun h ↦ not_p_dvd_val_frobE a (by simp [h])

/-- Bound for the different of a chart: write the Kummer chart as S = Λ⟦z⟧ ⊂ A_inf with
Λ = `WittFq k.f` (Witt vectors of a finite field), let E = `k.E` ∈ S be the image of X^e A + p, and
let e be the ramification index of the chart. Then there is a polynomial P over Λ with E ∣ P(z) in S
such that θ(P'(z)) divides p^d in O_C, where θ : A_inf → O_C is Fontaine's map, where
d = `differentBound` is 0 if e = 1 and v_p(e) + 1 otherwise. -/
lemma exists_derivative_dvd_p_pow :
    ∃ P : (WittFq k.f)[X],
      k.E ∣ aeval k.z P ∧ theta (aeval k.z P.derivative).val ∣ p ^ k.differentBound := by
  -- Take `P = X ^ e - R`, with `R` the remainder of `z ^ e` modulo `E`. If `θ (P'(z))` did not
  -- divide `p ^ (v_p e + 1)`, this power would divide `P'`, whose top coefficient is `e`.
  -- Weierstrass division: `rem s` is the one polynomial of degree `< e` with `E ∣ s - (rem s)(z)`.
  have h_division : ∀ s : k.S, ∃ r : (WittFq k.f)[X]_k.e, k.frobE 0 ∣ s - r.val.aeval k.z ∧
      ∀ r' : (WittFq k.f)[X]_k.e, k.frobE 0 ∣ s - r'.val.aeval k.z → r' = r :=
    k.weierstrass_division 0 (one_mul k.e)
  choose rem h_rem h_uniq using h_division
  set R : (WittFq k.f)[X] := (rem (k.z ^ k.e)).val
  have hR : k.frobE 0 ∣ k.z ^ k.e - R.aeval k.z := h_rem (k.z ^ k.e)
  have hR_deg : ∀ i, k.e ≤ i → R.coeff i = 0 := by
    simpa [degreeLT] using (rem (k.z ^ k.e)).property
  have hP_dvd : k.E ∣ aeval k.z (X ^ k.e - R) := by simpa [Chart.frobE] using hR
  refine ⟨X ^ k.e - R, hP_dvd, ?_⟩
  unfold differentBound
  split_ifs with he_one
  · -- for `e = 1` the remainder `R` is a constant, so `P' = 1`
    have hR_derivative : R.derivative = 0 := by
      ext i
      simp [coeff_derivative, hR_deg (i + 1) (by omega)]
    simp [he_one, hR_derivative]
  set m : ℕ := padicValNat p k.e + 1
  -- divisibility in `O_C` is total, so it suffices to exclude `p ^ m ∣ θ (P'(z))`
  refine (dvd_total _ _).resolve_right fun h_dvd ↦ ?_
  apply pow_succ_padicValNat_not_dvd (p := p) (NeZero.ne k.e)
  -- the quotient can be taken in `S` modulo `E`: apply `exists_frobE_dvd_sub_of_dvd` to an
  -- `S`-linear retraction of `A_inf` onto `S`
  have h_theta_zero (r : Ainf) : thetaPhiInv 0 r = theta r := by
    simpa using thetaPhiInv_phi_pow 0 r
  have h_dvd_zero : thetaPhiInv 0 ((p ^ m : k.S) : Ainf) ∣
      thetaPhiInv 0 (aeval k.z (X ^ k.e - R).derivative).val := by simpa [h_theta_zero] using h_dvd
  -- (the type of `hx` is left to the elaborator: stated, it sends the check into long unfolding)
  obtain ⟨x, hx⟩ := k.exists_frobE_dvd_sub_of_dvd 0 k.coord₀ (p ^ m) _ h_dvd_zero
  rw [k.coord₀_coe] at hx
  -- `P'` and `p ^ m • rem x` have degree `< e` and are both remainders of `p ^ m * x` modulo `E`
  have h_deg : (X ^ k.e - R).derivative ∈ (WittFq k.f)[X]_k.e := by
    simp only [degreeLT, Submodule.mem_iInf, LinearMap.mem_ker, lcoeff_apply]
    intro i hi
    simp [coeff_derivative, coeff_X_pow, hR_deg (i + 1) (by omega), show i + 1 ≠ k.e by omega]
  -- the polynomials are left to unification: written out, elaboration times out
  have h_left : (⟨_, h_deg⟩ : (WittFq k.f)[X]_k.e) = rem (p ^ m * x) :=
    h_uniq (p ^ m * x) ⟨_, h_deg⟩ (dvd_sub_comm.mp hx)
  have h_mul : k.frobE 0 ∣ p ^ m * x - (p ^ m • rem x).val.aeval k.z := by
    simpa [mul_sub] using (h_rem x).mul_left (p ^ m)
  have h_right : p ^ m • rem x = rem (p ^ m * x) := h_uniq (p ^ m * x) _ h_mul
  have h_eq : (X ^ k.e - R).derivative = p ^ m • (rem x).val :=
    congrArg Subtype.val (h_left.trans h_right.symm)
  -- the coefficient of `X ^ (e - 1)` in `P'` is `e`, so `p ^ m` divides `e` in `Λ`
  have h_coeff : ((p ^ m : ℕ) : WittFq k.f) ∣ (k.e : WittFq k.f) := by
    have h_top : (X ^ k.e - R).derivative.coeff (k.e - 1) = (k.e : WittFq k.f) := by
      simp [coeff_derivative, hR_deg, NeZero.one_le]
    refine ⟨(rem x).val.coeff (k.e - 1), ?_⟩
    let coeff : (WittFq k.f)[X] →+ WittFq k.f :=
      { toFun := fun P ↦ P.coeff (k.e - 1)
        map_zero' := coeff_zero _
        map_add' := fun P Q ↦ coeff_add P Q _ }
    have h := congrArg coeff h_eq
    change (X ^ k.e - R).derivative.coeff (k.e - 1) = coeff (p ^ m • (rem x).val) at h
    rw [h_top, map_nsmul, nsmul_eq_mul] at h
    exact h
  -- pass from `Λ` to `O_C` by `θ`, and on to `ℕ` by `p`-adic norms
  have h_coeff_OC : ((p ^ m : ℕ) : OC) ∣ (k.e : OC) := by
    simpa using (theta.comp (algebraMap (WittFq k.f) Ainf)).map_dvd h_coeff
  have h_norm : ‖((k.e : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    simpa [← PadicComplex.norm_extends', valRingCp.dvd_iff_norm_le, norm_p_eq_inv] using h_coeff_OC
  have h_nat : p ^ m ∣ k.e := by
    exact_mod_cast (Padic.norm_int_le_pow_iff_dvd _ _).mp h_norm
  simpa only [m, Nat.padicValNat_def] using h_nat

/-- The subgroup Γ', with the restriction of j, is a group over G_p: its image is open. -/
@[simps]
instance : OverGp k.subgroup p where
  toGp := toGp.comp k.subgroup.subtype
  isOpen_range :=
    ⟨Subgroup.isOpen_of_mem_nhds _ (nhds_one_le_map_nearOne Γ (nearOne_le fun g ↦ ⟨g, rfl⟩))⟩

lemma not_frobE_dvd_p (a : ℕ) : ¬(k.frobE a).val ∣ p := by simp [frobE_dvd_iff, NeZero.ne]

lemma frobE_dvd_phi_pow_tau (h_lt : a < b) : (k.frobE a).val ∣ φ ^ b • tau := by
  -- Write `b` as `a + c + 1`: `thetaPhiInv a` sends `φ ^ (a + c + 1) τ` to `θ (φ ^ c μ) = 0`, as
  -- `φ τ = μ`.
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = a + c + 1 := Nat.exists_eq_add_of_lt h_lt
  simp [pow_add, mul_smul, phi_smul_ainf, phi_pow_smul c, frobE_dvd_iff]

/-- For a ≠ b, the element p_a = φ^a E does not divide p_b = φ^b E in A_inf. -/
lemma not_frobE_dvd_frobE_of_ne (h_ne : a ≠ b) : ¬(k.frobE a).val ∣ k.frobE b := by
  -- Both elements are prime, so each would divide the other. The one of smaller index divides
  -- `φ ^ n τ`, with `n` the larger index; the one of index `n` does not.
  intro h_dvd
  have prime (n : ℕ) : Prime (k.frobE n).val := by
    simp [Prime, isUnit_iff_dvd_one, frobE_dvd_iff]
  have not_dvd (n : ℕ) : ¬(k.frobE n).val ∣ φ ^ n • tau := by simp [frobE_dvd_iff]
  obtain hab | hba := h_ne.lt_or_gt
  · exact not_dvd b (((prime a).associated_of_dvd (prime b) h_dvd).dvd'.trans
      (frobE_dvd_phi_pow_tau hab))
  · exact not_dvd a (h_dvd.trans (frobE_dvd_phi_pow_tau hba))

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

/-- The coordinate z is a Teichmüller lift, so φ^a z = z^(p^a). -/
lemma phi_pow_smul_z : φ ^ a • k.z.val = k.z ^ p ^ a := by simp [phi_pow_smul, k.z_eq_teichmuller]

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

/-- Let Γ' be the subgroup of Γ of index prime to p attached to the Kummer chart S = Λ⟦z⟧, and let g
be in the Galois monoid, that is, an element (0, γ) of ℤ × Γ with γ ∈ Γ', acting through γ. Then for
every s ∈ S, the element zτ·E divides gs − s in A_inf, where zτ = `zTau` and z is the coordinate of
the chart. -/
lemma zTau_mul_E_dvd_smul_sub (s : k.S) : k.zTau * k.E ∣ g • s - s := by
  -- As `τ E` is associated to `μ` and `g` fixes the constants, it is enough that `z μ ∣ g z - z`.
  obtain ⟨_, γ, rfl⟩ := g
  obtain ⟨h_const, h_fix⟩ : FixesLambda k.f (toGp (γ : Γ)) ∧
      toGp (γ : Γ) • theta k.z = theta k.z := fixes γ
  have hz : theta k.z ≠ 0 := k.theta_z_ne_zero
  grw [zTau, mul_rotate, mul_assoc, k.associated_E_mul_tau_mu.dvd]
  apply k.dvd_smul_sub_of_fixesLambda _ h_const
  -- `z = [ϖ]` and `g z = [ϖ']` with `ϖ' = g ϖ`; `ϖ'` has the same untilt as `ϖ`, so `ϖ' = ϖ η`.
  -- `erw` sees through the coercion of `z` from `S` to `A_inf`.
  erw [← theta_smul, k.z_eq_teichmuller, smul_teichmuller] at *
  generalize MonoidHom.inr (Multiplicative ℕ) (Gp p) (toGp (γ : Γ)) • k.varpiFlat = ϖ'
    at h_fix ⊢
  change theta (WittVector.teichmuller p ϖ') = theta (WittVector.teichmuller p k.varpiFlat) at h_fix
  change WittVector.teichmuller p k.varpiFlat * mu ∣
    WittVector.teichmuller p ϖ' - WittVector.teichmuller p k.varpiFlat
  have h_untilt_dvd : k.varpiFlat.untilt ∣ ϖ'.untilt := by simpa using h_fix.symm.dvd
  obtain ⟨η, hη⟩ : k.varpiFlat ∣ ϖ' := Variety.untilt_dvd_iff.mp h_untilt_dvd
  -- `η` has untilt `1`, as `ϖ` and `ϖ η` have the same nonzero untilt; so `θ (φ ^ n ([η] - 1)) = 0`
  -- for all `n`, which makes `[η] - 1` a multiple of `μ` (`mu_dvd_of_theta_frobEnd`)
  have hη_one : η.untilt = 1 := by
    have h_untilt : k.varpiFlat.untilt * η.untilt = k.varpiFlat.untilt := by simpa [hη] using h_fix
    have h_ne : k.varpiFlat.untilt ≠ 0 := by simpa using hz
    exact (mul_eq_left₀ h_ne).mp h_untilt
  have h_theta (j : ℕ) : theta (frobEnd^[j] (WittVector.teichmuller p η - 1)) = 0 := by
    simp [hη_one]
  have h_mu : mu ∣ WittVector.teichmuller p η - 1 := mu_dvd_of_theta_frobEnd h_theta
  rw [hη, map_mul, ← mul_sub_one]
  exact mul_dvd_mul_left _ h_mu

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open Period Algebra IntermediateField algebraAdjoinAdjoin BdRPlus Submodule FrobGroup Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

/-- The ring homomorphism `A_inf → B_dR` that sends `r` to the image of `φ^{-a} r`. -/
def phiInvToBdR : Ainf →+* BdR :=
  (algebraMap Ainf BdR).comp (MulSemiringAction.toRingHom (FrobGroup Γ) Ainf (φ ^ a)⁻¹)

/-- The subfield `𝒦_a` of `B_dR` generated over the fixed field of `Γ'` by the products
`b * φ^{-a} s` with `b` in `S_B` and `s` in `S`. It is the field generated by the images of `S_B`
and of `φ^{-a} S`, see `KummerChart.valueField_eq_adjoin_union`. -/
def KummerChart.valueField : IntermediateField (localFieldOf k.subgroup) BdR :=
  IntermediateField.adjoin (localFieldOf k.subgroup)
    (Set.range fun q : k.bicommutant × k.S ↦
      algebraMap k.bicommutant BdR q.1 * phiInvToBdR a q.2)

variable {a}

omit [KummerChart Γ] in
@[simp] lemma phiInvToBdR_eq_zero_iff : phiInvToBdR a r = 0 ↔ r = 0 := by
  simp [phiInvToBdR, inv_smul_eq_iff]

omit Γ k in
lemma smul_mem_hodgeFil (g : Gp p) (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n := by
  -- `g` multiplies `tUnit ^ n` by a scalar (`smul_tUnit_zpow`)
  obtain ⟨y, rfl⟩ := mem_hodgeFil.mp hx
  -- `↓` rewrites `g • tUnit ^ n` by `smul_tUnit_zpow` before `simp` splits the power
  simp [↓smul_mul', ↓smul_tUnit_zpow, smul_of_tower_mem, mem_hodgeFil]

namespace KummerChart

variable (g : k.galMonoid)

/-- The Galois monoid acts on B_dR through the Galois group G_p. -/
instance : MulSemiringAction k.galMonoid BdR := .compHom _ ((toGp.comp snd).domRestrict _)

/-- The action of the Galois monoid on B_dR is compatible with its action on A_inf. -/
instance : SMulDistribClass k.galMonoid Ainf BdR := ⟨fun ⟨_, γ, rfl⟩ ↦ smul_distrib_smul (toGp γ)⟩

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

lemma galMonoid_smul_mem_hodgeFil (hx : x ∈ hodgeFil n) : g • x ∈ hodgeFil n :=
  smul_mem_hodgeFil _ hx

/-- For r in A_inf, the image of φ^{−a}(r) in B_dR lies in tB_dR^+ if and only if φ^a(E) divides
r in A_inf. -/
lemma phiInvToBdR_mem_hodgeFil_one_iff :
    phiInvToBdR a r ∈ hodgeFil 1 ↔ (k.frobE a : Ainf) ∣ r :=
  algebraMap_mem_hodgeFil_one_iff.trans (by simp [frobE_dvd_iff, ← thetaPhiInv_phi_pow a])

/-- Let `r` in A_inf be prime to `φ^a E`. Then for every integer `m` and every `y` in B_dR, the
product of `(φ^{-a} r)^m` and `y` lies in Fil^n = t^n B_dR^+ exactly when `y` does. -/
lemma mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr : ¬(k.frobE a : Ainf) ∣ r) (m : ℤ) :
    phiInvToBdR a r ^ m * y ∈ hodgeFil n ↔ y ∈ hodgeFil n := by
  -- `phiInvToBdR a r` comes from a unit of `BdRPlus`: a non-unit lies in `hodgeFil 1`, which
  -- forces `k.frobE a ∣ r`.
  have hu : IsUnit (algebraMap Ainf BdRPlus ((φ ^ a)⁻¹ • r)) :=
    isUnit_iff.mpr fun h_fil ↦
      hr (phiInvToBdR_mem_hodgeFil_one_iff.mp (algebraMap_mem_hodgeFil_one_iff.mpr h_fil))
  have h_unit : phiInvToBdR a r = algebraMap BdRPlus BdR hu.unit := rfl
  have h_smul : phiInvToBdR a r ^ m * y = hu.unit ^ m • y := by
    cases m <;> simp [h_unit, Units.smul_def, smul_def']
  rw [h_smul, smul_mem_iff']

/-- For every integer m, let u be the image in B_dR of φ^{−a}(φ^a E), that is, of E. Then u^m lies
in Fil^m = t^m B_dR^+. -/
lemma phiInvToBdR_frobE_zpow_mem_hodgeFil (a : ℕ) (m : ℤ) :
    phiInvToBdR a (k.frobE a) ^ m ∈ hodgeFil m := by
  -- `phiInvToBdR a (k.frobE a)` is the image of `E`, and `E w = t` for a unit `w` of `BdRPlus`.
  obtain ⟨w, hw⟩ : Associated (algebraMap Ainf BdRPlus k.E) tPeriod :=
    (k.associated_E_xi.map _).trans associated_xi_tPeriod
  refine mem_hodgeFil.mpr ⟨↑(w ^ m)⁻¹, ?_⟩
  cases m <;>
    simp [phiInvToBdR, val_frobE, tUnit, ← hw, mul_pow, field, ← IsScalarTower.algebraMap_apply]

lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a :=
  subset_adjoin _ _ ⟨(1, s), by simp⟩

lemma algebraMap_bicommutant_mem_valueField (b : k.bicommutant) :
    algebraMap k.bicommutant BdR b ∈ valueField a :=
  subset_adjoin _ _ ⟨(b, 1), by simp⟩

/-- The field `𝒦_a` is generated by the images of `S_B` and of `φ^{-a} S`. -/
lemma valueField_eq_adjoin_union :
    valueField a = IntermediateField.adjoin (localFieldOf k.subgroup)
      (Set.range (algebraMap k.bicommutant BdR) ∪ Set.range fun s : k.S ↦ phiInvToBdR a s) := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.forall_mem_range.mpr fun (b, s) ↦
      mul_mem (subset_adjoin _ _ (.inl ⟨b, rfl⟩)) (subset_adjoin _ _ (.inr ⟨s, rfl⟩)))
  · exact IntermediateField.adjoin_le_iff.mpr (Set.union_subset
      (Set.forall_mem_range.mpr algebraMap_bicommutant_mem_valueField)
      (Set.forall_mem_range.mpr phiInvToBdR_mem_valueField))

/-- The image in B_dR of an element `s` of S is the image of `s` under S_B → B_dR: both maps
factor through B^+. -/
private lemma algebraMap_ainf_eq_algebraMap_bicommutant (s : k.S) :
    algebraMap Ainf BdR s =
      algebraMap k.bicommutant BdR ⟨Chart.ainfToBPlus s, k.ainfToBPlus_mem_bicommutant s⟩ :=
  rfl

/-- The field `𝒦_0` is contained in `𝒦_a`. -/
lemma valueField_zero_le : valueField 0 ≤ valueField a := by
  rw [valueField_eq_adjoin_union (a := 0)]
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    (Set.forall_mem_range.mpr algebraMap_bicommutant_mem_valueField)
    (Set.forall_mem_range.mpr fun s ↦ ?_))
  -- At level `0` the image of `S` lies in the image of `S_B`.
  rw [show phiInvToBdR 0 (s : Ainf) = algebraMap Ainf BdR s by simp [phiInvToBdR],
    algebraMap_ainf_eq_algebraMap_bicommutant]
  exact algebraMap_bicommutant_mem_valueField _

/-- An element of `B_dR` fixed by `Γ'` lies in `Fil⁰` and in `𝒦₀`. -/
lemma mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed
    (h_fixed : ∀ g : k.subgroup, x = toGp (g : Γ) • x) :
    x ∈ hodgeFil 0 ∧ x ∈ valueField 0 := by
  -- Tate–Sen: a fixed element of `BdR` is a constant `c` in the fixed field of `toGp Γ'`.
  obtain ⟨c, hc⟩ : ∃ c : localFieldOf k.subgroup,
      x - algebraMap (localFieldOf k.subgroup) BdR c ∈ (⊥ : Submodule BdRPlus BdR) :=
    BdR.exists_sub_mem_of_smul_sub_mem _ ⊥ fun g ↦ sub_eq_zero.mpr (h_fixed g).symm
  rw [sub_eq_zero.mp ((Submodule.mem_bot BdRPlus).mp hc)]
  exact ⟨algebraMap_mem_hodgeFil_zero, (valueField 0).algebraMap_mem c⟩

@[simp]
lemma coord₀_one : k.coord₀ 1 = 1 := k.coord₀_coe 1

/-- Let `f : A_inf → S` be `S`-linear, and let the `v l` lie in `𝒦_a` = `valueField a`, the subfield
of `B_dR` generated over the fixed field of Γ' by the images of `S_B` and of φ^{-a} S. If the sum of
the `φ^{-a} (r l) * v l` lies in a `B_dR^+`-submodule `W` of `B_dR`, then so does the sum of the
`φ^{-a} (f (r l)) * v l`. -/
lemma sum_phiInvToBdR_map_mul_mem_of_mem_valueField (f : Ainf →ₗ[k.S] k.S) {ι : Type*} [Fintype ι]
    (v : ι → BdR) (r : ι → Ainf) (hv : ∀ l : ι, v l ∈ valueField a) {W : Submodule BdRPlus BdR}
    (h_sum : ∑ l : ι, phiInvToBdR a (r l) * v l ∈ W) :
    ∑ l : ι, phiInvToBdR a (f (r l)) * v l ∈ W := by
  -- Let `A` be the algebra generated over the constants by the products `b * φ^{-a} s`.
  let prod : k.bicommutant × k.S →* BdR := (algebraMap k.bicommutant BdR).toMonoidHom.coprod
    ((phiInvToBdR a).domRestrict k.S).toMonoidHom
  let A : Subalgebra (localFieldOf k.subgroup) BdR :=
    Algebra.adjoin (localFieldOf k.subgroup) (Set.range prod)
  -- Clear denominators: `𝒦_a` is the fraction field of `A`.
  obtain ⟨d, w, hw⟩ : ∃ (d : BdR) (w : ι → A), ∀ l, d * w l = v l := by
    obtain ⟨d, hd⟩ : ∃ d : nonZeroDivisors A, ∀ l : ι, IsLocalization.IsInteger A
        ((d : A) • (⟨v l, hv l⟩ : IntermediateField.adjoin (localFieldOf k.subgroup)
          (Set.range prod))) :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) _
    choose w hw using hd
    refine ⟨(((d : A) : BdR))⁻¹, w, fun l ↦ ?_⟩
    -- `using!`: the map from `A` to its field of fractions is the inclusion, seen only by unfolding
    simpa [Subtype.ext_iff, smul_def' (d : A), ← inv_mul_eq_iff_eq_mul₀] using! hw l
  -- The products form a monoid, so they span `A` over the constants.
  have h_span (l : ι) : ∃ (q : Finset (k.bicommutant × k.S)) (c : q → localFieldOf k.subgroup),
      ∑ i : q, c i • prod i = w l := by
    have h_mem : (w l : BdR) ∈ span (localFieldOf k.subgroup) (prod '' Set.univ) := by
      simpa using (adjoin_eq_span _ (Set.range prod)).le (w l).property
    obtain ⟨q, -, c, hc⟩ := (mem_span_image_iff_exists_fun _).mp h_mem
    exact ⟨q, c, hc⟩
  choose q c hc using h_span
  -- The conjugate `f' = φ^{-a} ∘ f ∘ φ^a` is again `S`-linear.
  let f' : Ainf →ₗ[k.S] Ainf :=
    { toFun x := (φ ^ a)⁻¹ • f (φ ^ a • x)
      map_add' := by simp
      map_smul' s x := by
        simpa [smul_def', inv_smul_eq_iff, Subtype.ext_iff] using
          f.map_smul ⟨φ ^ a • s, by simp [phi_pow_smul, ← k.coe_phi_pow]⟩ (φ ^ a • x) }
  -- Applying the extension of `f'` to `BPlus` to the terms `b * φ^{-a} (s * r l)` multiplies
  -- their sum, weighted by the `c`, by some `u` in `BdRPlus`. The extension is linear over
  -- `bicommutant` and sends such a term to `b * φ^{-a} s * φ^{-a} (f (r l))`.
  obtain ⟨u, h_mul⟩ : ∃ u : BdRPlus, ∑ l, w l * phiInvToBdR a (f (r l)) =
      (∑ l, w l * phiInvToBdR a (r l)) * algebraMap BdRPlus BdR u := by
    let term (l : ι) (bs : k.bicommutant × k.S) : BPlus :=
      bs.fst * Chart.ainfToBPlus ((φ ^ a)⁻¹ • bs.snd • r l)
    obtain ⟨u, hu⟩ : ∑ i : Σ l, q l, algebraMap (PadicAlgCl p) BdRPlus (c i.fst i.snd) *
          algebraMap BPlus BdRPlus (term i.fst i.snd) ∣
        ∑ i : Σ l, q l, algebraMap (PadicAlgCl p) BdRPlus (c i.fst i.snd) *
          algebraMap BPlus BdRPlus (k.extendToBPlus f' (term i.fst i.snd)) :=
      k.isChartOf.dvd_extendToBPlus _ (fun i : Σ l, q l ↦ (c i.fst i.snd).property) f'
        fun i ↦ term i.fst i.snd
    -- evaluate the extension of `f'` on each term; it is linear over `bicommutant`
    simp [term, f', k.extendToBPlus_mul, k.extendToBPlus_ainfToBPlus,
      -not_isEmpty_of_nonempty] at hu
    refine ⟨u, ?_⟩
    -- regroup the sum over the pairs `(l, i)`; the two sides then agree only up to the maps
    -- `B^+ → B_dR^+ → B_dR` and `S_B → B_dR`, which `simp` does not identify without unfolding
    with_unfolding_all
      simpa [← hc, prod, sum_mul, sum_sigma', smul_def', mul_assoc,
        -not_isEmpty_of_nonempty] using!
        congr(algebraMap BdRPlus BdR $hu)
  -- Multiply by `d`: the new sum is `u` times the old one.
  have h_scale (z : ι → BdR) : ∑ l, z l * v l = d * ∑ l, w l * z l := by
    simp only [← hw, mul_sum, mul_assoc, mul_comm (z _)]
  have h_new : ∑ l, phiInvToBdR a (f (r l)) * v l = u • ∑ l, phiInvToBdR a (r l) * v l := by
    rw [h_scale, h_scale, h_mul, Algebra.smul_def]
    ring
  rw [h_new]
  exact smul_mem W u h_sum

/-- Let `g` and `t 0, …, t (m - 1)` be elements of the Galois monoid of the chart, that is, elements
(0, γ) of ℤ × Γ with γ in the subgroup Γ', each acting through γ. Let `x` be an element of `𝒦_a`
(the subfield of `B_dR` generated over the fixed field of Γ' by `S_B` and φ^{-a} S) that lies in
Fil⁰ = B_dR^+. Suppose that for every `s` in `S`, `φ^a E` divides `g (∑ l, t l s) - ∑ l, t l s` in
A_inf; then `g (∑ l, t l x) - ∑ l, t l x` lies in Fil¹ = t B_dR^+. -/
lemma smul_sub_mem_hodgeFil_of_valueField {m : ℕ} (t : Fin m → k.galMonoid)
    (hx : x ∈ valueField a) (hx_int : x ∈ hodgeFil 0)
    (hg : ∀ s : k.S,
      (k.frobE a : Ainf) ∣ g • ∑ l : Fin m, t l • (s : Ainf) - ∑ l : Fin m, t l • (s : Ainf)) :
    g • ∑ l : Fin m, t l • x - ∑ l : Fin m, t l • x ∈ hodgeFil 1 := by
  -- By density, `p ^ e * x ≡ r` modulo `hodgeFil 1` for some `e` and some `r` in `Ainf`.
  obtain ⟨y, hy⟩ : ∃ y : BdRPlus, algebraMap BdRPlus BdR y = x := by
    simpa using mem_hodgeFil.mp hx_int
  obtain ⟨e, r, hr⟩ : ∃ e : ℕ, ∃ r : Ainf,
      algebraMap Ainf BdRPlus xi ^ 1 ∣ p ^ e * y - algebraMap Ainf BdRPlus r :=
    y.exists_Ainf_approx 1
  -- Read this as a relation with coefficients `1`, `φ ^ a • r` between `p ^ e • x` and `-1`, and
  -- apply the retraction `k.coord₀ : Ainf → S` to the coefficients: `r` is replaced by `φ^{-a} s`.
  let s : k.S := k.coord₀ (φ ^ a • r)
  have h_rel : ∑ l : Fin 2, phiInvToBdR a (![1, φ ^ a • r] l) * ![p ^ e • x, -1] l ∈
      hodgeFil 1 := by
    simpa [phiInvToBdR, ← hy, sub_eq_add_neg, IsScalarTower.algebraMap_apply Ainf BdRPlus BdR] using
      algebraMap_mem_hodgeFil_iff_xi_pow_dvd.mpr hr
  have approx : p ^ e • x - phiInvToBdR a s ∈ hodgeFil 1 := by
    simpa [← sub_eq_add_neg] using sum_phiInvToBdR_map_mul_mem_of_mem_valueField k.coord₀
      ![p ^ e • x, -1]
      ![1, φ ^ a • r] (Fin.forall_fin_two.mpr ⟨nsmul_mem hx (p ^ e), neg_mem (one_mem _)⟩) h_rel
  -- By `hg` the claim holds for `φ^{-a} s`, hence for `p ^ e • x`; `p` is prime to `k.frobE a`.
  refine (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_p a) e).mp ?_
  have h_fix_s :
      phiInvToBdR a (g • ∑ l, t l • (s : Ainf) - ∑ l, t l • (s : Ainf)) ∈ hodgeFil 1 :=
    phiInvToBdR_mem_hodgeFil_one_iff.mpr (hg s)
  have approx_sum : ∑ l, t l • (p ^ e • x - phiInvToBdR a s) ∈ hodgeFil 1 :=
    sum_mem fun l _ ↦ galMonoid_smul_mem_hodgeFil (t l) approx
  have h_fix_approx : g • ∑ l, t l • (p ^ e • x - phiInvToBdR a s) ∈ hodgeFil 1 :=
    galMonoid_smul_mem_hodgeFil g approx_sum
  -- `p ^ e` times the claim is the sum of `h_fix_approx` and `h_fix_s` minus `approx_sum`
  simpa [mul_sub, mul_sum, smul_sum, smul_sub, ← sub_eq_add_neg] using
    sub_mem (add_mem h_fix_approx h_fix_s) approx_sum

end KummerChart

end New.Lift

end

end GrhPort0

-- Lib.PadicHodge.Kisin.Modules
section GrhPort1

/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open Period WittVector Submodule Set FrobGroup Module Fintype Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

/-- The actions of ℤ_p and of A_inf on W(C^♭) commute. -/
instance : SMulCommClass ℤ_[p] Ainf WittCFlat := inferInstance

/-! ### Saturation of a submodule -/

/-- The saturation of a submodule P of X by a submonoid M: the x in X with mx in P for some m in
M. -/
def saturateBy (M : Submonoid R) (P : Submodule R X) : Submodule R X :=
  -- the preimage of the `M`-torsion of `X ⧸ P`, with its carrier written out
  ((torsion' R (X ⧸ P) M).comap P.mkQ).copy {x : X | ∃ r ∈ M, r • x ∈ P}
    (by simp [← Quotient.mk_smul])

lemma mem_saturateBy_of_mem {M : Submonoid R} {x : X} (hx : x ∈ Q) : x ∈ saturateBy M Q :=
  ⟨1, one_mem M, by simpa using hx⟩

/-- If `r` divides an element `s` of `M` and `r • x` lies in the saturation of `Q` by `M`, then
so does `x`. -/
lemma mem_saturateBy_of_smul {M : Submonoid R} {r s : R} {x : X} (hrs : r ∣ s) (hs : s ∈ M)
    (hx : r • x ∈ saturateBy M Q) : x ∈ saturateBy M Q := by
  obtain ⟨c, rfl⟩ := hrs
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ M, a • r • x ∈ Q := hx
  -- `(a * (r * c)) • x = c • a • r • x`
  exact ⟨a * (r * c), mul_mem ha hs, by simpa [mul_smul, smul_comm c] using smul_mem Q c hax⟩

/-- Induction on the saturation by the monoid generated by the f(a): a property that holds on Q
and passes from f(a)·x to x holds on all of the saturation. -/
@[elab_as_elim]
lemma saturateBy_induction {ι : Sort*} {x : X} {f : ι → R} {C : X → Prop}
    (hx : x ∈ saturateBy (Submonoid.closure (range f)) Q) (h₀ : ∀ x ∈ Q, C x)
    (h₁ : ∀ (a : ι) (x : X), C (f a • x) → C x) : C x := by
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ Submonoid.closure (range f), r • x ∈ Q := hx
  -- Induction on the number of factors `f a` in `r`, where `r • x ∈ Q`.
  induction hr using Submonoid.closure_induction_right generalizing x with
  | one => exact h₀ x (by simpa using hrx)
  | mul_right r _ s hs ih =>
    obtain ⟨a, rfl⟩ := hs
    exact h₁ a x (ih (by simpa [mul_smul] using hrx))

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

/-- The letters of a Kummer chart: the multiplicative group of the field with p^f elements in
O^♭. A letter i singles out the embeddings g of a ring of coefficients into ℂ_p with g(ζ) = θ([i]),
[i] the Teichmüller lift; these are the embeddings above i, and φ^a sends [i] to [i^(p^a)]. -/
def Letter : Type := (flatFq k.f)ˣ
  deriving CommGroup, Finite, IsCyclic

/-- The letters form a finite type. -/
instance : Fintype Letter := .ofFinite _

/-- The number `p ^ f - 1` of letters is invertible in `ℤ_[p]`, being a unit modulo `p`. -/
instance : Invertible (card Letter : ℤ_[p]) :=
  IsUnit.invertible <| .of_map PadicInt.toZMod _ <| by
    simp [↓card_eq_nat_card, Letter, Nat.card_units, NeZero.pos, ZMod.natCast_self]

/-- The permutation i ↦ i^p of the letters, the units of the field with p^f elements. -/
def letterFrob : Equiv.Perm Letter :=
  (Units.mapEquiv (frobeniusEquiv (flatFq k.f) p).toMulEquiv).toEquiv

/-- The multiplicative map sending a letter to its Teichmüller lift in the Witt vectors of the
field with p^f elements, viewed in the ring S of the chart. -/
def letterTeich : Letter →* k.S :=
  (algebraMap (WittFq k.f) k.S).toMonoidHom.comp ((teichmuller p).comp (Units.coeHom (flatFq k.f)))

/-- The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the number of letters of the chart. -/
abbrev LetterRoot (O : Type*) [Monoid O] : Type _ := {ζ : O // ζ ^ Nat.card Letter = 1}

/-- A ring of coefficients: a finite free Z_p-algebra O with an element ζ, ζ^{p^f−1} = 1, which
cuts out the letters. -/
structure Coeffs where
  /-- The ring of coefficients O. -/
  (O : Type)
  /-- O is a commutative ring. -/
  [commRing : CommRing O]
  /-- O is a ℤ_p-algebra. -/
  [padicIntegerRing : PadicIntegerRing O p]
  /-- An element ζ of O with ζ^(p^f − 1) = 1. -/
  ζ : LetterRoot O

attribute [instance] Coeffs.commRing Coeffs.padicIntegerRing

-- A ring of coefficients is read as its underlying type.
instance : CoeSort Coeffs Type := ⟨Coeffs.O⟩

/-- A lattice with jump sets: a finite free O-module with an action of Γ, crystalline over Γ', with,
for each letter i, a finite set of integers that contains its jumps at every embedding g of O with
g(ζ) = θ(ω(i)). -/
structure JumpLattice (O : Coeffs) extends toGalLattice : GalLattice O Γ where
  /-- For each letter, a finite set of integers that holds the jumps at that letter. -/
  jumpSet : Letter → Finset ℤ
  /-- One set of integers for each embedding of O. -/
  embJumps : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ
  /-- The lattice is crystalline over Γ' and has its jumps at each embedding in the set given for
  that embedding. -/
  inClass : InClass (Filter.map k.subgroup.subtype ⊤) ⊥ embJumps toGalLattice
  /-- The set at a letter i contains the set of every embedding g with g(ζ) = θ(ω(i)). -/
  embJumps_subset {g : O →ₐ[ℤ_[p]] ℂ_[p]} {i : Letter} :
      g O.ζ = (theta (k.letterTeich i)).1 → embJumps g ⊆ jumpSet i

variable {k} {O : Coeffs} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

/-- The letter a steps before i: the image of i under the a-th power of the inverse of the
permutation x ↦ x^p, so that φ^a sends its Teichmüller lift to that of i. -/
@[simp]
abbrev Letter.stepBack : Letter := (k.letterFrob ^ a)⁻¹ i

/-- The standard exponent at the step `a` for the level `l` and the weight `u`: `0` for `a < l`
and `-u` for `a ≥ l`. -/
@[grind]
def stdOrders : ℤ := if a < l then 0 else -u

namespace JumpLattice

/-! ### Forms and the Kisin module -/

/-- The module W(C^♭)⊗L for the lattice underlying L. -/
abbrev Ambient : Type := DiagTensor (Rep.of (overZp L.ρ))

/-- For an O-linear map F: L → L' of lattices, the W(C^♭)-linear map W(C^♭) ⊗ L → W(C^♭) ⊗ L'
obtained by extension of scalars. -/
abbrev wittMap (F : L.Carrier →ₗ[O] L'.Carrier) : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  DiagTensor.map F

/-- The A_inf-submodule of W(C^♭) ⊗ L spanned by the elements 1 ⊗ y, y in L. -/
def ainfLattice : Submodule Ainf L.Ambient := span Ainf (M := L.Ambient) (range (DiagTensor.mk 1))

/-- The type of A_inf-linear maps from W(C^♭) ⊗ L to B_dR. -/
abbrev Functional : Type := L.Ambient →ₗ[Ainf] BdR

/-- The set of A_inf-linear maps μ: W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L, that is,
μ(1 ⊗ gt) = g·μ(1 ⊗ t). -/
def forms : Set L.Functional :=
  {μ : L.Functional | ∀ (t : L.Carrier) (g : k.subgroup),
    μ (DiagTensor.mk 1 (L.ρ g t)) = toGp g.val • μ (DiagTensor.mk 1 t)}

/-- The action of m ∈ ℤ × Γ on W(C^♭) ⊗ L is semilinear: m • (r • x) = (m • r) • (m • x). -/
lemma frobGroup_smul_smul (m : FrobGroup Γ) (r : Ainf) (x : L.Ambient) :
    m • r • x = (m • r) • m • x := smul_distrib_smul m r x

/-- The action of an element m of ℤ × Γ on W(C^♭) ⊗ L, as a map semilinear for the action of m
on A_inf. -/
@[simps]
def semilinearAct (m : FrobGroup Γ) :
    L.Ambient →ₛₗ[MulSemiringAction.toRingHom (FrobGroup Γ) Ainf m] L.Ambient where
  toFun x := m • x
  map_add' := smul_add m
  map_smul' := frobGroup_smul_smul m

/-- The A_inf-module of the x in A_inf[1/τ] ⊗ L (some power of the element `tau` of A_inf sends x
into the A_inf-span of the 1 ⊗ y, y in L) with μ(φ^n x) in B_dR^+ for all n ≥ 1 and all μ in
`New.Lift.KummerChart.JumpLattice.forms`. -/
def kisinAinf : Submodule Ainf L.Ambient :=
  saturateBy (Submonoid.powers tau) L.ainfLattice ⊓
    { carrier := {x : Ambient | ∀ n : ℕ, ∀ μ ∈ L.forms, μ (φ ^ (n + 1) • x) ∈ hodgeFil 0}
      add_mem' := by aesop
      zero_mem' := by simp
      smul_mem' := by simp_all [frobGroup_smul_smul, smul_of_tower_mem] }

/-- The invariant functionals μ (`New.Lift.KummerChart.JumpLattice.forms`) whose restriction to
1 ⊗ L comes from a Z_p-linear map of L into the period ring `Bmax`. -/
def crysForms : Set L.Functional :=
  {μ ∈ L.forms | ∃ l : L.Carrier →ₗ[ℤ_[p]] Bmax, ∀ t : Rep.of (overZp L.ρ),
    μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t)}

/-- For an A_inf-submodule Q of W(C^♭) ⊗ L, the S-submodule of the x in Q on which every form in
`New.Lift.KummerChart.JumpLattice.forms` takes values in the field 𝒦₀ = `valueField 0`, a subfield
of B_dR that contains the image of S. -/
def valueFieldPoints (Q : Submodule Ainf L.Ambient) : Submodule k.S L.Ambient where
  carrier := {x ∈ Q | ∀ μ ∈ L.forms, μ x ∈ valueField 0}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' s x hx := by
    obtain ⟨hx_mem, hx_val⟩ := hx
    refine ⟨smul_mem _ _ hx_mem, fun μ hμ ↦ ?_⟩
    -- `μ (s • x)` is the product of the image of `s` and `μ x`, both in `valueField 0`
    simpa [phiInvToBdR, smul_def', IsScalarTower.algebraMap_apply k.S Ainf BdR] using
      mul_mem (phiInvToBdR_mem_valueField s) (hx_val μ hμ)

/-- The Kisin module of L: the S-module of the x in `New.Lift.KummerChart.JumpLattice.kisinAinf` on
which all Γ'-equivariant forms take values in the field 𝒦₀ (`New.Lift.KummerChart.valueField`). -/
abbrev kisinModule : Submodule k.S L.Ambient := valueFieldPoints L.kisinAinf

/-- The image of `New.Lift.KummerChart.JumpLattice.kisinAinf` under φ^l. It is the A_inf-submodule
of the x in W(C^♭)⊗L with φ^{−l}x in `New.Lift.KummerChart.JumpLattice.kisinAinf`. -/
def frobKisinAinf : Submodule Ainf L.Ambient := L.kisinAinf.comap (semilinearAct (φ ^ l)⁻¹)

/-- The x in W(C^♭) ⊗ L that some product of the φ^a E multiplies into
`New.Lift.KummerChart.JumpLattice.kisinAinf`. -/
def kisinLocAinf : Submodule Ainf L.Ambient :=
  saturateBy (Submonoid.closure (range fun a ↦ (k.frobE a).1)) L.kisinAinf

/-- The Kisin module N with all φ^a E inverted: the x in
`New.Lift.KummerChart.JumpLattice.kisinLocAinf` on which all forms take values in the field 𝒦₀. -/
def kisinLoc : Submodule k.S L.Ambient := L.valueFieldPoints kisinLocAinf

/-! ### Equivariant maps -/

/-- A Γ-equivariant O-linear map L → L' between lattices over the same coefficients O. -/
abbrev Hom : Type := L.ρ.IntertwiningMap L'.ρ

/-- For an equivariant map F : L → L', the W(C^♭)-linear map W(C^♭)⊗L → W(C^♭)⊗L' obtained by
extension of scalars. -/
abbrev Hom.wittMap {L' : JumpLattice O} (F : L.Hom L') : L.Ambient →ₗ[WittCFlat] L'.Ambient :=
  L.wittMap L' F.toLinearMap

/-- Scalar multiplication on L by the root of unity ζ of the coefficient ring O, as an
equivariant map from L to itself. -/
def mulZeta : L.Hom L := ⟨LinearMap.lsmul O L.Carrier O.ζ, by aesop⟩

/-- The endomorphism ω(i)⁻¹ζ of W(C^♭) ⊗ L, with ζ acting through L and ω(i), the Teichmüller
lift of the letter i, as a scalar. -/
def letterOp : L.Ambient →ₗ[WittCFlat] L.Ambient := k.letterTeich i⁻¹ • L.mulZeta.wittMap

/-- The part of W(C^♭) ⊗ L at the letter i: the A_inf-submodule on which ζ acts as the
Teichmüller lift ω(i). -/
def letterPart : Submodule Ainf L.Ambient := (L.letterOp i - 1).ker.restrictScalars Ainf

/-- The endomorphism q⁻¹ Σ_{n<q} (ω(i)⁻¹ζ)^n of W(C^♭) ⊗ L, q = p^f − 1; as ζ^q = 1 it
projects to the part at the letter i. -/
def letterProj : L.Ambient →ₗ[WittCFlat] L.Ambient :=
  ⅟(card Letter : ℤ_[p]) • ∑ n ∈ Finset.range (card Letter), L.letterOp i ^ n

/-- The A_inf-linear μ: W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L and send the
projection of 1 ⊗ L to the letter i into t^{−u}B_dR^+. -/
def formsOfType : Set L.Functional :=
  {μ ∈ L.forms | ∀ t : Rep.of (overZp L.ρ), μ (L.letterProj i (DiagTensor.mk 1 t)) ∈ hodgeFil (-u)}

open scoped Classical in
/-- The total multiplicity of the Hodge–Tate jump u of L over all embeddings γ of O in ℂ_p above
the letter i, that is, with γ(ζ) = θ(ω(i)). -/
abbrev jumpMultiplicity : ℕ :=
  ∑ γ : O.O →ₐ[ℤ_[p]] ℂ_[p] with γ O.ζ = ↑(theta (k.letterTeich i)), jump L.ρ γ u

/-- The x in W(C^♭) ⊗ L that some non-zero divisor of A_inf multiplies into the A_inf-span of
the elements 1 ⊗ y, y in L. -/
abbrev fracSpan : Submodule Ainf L.Ambient := saturateBy (nonZeroDivisors Ainf) L.ainfLattice

/-- The least natural number a such that all Hodge–Tate jumps of L, as a Z_p-representation of
Γ', lie in [−a, a]; it is 0 if there is none. -/
def jumpBound : ℕ :=
  sInf {a : ℕ | ∀ u : ℤ,
    jump ((overZp L.ρ).comp k.subgroup.subtype) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -a ≤ u ∧ u ≤ a}

/-- For an A_inf-linear μ: W(C^♭) ⊗ L → B_dR, the map μ ∘ φ^{−a}, semilinear for φ^{−a}: A_inf →
B_dR. -/
def valueAt (μ : L.Functional) : L.Ambient →ₛₗ[phiInvToBdR a] BdR where
  toAddHom := μ.toAddHom.comp (semilinearAct (φ ^ a)⁻¹).toAddHom
  map_smul' := by simp [phiInvToBdR, smul_def']

end JumpLattice

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open Period WittVector Submodule Set FrobGroup Module RingHom Finset Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-- The map `W(C^♭) ⊗ L → W(C^♭) ⊗ L'` induced by an equivariant `F` commutes with the action of
`m` in ℤ × Γ. -/
@[simp] lemma Hom.wittMap_smul (x : L.Ambient) : F.wittMap (m • x) = m • F.wittMap x := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [F.isIntertwining]
  | h_add x y hx hy => simp [hx, hy]

/-- The map induced by an O-linear `F : L → L'` sends the A_inf-span of the `1 ⊗ y`, y in L, into
the corresponding span for L'. -/
lemma wittMap_mem_ainfLattice (F : L.Carrier →ₗ[O.O] L'.Carrier) :
    x ∈ L.ainfLattice → L.wittMap L' F x ∈ L'.ainfLattice := fun hx ↦
  mapsTo_span (f := (L.wittMap L' F).restrictScalars Ainf) (by simp) hx

/-- Composing an invariant functional on `L'` with the map induced by `F` gives an invariant
functional on `L`. -/
lemma Hom.comp_wittMap_mem_forms {μ : L'.Functional} :
    μ ∈ L'.forms → μ ∘ₗ F.wittMap ∈ L.forms := by
  intro hμ t g
  -- `F.wittMap (1 ⊗ t) = 1 ⊗ F t`, and `F` commutes with `ρ g`.
  simpa [F.isIntertwining] using hμ (F t) g

/-- Let `F : L → L'` be an equivariant map of lattices with jump sets, and let
`F.wittMap : W(C^♭) ⊗ L → W(C^♭) ⊗ L'` be its extension of scalars. Then `F.wittMap` sends
`L.kisinAinf` into `L'.kisinAinf`. Here `kisinAinf` is the A_inf-module of those x in A_inf[1/τ] ⊗ L
with μ(φ^n x) ∈ B_dR^+ for all n ≥ 1 and all μ in `forms`. -/
lemma Hom.wittMap_mem_kisinAinf : x ∈ L.kisinAinf → F.wittMap x ∈ L'.kisinAinf := by
  rintro ⟨⟨r, hr, hrx⟩, h_fil⟩
  -- `F.wittMap` commutes with `r` and maps the lattice of `L` into that of `L'`.
  have h_lattice : r • F.wittMap x ∈ L'.ainfLattice := by
    simpa using wittMap_mem_ainfLattice F.toLinearMap hrx
  refine ⟨⟨r, hr, h_lattice⟩, fun n μ hμ ↦ ?_⟩
  -- `F.wittMap` commutes with `φ`, and `μ ∘ F.wittMap` is again invariant
  simpa [F.wittMap_smul] using h_fil n _ (F.comp_wittMap_mem_forms hμ)

/-- The map induced by an equivariant `F : L → L'` sends the Kisin module of L into that of L'. -/
lemma Hom.wittMap_mem_kisinModule (hx : x ∈ L.kisinModule) : F.wittMap x ∈ L'.kisinModule := by
  obtain ⟨hx_ainf, hx_value⟩ := hx
  exact ⟨F.wittMap_mem_kisinAinf hx_ainf, fun μ hμ ↦ hx_value _ (F.comp_wittMap_mem_forms hμ)⟩

/-- The map induced by an equivariant `F : L → L'` sends `L.frobKisinAinf l`, the image of
`L.kisinAinf` under φ^l, into `L'.frobKisinAinf l`. -/
lemma Hom.wittMap_mem_frobKisinAinf :
    x ∈ L.frobKisinAinf l → F.wittMap x ∈ L'.frobKisinAinf l := fun hx ↦ by
  simpa [frobKisinAinf] using F.wittMap_mem_kisinAinf hx

/-! ### The projectors to the letters -/

/-- The n-th power of `letterOp i`, that is of ω(i)⁻¹ζ, on a pure tensor `a ⊗ t`. -/
@[simp]
lemma letterOp_pow_mk (n : ℕ) (a : WittCFlat) (t : Rep.of (overZp L.ρ)) :
    (L.letterOp i ^ n) (no_index (DiagTensor.mk a t)) =
      k.letterTeich i⁻¹ ^ n • .mk a (O.ζ.val ^ n • t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [letterOp, pow_succ', mulZeta, smul_smul, mul_comm]

/-- x lies in the part at the letter i exactly when ζ acts on it as the Teichmüller lift ω(i). -/
lemma mem_letterPart_iff_mulZeta :
    x ∈ letterPart i ↔ L.mulZeta.wittMap x = k.letterTeich i • x :=
  sub_eq_zero.trans (inv_smul_eq_iff (g := k.letterTeich.toHomUnits i))

/-- The ring S of the chart acts on W(C^♭) ⊗ L through its inclusion in A_inf. -/
lemma smul_eq_val_smul (s : k.S) : s • x = s.val • x := rfl

/-- The map induced by an equivariant `F : L → L'` commutes with the projectors to the letter i. -/
@[simp] lemma Hom.wittMap_letterProj (x : L.Ambient) :
    F.wittMap (L.letterProj i x) = L'.letterProj i (F.wittMap x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj]
  | h_add x y hx hy => simp [hx, hy]

/-- If `m` in ℤ × Γ sends ω(i)⁻¹ to ω(i')⁻¹, it carries the projector to the letter i into the
projector to the letter i'. -/
lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj, smul_comm m, smul_sum, smul_eq_val_smul, h_teich,
    frobGroup_smul_smul]
  | h_add x y hx hy => simp [hx, hy]

/-- An element `g` of the Galois monoid of the chart commutes with the projector to each letter. -/
lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by
  -- `g` comes from `Γ'`, which fixes the Teichmüller lift `letterTeich i⁻¹`
  obtain ⟨γ, hγ⟩ := g.property
  refine smul_letterProj ?_ x
  rw [← hγ]
  exact (fixes γ).1 _

/-- φ^l sends ω(i)⁻¹ to ω(j)⁻¹, where j is the image of i under the l-th power of i ↦ i^p. -/
lemma phi_pow_smul_letterTeich :
    φ ^ l • (k.letterTeich i⁻¹).val = k.letterTeich ((k.letterFrob ^ l) i)⁻¹ := by
  -- `φ ^ l` raises the Teichmüller lift `letterTeich i⁻¹` to the power `p ^ l`, as `letterFrob ^ l`
  -- does with `i`. We use `erw`, as `frobEnd` is `x ↦ x ^ p` only up to unfolding.
  erw [phi_pow_smul, k.letterFrob.coe_pow, pow_iterate, map_pow, k.S.coe_pow, Subtype.coe_mk,
    map_teichmuller]
  simp

/-- The projector to the letter i takes values in the part at the letter i. -/
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by
  -- Let `q` be the order of `k.Letter`. The geometric sum gives
  -- `(letterOp i - 1) * ∑ n < q, letterOp i ^ n = letterOp i ^ q - 1`, and `letterOp i ^ q = 1`
  -- because `ζ ^ q = 1` and `i⁻¹ ^ q = 1`.
  have hζ : O.ζ.val ^ Fintype.card k.Letter = 1 := by simpa using O.ζ.property
  have h_order (y : L.Ambient) : (L.letterOp i ^ Fintype.card k.Letter) y = y := by
    induction y using DiagTensor.induction with
    | h_mk a t => simp [← map_pow, hζ, map_one]
    | h_add y z hy hz => rw [map_add, hy, hz]
  change ((L.letterOp i - 1) * L.letterProj i) x = 0
  simp [letterProj, mul_geom_sum, h_order]

/-- x lies in the part at the letter i exactly when the projector to i fixes it. -/
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by
  constructor
  · -- if `letterOp i` fixes `x`, so do its powers, and `letterProj i` is their average
    intro hx
    simp_all [letterProj, End.pow_apply, letterPart, Function.iterate_fixed, sub_eq_zero,
      invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  · intro h_fixed
    simpa [h_fixed] using (letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i)

/-- The part at each letter is stable under the Galois monoid of the chart, in both directions. -/
lemma gal_smul_mem_letterPart : g • x ∈ letterPart i ↔ x ∈ letterPart i := by
  simp [mem_letterPart_iff_letterProj, k.galMonoid.smul_def, ← gal_smul_letterProj,
    smul_left_cancel_iff]

/-- `φ ^ a • x` lies in the part at the letter i exactly when x lies in the part at `i.stepBack a`,
the letter whose `p ^ a`-th power is i. -/
lemma phi_pow_smul_mem_letterPart_iff :
    φ ^ a • x ∈ letterPart i ↔ x ∈ letterPart (i.stepBack a) := by
  have h_comm (y : L.Ambient) :
      φ ^ a • L.letterProj (i.stepBack a) y = L.letterProj i (φ ^ a • y) := by
    simpa using smul_letterProj (phi_pow_smul_letterTeich (l := a) (i := i.stepBack a)) y
  simp [mem_letterPart_iff_letterProj, ← h_comm, smul_left_cancel_iff]

/-! ### Small facts on the Kisin module and the constants -/

lemma frobKisinAinf_zero : L.frobKisinAinf 0 = L.kisinAinf := by
  simp [frobKisinAinf, Submodule.ext_iff]

/-- The unit `frobEUnit a` acts by the element φ^a E of S, also on powers. -/
lemma frobEUnit_pow_smul (n : ℕ) : k.frobEUnit a ^ n • x = (k.frobE a).val ^ n • x := by
  simp [Units.smul_def, frobEUnit, ← map_pow]

omit Γ in
/-- The Witt vectors of the field with p^f elements have rank f over ℤ_p. -/
lemma finrank_wittFq {f : ℕ+} : Module.finrank ℤ_[p] (WittFq f) = f := by
  -- Count the quotient modulo `p` in two ways: it has `p ^ finrank` elements, and it is the
  -- residue field `flatFq f`, which has `p ^ f` elements.
  have h_ideal : pPowMultiples (WittFq f) 1 = (Ideal.span {(p : WittFq f)}).toAddSubgroup :=
    AddSubgroup.ext fun y ↦ by simp [mem_span_singleton, mul_comm, Nat.cast_smul_eq_nsmul]
  have h_index : (pPowMultiples (WittFq f) 1).index = Nat.card (flatFq f) :=
    (congrArg AddSubgroup.index h_ideal).trans (Nat.card_congr quotientPEquiv.toEquiv)
  simpa [Nat.pow_right_inj Fact.out] using h_index

lemma zTauUnit_smul : k.zTauUnit • x = k.zTau • x := (rfl)

@[simp]
lemma frobEUnit_smul : k.frobEUnit a • x = (k.frobE a).val • x := (rfl)

/-- The B_dR-linear map sending μ: W(C^♭) ⊗ L → B_dR to the vector of its values μ(1 ⊗ e_l) on a
chosen Z_p-basis (e_l) of L. -/
noncomputable def basisValues : L.Functional →ₗ[BdR] Fin (Module.finrank ℤ_[p] L.Carrier) → BdR :=
  LinearMap.pi fun l ↦ LinearMap.applyₗ' BdR
    (DiagTensor.mk 1 (finBasis ℤ_[p] (Rep.of (overZp L.ρ)) l))

/-- The A_inf-span of the `1 ⊗ y`, y in L, is spanned by the `1 ⊗ e_l` for the chosen ℤ_p-basis
(e_l) of L. -/
lemma ainfLattice_eq_span_basis :
    L.ainfLattice = span Ainf
      (Set.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p] (Rep.of (overZp L.ρ)))) := by
  -- the vectors `1 ⊗ t` are the `ℤ_[p]`-span of those with `t` in the basis
  rw [← span_span_of_tower ℤ_[p], range_comp, ← map_span, Module.Basis.span_eq, Submodule.map_top,
    LinearMap.coe_range]
  rfl

/-! ### Invariant functionals and their conjugates -/

/-- Two functionals that agree on `1 ⊗ L` agree on `L.fracSpan`, since `B_dR` is torsion-free over
`A_inf`. -/
lemma apply_eq_of_mem_fracSpan (f f' : L.Functional) (h_values : basisValues f = basisValues f') :
    x ∈ L.fracSpan → f x = f' x := by
  rintro ⟨r, hr, hrx⟩
  -- `f` and `f'` agree on the span of the `1 ⊗ e_l`, which contains `r • x`.
  have h_eqOn : Set.EqOn f f'
      (Set.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p] (Rep.of (overZp L.ρ)))) := by
    simpa [basisValues, funext_iff] using h_values
  have h_smul : f (r • x) = f' (r • x) := f.eqOn_span h_eqOn (ainfLattice_eq_span_basis.le hrx)
  simpa [smul_right_inj, show r ≠ 0 by simpa using hr] using h_smul

/-- An element g of Γ, embedded in ℤ × Γ, acts on A_inf through `toGp g`. -/
@[simp]
lemma inr_smul {r : Ainf} (g : Γ) : inr g • r = toGp g • r := rfl

/-- The conjugate of an A_inf-linear map μ: W(C^♭) ⊗ L → B_dR by g in Γ, namely
x ↦ (toGp g)⁻¹ · μ(g x). -/
@[simps]
noncomputable def conjForm (μ : L.Functional) (g : Γ) : L.Functional :=
  ⟨⟨fun x ↦ (toGp g)⁻¹ • μ (inr g • x), by simp⟩, by simp [smul_distrib_smul]⟩

/-- An invariant functional commutes with `Γ'` on all of `L.fracSpan`. -/
lemma form_gal_smul (hμ : μ ∈ L.forms) (hx : x ∈ L.fracSpan) : μ (g • x) = g • μ x := by
  obtain ⟨_, γ, rfl⟩ := g
  -- `conjForm μ γ` and `μ` agree on `1 ⊗ L` by invariance, hence on `L.fracSpan`.
  have h_values : basisValues (conjForm μ γ) = basisValues μ := by
    funext l
    simp [basisValues, hμ _]
  have h_conj : conjForm μ γ x = μ x := apply_eq_of_mem_fracSpan _ _ h_values hx
  exact inv_smul_eq_iff.1 h_conj

/-- The A_inf-span of the `1 ⊗ y`, y in L, is stable under ℤ × Γ. -/
lemma smul_mem_ainfLattice : x ∈ L.ainfLattice → m • x ∈ L.ainfLattice := fun hx ↦
  mapsTo_span (f := semilinearAct m) (by simp) hx

/-- `L.fracSpan` is stable under ℤ × Γ: if r x lies in the lattice, so does (m r)(m x). -/
lemma smul_mem_fracSpan : x ∈ L.fracSpan → m • x ∈ L.fracSpan := by
  rintro ⟨r, hr, hrx⟩
  refine ⟨m • r, ?_, ?_⟩
  · -- `m` acts on A_inf by a ring automorphism, so it keeps non-zero divisors.
    simpa [smul_eq_zero_iff_eq] using hr
  · -- `(m • r) • (m • x) = m • (r • x)`, and `r • x` lies in the lattice.
    rw [← frobGroup_smul_smul]
    exact smul_mem_ainfLattice m hrx

/-- `valueAt a μ`, which is μ ∘ φ^{-a}, turns the action of the n-th power of the unit φ^b E into
multiplication by the n-th power (n ∈ ℤ) of its image `phiInvToBdR a (frobE b)` in B_dR under
φ^{-a}. -/
lemma valueAt_frobEUnit_zpow_smul :
    ∀ x : L.Ambient,
      valueAt a μ (k.frobEUnit b ^ n • x) = phiInvToBdR a (k.frobE b) ^ n * valueAt a μ x := by
  -- Replace `x` by `frobEUnit b ^ (-n).toNat • x`, so that only natural powers of `frobEUnit b`
  -- remain.
  refine (MulAction.surjective (k.frobEUnit b ^ (-n).toNat)).forall.2 ?_
  cases n with
  | ofNat n => simp [frobEUnit_pow_smul]
  | negSucc n =>
    -- `↓`: `smul_smul` must join the unit and its inverse before `frobEUnit_pow_smul` applies.
    simp [↓smul_smul, frobEUnit_pow_smul]

lemma mk_one_mem_ainfLattice (t : Rep.of (overZp L.ρ)) : no_index (.mk 1 t) ∈ L.ainfLattice :=
  subset_span ⟨t, rfl⟩

/-- The projection of `1 ⊗ t` to a letter stays in the A_inf-span of the `1 ⊗ y`. -/
lemma letterProj_mk_mem_ainfLattice (t : Rep.of (overZp L.ρ)) :
    L.letterProj i (DiagTensor.mk 1 t) ∈ L.ainfLattice := by
  simp (maxDischargeDepth := 4) [letterProj, sum_mem, smul_of_tower_mem, mk_one_mem_ainfLattice]

/-- An invariant functional composed with the projector to a letter is again invariant. -/
lemma comp_letterProj_mem_forms (h : μ ∈ L.forms) : μ ∘ₗ L.letterProj i ∈ L.forms := by
  intro t g
  -- `μ` commutes with `g` on `fracSpan`, and `g` commutes with `letterProj i`
  -- Elaborator: `erw`, as the goal carries `letterProj i` with its scalars restricted to A_inf.
  erw [← form_gal_smul ⟨_, g, rfl⟩ h (mem_saturateBy_of_mem (letterProj_mk_mem_ainfLattice t)),
    gal_smul_letterProj]
  simp

lemma valueAt_comp_wittMap {μ : L'.Ambient →ₗ[Ainf] BdR} :
    valueAt a (μ ∘ₗ F.wittMap) x = valueAt a μ (F.wittMap x) := by simp [valueAt]

/-! ### The letters decompose the module -/

/-- The projectors to the letters sum to the identity of W(C^♭) ⊗ L. -/
lemma sum_letterProj (x : L.Ambient) : ∑ i : Letter, L.letterProj i x = x := by
  -- Orthogonality of characters of the cyclic group `k.Letter`, of order `q` say: for `0 < n < q`
  -- the character `i ↦ letterTeich i⁻¹ ^ n` is not trivial, so its values sum to zero.
  have h_orth (n : ℕ) (hn : n ∈ Finset.range (Fintype.card k.Letter)) (hn₀ : n ≠ 0) :
      ∑ i, k.letterTeich i⁻¹ ^ n = 0 := by
    refine sum_hom_units_eq_zero (k.letterTeich.comp invMonoidHom ^ n) fun h_triv ↦ ?_
    have hn_lt : n < Nat.card k.Letter := by simpa using hn
    obtain ⟨i, hi⟩ : ∃ i : k.Letter, i ^ n ≠ 1 := exists_pow_ne_one_of_isCyclic hn₀ hn_lt
    -- The zeroth Witt component of `letterTeich i ^ n = 1` gives `i ^ n = 1`.
    have h_coeff : Units.val (i ^ n : (flatFq k.f)ˣ) = ((1 : (flatFq k.f)ˣ) : flatFq k.f) := by
      -- Elaborator: `using!`; the Teichmüller coefficient is matched only after unfolding.
      simpa [letterTeich, algebraMap_toAlgebra, ← map_pow] using!
        congrArg (fun s : k.S ↦ s.val.coeff 0) (DFunLike.congr_fun h_triv i⁻¹)
    exact hi (Units.ext h_coeff)
  suffices ∑ i : k.Letter, ∑ n ∈ Finset.range (Fintype.card k.Letter),
      k.letterTeich i⁻¹ ^ n • (L.mulZeta.wittMap ^ n) x =
    Fintype.card k.Letter • x by
      simpa [letterProj, letterOp, ← smul_sum, smul_pow, invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  -- After exchanging the two sums only the term `n = 0` survives, and it equals `q • x`.
  rw [sum_comm, sum_eq_single 0 (fun n hn hn₀ ↦ ?_) (by simp)]
  · simp
  · -- Elaborator: `erw`, as the scalar `0` of `S` acts here through A_inf only up to unfolding.
    erw [← sum_smul, h_orth n hn hn₀, zero_smul]

/-! ### Functionals of given type and Hodge–Tate jumps -/

/-- For a lattice with jump sets `L`, a letter `i` and `u : ℤ`, `formsOfType i u` is the set of
A_inf-linear maps W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L and send the projection of
1 ⊗ L to `i` into t^{−u}B_dR^+. `L.jumpMultiplicity i u` is the total multiplicity of the Hodge–Tate
jump `u` over the embeddings of `O` above `i`. There are `r ≤ L.jumpMultiplicity i u` forms `ν m` of
type `u` at `i` such that every form of type `u` at `i` is a `Q̄_p`-combination of the `ν m` modulo
a form in `formsOfType i (u - 1)`. -/
lemma exists_span_formsOfType_mod_pred (i : Letter) (u : ℤ) :
    ∃ r ≤ L.jumpMultiplicity i u, ∃ ν : Fin r → L.formsOfType i u, ∀ μ ∈ L.formsOfType i u,
      ∃ c : Fin r → PadicAlgCl p,
      μ - ∑ m : Fin r, c m • (ν m).val ∈ formsOfType i (u - 1) := by
  -- The symbol `f μ : L.Carrier → ℂ_p` of `μ` is its leading coefficient on the letter `i`; the
  -- symbols are Hodge–Tate maps of weight `u`, so
  -- `IsPotentiallyCrystalline.sum_jump_eq_jump_overZp` bounds their span. In a basis of symbols the
  -- coordinates are Galois invariant, hence algebraic (Ax–Sen–Tate).
  have h_type (μ : L.formsOfType i u) (t : Rep.of (overZp L.ρ)) :
      ∃ y : BdRPlus, y • (tUnit ^ (-u)).1 = μ.1 (L.letterProj i (.mk 1 t)) :=
    mem_span_singleton.1 (μ.property.2 t)
  -- Write `μ (letterProj i (1 ⊗ t)) = a μ t • tUnit ^ (-u)` with `a μ t` in `B_dR⁺`.
  choose a ha using h_type
  -- The leading coefficient can be computed from any expression `y • tUnit ^ (-u)`.
  have theta_a {μ : L.formsOfType i u} {t : Rep.of (overZp L.ρ)} {z : ℂ_[p]} {y : BdRPlus}
      (h : μ.1 (L.letterProj i (.mk 1 t)) = y • (tUnit ^ (-u)).1)
      (hz : thetaBdR y = z := by simp +zetaDelta [smul_def', -toRingHom_ofId]) :
      thetaBdR (a μ t) = z := by
    rw [show a μ t = y from (smul_left_inj (Units.ne_zero _)).1 ((ha μ t).trans h), hz]
  let f (μ : L.formsOfType i u) : L.Carrier →ₛₗ[(ofId ℤ_[p] ℂ_[p] : ℤ_[p] →+* ℂ_[p])] ℂ_[p] :=
    { toFun := thetaBdR ∘ a μ
      map_add' _ _ := theta_a (by simp [add_smul, ← ha]) (map_add ..)
      map_smul' c t := theta_a (y := c • a μ t) (by simp [← ha]) }
  -- `g` multiplies `tUnit ^ (-u)` by the cyclotomic character to the power `-u`, and `ζ` acts on
  -- the letter `i` by `letterTeich i`.
  have f_gal (μ : L.formsOfType i u) (t : Rep.of (overZp L.ρ)) (g : k.subgroup) :
      f μ (L.ρ g t) = (χ g ^ (-u)).1 • toGp g • f μ t :=
    theta_a <| by
      erw [comp_letterProj_mem_forms μ.property.1, ← ha, smul_distrib_smul, smul_tUnit_zpow,
        smul_comm, ← smul_assoc]
  have f_ζ (μ : L.formsOfType i u) (t : Rep.of (overZp L.ρ)) :
      f μ (O.ζ.1 • t) = theta (k.letterTeich i) * f μ t :=
    theta_a (by
      erw [← mulZeta.wittMap_letterProj (.mk 1 t),
        mem_letterPart_iff_mulZeta.1 letterProj_mem_letterPart, μ.1.map_smul, ← ha, ← smul_assoc])
  -- A basis `b` of the span of the symbols, made of symbols `b m = f (ν m)`.
  obtain ⟨b, hb, span_b, b_indep⟩ := exists_fun_fin_finrank_span_eq ℂ_[p] (.range f)
  choose ν hν using hb
  -- The symbols are Hodge–Tate maps of weight `u` on which `ζ` acts by `letterTeich i`, so their
  -- span has dimension at most the jump multiplicity.
  have h_rank :
      Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range f)) ≤ L.jumpMultiplicity i u :=
    L.inClass.isPotentiallyCrystalline.sum_jump_eq_jump_overZp.2 O.ζ.1 (theta (k.letterTeich i)) u
      (range f)
      (forall_mem_range.2 fun μ ↦ ⟨fun t ↦ nearOne_le (f_gal μ t), f_ζ μ⟩)
  refine ⟨_, h_rank, ν, ?_⟩
  -- `μ` is taken as an element of the subtype `L.formsOfType i u`, the domain of `a` and `f`.
  refine SetCoe.forall'.2 fun μ ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : _ → ℂ_[p], ∑ m, c m • b m = f μ :=
    (mem_span_range_iff_exists_fun _).1 (span_b.ge (subset_span ⟨μ, rfl⟩))
  -- `f μ` and the `b m` transform in the same way, so `toGp g • c` are coordinates of `f μ` too.
  have c_fixed (g : k.subgroup) (m : Fin _) : toGp g • c m = c m := by
    refine (b_indep.eq_coords_of_eq (g := toGp g • c) (LinearMap.ext ?_) m).symm
    refine (L.ρ.apply_bijective g).2.forall.2 ?_
    simpa [← hc, ← hν, f_gal, smul_sum, -toRingHom_ofId] using (f_gal μ · g)
  choose c' hc' c_eq using fun m ↦ (forall_smul_eq_iff_mem_localFieldOf k.subgroup).1 fun g ↦
    c_fixed g m
  refine ⟨c', fun t g ↦ ?_, fun t ↦ ?_⟩
  · -- The difference is invariant, since `Γ'` fixes the coefficients.
    simp_all [μ.property.1 t, (ν _).property.1 t, smul_sub, smul_sum, smul_def', -toRingHom_ofId]
  · -- The leading coefficient of the difference vanishes, so its pole has order at most `u - 1`.
    have lead : thetaBdR (a μ t - ∑ m, c' m • a (ν m) t) = 0 := by
      simpa [← hν, c_eq, smul_def', sub_eq_zero, -toRingHom_ofId] using!
        LinearMap.congr_fun hc.symm t
    simpa [← ha, ↓← smul_def', sub_smul, sum_smul] using!
      mul_mem_hodgeFil (n := -u) (algebraMap_mem_hodgeFil_one_iff.2 lead) (subset_span rfl)

/-- If n is not in `L.jumpSet i`, every functional of type n at the letter i is of type n - 1. -/
lemma formsOfType_subset_pred_of_notMem (h : n ∉ L.jumpSet i) :
    L.formsOfType i n ⊆ L.formsOfType i (n - 1) := by
  obtain ⟨r, hr, ν, span_ν⟩ := L.exists_span_formsOfType_mod_pred i n
  -- `n` is no jump at any embedding over the letter `i`, so the family `ν` is empty.
  have no_jump : L.jumpMultiplicity i n = 0 := by
    refine sum_eq_zero fun γ hγ ↦ ?_
    by_contra h_jump
    have h_over : γ O.ζ = (theta (letterTeich i) : ℂ_[p]) := by simpa using hγ
    exact h (L.embJumps_subset h_over (L.inClass.mem_of_jump_ne_zero h_jump))
  obtain rfl : r = 0 := Nat.le_zero.1 (hr.trans_eq no_jump)
  intro μ hμ
  simpa using span_ν μ hμ

end New.Lift.KummerChart.JumpLattice

end

end GrhPort1

-- Lib.PadicHodge.Kisin.FrameTheorem
section GrhPort2

/-!
# The frame theorem for Kisin modules and stability under normalising Galois elements

Let `L` be a lattice datum over a Kummer chart `k`. The ring `S` of `k` has a variable `z` and the
element `E = z ^ e * unit + p`, and `k.frobE m` is `φ ^ m E`; `phiInvToBdR 0` is the map
`Ainf → BdR`. Let `h = L.jumpBound` and `τ = [ε^{1/p}] − 1`. A form is an `Ainf`-linear map
`W(C♭) ⊗ L → B_dR`. Those in `L.forms` are `Γ'`-equivariant on `1 ⊗ L`. They cut out the
`Ainf`-module `L.kisinAinf` and the Kisin module `N = L.kisinModule` over `S`. `L.ainfLattice` is
`Ainf ⊗ L`; `L.fracSpan` holds the `x` with `r • x ∈ L.ainfLattice` for some non-zero divisor `r` of
`Ainf`, and `L.frobKisinAinf l` is `φ ^ l (L.kisinAinf)`.

## Overview of this theory

A chart (`New.Lift.Chart`) is a `Λ`-algebra map `Λ⟦X⟧ → A_inf`, with `Λ = W(𝔽_{p^f})`. It sends `X`
to a non-unit Teichmüller lift `z = [ϖ^♭]`. It sends some `X^e V + p`, with `V` a unit, to a
generator `E` of `ker θ`. `S` is its image. `B⁺` (`New.Period.BPlus`) receives `A_inf` and maps to
`B_max` (`New.Period.Bmax`) and `B_dR`. Its `S`-subalgebra `S_B` (`New.Lift.Chart.bicommutant`) is
the `p`-adic closure of `S[E/p]` with `p` inverted
(`New.Lift.Chart.adjoinEDivPClosure_eq_bicommutant`). Put `μ = [ε] - 1`, with `ε` a compatible
system of `p`-power roots of unity, and `τ = φ⁻¹ μ`.

* Let `K` be the field fixed by an open subgroup `G_K` of `Gal(ℚ̄_p/ℚ_p)`. There is a Kummer chart
  (`New.Lift.KummerChart`) with `Λ` and `θ z` fixed by `G_K` and `e f = [K : ℚ_p]`
  (`New.Lift.exists_kummerChart`).
* Let `c` be a chart for `G_K` (`IsChartOf`). Let `T` be a crystalline `ℤ_p`-lattice with action
  `ρ`, whose jumps (the `k` with `New.Period.jump` nonzero) lie in `[-a, b]`. In a basis of `T`
  there are three objects. The first is `P`, invertible over `B_max`, with `ρ(g) · g P = P`. The
  second is a unit `v` with `E τ v = μ`. The third is `U` over `B⁺`, whose image in `B_max` is
  `(E τ)^a P`. This `U` satisfies the predicate `IsPeriodMatrix` with height `a + b` and Frobenius
  factor `v^a` (`New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`).
* Take such a `U` of height `h` and factor `v`. There are `Q` and `Q'` over `A_inf`, `Z` over `S_B`
  and `B` over `S` with `Q Q' = τ^h`, `U Z = E^h Q` and `φ Q = v Q B`
  (`New.Lift.Chart.IsPeriodMatrix.exists_frame`).
* On a Kummer chart, let `h = jumpBound`. Let `N` be the `S`-module `kisinModule` and `M` its
  `A_inf`-span `kisinAinf`. Then `τ^h` maps `M` into `ainfLattice` and back, and `E^h φ N ⊆ N`. Take
  a crystalline form `λ` (`crysForms`, valued in `B_dR`). Then `E^h λ(N)` lies in the image of
  `S_B`. Suppose `d ∈ A_inf` is such that `d ∣ E^m r` in `B⁺` forces `d ∣ r`. Then `x ∈ M` lies in
  `d M` once, for one `n`, `E^n λ(x) ∈ d B⁺` for all such `λ`
  (`New.Lift.KummerChart.JumpLattice.mem_smul_kisinAinf_of_crysForms`).

This is a substitute, in the form needed here, for part of Kisin's theorem on the module of a
crystalline lattice (Kisin 2006; Bhatt–Morrow–Scholze 2018). The inclusion `E^n N ⊆ S φ N` and an
equivalence of categories are not stated.

Contents of the files. `Charts`: coordinates and an approximation lemma.
`Bicommutant`: extension to `B⁺`.
`PeriodMatrixBasis`: `U`, and `Q` with `det Q ≠ 0`. `PeriodMatrixFrame`: `p ∤ det Q`, hence the
frame. `KummerChartDeRham`: the different, and values in `B_dR`. `Modules`: `M`, `N` and the
`B_dR`-valued forms. `FrameTheorem`: `N` as the `S`-span of the columns of `τ^{-h} Q`, using
`Lib.PadicHodge.RadiusLemma`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.frame_theorem`: a relation `∑ c i • v i = 0` among vectors of
  `L.valueFieldPoints L.fracSpan` still holds after applying any `k.S`-linear `f : Ainf → k.S` to
  the coefficients (`New.Lift.KummerChart.JumpLattice.FrameProperties`).
* `New.Lift.KummerChart.JumpLattice.valueFieldPoints_frobKisinAinf_eq_span`: the vectors of
  `φ ^ l (L.kisinAinf)` on which all forms in `L.forms` take values in `k.valueField 0` form the
  `S`-span of `φ ^ l N`.
* `New.Lift.KummerChart.JumpLattice.smul_mem_kisinAinf`: an element `g` that conjugates `Γ'` into
  itself preserves the module `New.Lift.KummerChart.JumpLattice.kisinAinf`. The reason is that
  conjugation by `g` keeps forms `Γ'`-equivariant
  (`New.Lift.KummerChart.JumpLattice.conjForm_mem_forms`).

Notions from other files:
* `New.Lift.KummerChart.JumpLattice`: A finite free O-module with an action of Γ, crystalline over
  Γ', together with a finite set of integers for each embedding of O in `ℂ_[p]` that contains the
  jumps at that embedding. It also carries finite sets of integers indexed by `Letter`, which this
  file does not use directly.
* `New.Lift.KummerChart.JumpLattice.Ambient`: The module W(C^♭)⊗L for the lattice underlying L;
  `DiagTensor.mk 1 t` is the vector 1 ⊗ t.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`: The x in A_inf[1/τ] ⊗ L with μ(φ^n x) in B_dR^+ for
  all n ≥ 1 and all μ in `L.forms`, where τ = [ε^{1/p}] − 1. The Kisin module consists of those x on
  which all forms in `L.forms` take values in the subfield `k.valueField 0` of B_dR.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.Kisin.Modules` for sources.
-/

/-! ## The frame theorem: spanning and bounded height -/

section FrameTheorem

namespace New.Lift.KummerChart.JumpLattice

open Period Pointwise Submodule Set FrobGroup Module FaithfulSMul Matrix Algebra MulSemiringAction
  Finset LinearMap TensorProduct algebraMap
open Chart hiding φ

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

/-- Every `ℤ_[p]`-linear map `f` from the lattice `L` to `BdR` is the restriction of some
form `μ` to the vectors `1 ⊗ t`. -/
lemma exists_functional_extend (f : Rep.of (overZp L.ρ) →ₗ[ℤ_[p]] BdR) :
    ∃ μ : L.Functional, ∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) = f t := by
  -- Over the field `BdR`, some linear map `Ψ` on `BdR ⊗ WittCFlat` with values in
  -- `L.Carrier →ₗ BdR` sends the non-zero vector `1` to `f`. Its restriction to `WittCFlat` is
  -- `Ainf`-linear and defines `μ`.
  have h_nontrivial : Nontrivial (BdR ⊗[Ainf] WittCFlat) :=
    nontrivial_of_algebraMap_injective_of_isDomain Ainf BdR WittCFlat
      (algebraMap_injective Ainf BdR) (algebraMap_injective Ainf WittCFlat)
  obtain ⟨Ψ, -, hΨ⟩ :=
    exists_extend_of_notMem (K := BdR) (p := ⊥) (v := (1 : BdR ⊗[Ainf] WittCFlat)) 0 one_ne_zero f
  exact ⟨AlgebraTensorModule.lift ((liftBaseChangeEquiv BdR).symm Ψ), DFunLike.congr_fun hΨ⟩

/-- Let `μ` and `μ'` be forms, `g ∈ Γ`, and let `A` be an invertible matrix over `BdR` with
`ρ(g) * g(A) = A`, where `ρ(g)` is the matrix of `g` in the basis `finBasis ℤ_[p] L.Carrier`. Then
`μ'(1 ⊗ g t) = g • μ(1 ⊗ t)` for all `t` if and only if
`basisValues μ' ᵥ* A = g • (basisValues μ ᵥ* A)`; here `basisValues` is the vector of values
of a form on the basis vectors `1 ⊗ e i`. -/
lemma equivariant_iff_basisValues {μ : L.Functional} {g : GroupOverGp.G}
    {A : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BdR}
    {μ' : L.Functional} (hA : IsUnit A)
    (h_cocycle : (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g).map (algebraMap ℤ_[p] BdR) *
      A.map (fun x : BdR ↦ toGp g • x) = A) :
    (∀ t : L.Carrier, μ' (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ (DiagTensor.mk 1 t)) ↔
      basisValues μ' ᵥ* A = toGp g • basisValues μ ᵥ* A := by
  set P := (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g).map (algebraMap ℤ_[p] BdR)
  set gA := A.map (fun x : BdR ↦ toGp g • x)
  -- Both sides of the matrix equation are products with the invertible matrix `gA = g • A`:
  -- the left one by `h_cocycle : P * gA = A`, the right one since `g` acts by a ring map.
  have h_left : basisValues μ' ᵥ* A = basisValues μ' ᵥ* P ᵥ* gA := by rw [vecMul_vecMul, h_cocycle]
  have h_right : toGp g • basisValues μ ᵥ* A = (toGp g • basisValues μ) ᵥ* gA :=
    funext ((toRingHom (Gp p) BdR (toGp g)).map_vecMul A (basisValues μ))
  have h_unit : IsUnit gA := hA.map (toRingHom (Gp p) BdR (toGp g)).mapMatrix
  have h_entry (l : Fin (finrank ℤ_[p] L.Carrier)) :
      (basisValues μ' ᵥ* P) l = μ' (.mk 1 (L.ρ g (finBasis ℤ_[p] L.Carrier l))) := by
    simp [P, repMatrix, toMatrixAlgEquiv_apply, ← smul_def', ← commutes, ← map_smul_of_tower,
      ← map_sum, -LinearMap.map_smulₛₗ, -map_smul, vecMul, dotProduct, basisValues]
  rw [h_left, h_right, (vecMul_injective_of_isUnit h_unit).eq_iff]
  simp only [funext_iff, h_entry]
  refine ⟨fun h l ↦ h (finBasis ℤ_[p] L.Carrier l), fun h t ↦ ?_⟩
  -- The forms `conjForm μ' g` and `μ` agree on a basis, so they agree on `L.fracSpan`.
  have h_row : basisValues (conjForm μ' g) = basisValues μ := funext fun l ↦ by
    simp [h, basisValues]
  simpa [inv_smul_eq_iff] using
    apply_eq_of_mem_fracSpan (conjForm μ' g) μ h_row
      (mem_saturateBy_of_mem (mk_one_mem_ainfLattice t))

/-- The module `L.kisinAinf` lies in `L.fracSpan`: a power of `τ` is a non-zero divisor of
`Ainf`. -/
lemma kisinAinf_le_fracSpan : L.kisinAinf ≤ L.fracSpan := by
  rintro x ⟨⟨_, ⟨N, rfl⟩, hτx⟩, -⟩
  exact ⟨tau ^ N, by simp, hτx⟩

/-- The module `W(C♭) ⊗ L` has no `Ainf`-torsion. -/
instance : IsTorsionFree Ainf L.Ambient := .trans_faithfulSMul _ WittCFlat (_ ⊗ _)

/-! ### A frame of the lattice

The proof of `frame_theorem` reads everything off a frame of `L` (`Frame`): the period matrix
`(E * τ) ^ a • M` of `L`, with `a = L.jumpBound`, and the frame `Q`, `Q'`, `Z`, `Y`, `B` that
`New.Lift.Chart.IsPeriodMatrix.exists_frame` gives for it. -/

/-- The vector `∑ i, t i • (1 ⊗ e i)` of `L.ainfLattice` with coordinates `t` in the basis
`e = finBasis ℤ_[p] L.Carrier`. -/
private noncomputable def latticeVec (L : JumpLattice O) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf (DiagTensor.mk 1 ∘ finBasis ℤ_[p] L.Carrier)

private lemma ainfLattice_eq_range_latticeVec : L.ainfLattice = (latticeVec L).range := by
  simp [ainfLattice_eq_span_basis, latticeVec]

/-- The ring map `Bmax → BdR` that applies `φ ^ m` and then maps to `BdR`. -/
private noncomputable def frobPowToBdR (m : ℕ) : Bmax →+* BdR :=
  (algebraMap Bmax BdR).comp (toRingHom FrobGal Bmax (.ofAdd m, 1))

/-- A frame of the lattice `L`, with `a = L.jumpBound`: a period matrix `U` made from an invertible
matrix `M` (`New.Lift.Chart.IsPeriodMatrixOf`), the matrices `Q`, `Q'`, `Z`, `Y`, `B` of
`New.Lift.Chart.IsPeriodMatrix.exists_frame`, and vectors `n i` such that `τ ^ a • n i` is the
vector of `L.ainfLattice` with coordinates the column `i` of `Q`. -/
private structure Frame (L : JumpLattice O) where
  /-- An invertible matrix over `Bmax` with invariant columns. -/
  M : GL (Fin (finrank ℤ_[p] L.Carrier)) Bmax
  /-- The period matrix, over `BPlus`. -/
  U : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- The unit `μ / (E * τ)` of `Ainf`. -/
  v : Ainfˣ
  /-- The period matrix is made from `M` by the factor `(E * τ) ^ a`, with unit `v`. -/
  isPeriodMatrixOf : k.chart.IsPeriodMatrixOf ((overZp L.ρ).comp k.subgroup.subtype) L.jumpBound
    L.jumpBound (finBasis ℤ_[p] L.Carrier) M.val U v
  /-- The frame matrix over `Ainf` whose columns give the basis. -/
  Q : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf
  /-- An inverse of `Q` up to `τ ^ (a + a)`. -/
  Q' : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf
  /-- The matrix over `BPlus` with entries in `k.bicommutant` that carries `U` to
  `E ^ (a + a) • Q`. -/
  Z : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- An inverse of `Z` up to `E ^ (a + a)`. -/
  Y : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- The matrix over `S` through which the Frobenius acts on `Q`. -/
  B : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) k.S
  /-- `Q * Q' = τ ^ (a + a)`. -/
  Q_mul_Q' : Q * Q' = tau ^ (L.jumpBound + L.jumpBound) • 1
  /-- The entries of `Z` lie in `k.bicommutant`. -/
  Z_mem : ∀ i j : Fin (finrank ℤ_[p] L.Carrier), Z i j ∈ k.bicommutant
  /-- `U * Z = E ^ (a + a) • Q`. -/
  U_mul_Z : U * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • Q.map ainfToBPlus
  /-- `Y * Z = E ^ (a + a)`. -/
  Y_mul_Z : Y * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • 1
  /-- The Frobenius acts on `Q` by `φ Q = v ^ a • (Q * B)`. -/
  map_frobEnd_Q : Q.map frobEnd = v ^ L.jumpBound • (Q * B.map (↑))
  /-- The elements of `FixesThetaZ` act on `Z` through matrices over `Ainf`. -/
  exists_smul_Z : ∀ g : Gp p, k.FixesThetaZ g →
    ∃ G : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf,
      g • Z = Z * G.map ainfToBPlus
  /-- The vectors `τ ^ (-a) • Qᵀ i`. -/
  n : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient
  /-- `τ ^ a • n i` has the coordinates of the column `i` of `Q`. -/
  tau_pow_smul_n (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ^ L.jumpBound • n i = latticeVec L (Qᵀ i)

/-- Every lattice has a frame. -/
private lemma nonempty_frame : Nonempty (Frame L) := by
  -- The period matrix comes from the crystalline basis, the frame from
  -- `New.Lift.Chart.IsPeriodMatrix.exists_frame`, and `n i` from the fact that `τ ^ a` acts
  -- bijectively on `W(C♭) ⊗ L`, as `p` does not divide `τ`.
  obtain ⟨h_adm, -, -⟩ := L.inClass
  obtain ⟨M, U, v, hM⟩ := isChartOf.exists_isPeriodMatrixOf L.jumpBound L.jumpBound
    (ρ := (overZp L.ρ).comp k.subgroup.subtype) (h_adm.mono le_sup_right :)
      (finBasis ℤ_[p] L.Carrier)
    (by
      let bounds : Set ℕ := {a | ∀ u : ℤ,
        jump ((overZp L.ρ).comp k.subgroup.subtype) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
          -a ≤ u ∧ u ≤ a}
      have hbounds : bounds.Nonempty := by
        obtain ⟨a, ha⟩ := exists_jump_bound
          (ρ := (overZp L.ρ).comp k.subgroup.subtype) (γ := ofId ℤ_[p] ℂ_[p])
        exact ⟨a, ha⟩
      exact Nat.sInf_mem hbounds)
  obtain ⟨Q, Q', Z, Y, B, hQQ', hZ, hUZ, hYZ, hφQ, hZ_gal⟩ := hM.isPeriodMatrix.exists_frame
  have h_surj (x : L.Ambient) : ∃ y : L.Ambient, tau ^ L.jumpBound • y = x := by
    simpa [← map_pow] using
      ((isUnit_algebraMap_wittCFlat_of_not_p_dvd not_p_dvd_tau).pow
        L.jumpBound).smul_bijective.surjective x
  choose n hn using fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ h_surj (latticeVec L (Qᵀ i))
  exact ⟨⟨M, U, v, hM, Q, Q', Z, Y, B, hQQ', hZ, hUZ, hYZ, hφQ, hZ_gal, n, hn⟩⟩

namespace Frame

/-- The combination `F.comb m t = ∑ i, t i • φ ^ m • F.n i`. -/
private noncomputable def comb (F : Frame L) (m : ℕ) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf ((fun x : L.Ambient ↦ φ • x)^[m] ∘ F.n)

/-- `(φ ^ m τ ^ a) • F.comb m t`, with `a = L.jumpBound`, is the vector of `L.ainfLattice` with
coordinates `φ ^ m Q * t`. -/
private lemma smul_comb_eq_latticeVec (F : Frame L) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (φ ^ m • tau ^ L.jumpBound) • F.comb m t =
      latticeVec L (F.Q.map (fun r : Ainf ↦ φ ^ m • r) *ᵥ t) := by
  -- `φ ^ m` fixes the vectors `1 ⊗ e j`, so it acts on `latticeVec L v` through the coordinates.
  have h_phi_col (j : Fin (finrank ℤ_[p] L.Carrier)) : φ ^ m • latticeVec L (F.Qᵀ j) =
      latticeVec L ((F.Q.map fun r : Ainf ↦ φ ^ m • r)ᵀ j) := by
    simp [latticeVec, smul_sum, Fintype.linearCombination_apply, frobGroup_smul_smul,
      MonoidHom.map_one]
  simp [comb, smul_sum, smul_comm _ (t _), ← frobGroup_smul_smul, F.tau_pow_smul_n, ↓mulVec_eq_sum,
    -smul_pow', h_phi_col, Fintype.linearCombination_apply]

/-- `τ ^ a • ∑ i, t i • F.n i`, with `a = L.jumpBound`, is the vector of `L.ainfLattice` with
coordinates `Q * t`. -/
private lemma tau_pow_smul_sum_eq_latticeVec (F : Frame L)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    tau ^ L.jumpBound • ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i =
      latticeVec L (F.Q *ᵥ t) := by
  simpa [comb, Fintype.linearCombination_apply] using F.smul_comb_eq_latticeVec 0 t

/-- A form `μ` lies in `L.forms` if and only if, for any `m`, its coordinates
`basisValues μ ᵥ* φ ^ m M` in the frame are fixed by every `g ∈ Γ'`. The reason is that the
columns of `M` are invariant. -/
private lemma mem_forms_iff (F : Frame L) (m : ℕ) {μ : L.Functional} :
    μ ∈ L.forms ↔ ∀ (g : k.subgroup) (ν : Fin (finrank ℤ_[p] L.Carrier)),
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν =
        (toGp g.val • basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν := by
  refine forall_comm.trans (forall_congr' fun g ↦ ?_)
  refine (equivariant_iff_basisValues (F.M.isUnit.map (frobPowToBdR m).mapMatrix) ?_).trans
    funext_iff
  -- The invariance of the columns of `M`, mapped by `frobPowToBdR m`, which commutes with `g`.
  have h_cols : (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g.val).map (algebraMap ℤ_[p] Bmax) *
      F.M.val.map (fun x : Bmax ↦ toGp g.val • x) = F.M.val :=
    F.isPeriodMatrixOf.hasInvariantColumns g
  have h_mapped := congrArg (frobPowToBdR m).mapMatrix h_cols
  -- `using!`: the two actions of `g` on `BdR` agree only by unfolding their definitions.
  simpa [frobPowToBdR, smul_smul, ↓map_mul, @MulAction.compHom_smul_def _ _ Bmax, Function.comp_def,
    ← IsScalarTower.algebraMap_apply] using! h_mapped

/-- For a form `μ ∈ L.forms`, each coordinate `(basisValues μ ᵥ* φ ^ m M) ν` lies in `hodgeFil 0`
and in the field `valueField 0`, being fixed by `Γ'`. -/
private lemma coord_mem_hodgeFil_zero_and_mem_valueField (F : Frame L) (m : ℕ) {μ : L.Functional}
    (hμ : μ ∈ L.forms) (ν : Fin (finrank ℤ_[p] L.Carrier)) :
    (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ hodgeFil 0 ∧
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ valueField 0 :=
  mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed fun g ↦ (F.mem_forms_iff m).mp hμ g ν

/-- The values of a form on `F.comb m t` in terms of the frame: with `a = L.jumpBound`,
`φ ^ m E ^ a • μ (F.comb m t)` is the product of the coordinates `basisValues μ ᵥ* φ ^ m M` with
`φ ^ m Z * t`. -/
private lemma frobE_pow_smul_apply_comb (F : Frame L) (μ : L.Functional) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (k.frobE m).val ^ L.jumpBound • μ (F.comb m t) =
      basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M ⬝ᵥ
        (↑) ∘ (F.Z.map frobEnd^[m] *ᵥ ainfToBPlus ∘ t) := by
  -- Compare `smul_comb_eq_latticeVec` with `(E * τ) ^ a • M * Z = U * Z = E ^ (a + a) • Q`, and
  -- cancel the unit `φ ^ m ((E * τ) ^ a)`.
  set a : ℕ := L.jumpBound with ha
  have h_cmp : (k.frobE m).val ^ (a + a) • μ ((φ ^ m • tau ^ a) • F.comb m t) -
        basisValues μ ⬝ᵥ (frobPowToBdR m).mapMatrix ((F.U * F.Z).map (↑)) *ᵥ t • 1 =
      (k.frobE m).val ^ (a + a) • μ (latticeVec L (F.Q.map (fun r : Ainf ↦ φ ^ m • r) *ᵥ t)) -
        basisValues μ ⬝ᵥ (frobPowToBdR m).mapMatrix
          ((k.E.val ^ (a + a) • F.Q.map ainfToBPlus).map (↑)) *ᵥ t • 1 := by
    rw [F.smul_comb_eq_latticeVec, F.U_mul_Z]
  rw [Matrix.map_mul, F.isPeriodMatrixOf.map_eq_smul, ← ha, map_mul, ← mulVec_mulVec,
    dotProduct_mulVec] at h_cmp
  apply (((isUnit_smul_of_dvd_mu 1 ⟨_, F.isPeriodMatrixOf.E_mul_tau_mul.symm⟩).pow a).map
    (frobPowToBdR m)).mul_left_cancel
  -- The normalisation unfolds the maps and the coordinates; `ring_nf` then closes the goal.
  linear_combination (norm := (
    simp [latticeVec, frobPowToBdR, smul_def', ↓map_apply, val_frobE, phi_pow_smul, mul_sum,
      ↓RingHom.mapMatrix_apply, FrobGal.smul_def, sum_mul, mul_comm (μ _),
      ← IsScalarTower.algebraMap_apply, Fintype.linearCombination_apply, mulVec, dotProduct,
      basisValues, vecMul, sub_eq_zero]
    ring_nf)) h_cmp

/-- The case `t = Pi.single i 1` of `frobE_pow_smul_apply_comb`: the value of a form on
`φ ^ m • F.n i`. -/
private lemma frobE_pow_mul_apply_smul_n (F : Frame L) (μ : L.Functional) (m : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    algebraMap Ainf BdR (k.frobE m).val ^ L.jumpBound * μ (φ ^ m • F.n i) =
      ∑ ν : Fin (finrank ℤ_[p] L.Carrier), (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν *
        algebraMap BPlus BdR (frobEnd^[m] (F.Z ν i)) := by
  simpa [comb, smul_def', dotProduct, Pi.single_apply, mulVec] using
    F.frobE_pow_smul_apply_comb μ m (Pi.single i 1)

/-- The frame vectors `F.n i` lie in `L.kisinAinf`. -/
private lemma n_mem_kisinAinf (F : Frame L) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    F.n i ∈ L.kisinAinf := by
  have h_lat : tau ^ L.jumpBound • F.n i ∈ L.ainfLattice := by
    simp [F.tau_pow_smul_n, ainfLattice_eq_range_latticeVec]
  refine ⟨⟨tau ^ L.jumpBound, ⟨L.jumpBound, rfl⟩, h_lat⟩, fun m μ hμ ↦ ?_⟩
  -- The factor `frobE (m + 1) ^ a` is prime to `E`, so it does not affect the filtration.
  refine (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne m.succ_pos.ne)
    L.jumpBound).1 ?_
  have h_sum : ∑ ν, (basisValues μ ᵥ* (frobPowToBdR (m + 1)).mapMatrix F.M) ν *
      algebraMap BPlus BdR (frobEnd^[m + 1] (F.Z ν i)) ∈ hodgeFil (0 + 0) :=
    sum_mem fun ν _ ↦ mul_mem_hodgeFil
      (F.coord_mem_hodgeFil_zero_and_mem_valueField (m + 1) hμ ν).left algebraMap_mem_hodgeFil_zero
  simpa [F.frobE_pow_mul_apply_smul_n, phiInvToBdR] using h_sum

/-- Each vector `φ ^ l • F.n i` lies in `L.valueFieldPoints (L.frobKisinAinf l)`: all forms in
`L.forms` take values in the field `valueField 0` on it. -/
private lemma phi_pow_smul_n_mem_valueFieldPoints (F : Frame L) (l : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    φ ^ l • F.n i ∈ L.valueFieldPoints (L.frobKisinAinf l) := by
  refine ⟨by simp [frobKisinAinf, F.n_mem_kisinAinf], fun μ hμ ↦ ?_⟩
  -- All terms of `frobE_pow_mul_apply_smul_n` lie in the field `valueField 0`.
  have h_frob : MapsTo frobEnd (k.bicommutant : Set BPlus) k.bicommutant :=
    fun y hy ↦ k.frobEnd_mem_bicommutant hy
  have hZ_mem (ν : Fin (finrank ℤ_[p] L.Carrier)) :
      algebraMap BPlus BdR (frobEnd^[l] (F.Z ν i)) ∈ valueField 0 := by
    have h_iter : frobEnd^[l] (F.Z ν i) ∈ k.bicommutant := h_frob.iterate l (F.Z_mem ν i)
    -- `valueField 0` contains the image of `k.bicommutant`: its generators include `b * 1`.
    exact Subfield.subset_closure (.inr ⟨(⟨_, h_iter⟩, 1), by simp [RingHom.map_one]⟩)
  have h_mem : algebraMap Ainf BdR (k.frobE l).val ^ L.jumpBound * μ (φ ^ l • F.n i) ∈
      valueField 0 := by
    rw [F.frobE_pow_mul_apply_smul_n]
    exact sum_mem fun ν _ ↦
      mul_mem (F.coord_mem_hodgeFil_zero_and_mem_valueField l hμ ν).right (hZ_mem ν)
  simpa [phiInvToBdR] using div_mem h_mem (phiInvToBdR_mem_valueField (k.frobE l ^ L.jumpBound))

/-- Crystalline forms detect the coefficients of `F.comb m t`, up to the factor
`φ ^ m E ^ (a + a)` with `a = L.jumpBound`. Let `W` be a `BPlus`-submodule of `BdR`. If
`μ (F.comb m t) ∈ W` for every crystalline form `μ`, then `φ ^ m E ^ (a + a) * t i` maps into `W`
for every `i`. -/
private lemma phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms (F : Frame L) (m : ℕ)
    (W : Submodule BPlus BdR) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (hW : ∀ μ ∈ L.crysForms, μ (F.comb m t) ∈ W) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    phiInvToBdR 0 (k.frobE m ^ (L.jumpBound + L.jumpBound) * t i) ∈ W := by
  -- Test with the forms `σ ν` given by the rows of `φ ^ m M⁻¹`; their coordinates are the unit
  -- vectors. Then combine the values with row `i` of `φ ^ m Y` and use `Y * Z = E ^ (a + a)`.
  have h_ext (ν : Fin (finrank ℤ_[p] L.Carrier)) : ∃ σ : L.Functional,
      ∀ s : Rep.of (overZp L.ρ), σ (DiagTensor.mk 1 s) =
        ((algHom ℤ_[p] Bmax BdR).toLinearMap ∘ₗ
          (finBasis ℤ_[p] L.Carrier).constr ℕ (frobEnd^[m] ∘ F.M.inv ν)) s :=
    exists_functional_extend _
  choose σ hσ using h_ext
  have h_unit (ν : Fin (finrank ℤ_[p] L.Carrier)) :
      basisValues (σ ν) ᵥ* (frobPowToBdR m).mapMatrix F.M = (1 : Matrix _ _ BdR) ν := by
    funext l
    have h_inv_entry := congrArg (fun X ↦ frobPowToBdR m (X ν l)) F.M.inv_val
    -- `using!`: `algHom ℤ_[p] Bmax BdR` and `algebraMap Bmax BdR` agree only by definition.
    simpa [frobPowToBdR, FrobGal.smul_def, hσ, Matrix.mul_apply, vecMul, dotProduct, basisValues,
      Matrix.one_apply] using! h_inv_entry
  have hσ_forms (ν : Fin (finrank ℤ_[p] L.Carrier)) : σ ν ∈ L.forms := by
    simp [F.mem_forms_iff m, ↓h_unit, Matrix.one_apply]
  have hσ_mem (ν : Fin (finrank ℤ_[p] L.Carrier)) : σ ν ∈ L.crysForms :=
    ⟨hσ_forms ν, _, hσ ν⟩
  have h_sum : ∑ ν, F.Y.map frobEnd^[m] i ν • (k.frobE m).val ^ L.jumpBound • σ ν (F.comb m t) ∈
      W :=
    sum_smul_mem W (F.Y.map frobEnd^[m] i) fun ν _ ↦
      W.smul_of_tower_mem ((k.frobE m).val ^ L.jumpBound) (hW (σ ν) (hσ_mem ν))
  suffices h_eq : phiInvToBdR 0 (k.frobE m ^ (L.jumpBound + L.jumpBound) * t i) =
      ∑ ν, F.Y.map frobEnd^[m] i ν • (k.frobE m).val ^ L.jumpBound • σ ν (F.comb m t) by
    rw [h_eq]
    exact h_sum
  simpa [↓F.frobE_pow_smul_apply_comb, ↓h_unit, ↓map_mul, ← mulVec_mulVec, val_frobE,
    algebraMap_eq_diagonal, phi_pow_smul, ↓mulVec.eq_1 (F.Y.map _), smul_def', phiInvToBdR,
    dotProduct, Matrix.one_apply, ← IsScalarTower.algebraMap_apply] using
    congr(algebraMap _ BdR (((frobEnd ^ m).mapMatrix $F.Y_mul_Z.symm *ᵥ ainfToBPlus ∘ t) i))

/-- For `x ∈ L.ainfLattice` and `a = L.jumpBound`, `τ ^ a • x` is a combination `F.comb 0 t` of
the `F.n i`. -/
private lemma exists_comb_eq_tau_pow_smul_of_mem_ainfLattice (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) :
    ∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = tau ^ L.jumpBound • x := by
  -- With `x = Σ α i (1 ⊗ e i)`, take `t = Q' * α` and use `Q * Q' = τ ^ (a + a)`.
  obtain ⟨α, rfl⟩ := ainfLattice_eq_range_latticeVec.le hx
  refine ⟨F.Q' *ᵥ α, ?_⟩
  simpa [comb, F.Q_mul_Q', pow_add, Fintype.linearCombination_apply, mul_smul, smul_mulVec] using
    F.tau_pow_smul_sum_eq_latticeVec (F.Q' *ᵥ α)

/-- Clause (a) of `frame_theorem`: an `S`-linear map `f : Ainf → S` carries a linear relation among
vectors of `L.valueFieldPoints L.fracSpan` to the relation with coefficients `f (c i)`. -/
private lemma sum_map_smul_eq_zero_of_sum_smul_eq_zero (F : Frame L) (f : Ainf →ₗ[k.S] k.S)
    {ι : Type} [Fintype ι] (v : ι → L.Ambient) (c : ι → Ainf)
    (hv : ∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan) (hc : ∑ i : ι, c i • v i = 0) :
    ∑ i : ι, f (c i) • v i = 0 := by
  -- A non-zero multiple of the sum is `F.comb 0 t`. The crystalline forms kill it, because
  -- `sum_phiInvToBdR_map_mul_mem_of_mem_valueField` carries the relation `μ (∑ i, c i • v i) = 0`
  -- through `f`; so `t = 0`.
  choose hv_frac hv_val using hv
  obtain ⟨r, hr, h_mem⟩ := fracSpan.sum_smul_mem (fun i ↦ f (c i)) (t := univ) fun i _ ↦ hv_frac i
  obtain ⟨t, ht⟩ := F.exists_comb_eq_tau_pow_smul_of_mem_ainfLattice h_mem
  have h_kill : ∀ μ ∈ L.crysForms, μ (F.comb 0 t) ∈ (⊥ : Submodule BPlus BdR) := by
    rintro μ ⟨hμ, -⟩
    have h_rel : ∑ i, phiInvToBdR 0 (c i) * μ (v i) ∈ (⊥ : Submodule BPlus BdR) := by
      simpa [smul_def', phiInvToBdR] using congrArg μ hc
    have h_zero : ∑ i, algebraMap Ainf BdR (f (c i)).1 * μ (v i) = 0 := by
      simpa [phiInvToBdR] using
        sum_phiInvToBdR_map_mul_mem_of_mem_valueField f _ c (fun i ↦ hv_val i μ hμ) (W := ⊥) h_rel
    simp [ht, smul_def', h_zero]
  have ht_zero (i : Fin (finrank ℤ_[p] L.Carrier)) : t i = 0 := by
    simpa using F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms 0 ⊥ t h_kill i
  simpa [comb, nonZeroDivisors.ne_zero hr, ht_zero, smul_eq_val_smul,
    Fintype.linearCombination_apply] using
    ht.symm

/-- If `w` divides every coefficient `t i`, then `F.comb 0 t` is `w` times a combination of the
`F.n i`. -/
private lemma exists_smul_comb_eq_of_dvd (F : Frame L) (w : Ainf)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) (hw : ∀ i : Fin (finrank ℤ_[p] L.Carrier), w ∣ t i) :
    ∃ u : Fin (finrank ℤ_[p] L.Carrier) → Ainf, w • F.comb 0 u = F.comb 0 t := by
  obtain ⟨u, rfl⟩ : (fun _ : Fin (finrank ℤ_[p] L.Carrier) ↦ w) ∣ t := pi_dvd_iff.mpr hw
  exact ⟨u, (map_smul (F.comb 0) w u).symm⟩

/-- Applying `φ ^ m` to `F.comb 0 t` gives the combination of the `φ ^ m • F.n i` with the
coefficients `φ ^ m • t i`. -/
private lemma comb_phi_pow_smul (F : Frame L) (m : ℕ) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb m (fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ φ ^ m • t i) = φ ^ m • F.comb 0 t := by
  simp [comb, smul_iterate, smul_sum, Fintype.linearCombination_apply, frobGroup_smul_smul]

/-- The test for `τ`: if every crystalline form sends `φ ^ (m + 1) • F.comb 0 t` into `hodgeFil 1`,
for every `m`, then `τ` divides every coefficient `t i`. -/
private lemma tau_dvd_of_forall_crysForms (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (ht : ∀ m : ℕ, ∀ μ ∈ L.crysForms, μ (φ ^ (m + 1) • F.comb 0 t) ∈ hodgeFil 1)
    (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ∣ t i := by
  -- By `tau_dvd_of_theta_frobEnd` it suffices that `E` divides every `φ ^ (m + 1) (t i)`. The
  -- factor `frobE (m + 1) ^ (a + a)` that the coefficient test leaves is prime to `E`.
  refine tau_dvd_of_theta_frobEnd fun m ↦ ?_
  have h_forms : ∀ μ ∈ L.crysForms, μ (F.comb (m + 1) fun j ↦ φ ^ (m + 1) • t j) ∈
      (hodgeFil 1).restrictScalars BPlus := by
    simpa [F.comb_phi_pow_smul] using ht m
  have h_fil : phiInvToBdR 0 (k.frobE (m + 1) ^ (L.jumpBound + L.jumpBound) * φ ^ (m + 1) • t i) ∈
      hodgeFil 1 :=
    F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms (m + 1) _ _ h_forms i
  have h_dvd : (k.frobE 0 : Ainf) ∣
      k.frobE (m + 1) ^ (L.jumpBound + L.jumpBound) * φ ^ (m + 1) • t i :=
    phiInvToBdR_mem_hodgeFil_one_iff.mp h_fil
  -- At index `0`, `thetaPhiInv` is `θ`; and `θ` does not kill `frobE (m + 1)`.
  have h_theta (r : Ainf) : thetaPhiInv 0 r = theta r := by simp [thetaPhiInv]
  have h_E_ne : theta (k.frobE (m + 1)).val ≠ 0 := by
    rw [← h_theta, Ne, ← frobE_dvd_iff]
    exact not_frobE_dvd_frobE_of_ne m.succ_pos.ne
  simpa [frobE_dvd_iff, phi_pow_smul, h_theta, h_E_ne] using h_dvd

/-- Let `x ∈ L.kisinAinf`. If `τ ^ N • x` is a combination `F.comb 0 t` of the `F.n i`, then so is
`x`: the powers of `τ` are removed one at a time by the test for `τ`. -/
private lemma exists_comb_eq_of_exists_comb_eq_tau_pow_smul (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) (N : ℕ) :
    (∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = tau ^ N • x) →
      ∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rintro ⟨t, ht⟩
    rw [pow_succ', mul_smul] at ht
    -- `E` divides `φ ^ (m + 1) τ`, so `τ ^ (N + 1) • x` passes the test for `τ`.
    have h_fil (m : ℕ) : ∀ μ ∈ L.crysForms, μ (φ ^ (m + 1) • F.comb 0 t) ∈ hodgeFil 1 := by
      rintro μ ⟨hμ, -⟩
      obtain ⟨-, hτx_forms⟩ := L.kisinAinf.smul_mem (tau ^ N) hx
      have h_tau : phiInvToBdR 0 (φ ^ (m + 1) • tau) ∈ hodgeFil 1 :=
        phiInvToBdR_mem_hodgeFil_one_iff.mpr (frobE_dvd_phi_pow_tau m.succ_pos)
      have h_forms : μ (φ ^ (m + 1) • tau ^ N • x) ∈ hodgeFil 0 := hτx_forms m μ hμ
      simpa [ht, smul_def', frobGroup_smul_smul, phiInvToBdR] using mul_mem_hodgeFil h_tau h_forms
    apply ih
    simpa [ht] using F.exists_smul_comb_eq_of_dvd tau t (F.tau_dvd_of_forall_crysForms t h_fil)

/-- The frame vectors `F.n i` span `L.kisinAinf` over `Ainf`. -/
private lemma span_n_eq_kisinAinf (F : Frame L) : span Ainf (Set.range F.n) = L.kisinAinf := by
  refine L.kisinAinf.span_eq_of_le (range_subset_iff.mpr F.n_mem_kisinAinf) fun x hx ↦ ?_
  -- Some `τ ^ N • x` lies in `L.ainfLattice`; then `τ ^ (a + N) • x` is a combination of the
  -- `F.n i`.
  obtain ⟨⟨_, ⟨N, rfl⟩, hτx⟩, -⟩ := Submodule.mem_inf.mp hx
  have h_comb : ∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf,
      F.comb 0 t = tau ^ (L.jumpBound + N) • x := by
    simpa only [smul_smul, ← pow_add] using F.exists_comb_eq_tau_pow_smul_of_mem_ainfLattice hτx
  simpa [mem_span_range_iff_exists_fun, comb, Fintype.linearCombination_apply] using
    F.exists_comb_eq_of_exists_comb_eq_tau_pow_smul hx (L.jumpBound + N) h_comb

/-- The vectors `φ ^ l • F.n i` span `L.valueFieldPoints (L.frobKisinAinf l)` over `S`. -/
private lemma span_phi_pow_smul_n_eq_valueFieldPoints (F : Frame L) (l : ℕ) :
    span k.S (Set.range fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ φ ^ l • F.n i) =
      L.valueFieldPoints (L.frobKisinAinf l) := by
  refine (valueFieldPoints _).span_eq_of_le
    (range_subset_iff.mpr (F.phi_pow_smul_n_mem_valueFieldPoints l)) fun x hx ↦ ?_
  -- Write `φ ^ (-l) x = ∑ i, t i • n i` and apply the `S`-linear map `k.coord₀ : Ainf → S`, which
  -- sends `1` to `1`, to the relation `-x + ∑ i, φ ^ l (t i) • φ ^ l • n i = 0`.
  obtain ⟨hx_frob, hx_val⟩ := hx
  obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun Ainf).mp (F.span_n_eq_kisinAinf.ge hx_frob)
  have h_le : L.frobKisinAinf l ≤ L.fracSpan :=
    fun y hy ↦ by simpa using smul_mem_fracSpan (φ ^ l) (kisinAinf_le_fracSpan hy)
  -- The vector `x` and the `φ ^ l • F.n i`, indexed by `Option`.
  let w : Option (Fin (finrank ℤ_[p] L.Carrier)) → L.Ambient :=
    fun o ↦ o.elim x fun i ↦ φ ^ l • F.n i
  have hw_frac : ∀ o, w o ∈ L.valueFieldPoints L.fracSpan := by
    rintro (_ | i)
    · exact ⟨h_le hx_frob, hx_val⟩
    · exact (F.phi_pow_smul_n_mem_valueFieldPoints l i).imp_left (h_le ·)
  have h_rel : ∑ o, k.coord₀ (φ ^ l • o.elim (-1) t) • w o = 0 := by
    refine F.sum_map_smul_eq_zero_of_sum_smul_eq_zero k.coord₀ w _ hw_frac ?_
    simp [w, ← frobGroup_smul_smul, ← smul_sum, ht]
  refine (mem_span_range_iff_exists_fun k.S).mpr ⟨fun i ↦ k.coord₀ (φ ^ l • t i), ?_⟩
  simpa [w, add_eq_zero_iff_eq_neg'] using h_rel

/-- The vectors `F.n i` are linearly independent over `Ainf`: crystalline forms detect the
coefficients. -/
private lemma linearIndependent_n (F : Frame L) : LinearIndependent Ainf F.n := by
  refine Fintype.linearIndependent_iff.mpr fun t ht i ↦ ?_
  have h_kill : ∀ μ ∈ L.crysForms, μ (F.comb 0 t) ∈ (⊥ : Submodule BPlus BdR) := by
    simp [comb, ht, Fintype.linearCombination_apply]
  simpa using F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms 0 ⊥ t h_kill i

private lemma comb_zero_apply (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb 0 t = ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i := by
  simp [comb, Fintype.linearCombination_apply]

/-- The frame vectors `F.n i` span the Kisin module over `S`. -/
private lemma span_n_eq_kisinModule (F : Frame L) : span k.S (Set.range F.n) = L.kisinModule := by
  simpa [frobKisinAinf_zero] using F.span_phi_pow_smul_n_eq_valueFieldPoints 0

/-- Clause (b) of `frame_theorem`. Let `3 e ≤ p ^ l` and `e A ≤ p ^ l δ`. Then `p ^ (4 δ)` times a
vector `x` of `L.valueFieldPoints (L.frobKisinAinf l)` lies in the `S`-span of the vectors `y`
of that module with `g • μ y - μ y ∈ hodgeFil A` for all `μ ∈ L.forms` and all `g ∈ Γ'`. -/
private lemma pow_smul_mem_span_of_mem_valueFieldPoints (F : Frame L) {l A δ : ℕ}
    (hl : 3 * k.e ≤ p ^ l) (hA : k.e * A ≤ p ^ l * δ) {x : L.Ambient}
    (hx : x ∈ L.valueFieldPoints (L.frobKisinAinf l)) :
    p ^ (4 * δ) • x ∈ span k.S
      {y ∈ L.valueFieldPoints (L.frobKisinAinf l) |
        ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g.val • μ y - μ y ∈ hodgeFil A} := by
  -- The radius lemma writes `φ ^ l Z = frobE l ^ a • (D * V)` with `D` fixed by `Γ'`, and
  -- `p ^ (4 δ) • c` lies in the span of the `y` with `V * y` natural modulo `E ^ A`.
  simp only [← F.span_phi_pow_smul_n_eq_valueFieldPoints l, mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨V, D, hD, hZV, h_rad⟩ :=
    radius_lemma (fixes _) (by simpa using (exists_smul_z 1).choose_spec) F.Z_mem F.Y_mul_Z
      (F.exists_smul_Z _ (fixes _)).choose_spec hl L.jumpBound
  rw [← Fintype.linearCombination_apply, ← map_nsmul]
  refine mapsTo_span (fun y hy ↦ ?_) (h_rad A δ hA c)
  refine ⟨⟨y, rfl⟩, fun μ hμ g ↦ ?_⟩
  -- Here `V * y = r + E ^ A • w` with `r` a vector of naturals.
  choose r w hw using mem_natCongruentSet.mp hy
  let coords : Fin (finrank ℤ_[p] L.Carrier) → BdR :=
    basisValues μ ᵥ* (frobPowToBdR l).mapMatrix F.M
  have h_val : ∑ i, (y i).val • μ (φ ^ l • F.n i) =
      coords ⬝ᵥ (↑) ∘ (D *ᵥ ((fun i ↦ (r i : BPlus)) + ainfToBPlus k.E.val ^ A • w)) := by
    simpa [coords, comb, hZV, ← mulVec_mulVec,
      eq_add_of_sub_eq' (funext hw : _ = (_ : BPlus) • w), algebraMap.smul, ← smul_sum, dotProduct,
      Function.comp_def, Fintype.linearCombination_apply, smul_mulVec] using
      F.frobE_pow_smul_apply_comb μ l fun i ↦ (y i : Ainf)
  -- The part with `r` is fixed by `g`, and the part with `E ^ A • w` lies in `hodgeFil A`.
  have h_coords_fix (ν : Fin (finrank ℤ_[p] L.Carrier)) : toGp g.val • coords ν = coords ν :=
    ((F.mem_forms_iff l).mp hμ g ν).symm
  have hD_fix (ν i : Fin (finrank ℤ_[p] L.Carrier)) : toGp g.val • D ν i = D ν i := by
    simpa using congrFun₂ (hD _ (fixes g).left) ν i
  have h_err : ∑ ν, coords ν *
      (phiInvToBdR 0 (k.frobE 0) ^ (A : ℤ) * algebraMap BPlus BdR (D ν ⬝ᵥ w)) ∈
        hodgeFil (0 + (A + 0)) :=
    sum_mem fun ν _ ↦ mul_mem_hodgeFil (F.coord_mem_hodgeFil_zero_and_mem_valueField l hμ ν).left
      (mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil 0 A) algebraMap_mem_hodgeFil_zero)
  simpa [h_val, ↓mulVec_add, mul_add, frobE, smul_sum, h_coords_fix, hD_fix,
    Fintype.linearCombination_apply, smul_eq_val_smul, dotProduct, mulVec_smul, mulVec,
    ← IsScalarTower.algebraMap_apply, sum_add_distrib, phiInvToBdR] using
    sub_mem (smul_mem_hodgeFil (toGp g) h_err) h_err

/-- Clause (d) of `frame_theorem`: for a crystalline form `μ` and `y` in the Kisin module,
`E ^ a • μ y` with `a = L.jumpBound` is the image of an element of `k.bicommutant`. -/
private lemma exists_mem_bicommutant_of_mem_kisinModule (F : Frame L) {μ : L.Functional}
    (hμ_crys : μ ∈ L.crysForms) {y : L.Ambient} (hy : y ∈ L.kisinModule) :
    ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s := by
  -- The coordinates of `μ` are fixed elements of `Bmax`, so they come from `k.bicommutant`.
  obtain ⟨hμ, l, hl⟩ := hμ_crys
  rw [← F.span_n_eq_kisinModule] at hy
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k.S).mp hy
  have h_fixed (ν : Fin (finrank ℤ_[p] L.Carrier)) (g : k.subgroup) :
      toGp g.val • ∑ i, l (finBasis ℤ_[p] L.Carrier i) * F.M i ν =
        ∑ i, l (finBasis ℤ_[p] L.Carrier i) * F.M i ν := by
    simpa [hl, frobPowToBdR, ← map_mul, ← map_sum, basisValues, Prod.mk_one_one, vecMul,
      dotProduct] using ((F.mem_forms_iff 0).mp hμ g ν).symm
  choose b hb_mem hb using fun ν ↦
    isChartOf.exists_mem_bicommutant_of_fixed
      (b := ∑ i, l (finBasis ℤ_[p] L.Carrier i) * F.M i ν) (h_fixed ν)
  refine ⟨b ⬝ᵥ F.Z *ᵥ ainfToBPlus ∘ fun i ↦ (c i : Ainf), ?_, ?_⟩
  · simp (maxDischargeDepth := 4) [sum_mem, mul_mem, hb_mem, F.Z_mem, dotProduct, mulVec]
  · simpa [hl, frobPowToBdR, ← map_mul, ← map_sum, ← hb, F.comb_zero_apply, frobE, smul_eq_val_smul,
      dotProduct, vecMul, basisValues, Prod.mk_one_one, ← IsScalarTower.algebraMap_apply] using
      F.frobE_pow_smul_apply_comb μ 0 fun i ↦ (c i : Ainf)

/-- Clause (e) of `frame_theorem`. Suppose `d` divides `r` whenever `d` divides `E ^ m r` in
`BPlus`. If every crystalline form `μ` has `E ^ n • μ x` in `BPlus ∙ d`, then `x ∈ L.kisinAinf` lies
in `d • L.kisinAinf`. -/
private lemma mem_smul_kisinAinf_of_forall_crysForms (F : Frame L) (d : Ainf)
    (hd : ∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r)
    {x : L.Ambient} (hx : x ∈ L.kisinAinf) {n : ℕ}
    (h_forms : ∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) :
    x ∈ d • L.kisinAinf := by
  -- Read off the coefficients of `x` modulo `d`; the two powers of `E` are dropped by `hd`.
  obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (F.span_n_eq_kisinAinf.ge hx)
  have h_dvd (i : Fin (finrank ℤ_[p] L.Carrier)) : d ∣ t i := by
    have h_forms' (μ : L.Functional) (hμ : μ ∈ L.crysForms) :
        μ (F.comb 0 (k.E.val ^ n • t)) ∈ BPlus ∙ algebraMap Ainf BdR d := by
      rw [map_smul, map_smul, F.comb_zero_apply]
      exact h_forms μ hμ
    obtain ⟨y, hy⟩ := mem_span_singleton.mp
      (F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms 0 _ (k.E.val ^ n • t) h_forms' i)
    have h_dvd_E : ainfToBPlus d ∣
        ainfToBPlus (k.E.val ^ (L.jumpBound + L.jumpBound) * (k.E.val ^ n * t i)) := by
      refine ⟨y, algebraMap_injective BPlus BdR ?_⟩
      simpa [frobE, commutes y, smul_def', ← IsScalarTower.algebraMap_apply, phiInvToBdR] using
        hy.symm
    exact hd (map_dvd ainfToBPlus (hd h_dvd_E))
  obtain ⟨u, hu⟩ := F.exists_smul_comb_eq_of_dvd d t h_dvd
  rw [← F.comb_zero_apply t, ← hu, F.comb_zero_apply, ← F.span_n_eq_kisinAinf]
  exact smul_mem_pointwise_smul _ d _ ((mem_span_range_iff_exists_fun Ainf).mpr ⟨u, rfl⟩)

/-- Clause (f) of `frame_theorem`: `τ ^ a`, with `a = L.jumpBound`, carries `L.kisinAinf` into
`L.ainfLattice`. -/
private lemma tau_pow_smul_mem_ainfLattice_of_mem_kisinAinf (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) : tau ^ L.jumpBound • x ∈ L.ainfLattice := by
  obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (F.span_n_eq_kisinAinf.ge hx)
  simp [F.tau_pow_smul_sum_eq_latticeVec, ainfLattice_eq_range_latticeVec]

/-- Clause (g) of `frame_theorem`: `τ ^ a`, with `a = L.jumpBound`, carries `L.ainfLattice` into
`L.kisinAinf`. -/
private lemma tau_pow_smul_mem_kisinAinf_of_mem_ainfLattice (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) : tau ^ L.jumpBound • x ∈ L.kisinAinf := by
  obtain ⟨t, ht⟩ := F.exists_comb_eq_tau_pow_smul_of_mem_ainfLattice hx
  rw [← ht, ← F.span_n_eq_kisinAinf, F.comb_zero_apply]
  exact (mem_span_range_iff_exists_fun Ainf).mpr ⟨t, rfl⟩

/-- Clause (h) of `frame_theorem`: `E ^ a • φ`, with `a = L.jumpBound` and `E` the unit
`k.frobEUnit 0` of `W(C♭)`, maps the Kisin module into itself. -/
private lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinModule) : k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule := by
  -- We have `φ τ = E * τ * v` and `φ Q = v ^ a • (Q * B)`; cancel `τ ^ a` and `v ^ a`.
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k.S).mp (F.span_n_eq_kisinModule.ge hx)
  refine F.span_n_eq_kisinModule.le ((mem_span_range_iff_exists_fun k.S).mpr ⟨F.B *ᵥ k.φ ∘ c, ?_⟩)
  simpa [mul_comm _ F.v.val, mul_comm _ tau, phi_smul_ainf, F.map_frobEnd_Q,
    ← F.isPeriodMatrixOf.E_mul_tau_mul, ← F.tau_pow_smul_sum_eq_latticeVec, ← mulVec_mulVec,
    mul_pow, ↓frobEUnit_pow_smul, Units.smul_def, smul_sum (r := φ), Chart.φ, frobE, comb, mulVec,
    dotProduct, smul_eq_val_smul, frobGroup_smul_smul, smul_mulVec, Fintype.linearCombination_apply,
    mul_smul] using
    (F.smul_comb_eq_latticeVec 1 fun i ↦ φ • (c i : Ainf)).symm

end Frame

/-- The properties of `L.kisinAinf` and of the Kisin module `L.kisinModule` given by the frame
theorem, with `a = L.jumpBound`, `S = k.S` the ring of the Kummer chart and `E = k.E`. -/
structure FrameProperties (L : JumpLattice O) : Prop where
  /-- (a) An `S`-linear map `f : Ainf → S` carries a relation `∑ i, c i • v i = 0` among vectors of
  `L.valueFieldPoints L.fracSpan` to the relation `∑ i, f (c i) • v i = 0`. -/
  sum_map_smul_eq_zero :
    ∀ (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι] (v : ι → L.Ambient) (c : ι → Ainf),
      (∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan) →
        ∑ i : ι, c i • v i = 0 → ∑ i : ι, f (c i) • v i = 0
  /-- (b) If `3 e ≤ p ^ l` and `e A ≤ p ^ l δ`, then `p ^ (4 δ)` times a vector of
  `L.valueFieldPoints (L.frobKisinAinf l)` lies in the `S`-span of the vectors `y` of that module
  with `g • μ y - μ y ∈ hodgeFil A` for every `μ ∈ L.forms` and every `g ∈ Γ'`. -/
  pow_smul_mem_span_of_mem_valueFieldPoints :
    ∀ l A δ : ℕ, 3 * k.e ≤ p ^ l → k.e * A ≤ p ^ l * δ →
      ∀ x ∈ L.valueFieldPoints (L.frobKisinAinf l),
        p ^ (4 * δ) • x ∈ span k.S
          {y ∈ L.valueFieldPoints (L.frobKisinAinf l) |
            ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g.val • μ y - μ y ∈ hodgeFil A}
  /-- (c) `L.kisinAinf` is the `Ainf`-span of the Kisin module. -/
  kisinAinf_eq_span_kisinModule : L.kisinAinf = span Ainf (L.kisinModule : Set L.Ambient)
  /-- (d) For a crystalline form `μ` and `y` in the Kisin module, `E ^ a • μ y` is the image of an
  element of `k.bicommutant`. -/
  exists_mem_bicommutant_pow_smul_eq :
    ∀ μ ∈ L.crysForms, ∀ y ∈ L.kisinModule,
      ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s
  /-- (e) Let `d ∈ Ainf` divide `r` whenever it divides `E ^ m r` in `BPlus`. Then `x ∈ L.kisinAinf`
  lies in `d • L.kisinAinf` once, for one `n`, `E ^ n • μ x ∈ BPlus ∙ d` for every crystalline form
  `μ`. -/
  mem_smul_kisinAinf_of_forall_crysForms :
    ∀ d : Ainf, (∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r) →
      ∀ x ∈ L.kisinAinf, ∀ n : ℕ,
        (∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) →
          x ∈ d • L.kisinAinf
  /-- (f) `τ ^ a` carries `L.kisinAinf` into `L.ainfLattice`. -/
  tau_pow_smul_mem_ainfLattice : ∀ x ∈ L.kisinAinf, tau ^ L.jumpBound • x ∈ L.ainfLattice
  /-- (g) `τ ^ a` carries `L.ainfLattice` into `L.kisinAinf`. -/
  tau_pow_smul_mem_kisinAinf : ∀ x ∈ L.ainfLattice, tau ^ L.jumpBound • x ∈ L.kisinAinf
  /-- (h) `E ^ a • φ`, with `E` the unit `k.frobEUnit 0` of `W(C♭)`, maps the Kisin module into
  itself. -/
  frobEUnit_pow_smul_phi_smul_mem_kisinModule :
    ∀ x ∈ L.kisinModule, k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule
  /-- (i) Some vectors `v i`, one for each index of a basis of `L`, span the Kisin module over `S`,
  span `L.kisinAinf` over `Ainf`, and are linearly independent over `Ainf`. -/
  exists_span_eq_kisinModule_linearIndependent :
    ∃ v : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient,
      span k.S (Set.range v) = L.kisinModule ∧
      span Ainf (Set.range v) = L.kisinAinf ∧
      LinearIndependent Ainf v

/-- The frame theorem for the lattice `L` over the Kummer chart `k`: `L` has the nine properties of
`FrameProperties`. This gives part of Kisin's theorem: it shows `E ^ a φ N ⊆ N` but not the
finite-height inclusion `E ^ n N ⊆ S φ N`. That theorem concerns the module attached to a
crystalline lattice, for Kummer charts. -/
theorem frame_theorem : FrameProperties L := by
  -- Every field is read off a frame `F` of `L` (`Frame`). The vectors `F.n i` span `L.kisinAinf`
  -- over `Ainf`, and the `φ ^ l • F.n i` span `L.valueFieldPoints (L.frobKisinAinf l)` over `S`;
  -- the other fields are computations in these coordinates.
  obtain ⟨F⟩ : Nonempty (Frame L) := nonempty_frame
  exact
    { sum_map_smul_eq_zero := F.sum_map_smul_eq_zero_of_sum_smul_eq_zero
      pow_smul_mem_span_of_mem_valueFieldPoints l A δ hl hA x :=
        F.pow_smul_mem_span_of_mem_valueFieldPoints hl hA
      kisinAinf_eq_span_kisinModule := by
        rw [← F.span_n_eq_kisinModule, span_span_of_tower, F.span_n_eq_kisinAinf]
      exists_mem_bicommutant_pow_smul_eq μ hμ y := F.exists_mem_bicommutant_of_mem_kisinModule hμ
      mem_smul_kisinAinf_of_forall_crysForms d hd x hx n :=
        F.mem_smul_kisinAinf_of_forall_crysForms d hd hx
      tau_pow_smul_mem_ainfLattice x := F.tau_pow_smul_mem_ainfLattice_of_mem_kisinAinf
      tau_pow_smul_mem_kisinAinf x := F.tau_pow_smul_mem_kisinAinf_of_mem_ainfLattice
      frobEUnit_pow_smul_phi_smul_mem_kisinModule x := F.frobEUnit_pow_smul_phi_smul_mem_kisinModule
      exists_span_eq_kisinModule_linearIndependent :=
        ⟨F.n, F.span_n_eq_kisinModule, F.span_n_eq_kisinAinf, F.linearIndependent_n⟩ }

/-- `kisinAinf` is the A_inf-module of those x in A_inf[1/τ] ⊗ L with μ(φ^n x) ∈ B_dR⁺ for all n ≥ 1
and all Γ'-equivariant forms μ (`forms`). It equals the A_inf-span of the Kisin module
`kisinModule`, the S-module of its elements on which all these forms take values in the field
`k.valueField 0`. This is the field `kisinAinf_eq_span_kisinModule` of `frame_theorem`. -/
lemma kisinAinf_eq_span_kisinModule : L.kisinAinf = span Ainf (L.kisinModule : Set L.Ambient) :=
  frame_theorem.kisinAinf_eq_span_kisinModule

/-- Let `μ` be a crystalline invariant form of `L` (`crysForms`: an invariant functional
W(C^♭) ⊗ L → `BdR` whose restriction to 1 ⊗ L comes from a ℤ_p-linear map L → `Bmax`), and let `y`
be a vector of the Kisin module of `L`. Let `jumpBound` be the least a such that all Hodge–Tate
jumps of `L` lie in [−a, a]. Then `E ^ jumpBound • μ y` is the image in `BdR` of an element of
`bicommutant`, the ring S_B ⊂ `BPlus` of the chart, which is the closure of S[E/p] in `BPlus` with p
inverted. -/
lemma exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule {μ : L.Functional}
    (hμ : μ ∈ L.crysForms) {y : L.Ambient} (hy : y ∈ L.kisinModule) :
    ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s :=
  frame_theorem.exists_mem_bicommutant_pow_smul_eq μ hμ y hy

/-- Crystalline forms detect divisibility in `kisinAinf`. Let powers of `E` cancel from `d`: if `d`
divides `E ^ m * r` in `BPlus`, then `d` divides `r` in `Ainf`. If `x` lies in `kisinAinf` and, for
one `n`, the values `E ^ n • μ x` of all crystalline invariant forms `μ` are `BPlus`-multiples of
`d`, then `x` lies in `d • kisinAinf`. -/
lemma mem_smul_kisinAinf_of_crysForms {d : Ainf}
    (h_cancel : ∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r)
    {x : L.Ambient} (hx : x ∈ L.kisinAinf) {n : ℕ}
    (h_val : ∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) :
    x ∈ d • L.kisinAinf :=
  frame_theorem.mem_smul_kisinAinf_of_forall_crysForms d h_cancel x hx n h_val

/-- Multiplication by `tau ^ jumpBound` maps `kisinAinf` into `ainfLattice`. -/
lemma tau_pow_jumpBound_smul_mem_ainfLattice_of_mem_kisinAinf {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) : tau ^ L.jumpBound • x ∈ L.ainfLattice :=
  frame_theorem.tau_pow_smul_mem_ainfLattice x hx

/-- Multiplication by `tau ^ jumpBound` maps `ainfLattice` into `kisinAinf`. -/
lemma tau_pow_jumpBound_smul_mem_kisinAinf_of_mem_ainfLattice {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) : tau ^ L.jumpBound • x ∈ L.kisinAinf :=
  frame_theorem.tau_pow_smul_mem_kisinAinf x hx

/-- For a jump lattice `L`, there is a family `v` in W(C^♭) ⊗ L, indexed by `Fin` of the ℤ_p-rank of
`L`, that is linearly independent over `Ainf`. Its `S`-span is the Kisin module of `L`, and its
`Ainf`-span is `kisinAinf`, the A_inf-module of the x in A_inf[1/τ] ⊗ L with μ(φ^n x) ∈ B_dR^+ for
all n ≥ 1 and all invariant forms μ. -/
lemma exists_span_eq_kisinModule_linearIndependent :
    ∃ v : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient,
      span k.S (Set.range v) = L.kisinModule ∧
      span Ainf (Set.range v) = L.kisinAinf ∧
      LinearIndependent Ainf v :=
  frame_theorem.exists_span_eq_kisinModule_linearIndependent

/-- For a jump lattice `L` (a finite free `O`-module with a `Γ`-action, crystalline over `Γ'`), the
vectors of `L.frobKisinAinf l`, the image of `kisinAinf` under `φ ^ l`, on which all forms in
`L.forms` take values in the field `valueField 0` ⊂ B_dR form the `S`-span of the image of the Kisin
module `L.kisinModule` under `φ ^ l`. -/
lemma valueFieldPoints_frobKisinAinf_eq_span (l : ℕ) :
    L.valueFieldPoints (L.frobKisinAinf l) =
      span k.S ((fun y : L.Ambient ↦ φ ^ l • y) '' (L.kisinModule : Set L.Ambient)) := by
  -- Both sides are spanned by the vectors `φ ^ l • F.n i` of a frame `F`, as `φ` preserves `S`.
  obtain ⟨F⟩ : Nonempty (Frame L) := nonempty_frame
  rw [← F.span_phi_pow_smul_n_eq_valueFieldPoints l, ← F.span_n_eq_kisinModule]
  refine le_antisymm (span_mono (range_subset_iff.mpr fun i ↦ ?_)) (span_le.2 ?_)
  · exact ⟨F.n i, subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k.S).mp hy
    refine (mem_span_range_iff_exists_fun k.S).mpr ⟨fun i ↦ (k.φ ^ l) (c i), ?_⟩
    simp only [smul_sum, smul_eq_val_smul, frobGroup_smul_smul, Chart.coe_phi_pow, phi_pow_smul]

private lemma mem_kisinAinf_of_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    x ∈ L.kisinAinf :=
  hx.left

/-- Some power of `tau` multiplies a vector of `kisinAinf` into `ainfLattice`. -/
private lemma mem_saturateBy_of_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.kisinAinf) :
    x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice :=
  hx.left

/-- For a jump lattice `L` (a finite free `O`-module with a `Γ`-action, crystalline over `Γ'` of the
Kummer chart `k`), the Kisin module is free over `S`. This module consists of the x in `kisinAinf`
on which all `Γ'`-equivariant forms take values in the field `valueField 0`. -/
lemma free_kisinModule : Module.Free k.S L.kisinModule := by
  -- The family `v` is linearly independent over `Ainf`, hence over `S`, and spans the module.
  obtain ⟨v, h_span_S, -, h_indep⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  rw [← h_span_S]
  exact .of_basis (Basis.span (h_indep.restrict_scalars' k.S))

/-- After inverting `tau`, the `Ainf`-span of the Kisin module and `ainfLattice` agree: they have
the same saturation by the powers of `tau`. This is a case of the comparison over `A_inf[1/μ]` for
Breuil–Kisin–Fargues modules (Bhatt–Morrow–Scholze 2018, Lemma 4.26), before the Frobenius twist. -/
lemma saturateBy_tau_span_kisinModule :
    saturateBy (Submonoid.powers tau) (span Ainf (L.kisinModule : Set L.Ambient)) =
      saturateBy (Submonoid.powers tau) L.ainfLattice := by
  -- `tau ^ jumpBound` carries each of `kisinAinf` and `ainfLattice` into the other.
  have h_le {M N : Submodule Ainf L.Ambient} (hMN : ∀ {x}, x ∈ M → tau ^ L.jumpBound • x ∈ N) :
      saturateBy (Submonoid.powers tau) M ≤ saturateBy (Submonoid.powers tau) N := by
    rintro x ⟨r, hr, hrx⟩
    exact ⟨tau ^ L.jumpBound * r, mul_mem ⟨L.jumpBound, rfl⟩ hr, by simpa [mul_smul] using hMN hrx⟩
  rw [← kisinAinf_eq_span_kisinModule]
  exact le_antisymm (h_le tau_pow_jumpBound_smul_mem_ainfLattice_of_mem_kisinAinf)
    (h_le tau_pow_jumpBound_smul_mem_kisinAinf_of_mem_ainfLattice)

/-- In W(C^♭) ⊗ L, `kisinAinf` is the A_inf-module of those `x` in A_inf[1/τ] ⊗ L with
μ(φ^n x) ∈ B_dR⁺ for all n ≥ 1 and all μ in `L.forms`. Then `x` lies in `kisinAinf` if
and only if two conditions hold. First, some power of `tau` = [ε^{1/p}] − 1 multiplies `x` into
`ainfLattice`, the A_inf-span of the elements 1 ⊗ y with y in L. Second, for some `n` and every `μ`
in `crysForms`, `E ^ n • μ x` is the image in `BdR` of an element of `BPlus`; here `crysForms` are
the invariant forms whose restriction to 1 ⊗ L comes from a Z_p-linear map L → `Bmax`, and `E` is
`k.E`. -/
theorem mem_kisinAinf_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinAinf ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s : BPlus, k.E.val ^ n • μ x = algebraMap BPlus BdR s := by
  -- Forwards: expand `x` in a family `v` that spans `kisinAinf` and bound the values on each `v i`.
  -- Backwards: some `tau ^ N • x` lies in `kisinAinf`, and the crystalline forms show that it is
  -- divisible by `tau ^ N` there.
  obtain ⟨v, h_span_S, h_span_A, -⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  constructor
  · intro hx
    refine ⟨mem_saturateBy_of_mem_kisinAinf hx, L.jumpBound, fun μ hμ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (h_span_A.ge hx)
    choose q _ hq using fun i : Fin (finrank ℤ_[p] L.Carrier) ↦
      exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ (h_span_S.le (subset_span ⟨i, rfl⟩))
    refine ⟨∑ i, u i • q i, ?_⟩
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm _ (u _), hq, algebraMap.smul]
  rintro ⟨hx_sat, n, h_val⟩
  rw [← saturateBy_tau_span_kisinModule, ← kisinAinf_eq_span_kisinModule] at hx_sat
  obtain ⟨r, ⟨N, rfl⟩, hx_tau : tau ^ N • x ∈ L.kisinAinf⟩ := hx_sat
  have h_dvd : tau ^ N • x ∈ tau ^ N • L.kisinAinf := by
    refine mem_smul_kisinAinf_of_crysForms tau_pow_dvd_of_dvd_E_pow_mul hx_tau (n := n)
      fun μ hμ ↦ ?_
    obtain ⟨s, hs⟩ := h_val μ hμ
    refine mem_span_singleton.mpr ⟨s, ?_⟩
    rw [map_smul, smul_comm (k.E.val ^ n), hs, Algebra.smul_def, Algebra.smul_def, mul_comm]
  obtain ⟨w, hw, hw_eq⟩ := (mem_smul_pointwise_iff_exists _ (tau ^ N) L.kisinAinf).mp h_dvd
  rwa [← smul_right_injective L.Ambient (pow_ne_zero N tau_ne_zero) hw_eq]

/-- Let the vectors `v i` lie in the Kisin module of `L`, and let `u i ∈ Ainf`. Suppose that for
every `ν` in `crysForms` (the invariant A_inf-linear functionals to B_dR whose restriction to 1 ⊗ L
comes from a Z_p-linear map L → B_max), `E ^ n • ν (∑ i, u i • v i)` is the image in `BdR` of an
element of `bicommutant`, the elements of B^+ = A_max[1/p] whose multiplication commutes with every
S-linear endomorphism of B^+ preserving the image of A_max. Then every `μ` in `crysForms` vanishes
on `∑ i, (u i - k.coord₀ (u i)) • v i`, where `k.coord₀ (u i)` is the coordinate of `u i` in S for
the chosen topological basis of `Ainf` over S, i.e. the coordinate that is the identity on S. -/
lemma apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms {μ : L.Functional} {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} (hv_mem : ∀ i : ι, v i ∈ L.kisinModule) {u : ι → Ainf} {n : ℕ}
    (h_val : ∀ ν ∈ L.crysForms, ∃ s ∈ k.bicommutant,
      k.E.val ^ n • ν (∑ i : ι, u i • v i) = algebraMap BPlus BdR s)
    (hμ : μ ∈ L.crysForms) :
    μ (∑ i : ι, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i) = 0 := by
  -- Write `E ^ a • μ (v i)`, with `a = jumpBound`, as the image of `q i ∈ bicommutant`, and put
  -- `w i = E ^ n * q i`. In `BPlus`, `E ^ (a + n)` times the value on `∑ i, u i • v i` is
  -- `∑ i, u i * w i`, which lies in `bicommutant`. The extended coordinate at `1` fixes it and
  -- replaces each `u i` by its coordinate `c i`, so `E ^ (a + n)` kills the value on the
  -- difference.
  set a : ℕ := L.jumpBound
  set c : ι → Ainf := fun i ↦ algebraMap k.S Ainf (k.coord₀ (u i))
  choose q hq_mem hq using fun i : ι ↦
    exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ (hv_mem i)
  obtain ⟨s, hs_mem, hs⟩ := h_val μ hμ
  let w : ι → BPlus := fun i ↦ ainfToBPlus (k.E.val ^ n) * q i
  have hw_mem (i : ι) : w i ∈ k.bicommutant :=
    mul_mem (ainfToBPlus_mem_bicommutant (k.E ^ n)) (hq_mem i)
  have h_value (r : ι → Ainf) : k.E.val ^ a • k.E.val ^ n • μ (∑ i, r i • v i) =
      algebraMap BPlus BdR (∑ i, ainfToBPlus (r i) * w i) := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_comm (k.E.val ^ a), a, hq]
    simp only [w, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_left_comm]
  have h_eq : ∑ i, ainfToBPlus (u i) * w i = ainfToBPlus (k.E.val ^ a) * s := by
    apply algebraMap_injective BPlus BdR
    rw [← h_value, hs, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  have h_mem : ainfToBPlus (k.E.val ^ a) * s ∈ k.bicommutant :=
    mul_mem (ainfToBPlus_mem_bicommutant (k.E ^ a)) hs_mem
  have h_coord (i : ι) :
      k.chart.extendedCoord k.oneIndex (ainfToBPlus (u i) * w i) = ainfToBPlus (c i) * w i := by
    rw [mul_comm, k.chart.extendToBPlus_mul _ (hw_mem i), k.chart.extendToBPlus_ainfToBPlus,
      LinearMap.comp_apply, Algebra.linearMap_apply, mul_comm]
  have h_fix : ∑ i, ainfToBPlus (c i) * w i = ∑ i, ainfToBPlus (u i) * w i := by
    simpa only [← h_eq, map_sum, h_coord] using k.chart.extendedCoord_oneIndex_eq_self h_mem
  have h_zero : k.E.val ^ a • k.E.val ^ n • μ (∑ i, (u i - c i) • v i) = 0 := by
    simp only [h_value, map_sub, sub_mul, Finset.sum_sub_distrib, h_fix, sub_self, map_zero]
  simpa only [smul_eq_zero, pow_ne_zero _ k.chart.E_ne_zero, false_or] using h_zero

/-- Let `x` be a vector of W(C^♭) ⊗ L, for a lattice `L` with jump sets over the Kummer chart `k`
with ring S. Then `x` lies in the Kisin module of `L` if and only if two conditions hold. First,
some power of `tau` = [ε^{1/p}] − 1 multiplies `x` into `ainfLattice`, the A_inf-span of the 1 ⊗ y
with y in L. Second, for some `n` and every `μ` in `crysForms` (the invariant A_inf-linear
functionals to B_dR whose restriction to 1 ⊗ L comes from a Z_p-linear map L → B_max), `E ^ n • μ x`
is the image in `BdR` of an element of `bicommutant`, the elements of B^+ = A_max[1/p] whose
multiplication commutes with every S-linear endomorphism of B^+ preserving the image of A_max, which
equals `adjoinEDivPClosure` by `Chart.adjoinEDivPClosure_eq_bicommutant`. -/
theorem mem_kisinModule_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinModule ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s ∈ k.bicommutant,
        k.E.val ^ n • μ x = algebraMap BPlus BdR s := by
  -- Forwards: the values of crystalline forms on the Kisin module. Backwards: `x` lies in
  -- `kisinAinf`, so it is a combination `∑ i, u i • v i` of a family `v` that spans it. Replacing
  -- each `u i` by its coordinate at `1` changes `x` by a vector on which every crystalline form
  -- vanishes, and that vector is `0` by the divisibility test with `d = 0`.
  obtain ⟨v, h_span_S, h_span_A, -⟩ := exists_span_eq_kisinModule_linearIndependent (L := L)
  constructor
  · intro hx
    exact ⟨mem_saturateBy_of_mem_kisinAinf (mem_kisinAinf_of_mem_kisinModule hx), L.jumpBound,
      fun μ hμ ↦ exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule hμ hx⟩
  rintro ⟨hx_sat, n, h_val⟩
  have hx_A : x ∈ L.kisinAinf := by
    refine mem_kisinAinf_iff_crysForms.mpr ⟨hx_sat, n, fun μ hμ ↦ ?_⟩
    obtain ⟨s, -, hs⟩ := h_val μ hμ
    exact ⟨s, hs⟩
  obtain ⟨u, rfl⟩ := (mem_span_range_iff_exists_fun Ainf).mp (h_span_A.ge hx_A)
  have hv_mem (i : Fin (finrank ℤ_[p] L.Carrier)) : v i ∈ L.kisinModule :=
    h_span_S.le (subset_span ⟨i, rfl⟩)
  -- `d = 0` passes the hypothesis of the divisibility test, as `E ≠ 0`.
  have h_zero_cancel {m : ℕ} {r : Ainf}
      (h_dvd : ainfToBPlus (0 : Ainf) ∣ ainfToBPlus (k.E.val ^ m * r)) : (0 : Ainf) ∣ r := by
    simpa only [map_zero, zero_dvd_iff, map_eq_zero_iff _ (algebraMap_injective Ainf BPlus),
      mul_eq_zero, pow_ne_zero m k.chart.E_ne_zero, false_or] using h_dvd
  have h_diff_mem : ∑ i, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i ∈ L.kisinAinf :=
    sum_mem fun i _ ↦ L.kisinAinf.smul_mem _ (mem_kisinAinf_of_mem_kisinModule (hv_mem i))
  have h_diff : ∑ i, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i ∈
      (0 : Ainf) • L.kisinAinf := by
    refine mem_smul_kisinAinf_of_crysForms h_zero_cancel h_diff_mem (n := 0) fun μ hμ ↦ ?_
    simp only [apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms hv_mem h_val hμ, smul_zero,
      zero_mem]
  have hx_coord : ∑ i, u i • v i = ∑ i, k.coord₀ (u i) • v i := by
    obtain ⟨y, -, hy⟩ := (mem_smul_pointwise_iff_exists _ (0 : Ainf) L.kisinAinf).mp h_diff
    simpa only [zero_smul, sub_smul, Finset.sum_sub_distrib, algebraMap_smul, sub_eq_zero]
      using hy.symm
  rw [hx_coord]
  exact sum_mem fun i _ ↦ L.kisinModule.smul_mem (k.coord₀ (u i)) (hv_mem i)

end New.Lift.KummerChart.JumpLattice

end FrameTheorem

/-! ## Galois elements normalising a subgroup -/

namespace New.Lift.KummerChart.JumpLattice

open Period Submodule FrobGroup

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {x : L.Ambient} {μ : L.Functional}

/-- For the Kummer chart `k`, let `k.bicommutant` be its ring S_B: the elements of `BPlus` whose
multiplication commutes with every `k.S`-linear map of `BPlus` keeping the image of A_max,
equivalently the closure of `S[E/p]` in `BPlus` with `p` inverted. Let `E` be the chart's element
`k.E`. If `g ∈ G_p` and `d ∈ BPlus` are such that `d` divides `g • y - y` for every `y` in
`k.bicommutant`, and `x ∈ BdR` has `E ^ m • x` equal to the image of an element of `k.bicommutant`,
then `E ^ (2 * m) • (g • x - x)` is a `BPlus`-multiple of the image of `d` in `BdR`. -/
lemma pow_smul_gal_sub_mem_span_of_dvd {g : Gp p} {d : BPlus} {m : ℕ} {x : BdR}
    (hd : ∀ {y : BPlus}, y ∈ k.bicommutant → d ∣ g • y - y)
    (hx_mem : ∃ s ∈ k.bicommutant, k.E.val ^ m • x = algebraMap BPlus BdR s) :
    k.E.val ^ (2 * m) • (g • x - x) ∈ BPlus ∙ algebraMap BPlus BdR d := by
  obtain ⟨s, hs, hx⟩ := hx_mem
  -- In `BdR` put `F = E ^ m`. As `g • E` is associate to `E`, `F = (g • F) v` for some `v`. As `g`
  -- moves elements of `bicommutant` by multiples of `d`, `g • F - F = d r` and `g • s - s = d t`.
  -- Then `F ^ 2 (g • x - x) = v (F (g • s - s) - (g • F - F) s) = v (F t - r s) d`.
  set F : BdR := algebraMap Ainf BdR (k.E.val ^ m) with hF
  set gF : BdR := algebraMap Ainf BdR ((g • k.E.val) ^ m) with hgF
  obtain ⟨v, hv⟩ : (g • k.E.val) ^ m ∣ k.E.val ^ m :=
    pow_dvd_pow_of_dvd (k.associated_smul_E g).dvd' m
  obtain ⟨r, hr⟩ :
      d ∣ g • algebraMap Ainf BPlus (k.E.val ^ m) - algebraMap Ainf BPlus (k.E.val ^ m) :=
    hd (k.ainfToBPlus_mem_bicommutant (k.E ^ m))
  obtain ⟨t, ht⟩ := hd hs
  have h_assoc : F = gF * algebraMap Ainf BdR v := by rw [hF, hgF, ← map_mul, ← hv]
  have h_x : F * x = algebraMap BPlus BdR s := by rw [hF, ← Algebra.smul_def, hx]
  have h_gx :
      gF * (g • x) = algebraMap BPlus BdR s + algebraMap BPlus BdR d * algebraMap BPlus BdR t :=
    calc gF * (g • x) = g • (F * x) := by simp [hF, hgF, smul_mul', smul_pow']
      _ = algebraMap BPlus BdR (g • s) := by rw [h_x, smul_algebraMap_eq_algebraMap_smul]
      _ = _ := by rw [eq_add_of_sub_eq' ht, map_add, map_mul]
  have h_gF : gF - F = algebraMap BPlus BdR d * algebraMap BPlus BdR r := by
    simpa [hF, hgF, ← IsScalarTower.algebraMap_apply, smul_pow'] using
      congrArg (algebraMap BPlus BdR) hr
  have h_key : F ^ 2 * (g • x - x) = algebraMap Ainf BdR v * (F * algebraMap BPlus BdR t -
      algebraMap BPlus BdR r * algebraMap BPlus BdR s) * algebraMap BPlus BdR d := by
    linear_combination (F * algebraMap Ainf BdR v) * h_gx + (F * g • x - algebraMap BPlus BdR s) *
      h_assoc - F * h_x - (algebraMap Ainf BdR v * algebraMap BPlus BdR s) * h_gF
  refine mem_span_singleton.mpr ⟨v • (k.E.val ^ m • t - r * s), ?_⟩
  simpa [hF, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, pow_mul'] using h_key.symm

/-- Let `g ∈ Γ` satisfy `g Γ' g⁻¹ ⊆ Γ'`, and let `μ` be a `Γ'`-equivariant form (`forms`). Then the
conjugate `conjForm μ g`, the form `y ↦ g⁻¹ • μ (g • y)`, is `Γ'`-equivariant. -/
lemma conjForm_mem_forms {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hμ : μ ∈ L.forms) : conjForm μ g ∈ L.forms := by
  -- For `γ ∈ Γ'`, use the equivariance of `μ` under `g γ g⁻¹ ∈ Γ'` at the vector `g t`.
  intro t γ
  simpa [mul_smul, inv_smul_eq_iff] using hμ (L.ρ g t) ⟨g * γ * g⁻¹, hg γ γ.prop⟩

/-- Let `g ∈ Γ` satisfy `g Γ' g⁻¹ ⊆ Γ'`. Then `g`, acting through `inr`, maps the module `kisinAinf`
of `L` into itself. -/
lemma smul_mem_kisinAinf {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hx : x ∈ L.kisinAinf) : inr g • x ∈ L.kisinAinf := by
  obtain ⟨⟨_, ⟨N, rfl⟩, hτx⟩, h_fil⟩ := hx
  refine ⟨?_, fun n μ hμ ↦ ?_⟩
  · -- `g • τ ^ N` multiplies `g • x` into `L.ainfLattice`, and it divides `τ ^ N`.
    have h_mem : (inr g • tau ^ N) • inr g • x ∈ L.ainfLattice := by
      simpa only [frobGroup_smul_smul] using smul_mem_ainfLattice (inr g) hτx
    have h_dvd : inr g • tau ^ N ∣ tau ^ N := by simp [associated_smul_tau.pow_pow.dvd]
    exact mem_saturateBy_of_smul h_dvd ⟨N, rfl⟩ (mem_saturateBy_of_mem h_mem)
  · -- The conjugate form `conjForm μ g` is again invariant, and `g` commutes with `φ`.
    have h_conj : conjForm μ g (φ ^ (n + 1) • x) ∈ hodgeFil 0 :=
      h_fil n (conjForm μ g) (conjForm_mem_forms hg hμ)
    have h_val : μ (inr g • φ ^ (n + 1) • x) ∈ hodgeFil 0 := by
      simpa using smul_mem_hodgeFil (toGp g) h_conj
    have h_comm : φ ^ (n + 1) * inr g = inr g * φ ^ (n + 1) :=
      ((FrobGroup.commute_phi (inr g)).pow_left (n + 1)).eq
    rwa [smul_smul, h_comm, ← smul_smul]

end New.Lift.KummerChart.JumpLattice

end GrhPort2

-- New.Congruences.Lifting.ExponentLattices
section GrhPort3

/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open Period MulAction Pointwise Submodule Set FrobGroup NeZero MulSemiringAction Polynomial Finset
  Algebra LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

/-- The cost c_a(n) of the step n at p_a = φ^a(E): c_a(n) = v_p(n) + d + 3a, with v_p(0) = 0. Here
d = `k.differentBound` is 0 if the ramification index e of the chart is 1, and v_p(e) + 1
otherwise. -/
def cost (a : ℕ) (n : ℤ) : ℕ := padicValInt p n + (k.differentBound + 3 * a)

/-- For a unit `ω` and an integer `n`, the elements `ω ^ |n| - 1` and `ω ^ n - 1` are associated:
for negative `n` they differ by the unit `-ω ^ n`. -/
lemma associated_pow_natAbs_sub_one {R : Type*} [CommRing R] (ω : Rˣ) (n : ℤ) :
    Associated (ω.val ^ n.natAbs - 1) ((ω ^ n).val - 1) := by
  cases n with
  | ofNat m => simp
  | negSucc m => exact ⟨-ω⁻¹ ^ (m + 1), by simp [sub_mul, ← mul_pow]⟩

/-- If `g` in the Galois group `Γ'` of the chart multiplies `E` by `ω`, then `ω - 1` is divisible
by the product `k.zTau` of the coordinate `z` with the element `τ = [ε^{1/p}] - 1` of `A_inf`. -/
lemma zTau_dvd_sub_one_of_mul_eq_smul_E {g : k.subgroup} {ω : Ainf}
    (hω : k.E.val * ω = toGp g.val • k.E.val) : k.zTau ∣ ω - 1 := by
  have h_dvd : k.zTau * k.E.val ∣ toGp g.val • k.E.val - k.E.val :=
    zTau_mul_E_dvd_smul_sub ⟨inr g.val, g, rfl⟩ k.E
  rwa [← hω, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at h_dvd

/-- Let `g` in the Galois group `Γ'` of the Kummer chart multiply the coordinate `z` by
`[ε] ^ p ^ a` and `E` by `ω`. Then `θ (ω - 1)` divides `p ^ (d + a) θ(δ)` in `O_C`. Here `θ` is
Fontaine's map `A_inf → O_C`, `δ = k.zTau` is the product of `z` with the element
`τ = [ε^{1/p}] - 1` of `A_inf`, and `d = differentBound` bounds the different of the chart. -/
lemma theta_sub_one_dvd_pow_mul_theta_zTau {g : k.subgroup} {ω : Ainf}
    (hz : toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val)
    (hω : k.E.val * ω = toGp g.val • k.E.val) :
    theta (ω - 1) ∣ p ^ (k.differentBound + a) * theta k.zTau := by
  -- Apply Taylor's formula at `z` to a polynomial `F` with `F(z) = E G` and
  -- `θ F'(z) ∣ p ^ differentBound`, divide by `E` and apply `θ`.
  obtain ⟨F, ⟨G, hG : aeval k.z F = k.E * G⟩, hF'⟩ := k.exists_derivative_dvd_p_pow
  obtain ⟨u, hu⟩ : ∃ u : Ainfˣ, k.E.val * tau * u = mu := k.associated_E_mul_tau_mu
  let w : Ainf :=
    tau * u * (∑ j ∈ Finset.range (p ^ a), WittVector.teichmuller p epsTilt ^ j) * k.z.val
  have h_diff : toGp g.val • k.z.val - k.z.val = k.E.val * w := by
    rw [hz, ← sub_one_mul, ← mul_geom_sum, ← mu, ← hu]
    ring
  have h_theta_w : theta w = theta tau * theta u * p ^ a * theta k.z := by simp [w]
  have h_aeval : aeval (toGp g.val • k.z.val) F = toGp g.val • aeval k.z.val F :=
    aeval_algHom_apply (AlgHom.mk (toRingHom (Gp p) Ainf (toGp g.val)) (fixes g).1) k.z.val F
  obtain ⟨r, h_taylor⟩ : ∃ r : Ainf, aeval (k.z.val + k.E.val * w) F =
      aeval k.z.val F + aeval k.z.val F.derivative * (k.E.val * w) + r * (k.E.val * w) ^ 2 := by
    obtain ⟨r, hr⟩ := (F.map (algebraMap (WittFq k.f) Ainf)).binomExpansion k.z.val (k.E.val * w)
    exact ⟨r, by simpa only [derivative_map, eval_map_algebraMap] using hr⟩
  have h_div : ω * toGp g.val • G.val =
      G.val + (aeval k.z F.derivative).val * w + k.E.val * (r * w ^ 2) := by
    rw [add_eq_of_eq_sub' h_diff.symm, h_aeval] at h_taylor
    have hFz : aeval k.z.val F = k.E.val * G.val := by simp [hG]
    simp only [hFz, aeval_subalgebra_coe, smul_mul', ← hω] at h_taylor ⊢
    apply mul_left_cancel₀ k.E_ne_zero
    linear_combination h_taylor
  -- `θ` kills `E`, and `g` fixes `θ G`
  have h_theta : theta (ω - 1) * theta G = theta (aeval k.z F.derivative).val * theta w := by
    simpa [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes g), sub_mul, sub_eq_iff_eq_add'] using
      congrArg theta h_div
  calc theta (ω - 1) ∣ theta (aeval k.z F.derivative).val * theta w := Dvd.intro _ h_theta
    _ ∣ p ^ k.differentBound * theta w := mul_dvd_mul_right hF' _
    _ = p ^ (k.differentBound + a) * theta k.zTau * theta u := by
      rw [h_theta_w, zTau, map_mul]
      ring
    _ ∣ p ^ (k.differentBound + a) * theta k.zTau := (u.isUnit.map theta).mul_right_dvd.2 dvd_rfl

/-- Let `r` in `A_inf` be divisible by `k.zTau`, the product of the coordinate `z` of the Kummer
chart with the element `τ = [ε^{1/p}] - 1` of `A_inf`. Then `p θ(r) θ(z)` divides `θ(r) ^ p` in
`O_C`, for Fontaine's map `θ : A_inf → O_C`. -/
lemma p_mul_theta_mul_theta_z_dvd_pow {r : Ainf} (hr : k.zTau ∣ r) :
    p * theta r * theta k.z ∣ theta r ^ p := by
  -- For `r = τ z d`: `p θτ ∣ θτ ^ p` as `(θτ + 1) ^ p = 1`, and `θz ^ 2 ∣ θz ^ p`, `θd ∣ θd ^ p`.
  obtain ⟨d, rfl⟩ := hr
  have h_root : (theta tau + 1) ^ p = 1 := by
    simp [tau, ← map_pow, show PreTilt.untilt (epsRoot ^ p) = 1 from untilt_epsTilt]
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq P.out (theta tau) 1
  have h_tau : p * theta tau ∣ theta tau ^ p := ⟨-t, by linear_combination h_root - ht⟩
  calc p * theta (k.zTau * d) * theta k.z
      = p * theta tau * theta k.z ^ 2 * theta d := by
        rw [zTau, map_mul, map_mul]
        ring
    _ ∣ theta tau ^ p * theta k.z ^ p * theta d ^ p :=
        mul_dvd_mul (mul_dvd_mul h_tau (pow_dvd_pow _ P.out.two_le))
          (dvd_pow_self _ P.out.ne_zero)
    _ = theta (k.zTau * d) ^ p := by rw [zTau, map_mul, map_mul, mul_pow, mul_pow]

/-- For the product `k.zTau` of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1` in `A_inf`,
the image under `θ` divides `p ^ (2 a)` times the image under `thetaPhiInv a = θ ∘ φ^{-a}`. -/
lemma theta_zTau_dvd_pow_mul_thetaPhiInv :
    theta k.zTau ∣ p ^ (2 * a) * thetaPhiInv a k.zTau := by
  cases a with
  | zero => simp [thetaPhiInv]
  | succ a =>
    have h_sq : theta k.zTau ∣ p ^ 2 := by
      grw [zTau, map_mul, k.theta_z_dvd_p, tau_dvd_xi_sub_p]
      simp [sq]
    exact (h_sq.trans (pow_dvd_pow _ (by lia))).mul_right _

/-- The data for the step n ≠ 0 of the depth lemma at p_a = φ^a(E) (`k.frobE a`): an element g of
the Galois group Γ' of the chart (`k.galMonoid`) that multiplies p_a by a unit ω and acts trivially
on the ring S of the chart modulo p_a, the quotient X of ω^n − 1 by δ = zτ (`k.zTau`), and an
inverse υ of X modulo p_a up to the factor p^c, c = `cost a n`. -/
structure IsDepthStep (a : ℕ) (n : ℤ) (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf) : Prop where
  /-- g multiplies p_a by ω. -/
  smul_frobE : g • (k.frobE a).val = ω.val * (k.frobE a).val
  /-- g acts trivially on S modulo p_a. -/
  frobE_dvd_smul_sub : ∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val
  /-- υX ≡ p^c modulo p_a. -/
  frobE_dvd_mul_sub_pow : (k.frobE a).val ∣ υ * X - p ^ cost a n
  /-- δX = ω^n − 1. -/
  zTau_mul_eq_pow_sub_one : k.zTau * X = (ω ^ n).val - 1

/-- For an integer n ≠ 0 there are g in the Galois group Γ' of the Kummer chart (`k.galMonoid`), a
unit ω of A_inf and υ, X in A_inf that form a depth step at p_a = φ^a(E): g p_a = ω p_a, g acts
trivially on the ring S = Λ⟦z⟧ of the chart modulo p_a, υX ≡ p^c modulo p_a, and δX = ω^n − 1. Here
δ = `k.zTau` is the product of the coordinate z with the element τ = [ε^{1/p}] − 1 of A_inf. The
exponent c = `cost a n` is v_p(n) + d + 3a, where d = `k.differentBound` is 0 if the ramification
index e of the chart is 1, and v_p(e) + 1 otherwise. -/
lemma exists_isDepthStep (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf), IsDepthStep a n g ω υ X := by
  -- Take `g` with `g z = [ε] ^ p ^ a z` and `g E = E ω`; the unit asked for is `φ ^ a ω`. Taylor's
  -- formula bounds `θ ω - 1`, `lifting_the_exponent` bounds `θ (ω ^ n - 1)`, and cancelling
  -- `θ φ⁻ᵃ zTau ≠ 0` shows that `θ φ⁻ᵃ X` divides `p ^ cost`; `υ` lifts the quotient.
  obtain ⟨g, hz⟩ : ∃ g : k.subgroup,
      toGp g.val • k.z.val = WittVector.teichmuller p epsTilt ^ p ^ a * k.z.val :=
    k.exists_smul_z (p ^ a)
  obtain ⟨ω, hω⟩ : ∃ ω : Ainfˣ, k.E.val * ω = toGp g.val • k.E.val :=
    k.associated_smul_E (toGp g.val)
  have h_dvd : k.zTau ∣ ω - 1 := zTau_dvd_sub_one_of_mul_eq_smul_E hω
  have h_assoc := associated_pow_natAbs_sub_one ω n
  obtain ⟨X, hX⟩ : k.zTau ∣ φ ^ a • ((ω ^ n).val - 1) := by
    have h_dvd_zpow : k.zTau ∣ (ω ^ n).val - 1 :=
      (h_dvd.trans (sub_one_dvd_pow_sub_one ω.val n.natAbs)).trans h_assoc.dvd
    exact (k.zTau_dvd_phi_pow_smul a).trans
      (_root_.map_dvd (toRingHom (FrobGroup Γ) Ainf (φ ^ a)) h_dvd_zpow)
  have h_lte : theta (ω ^ n.natAbs - 1) ∣ p ^ padicValNat p n.natAbs * theta (ω - 1) :=
    lifting_the_exponent theta_surjective ω k.z k.not_isUnit_z (dvd_of_mul_left_dvd h_dvd)
      (p_mul_theta_mul_theta_z_dvd_pow h_dvd) (Int.natAbs_ne_zero.2 hn)
  have hX_dvd : thetaPhiInv a X ∣ p ^ cost a n := by
    have h_ne : thetaPhiInv a k.zTau ≠ 0 := mt frobE_dvd_iff.2 (not_frobE_dvd_zTau a)
    rw [← mul_dvd_mul_iff_left h_ne]
    calc thetaPhiInv a k.zTau * thetaPhiInv a X
        = theta ((ω ^ n).val - 1) := by rw [← map_mul, ← hX, thetaPhiInv_phi_pow]
      _ ∣ p ^ padicValNat p n.natAbs *
          (p ^ (k.differentBound + a) * (p ^ (2 * a) * thetaPhiInv a k.zTau)) := by
        grw [h_assoc.dvd', h_lte, theta_sub_one_dvd_pow_mul_theta_zTau a hz hω,
          theta_zTau_dvd_pow_mul_thetaPhiInv a]
      _ = thetaPhiInv a k.zTau * p ^ cost a n := by
        rw [cost, padicValInt, Nat.padicValNat_def]
        ring
  obtain ⟨υ, hυ⟩ : ∃ υ : Ainf, (p : OC) ^ cost a n = thetaPhiInv a X * theta υ :=
    theta_surjective.exists.1 hX_dvd
  let g' : k.galMonoid := ⟨inr g.val, g, rfl⟩
  have hg' (r : Ainf) : g' • r = toGp g.val • r := JumpLattice.inr_smul g.val
  let ω' : Ainfˣ := Units.map (toRingHom (FrobGroup Γ) Ainf (φ ^ a)).toMonoidHom ω
  refine ⟨g', ω', φ ^ a • υ, X, ?_, fun s ↦ ?_, ?_, ?_⟩
  · rw [val_frobE, smul_phi_pow_comm, hg', ← hω]
    simp [ω', mul_comm]
  · -- it is enough that `g z ≡ z`, and `[ε] ^ p ^ a = φ ^ a [ε] ≡ 1` modulo `p_a`
    have hz_dvd : (k.frobE a).val ∣ toGp g.val • k.z.val - k.z.val := by
      simp [hz, frobE_dvd_iff, ← iterate_frobEnd_teichmuller, ← phi_pow_smul]
    rw [hg']
    exact k.dvd_smul_sub_of_fixesLambda hz_dvd (fixes g).1 s
  · simp [frobE_dvd_iff, hυ, mul_comm]
  · simp [ω', ← hX, smul_sub, ← map_zpow]

/-- The statement of `exists_isDepthStep` with the four fields of `IsDepthStep` written out: for
n ≠ 0 there are g in Γ' (`k.galMonoid`), a unit ω and υ, X in A_inf such that g p_a = ω p_a, g acts
trivially on the ring S of the chart modulo p_a = φ^a(E) (`k.frobE a`), υX ≡ p^c modulo p_a, and
zτX = ω^n − 1, where τ = [ε^{1/p}] − 1. The exponent c = `cost a n` is v_p(n) + d + 3a, where
d = `k.differentBound` is 0 if the ramification index e of the chart is 1, and v_p(e) + 1
otherwise. -/
lemma exists_smul_frobE_eq_mul_and_zTau_mul_eq (a : ℕ) {n : ℤ} (hn : n ≠ 0) :
    ∃ (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf),
      g • (k.frobE a).val = ω.val * (k.frobE a).val ∧
      (∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val) ∧
      (k.frobE a).val ∣ υ * X - p ^ cost a n ∧
      k.zTau * X = (ω ^ n).val - 1 :=
  let ⟨g, ω, υ, X, h⟩ := exists_isDepthStep a hn
  ⟨g, ω, υ, X, h.smul_frobE, h.frobE_dvd_smul_sub, h.frobE_dvd_mul_sub_pow,
    h.zTau_mul_eq_pow_sub_one⟩

omit [KummerChart Γ] in
/-- The image under `thetaPhiInv a = θ ∘ φ^{-a}` of the Teichmüller lift `[ε]` of
`epsTilt = (1, ζ_p, ζ_{p²}, …)` is a primitive `p ^ a`-th root of unity. -/
lemma isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt :
    IsPrimitiveRoot (thetaPhiInv a (WittVector.teichmuller p epsTilt)) (p ^ a) := by
  let s : Multiplicative ℚ := .ofAdd ((p : ℚ) ^ a)⁻¹
  have h_image : (epsPow s).untilt = thetaPhiInv a (WittVector.teichmuller p epsTilt) := by
    simp [s, ← theta_teichmuller, ← thetaPhiInv_phi_pow a, phi_pow_smul, ne, ← map_pow,
      ← ofAdd_nsmul]
  have h_den : s.toAdd.den = p ^ a := by simp [s, ne]
  simpa only [h_image, h_den] using isPrimitiveRoot_untilt_epsPow s

/-- If `ζ` is a primitive `q`-th root of unity in a domain, `q ∣ N` and `q ∤ m`, then the sum of
`(ζ ^ m) ^ l` over `l < N` vanishes. -/
lemma sum_pow_eq_zero_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {q N m : ℕ} (hζ : IsPrimitiveRoot ζ q) (hN : q ∣ N) (hm : ¬q ∣ m) :
    ∑ l : Fin N, (ζ ^ m) ^ l.val = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.2 (mt (hζ.pow_eq_one_iff_dvd m).1 hm) : ζ ^ m - 1 ≠ 0)
  rw [← sum_range, mul_geom_sum, pow_right_comm, (hζ.pow_eq_one_iff_dvd N).2 hN]
  simp

/-- The Galois elements for the step n = 0 of the depth lemma. There are p^c elements t_l of the
Galois group Γ' of the chart (`k.galMonoid`) such that for every s in the ring S of the chart and
every g in Γ' one has g(∑_l t_l s) ≡ ∑_l t_l s modulo p_a = φ^a(E) (`k.frobE a`). The exponent
c = `cost a 0` is d + 3a, where d = `k.differentBound` is 0 if the ramification index e of the chart
is 1, and v_p(e) + 1 otherwise. -/
lemma exists_frobE_dvd_smul_sum_sub_sum (a : ℕ) :
    ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
      (k.frobE a).val ∣
        g • ∑ l : Fin (p ^ cost a 0), t l • s.val - ∑ l : Fin (p ^ cost a 0), t l • s.val := by
  -- Modulo `k.frobE a`, that is after `thetaPhiInv a`, write `s` as a polynomial `∑ w m • z ^ m`.
  -- The element `t l` multiplies `z` by `ζ ^ l`, with `ζ` a primitive `p ^ a`-th root of unity,
  -- so the sum over `l` keeps only the `m` divisible by `p ^ a`; `k.galMonoid` fixes these terms.
  obtain ⟨t, ht⟩ : ∃ t : ℕ → k.subgroup, ∀ l : ℕ,
      toGp (t l).val • k.z.val = WittVector.teichmuller p epsTilt ^ l * k.z.val :=
    Classical.skolem.1 k.exists_smul_z
  refine ⟨fun l ↦ ⟨_, t l, rfl⟩, ?_⟩
  rintro ⟨_, g, rfl⟩ s
  obtain ⟨w, hw⟩ : ∃ w : Fin (p ^ a * k.e) → WittFq k.f,
      thetaPhiInv a s = ∑ m : Fin (p ^ a * k.e), thetaPhiInv a (w m • k.z.val ^ m.val) := by
    simpa [frobE_dvd_iff, k.dvd_iff_coe_dvd, sub_eq_zero] using k.exists_dvd_sub_sum_z_pow a rfl s
  let avg (y : OC) : OC := ∑ l : Fin (p ^ cost a 0), toGp (t l).val • y
  let term (m : Fin (p ^ a * k.e)) : OC := thetaPhiInv a (w m • k.z.val ^ m.val)
  suffices h_term : ∀ m : Fin (p ^ a * k.e), toGp g.val • avg (term m) = avg (term m) by
    have h_avg : avg (thetaPhiInv a s) = ∑ m : Fin (p ^ a * k.e), avg (term m) := by
      simpa only [avg, hw, smul_sum] using sum_comm
    have h_fix : toGp g.val • avg (thetaPhiInv a s) = avg (thetaPhiInv a s) := by
      simp only [h_avg, smul_sum, h_term]
    simpa [avg, frobE_dvd_iff, sub_eq_zero] using h_fix
  intro m
  by_cases h_dvd : p ^ a ∣ m
  · -- `z ^ p ^ a = φ ^ a z` has image `θ z`, which all of `k.galMonoid` fixes
    obtain ⟨n, hn⟩ := h_dvd
    simp only [avg, term, hn, pow_mul, ← phi_pow_smul_z]
    simp [smul_def', ← thetaPhiInv_smul, fixes]
  · -- `ζ ^ m ≠ 1` and `a ≤ cost a 0`, so the geometric sum vanishes, and both sides with it
    let ζ : OC := thetaPhiInv a (WittVector.teichmuller p epsTilt)
    have h_geom : ∑ l : Fin (p ^ cost a 0), (ζ ^ m.val) ^ l.val = 0 :=
      sum_pow_eq_zero_of_isPrimitiveRoot (isPrimitiveRoot_thetaPhiInv_teichmuller_epsTilt a)
        (pow_dvd_pow p (by simp +arith [cost])) h_dvd
    have h_eigen (l : ℕ) : toGp (t l).val • term m = (ζ ^ m.val) ^ l * term m := by
      simp [ht, ζ, term, pow_right_comm _ _ m.val, ← thetaPhiInv_smul, mul_pow, smul_def', fixes,
        mul_left_comm]
    simp [avg, h_eigen, ← sum_mul, h_geom]

namespace JumpLattice

/-! ### Lattices with given orders -/

/-- The submodule of the x in A_inf·𝒩 (`L.kisinLocAinf`, for 𝒩 the Kisin module with all φ^a E
inverted) at the letter i with μ(φ^{−a}x) ∈ t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
`i.stepBack a` and all forms μ of type u at that letter. Such x are said to have orders c at i.
A letter is a unit of the field with p^f elements, and `i.stepBack a` is the letter whose p^a-th
power is i. The jumps at a letter j are the elements of `L.jumpSet j`, a finite set of integers that
contains the Hodge–Tate jumps of L above j. -/
def withOrders : Submodule Ainf L.Ambient :=
  L.kisinLocAinf ⊓ L.letterPart i ⊓
    { carrier :=
        {x : L.Ambient |
          ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
            L.valueAt a μ x ∈ hodgeFil (c a u)}
      add_mem' := fun hx hy a u hu μ hμ ↦ by simpa using add_mem (hx a u hu μ hμ) (hy a u hu μ hμ)
      zero_mem' := fun a u _ μ _ ↦ by simp
      smul_mem' := fun r x hx a u hu μ hμ ↦ by
        have hr : phiInvToBdR a r ∈ hodgeFil 0 := algebraMap_mem_hodgeFil_zero
        simpa using mul_mem_hodgeFil hr (hx a u hu μ hμ) }

/-- The elements of `L.kisinLoc`, the Kisin module with all `φ^a E` inverted, that lie at the letter
`i` and have the orders `stdOrders l`, which are `0` at `p_a = φ^a E` for `a < l` and `-u` on
the jump `u` for `a ≥ l`. -/
abbrev stdOrdersPart (l : ℕ) (i : Letter) : Submodule k.S L.Ambient :=
  L.kisinLoc ⊓ (L.withOrders i (stdOrders l)).restrictScalars k.S

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

lemma valueAt_def : L.valueAt a μ x = μ ((φ ^ a)⁻¹ • x) := rfl

@[simp]
lemma valueAt_zero : L.valueAt 0 μ x = μ x := by simp [valueAt]

/-- If `r` divides `k.frobE a` = φ^a E and `r • x` lies in `L.kisinLocAinf`, then so does `x`. So a
divisor of φ^a E can be cancelled in `L.kisinLocAinf`, where φ^a E is inverted. -/
lemma mem_kisinLocAinf_of_smul_of_dvd_frobE {r : Ainf} (hr : r ∣ (k.frobE a).val)
    (hrx : r • x ∈ L.kisinLocAinf) : x ∈ L.kisinLocAinf :=
  mem_saturateBy_of_smul hr (Submonoid.subset_closure (mem_range_self a)) hrx

/-- `(k.frobE a).val • x` lies in `L.kisinLocAinf` if and only if `x` does. So the element
`k.frobE a` = φ^a E can be cancelled in `L.kisinLocAinf`, where it is inverted. -/
lemma frobE_smul_mem_kisinLocAinf_iff :
    (k.frobE a).val • x ∈ L.kisinLocAinf ↔ x ∈ L.kisinLocAinf :=
  ⟨mem_kisinLocAinf_of_smul_of_dvd_frobE dvd_rfl, smul_mem _ _⟩

lemma mem_kisinLocAinf_of_mem_kisinLoc (hx : x ∈ L.kisinLoc) : x ∈ L.kisinLocAinf := hx.1

lemma kisinModule_le_kisinLoc : L.kisinModule ≤ L.kisinLoc :=
  fun _ ⟨h_span, h_val⟩ ↦ ⟨mem_saturateBy_of_mem h_span, h_val⟩

/-- Induction on `L.kisinLoc`, the Kisin module with all `p_a = φ^a E` inverted: a property that
holds on the Kisin module `L.kisinModule` and passes from `p_a • y` to `y` holds on `L.kisinLoc`. -/
lemma kisinLoc_induction {C : L.Ambient → Prop} (hx : x ∈ L.kisinLoc)
    (h_base : ∀ y ∈ L.kisinModule, C y)
    (h_step : ∀ a : ℕ, ∀ y ∈ L.kisinLoc, C ((k.frobE a).val • y) → C y) : C x := by
  have h_span := mem_kisinLocAinf_of_mem_kisinLoc hx
  revert hx
  exact saturateBy_induction (C := fun y ↦ y ∈ L.kisinLoc → C y) h_span
    (fun z hz_span ⟨_, hz_val⟩ ↦ h_base z ⟨hz_span, hz_val⟩)
    fun a z ih hz ↦ h_step a z hz (ih (smul_mem _ (k.frobE a) hz))

/-- The Kisin module `L.kisinLoc` with all `φ^a E` inverted is stable under multiplication and
division by the integer powers of `k.frobEUnit a`, which is `φ^a E` as a unit of `W(C^♭)`. -/
lemma frobEUnit_zpow_smul_mem_kisinLoc_iff :
    k.frobEUnit a ^ n • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc := by
  -- `k.frobEUnit a` stabilises `L.kisinLoc`, hence so do its integer powers.
  have h_stab (y : L.Ambient) : k.frobEUnit a • y ∈ L.kisinLoc ↔ y ∈ L.kisinLoc := by
    refine ⟨fun ⟨h_span, h_val⟩ ↦
      ⟨frobE_smul_mem_kisinLocAinf_iff.1 h_span, fun μ hμ ↦ ?_⟩, smul_mem _ (k.frobE a)⟩
    simpa [phiInvToBdR, smul_def'] using
      div_mem (h_val μ hμ) (phiInvToBdR_mem_valueField (k.frobE a))
  exact mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 h_stab) n) x

/-- The scalar extension `F.wittMap` to W(C^♭) of a map F: L → L′ of lattice data sends
`L.kisinLocAinf`, the A_inf-span of the Kisin module with all φ^a E inverted, into
`L'.kisinLocAinf`. -/
lemma Hom.wittMap_mem_kisinLocAinf {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLocAinf) : F.wittMap x ∈ L'.kisinLocAinf :=
  let ⟨s, hs, hsx⟩ := hx
  ⟨s, hs, by simpa using F.wittMap_mem_kisinAinf hsx⟩

/-- The scalar extension `F.wittMap` to W(C^♭) of a map F: L → L′ of lattice data sends
`L.kisinLoc`, the Kisin module with all φ^a E inverted, into `L'.kisinLoc`. -/
lemma Hom.wittMap_mem_kisinLoc {L' : JumpLattice O} {x : L.Ambient} (F : L.Hom L')
    (hx : x ∈ L.kisinLoc) : F.wittMap x ∈ L'.kisinLoc := by
  -- `F.wittMap` respects the Kisin modules, and `φ^a E` can be cancelled in `L'.kisinLoc`.
  refine kisinLoc_induction (C := fun y : L.Ambient ↦ F.wittMap y ∈ L'.kisinLoc) hx
    (fun y hy ↦ kisinModule_le_kisinLoc (F.wittMap_mem_kisinModule hy)) fun a y _ h_smul ↦ ?_
  have h_unit : k.frobEUnit a ^ (1 : ℤ) • F.wittMap y ∈ L'.kisinLoc := by
    simpa [smul_def'] using h_smul
  exact frobEUnit_zpow_smul_mem_kisinLoc_iff.mp h_unit

/-- The A_inf-span `L.kisinAinf` of the Kisin module is stable under the Galois group Γ' of the
chart (`k.galMonoid`). -/
lemma galMonoid_smul_mem_kisinAinf (hx : x ∈ L.kisinAinf) : g • x ∈ L.kisinAinf := by
  obtain ⟨_, γ, rfl⟩ := g
  exact smul_mem_kisinAinf (fun h hh ↦ mul_mem (mul_mem γ.prop hh) (inv_mem γ.prop)) hx

lemma galMonoid_smul_frobE_dvd_frobE (g : k.galMonoid) : g • (k.frobE a).val ∣ (k.frobE a).val := by
  obtain ⟨_, γ, rfl⟩ := g
  change toGp γ.val • (k.frobE a).val ∣ (k.frobE a).val
  exact (associated_smul_of_dvd (toGp γ.val) fun σ ↦ by
    simp [frobE_dvd_iff, frobE_dvd_iff.1 dvd_rfl]).dvd

/-- The A_inf-span `L.kisinLocAinf` of the Kisin module with all φ^a E inverted is stable under the
Galois group Γ' of the chart (`k.galMonoid`). -/
lemma galMonoid_smul_mem_kisinLocAinf (hx : x ∈ L.kisinLocAinf) : g • x ∈ L.kisinLocAinf := by
  have h_step (a : ℕ) (y : L.Ambient) (hy : g • (k.frobE a).val • y ∈ L.kisinLocAinf) :
      g • y ∈ L.kisinLocAinf := by
    rw [smul_distrib_smul] at hy
    exact mem_kisinLocAinf_of_smul_of_dvd_frobE (galMonoid_smul_frobE_dvd_frobE g) hy
  -- the base case is the stability of `L.kisinAinf`
  exact saturateBy_induction hx (fun y hy ↦ mem_saturateBy_of_mem (galMonoid_smul_mem_kisinAinf hy))
    h_step

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

lemma withOrders_le_kisinLocAinf : L.withOrders i c ≤ L.kisinLocAinf :=
  inf_le_left.trans inf_le_left

lemma withOrders_le_letterPart : L.withOrders i c ≤ L.letterPart i :=
  inf_le_left.trans inf_le_right

/-- If `x` has orders `c` at the letter `i`, `u` is a jump at the letter `i.stepBack a` and `μ`
is a form of type `u` at that letter, then `L.valueAt a μ x` lies in `hodgeFil (c a u)`. -/
lemma valueAt_mem_hodgeFil_of_mem_withOrders (hx : x ∈ L.withOrders i c)
    (hu : u ∈ L.jumpSet (i.stepBack a)) (hμ : μ ∈ L.formsOfType (i.stepBack a) u) :
    L.valueAt a μ x ∈ hodgeFil (c a u) :=
  (mem_withOrders_iff.1 hx).right.right a u hu μ hμ

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- An element with orders `c` also has all smaller orders `c'`; only the values at the
jumps are compared. -/
lemma mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' :=
  mem_withOrders_of_mem_hodgeFil hx fun a u hu h_lt ↦ absurd h_lt (h_le a u hu).not_gt

/-- Let x lie in the A_inf-span `L.ainfLattice` of 1 ⊗ L, at the letter i, and let μ be a form of
type u at the letter `i.stepBack a`, a steps before i. Then μ(φ^{−a}x) lies in t^{−u}B_dR^+. -/
lemma valueAt_mem_hodgeFil_of_mem_ainfLattice (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (hx : x ∈ L.ainfLattice) (hi : x ∈ L.letterPart i) : L.valueAt a μ x ∈ hodgeFil (-u) := by
  -- The bound on `μ ∘ letterProj` extends from the generators of `L.ainfLattice` to all of it, and
  -- `(φ ^ a)⁻¹ • x` is its own projection.
  have h_span : L.ainfLattice ≤
      ((hodgeFil (-u)).restrictScalars Ainf).comap (μ ∘ₗ L.letterProj (i.stepBack a)) :=
    span_le.2 (range_subset_iff.2 hμ.2)
  have h_letter : L.letterProj (i.stepBack a) ((φ ^ a)⁻¹ • x) = (φ ^ a)⁻¹ • x :=
    mem_letterPart_iff_letterProj.1 (phi_pow_smul_mem_letterPart_iff.1 (by simpa))
  rw [valueAt_def, ← h_letter]
  exact h_span (smul_mem_ainfLattice (φ ^ a)⁻¹ hx)

/-- Let F: L → L' be an equivariant map of lattice data, and let the jump set `L'.jumpSet j` lie in
`L.jumpSet j` for every letter j. Then the scalar extension `F.wittMap` of F to W(C^♭) sends
elements with orders c at the letter i to elements with orders c at i. -/
lemma Hom.wittMap_mem_withOrders {i : Letter} {c : ℕ → ℤ → ℤ} {L' : JumpLattice O} {x : L.Ambient}
    (F : L.Hom L') (hU : L'.jumpSet ≤ L.jumpSet) (hx : x ∈ L.withOrders i c) :
    F.wittMap x ∈ L'.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨F.wittMap_mem_kisinLocAinf h_span, ?_, fun a u hu μ hμ ↦ ?_⟩
  · rw [mem_letterPart_iff_letterProj] at h_letter ⊢
    rw [← wittMap_letterProj, h_letter]
  · -- The pull-back of `μ` along `F` is a form on `L` of the same type.
    have h_pull : μ ∘ₗ F.wittMap ∈ L.formsOfType (i.stepBack a) u :=
      ⟨F.comp_wittMap_mem_forms hμ.1, fun t ↦ by simpa using hμ.2 _⟩
    simpa [← valueAt_comp_wittMap] using h_exp a u (hU _ hu) _ h_pull

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-- Let i be a letter and let x in `L.Ambient` = W(C^♭) ⊗ L have orders c at i: x lies in the
A_inf-span `L.kisinLocAinf` of the Kisin module `L.kisinLoc` with all φ^a E inverted, and in the
part at i, and its values μ(φ^{−a}x) lie in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
`i.stepBack a` and all forms μ of type u there. Let p_b = φ^b E, as the unit `k.frobEUnit b` of
W(C^♭). Then p_b^m x has at i the orders c raised by m at p_b, that is, for a = b, and unchanged for
a ≠ b. -/
lemma frobEUnit_zpow_smul_mem_withOrders_add {i : Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c) :
    k.frobEUnit b ^ m • x ∈
      L.withOrders i fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0 := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨?_, ?_, fun a u hu μ hμ ↦ ?_⟩
  · have h_stab : ∀ y : L.Ambient, k.frobEUnit b • y ∈ L.kisinLocAinf ↔ y ∈ L.kisinLocAinf :=
      fun _ ↦ frobE_smul_mem_kisinLocAinf_iff (a := b)
    exact (mem_stabilizer_set.1 (zpow_mem (mem_stabilizer_set.2 h_stab) m) x).2 h_span
  · rw [mem_letterPart_iff_letterProj] at h_letter ⊢
    simp [h_letter]
  · rw [valueAt_frobEUnit_zpow_smul]
    obtain rfl | hba := eq_or_ne b a
    · simpa [add_comm] using mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil b m)
        (h_exp b u hu μ hμ)
    · -- Otherwise `p_b` is prime to `p_a`, so its powers do not change the order.
      simpa [hba, mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne hba.symm)]
        using h_exp a u hu μ hμ

/-- Let `x` have orders `c` at the letter `i`, and let `p_b = φ^b E` be the unit `k.frobEUnit b`.
Then `p_b ^ m • x` has orders `c'` if, at the jumps `u`, `c' b u ≤ c b u + m` and
`c' a u ≤ c a u` for `a ≠ b`. -/
lemma frobEUnit_zpow_smul_mem_withOrders (b : ℕ) (m : ℤ) (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u + if b = a then m else 0) :
    k.frobEUnit b ^ m • x ∈ L.withOrders i c' :=
  mem_withOrders_of_le (frobEUnit_zpow_smul_mem_withOrders_add b m hx) h_le

/-- Let `p_b = φ^b E` be the unit `k.frobEUnit b`. Then `p_b ^ m • x` has orders at the letter `i`
given by c(a,u) + m for a = b and c(a,u) for a ≠ b if and only if `x` has the orders `c` at `i`. -/
lemma frobEUnit_zpow_smul_mem_withOrders_add_iff (b : ℕ) (m : ℤ) :
    k.frobEUnit b ^ m • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ c a u + if b = a then m else 0) ↔
      x ∈ L.withOrders i c := by
  refine ⟨fun hx ↦ ?_, frobEUnit_zpow_smul_mem_withOrders_add b m⟩
  have h_back : k.frobEUnit b ^ (-m) • k.frobEUnit b ^ m • x ∈ L.withOrders i c :=
    frobEUnit_zpow_smul_mem_withOrders b (-m) hx fun a u _ ↦ by grind
  simpa [smul_smul, ← zpow_add] using h_back

/-- Let `F = ∏_{b ∈ s} p_b ^ r b` be a product of integer powers of the units `p_b = φ^b E`
(`k.frobEUnit b`). Then `F • x` has the orders `c` raised by `r a` at `p_a` for `a ∈ s` (and
unchanged at the other `p_a`) at the letter `i` if and only if `x` has the orders `c` at `i`. -/
lemma prod_frobEUnit_zpow_smul_mem_withOrders_add_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ c a u + if a ∈ s then r a else 0) ↔
      x ∈ L.withOrders i c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    have h_exponents : (fun (a : ℕ) (u : ℤ) ↦ c a u + if a ∈ insert b s then r a else 0) =
        fun (a : ℕ) (u : ℤ) ↦ (c a u + if a ∈ s then r a else 0) + if b = a then r b else 0 := by
      grind
    rw [prod_insert hb, mul_smul, h_exponents, frobEUnit_zpow_smul_mem_withOrders_add_iff, ih]

/-- The Kisin module `L.kisinLoc` with all `φ^a E` inverted is stable under multiplication and
division by products of integer powers of the units `k.frobEUnit b = φ^b E`. -/
lemma prod_frobEUnit_zpow_smul_mem_kisinLoc_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.kisinLoc ↔ x ∈ L.kisinLoc := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [prod_insert hb, mul_smul, frobEUnit_zpow_smul_mem_kisinLoc_iff, ih]

/-- Every element of `L.kisinLocAinf` has a multiple by a non-zero element of A_inf in the
A_inf-span of 1 ⊗ L, that is, lies in `L.fracSpan`. -/
lemma kisinLocAinf_le_fracSpan : L.kisinLocAinf ≤ L.fracSpan :=
  fun _ hx ↦ saturateBy_induction hx kisinAinf_le_fracSpan
    fun _ _ hy ↦ mem_saturateBy_of_smul dvd_rfl (by simp) hy

/-- For x in `L.kisinLocAinf`, a form μ (Γ'-equivariant on 1 ⊗ L) and g in Γ', the map
`L.valueAt a μ` = μ ∘ φ^{−a} sends gx − x to gv − v, where v is its value on x. -/
lemma valueAt_smul_sub {a : ℕ} {μ : L.Functional} {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) :
    L.valueAt a μ (g • x - x) = g • L.valueAt a μ x - L.valueAt a μ x := by
  have h_comm : (φ ^ a)⁻¹ • g • x = g • (φ ^ a)⁻¹ • x := by
    simp [inv_smul_eq_iff, ← smul_phi_pow_comm]
  rw [map_sub, valueAt_def, valueAt_def, h_comm,
    form_gal_smul g hμ (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan hx))]

/-- If x has orders c at the letter i and g lies in the Galois group Γ' of the chart, then gx − x
has orders c at i. -/
lemma smul_sub_mem_withOrders (hx : x ∈ L.withOrders i c) (g : k.galMonoid) :
    g • x - x ∈ L.withOrders i c := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
    sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩
  rw [valueAt_smul_sub h_span hμ.1]
  exact sub_mem (galMonoid_smul_mem_hodgeFil g (h_exp a u hu μ hμ)) (h_exp a u hu μ hμ)

/-! ### Divisibility of `g x - x` by `zTau` -/


/-- An element `g` of `k.galMonoid` (the image of `Γ'` under `inr`) that comes from
`γ` in `Γ'` acts on `B_dR` through the image of `γ` in `G_p`. -/
lemma galMonoid_smul_eq_toGp_smul {g : k.galMonoid} {γ : k.subgroup} (hγ : inr γ.val = g.val)
    (y : BdR) : g • y = toGp γ.val • y := by
  rw [show g = ⟨inr γ.val, γ, rfl⟩ from Subtype.ext hγ.symm]
  rfl

/-- Let `x` in `L.Ambient = W(C^♭) ⊗ L` lie in the Kisin module `L.kisinModule` of the Galois
lattice `L`, and let `g` be an element of the Galois group `Γ'` of the Kummer chart `k`. Then
`g x - x` is `δ = k.zTau` times a vector of `L.kisinAinf`, the `A_inf`-span of the Kisin module. -/
lemma exists_zTau_smul_eq_smul_sub {x : L.Ambient} (g : k.galMonoid) (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf, k.zTau • y = g • x - x := by
  -- Divisibility by `zTau` is tested with crystalline forms. Their values on `x` lie in
  -- `bicommutant` up to a power `E ^ n`, so `g` moves them, times `E ^ (2 * n)`, by multiples of
  -- `zTau`.
  obtain ⟨-, n, h_values⟩ := mem_kisinModule_iff_crysForms.mp hx
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, inr γ.val = g.val := g.prop
  have h_cancel {m : ℕ} {r : Ainf}
      (h_dvd : Chart.ainfToBPlus k.zTau ∣ Chart.ainfToBPlus (k.E.val ^ m * r)) : k.zTau ∣ r := by
    rw [zTau, ← pow_one k.z.val] at h_dvd ⊢
    exact k.chart.tau_mul_z_pow_dvd_of_dvd_E_pow_mul h_dvd
  rw [← mem_smul_pointwise_iff_exists]
  refine mem_smul_kisinAinf_of_crysForms h_cancel
    (sub_mem (galMonoid_smul_mem_kisinAinf hx.1) hx.1) (n := 2 * n) fun μ hμ ↦ ?_
  -- the forms are equivariant: `μ (g x) = γ (μ x)`
  rw [map_sub, form_gal_smul g hμ.1 (kisinAinf_le_fracSpan hx.1), galMonoid_smul_eq_toGp_smul hγ]
  exact pow_smul_gal_sub_mem_span_of_dvd (k.tau_mul_z_dvd_smul_sub (fixes γ)) (h_values μ hμ)

/-- Let L be a Galois lattice over the Kummer chart k, inside `L.Ambient` = W(C^♭) ⊗ L, let x lie in
its Kisin module `L.kisinLoc`, in which φ^a E is inverted for every a ≥ 0, and let g lie in the
Galois group Γ' of k. Then (zτ)^{−1}(gx − x) lies in `L.kisinLocAinf`, the A_inf-span of
`L.kisinLoc`.

This is a form of the known triviality of the Galois action on Kisin modules modulo the variable. -/
lemma zTauUnit_inv_smul_sub_mem_kisinLocAinf {x : L.Ambient} (g : k.galMonoid)
    (hx : x ∈ L.kisinLoc) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.kisinLocAinf := by
  refine kisinLoc_induction (C := fun y ↦ k.zTauUnit⁻¹ • (g • y - y) ∈ L.kisinLocAinf) hx
    (fun y hy ↦ ?_) fun a y hy ih ↦ ?_
  · -- For `y ∈ L.kisinModule` the quotient lies in `L.kisinAinf`.
    obtain ⟨w, hw, h_eq⟩ := exists_zTau_smul_eq_smul_sub g hy
    rw [← h_eq, ← zTauUnit_smul, inv_smul_smul]
    exact mem_saturateBy_of_mem hw
  · -- With `g p_a = p_a + zTau E r`, the quotient for `p_a y` is `p_a` times the quotient for `y`
    -- plus `E r g y`, which lies in `L.kisinLocAinf`.
    obtain ⟨r, hr⟩ : ∃ r : Ainf, g • (k.frobE a).val - k.frobE a = k.zTau * k.E * r :=
      zTau_mul_E_dvd_smul_sub g (k.frobE a)
    have h_expand : g • (k.frobE a).val • y - (k.frobE a).val • y =
        (k.frobE a).val • (g • y - y) + k.zTau • (k.E * r) • g • y := by
      rw [smul_distrib_smul, eq_add_of_sub_eq' hr, add_smul, mul_assoc, mul_smul k.zTau, smul_sub,
        add_sub_right_comm]
    have h_split : k.zTauUnit⁻¹ • (g • (k.frobE a).val • y - (k.frobE a).val • y) =
        (k.frobE a).val • k.zTauUnit⁻¹ • (g • y - y) + (k.E * r) • g • y := by
      rw [h_expand, smul_add, ← zTauUnit_smul, inv_smul_smul, smul_comm]
    have h_error : (k.E * r) • g • y ∈ L.kisinLocAinf :=
      smul_mem _ _ (galMonoid_smul_mem_kisinLocAinf (mem_kisinLocAinf_of_mem_kisinLoc hy))
    rwa [← frobE_smul_mem_kisinLocAinf_iff (a := a), ← add_mem_cancel_right h_error, ← h_split]

/-! ### Frobenius, values and retractions -/

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

/-- The A_inf-module `L.kisinAinf` is spanned by the Kisin module `L.kisinModule`. This is a part of
`frame_theorem`. -/
lemma span_kisinModule : span Ainf (L.kisinModule : Set L.Ambient) = L.kisinAinf :=
  L.frame_theorem.kisinAinf_eq_span_kisinModule.symm

/-- The A_inf-span of the Kisin module `L.kisinLoc` with all φ^a E inverted is `L.kisinLocAinf`,
which is defined as the set of x that some product of the φ^a E sends into `L.kisinAinf`, the
A_inf-span of the Kisin module `L.kisinModule`. -/
lemma span_kisinLoc : span Ainf (L.kisinLoc : Set L.Ambient) = L.kisinLocAinf := by
  have h_base : L.kisinAinf ≤ span Ainf (L.kisinLoc : Set L.Ambient) :=
    span_kisinModule.ge.trans (span_mono kisinModule_le_kisinLoc)
  have h_step (a : ℕ) (y : L.Ambient)
      (hy : (k.frobE a).val • y ∈ span Ainf (L.kisinLoc : Set L.Ambient)) :
      y ∈ span Ainf (L.kisinLoc : Set L.Ambient) := by
    -- `p_a⁻¹` maps `L.kisinLoc`, hence its span, into itself
    let f : L.Ambient →ₗ[Ainf] L.Ambient := k.frobEUnit a ^ (-1 : ℤ) • LinearMap.id
    have h_maps : MapsTo f L.kisinLoc L.kisinLoc :=
      fun z hz ↦ frobEUnit_zpow_smul_mem_kisinLoc_iff.2 hz
    simpa [f, ← frobEUnit_smul] using mapsTo_span h_maps hy
  exact span_eq_of_le _ (fun x ↦ mem_kisinLocAinf_of_mem_kisinLoc)
    fun x hx ↦ saturateBy_induction hx h_base h_step

/-- An S-linear map f: A_inf → S preserves linear relations among elements v_i of `L.fracSpan` on
which all Γ'-equivariant forms take values in the field 𝒦₀ = `valueField 0`. This is a part of
`frame_theorem`. -/
lemma sum_map_smul_eq_zero_of_mem_valueFieldPoints (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 :=
  L.frame_theorem.sum_map_smul_eq_zero f v b hv h_zero

/-- An S-linear map f: A_inf → S preserves linear relations among elements v_i of `L.kisinLoc`, the
Kisin module with all φ^a E inverted: if ∑ b_i v_i = 0 with b_i in A_inf, then ∑ f(b_i) v_i = 0. -/
lemma sum_map_smul_eq_zero_of_mem_kisinLoc (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} {b : ι → Ainf} (hv : ∀ i : ι, v i ∈ L.kisinLoc)
    (h_zero : ∑ i : ι, b i • v i = 0) : ∑ i : ι, f (b i) • v i = 0 := by
  refine sum_map_smul_eq_zero_of_mem_valueFieldPoints f (fun i ↦ ?_) h_zero
  exact ⟨kisinLocAinf_le_fracSpan (hv i).1, (hv i).2⟩

/-- The element τ^h multiplies the A_inf-span `L.ainfLattice` of 1 ⊗ L into `L.kisinAinf`, the
A_inf-span of the Kisin module. Here τ = `tau` is [ε^{1/p}] − 1, and h = `L.jumpBound` is the least
natural number with all Hodge–Tate jumps of L over Γ' in [−h, h]. This is a part of
`frame_theorem`. -/
lemma tau_pow_smul_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.ainfLattice) :
    tau ^ L.jumpBound • x ∈ L.kisinAinf :=
  L.frame_theorem.tau_pow_smul_mem_kisinAinf x hx

/-- Let L be a Galois lattice over the Kummer chart and a ≥ 0. Let μ be a form, that is, an
A_inf-linear map `L.Ambient` = W(C^♭) ⊗ L → B_dR that is Γ'-equivariant on 1 ⊗ L, and let x lie in
the Kisin module `L.kisinLoc` with all φ^b E inverted. Then the value `valueAt a μ x` = μ(φ^{−a}x)
lies in `valueField a`, the subfield of B_dR generated over the fixed field of Γ' by the images of
the ring `k.bicommutant` and of φ^{−a}S. -/
lemma valueAt_mem_valueField {a : ℕ} {μ : L.Functional} {x : L.Ambient} (hμ : μ ∈ L.forms)
    (hx : x ∈ L.kisinLoc) : valueAt a μ x ∈ valueField a := by
  -- Some `ρ = φ ^ a (τ ^ jumpBound r) ≠ 0` has `ρ x = ∑ (φ ^ a t l) (φ ^ a v l)` with
  -- `v l ∈ L.kisinLoc`. A coordinate `f` with `f ρ ≠ 0` turns this into a relation over `k.S`, to
  -- be solved for `valueAt a μ x` in the field `valueField a`.
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ nonZeroDivisors Ainf, r • (φ ^ a)⁻¹ • x ∈ L.ainfLattice :=
    smul_mem_fracSpan (φ ^ a)⁻¹ (kisinLocAinf_le_fracSpan (mem_kisinLocAinf_of_mem_kisinLoc hx))
  obtain ⟨n, t, v, hv⟩ : ∃ (n : ℕ) (t : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ l : Fin n, t l • (v l).val = tau ^ L.jumpBound • r • (φ ^ a)⁻¹ • x :=
    mem_span_set'.1 (span_kisinLoc.ge (mem_saturateBy_of_mem (tau_pow_smul_mem_kisinAinf hrx)))
  let ρ : Ainf := φ ^ a • (tau ^ L.jumpBound * r)
  have hρx : ρ • x = ∑ l : Fin n, (φ ^ a • t l) • φ ^ a • (v l).val := by
    simpa [ρ, smul_sum, frobGroup_smul_smul, smul_smul] using
      congrArg (fun y : L.Ambient ↦ φ ^ a • y) hv.symm
  obtain ⟨f, hf⟩ : ∃ f : Ainf →ₗ[k.S] k.S, f ρ ≠ 0 := by
    have hρ_ne : ρ ≠ 0 := by simp [ρ, smul_eq_zero_iff_eq, nonZeroDivisors.ne_zero hr]
    exact (not_forall.1 (mt k.adicBasis.eq_zero_of_coord hρ_ne)).elim fun j hj ↦ ⟨_, hj⟩
  have h_rel : f ρ • x = ∑ l : Fin n, f (φ ^ a • t l) • φ ^ a • (v l).val := by
    -- the relation `-ρ x + ∑ (φ ^ a t l) (φ ^ a v l) = 0`, indexed by `Option (Fin n)`
    let w : Option (Fin n) → L.Ambient := fun l ↦ l.elim x fun l ↦ φ ^ a • (v l).val
    let b : Option (Fin n) → Ainf := fun l ↦ l.elim (-ρ) fun l ↦ φ ^ a • t l
    have hw : ∀ l : Option (Fin n), w l ∈ L.kisinLoc :=
      Option.forall.2 ⟨hx, fun l ↦ phi_pow_smul_mem_kisinLoc (v l).prop⟩
    have h_zero : ∑ l, b l • w l = 0 := by simpa [b, w, neg_add_eq_zero] using hρx
    simpa [b, w, neg_add_eq_zero] using sum_map_smul_eq_zero_of_mem_kisinLoc f hw h_zero
  have h_val : valueAt a μ x =
      (phiInvToBdR a (f ρ))⁻¹ * ∑ l : Fin n, phiInvToBdR a (f (φ ^ a • t l)) * μ (v l) := by
    have h_phi (y : L.Ambient) : valueAt a μ (φ ^ a • y) = μ y := by simp [valueAt]
    rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hf)]
    simpa [smul_eq_val_smul, h_phi] using congrArg (valueAt a μ) h_rel
  have h_field (l : Fin n) : μ (v l) ∈ valueField a := by
    obtain ⟨-, h_values⟩ := (v l).prop
    exact valueField_zero_le (h_values μ hμ)
  rw [h_val]
  exact mul_mem (inv_mem (phiInvToBdR_mem_valueField _))
    (sum_mem fun l _ ↦ mul_mem (phiInvToBdR_mem_valueField _) (h_field l))

/-- The chart comes with a chosen topological S-basis of A_inf, and λ₀ = `k.coord₀`: A_inf → S is
the coordinate in this basis that restricts to the identity on S. For a Galois lattice L there is an
S-linear map r from `L.kisinLocAinf`, the A_inf-span in W(C^♭) ⊗ L of the Kisin module `L.kisinLoc`,
to `L.kisinLoc` with r(ax) = λ₀(a)x for a in A_inf and x in `L.kisinLoc`. -/
lemma exists_coordRetract :
    ∃ r : L.kisinLocAinf →ₗ[k.S] L.kisinLoc, ∀ a : Ainf, ∀ x ∈ L.kisinLoc,
      ∀ hax : a • x ∈ L.kisinLocAinf, (r ⟨a • x, hax⟩).val = k.coord₀ a • x := by
  -- `Ainf ⊗_S L.kisinLoc` maps onto the span of `L.kisinLoc` by `π (a ⊗ x) = a • x`, and to
  -- `L.kisinLoc` by `ℓ (a ⊗ x) = coord₀ a • x`. As `coord₀` keeps linear relations, `ℓ` kills the
  -- kernel of `π`, so it factors through `π`.
  rw [← span_kisinLoc]
  let π : TensorProduct k.S Ainf L.kisinLoc →ₗ[k.S] span Ainf (L.kisinLoc : Set L.Ambient) :=
    (tensorToSpan Ainf L.kisinLoc).restrictScalars k.S
  let ℓ : TensorProduct k.S Ainf L.kisinLoc →ₗ[k.S] L.kisinLoc :=
    TensorProduct.lift (LinearMap.lsmul k.S L.kisinLoc ∘ₗ k.coord₀)
  have h_ker : LinearMap.ker π ≤ LinearMap.ker ℓ := fun s hs ↦ by
    obtain ⟨n, a, v, rfl⟩ := s.exists_sum_tmul_eq
    have h_rel : ∑ j : Fin n, a j • (v j).val = 0 := by simpa [π, Subtype.ext_iff] using hs
    simpa [ℓ, Subtype.ext_iff] using
      sum_map_smul_eq_zero_of_mem_kisinLoc k.coord₀ (fun j ↦ (v j).prop) h_rel
  have hπ : Function.Surjective π := surjective_tensorToSpan _ _
  refine ⟨(LinearMap.ker π).liftQ ℓ h_ker ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap,
    fun a x hx hax ↦ ?_⟩
  have h_tmul : π (a ⊗ₜ ⟨x, hx⟩) = ⟨a • x, hax⟩ := by simp [π, Subtype.ext_iff]
  simp [← h_tmul, ℓ]

/-- A chosen S-linear map from the A_inf-span `L.kisinLocAinf` to `L.kisinLoc` sending a·x to
λ₀(a)·x for a in A_inf and x in `L.kisinLoc`. Here λ₀ = `k.coord₀`: A_inf → S is the coordinate that
is the identity on S. This property is `coordRetract_smul`. -/
def coordRetract : L.kisinLocAinf →ₗ[k.S] L.kisinLoc := L.exists_coordRetract.choose

/-- The retraction `coordRetract` sends a·x to λ₀(a)·x for a in A_inf and x in `L.kisinLoc`, where
λ₀ = `k.coord₀`: A_inf → S is the coordinate that is the identity on S. -/
lemma coordRetract_smul (a : Ainf) {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hax : a • x ∈ L.kisinLocAinf) : (coordRetract ⟨a • x, hax⟩).val = k.coord₀ a • x :=
  L.exists_coordRetract.choose_spec a x hx hax

/-- Let v_i be finitely many elements of `L.kisinLoc` and a_i elements of A_inf, and let
y = ∑ a_i v_i in the A_inf-span `L.kisinLocAinf`. Then the retraction `coordRetract` sends y to
∑ λ₀(a_i) v_i, where λ₀ = `k.coord₀`: A_inf → S is the coordinate that is the identity on S. -/
lemma coordRetract_sum {ι : Type*} [Fintype ι] {a : ι → Ainf} {v : ι → L.Ambient}
    (hv : ∀ i : ι, v i ∈ L.kisinLoc) {y : L.kisinLocAinf} (hy : ∑ i : ι, a i • v i = y.val) :
    (coordRetract y).val = ∑ i : ι, k.coord₀ (a i) • v i := by
  have h_mem (i : ι) : a i • v i ∈ L.kisinLocAinf :=
    smul_mem _ (a i) (mem_kisinLocAinf_of_mem_kisinLoc (hv i))
  obtain rfl : y = ∑ i : ι, ⟨a i • v i, h_mem i⟩ := Subtype.ext (by simp [← hy])
  simp [coordRetract_smul _ (hv _)]

/-- The retraction `coordRetract` from the A_inf-span `L.kisinLocAinf` to `L.kisinLoc` is the
identity on `L.kisinLoc`. -/
lemma coordRetract_of_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc)
    (hx_span : x ∈ L.kisinLocAinf) : (coordRetract ⟨x, hx_span⟩).val = x := by
  simpa using coordRetract_smul 1 hx (smul_mem _ 1 hx_span)

/-- The retractions `coordRetract` commute with a map F: L → L′ of lattice data: if the scalar
extension `F.wittMap` of F to W(C^♭) sends y to y′, then it sends the retraction of y to the
retraction of y′. -/
lemma Hom.wittMap_coordRetract {L' : JumpLattice O} (F : L.Hom L') (y : L.kisinLocAinf)
    (y' : L'.kisinLocAinf) (hyy' : F.wittMap y = y') :
    F.wittMap (coordRetract y) = coordRetract y' := by
  -- Both sides are computed on an expansion of `y` in elements of `L.kisinLoc` and on its image.
  obtain ⟨n, a, v, hy⟩ : ∃ (n : ℕ) (a : Fin n → Ainf) (v : Fin n → L.kisinLoc),
      ∑ i : Fin n, a i • (v i).val = y.val := mem_span_set'.1 (span_kisinLoc.ge y.prop)
  have hy' : ∑ i : Fin n, a i • F.wittMap (v i) = y' := by simp [← hyy', ← hy]
  simp [coordRetract_sum (fun i ↦ (v i).prop) hy,
    coordRetract_sum (fun i ↦ F.wittMap_mem_kisinLoc (v i).prop) hy']

/-! ### The gap rule and depth -/

/-- The gap rule. Let `i` be a letter, let `j = i.stepBack a` be the letter with `j ^ p ^ a = i`,
and let `c : ℕ → ℤ → ℤ`. Let `x` have orders `c` at `i`: it lies in `L.kisinLocAinf` and in the part
at `i`, and for every `b` and every jump `v` at `i.stepBack b` the forms of type `v` there send
`φ^{-b} x` into `hodgeFil (c b v) = t^(c b v)B_dR⁺`. A form of type `u` at `j` is an `A_inf`-linear
map `μ` to `B_dR` that is `Γ'`-equivariant on `1 ⊗ L` and maps the projection of `1 ⊗ L` to `j` into
`hodgeFil (-u)`. If `W` contains `hodgeFil (c a v)` for every jump `v ≤ u` at `j`, then
`valueAt a μ x = μ (φ^{-a} x)` lies in `W` for each such form `μ`. -/
lemma valueAt_mem_of_hodgeFil_le {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {u : ℤ}
    {μ : L.Functional} {x : L.Ambient} (W : Submodule BdRPlus BdR)
    (hx : x ∈ L.withOrders i c) (hμ : μ ∈ L.formsOfType (i.stepBack a) u)
    (h_le : ∀ v ∈ L.jumpSet (i.stepBack a), v ≤ u → hodgeFil (c a v) ≤ W) :
    L.valueAt a μ x ∈ W := by
  by_contra h_not
  -- Then `μ` has every type `v ≤ u`: a jump on the way down would put the value in `W`.
  have h_type : ∀ v ≤ u, μ ∈ L.formsOfType (i.stepBack a) v :=
    Int.leInductionDown hμ fun v hv hμv ↦ formsOfType_subset_pred_of_notMem (fun h_jump ↦
      h_not (h_le v h_jump hv (valueAt_mem_hodgeFil_of_mem_withOrders hx h_jump hμv))) hμv
  -- So the value on a multiple `r • x ∈ L.ainfLattice` lies in every step of the filtration,
  -- hence is 0.
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ nonZeroDivisors Ainf, r • x ∈ L.ainfLattice :=
    kisinLocAinf_le_fracSpan (withOrders_le_kisinLocAinf hx)
  have h_all (m : ℤ) : valueAt a μ (r • x) ∈ hodgeFil m :=
    hodgeFil_anti (by lia : m ≤ -(u ⊓ -m)) (valueAt_mem_hodgeFil_of_mem_ainfLattice
      (h_type _ inf_le_left) hrx (smul_mem _ r (withOrders_le_letterPart hx)))
  obtain ⟨y, hy⟩ : ∃ y : BdRPlus, algebraMap BdRPlus BdR y = valueAt a μ (r • x) := by
    simpa using mem_hodgeFil.1 (h_all 0)
  obtain rfl : y = 0 := Adic.eq_zero_of_forall_pow_dvd fun n ↦
    algebraMap_mem_hodgeFil_iff_xi_pow_dvd.1 (by simpa only [← hy] using h_all n)
  -- Since `r ≠ 0`, the value on `x` is 0 as well, and `0 ∈ W`.
  have h_zero : L.valueAt a μ x = 0 := by simpa [nonZeroDivisors.ne_zero hr] using hy.symm
  simp [h_zero] at h_not

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

namespace New.Lift.KummerChart.JumpLattice

open Period Submodule DistribSMul algebraMap

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient}
  (Q : Submodule Ainf L.Ambient)

instance : Module ℤ_[p] L.kisinLoc := inferInstance

/-- For an A_inf-submodule Q of W(C^♭)⊗L, the Z_p-submodule of
`New.Lift.KummerChart.JumpLattice.kisinLoc` of the elements that lie in Q. -/
abbrev locKisinPart : Submodule ℤ_[p] L.kisinLoc :=
  (Q.restrictScalars ℤ_[p]).comap (L.kisinLoc.subtype.restrictScalars ℤ_[p])

/-- The Z_p-module of the x in W(C^♭) ⊗ L that are invariant modulo Q: gx − x lies in Q for all g in
Γ'. Take Q = `L.withOrders i o` and x in `L.kisinLocAinf` at the letter i. Then this holds if and
only if, for every a, every jump u at `i.stepBack a` and every form μ of type u there,
`valueAt a μ x` is a constant in `localFieldOf k.subgroup` modulo `hodgeFil (o a u)`. This is the
notion of depth in the module header (`mem_invariantsMod_withOrders_iff`). (The module is the
intersection of the preimages of Q under the maps g − 1; `copy` only makes membership unfold to the
displayed condition.) -/
def invariantsMod : Submodule ℤ_[p] L.Ambient :=
  (⨅ g : k.galMonoid, (Q.restrictScalars ℤ_[p]).comap (toLinearMap ℤ_[p] L.Ambient g - 1)).copy
    {x : L.Ambient | ∀ g : k.galMonoid, g • x - x ∈ Q} (by aesop)

/-- Let the Kummer chart be unramified: `E = z + p` and the ramification index is `1`, so that the
number `d = k.differentBound` is `0`. Then the cost `k.cost a n = v_p(n) + d + 3a` is at most `3a`
if `n = 0` or `p` does not divide `n`. -/
lemma cost_le_of_isUnramified (hk : k.IsUnramified) (hn : (p : ℤ) ∣ n → n = 0) :
    k.cost a n ≤ 3 * a := by
  obtain ⟨-, -, h_different⟩ := hk
  have h_val : padicValInt p n = 0 := by grind [padicValInt.eq_zero_iff]
  simp [cost, h_val, h_different]

/-- The order `hi a u` where `0 < lo a u` and `min (hi a u) 0` elsewhere. An element with
orders `lo` that is invariant modulo the elements with orders `hi` has these orders
(`mem_withOrders_improvedOrders`). -/
@[simp]
abbrev improvedOrders (lo hi : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  min (hi a u) (if 0 < lo a u then hi a u else 0)

lemma improvedOrders_le {lo hi : ℕ → ℤ → ℤ} {u : ℤ} : improvedOrders lo hi a u ≤ hi a u :=
  min_le_left _ _

lemma min_pos_of_improvedOrders_pos {lo hi : ℕ → ℤ → ℤ} {u : ℤ}
    (h_pos : 0 < improvedOrders lo hi a u) : 0 < min (lo a u) (hi a u) := by
  grind

/-- If `y` in `B_dR` is fixed modulo `hodgeFil n` by the Galois group `k.galMonoid` of the chart,
then `y` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_const_sub_mem_hodgeFil_of_smul_sub_mem {y : BdR}
    (h_fix : ∀ g : k.galMonoid, g • y - y ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, y - c ∈ hodgeFil n :=
  BdR.exists_sub_mem_of_smul_sub_mem k.subgroup (hodgeFil n) fun γ ↦
    h_fix ⟨FrobGroup.inr γ.val, γ, rfl⟩

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ` on `g • x - x` lies in `hodgeFil n` for all `g` in `k.galMonoid`, then the value on
`x` is congruent modulo `hodgeFil n` to a constant in the fixed field of `Γ'`. -/
lemma exists_valueAt_sub_mem_hodgeFil {μ : L.Functional} (hx : x ∈ L.kisinLocAinf)
    (hμ : μ ∈ L.forms) (h_smul_sub : ∀ g : k.galMonoid, valueAt a μ (g • x - x) ∈ hodgeFil n) :
    ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n :=
  exists_const_sub_mem_hodgeFil_of_smul_sub_mem fun g ↦ by
    simpa only [valueAt_smul_sub hx hμ] using h_smul_sub g

/-- The Galois group `k.galMonoid` of the chart fixes the image in `B_dR` of its fixed field
`localFieldOf k.subgroup`. -/
lemma galMonoid_smul_localFieldOf (c : localFieldOf k.subgroup) (g : k.galMonoid) :
    g • (c : BdR) = c := by
  obtain ⟨γ, hγ⟩ : ∃ γ : k.subgroup, FrobGroup.inr γ.val = g.val := g.prop
  have h_fix : toGp γ.val (c : PadicAlgCl p) = c := mem_localFieldOf.1 c.prop γ
  change g • ((c : PadicAlgCl p) : BdR) = ((c : PadicAlgCl p) : BdR)
  rw [galMonoid_smul_eq_toGp_smul hγ, BdR.smul_algebraMap_padicAlgCl, h_fix]

/-- Let `x` lie in `L.kisinLocAinf` and let `μ` be a `Γ'`-equivariant form. If the value
`valueAt a μ x` is congruent modulo `hodgeFil n` to a constant `c` in the fixed field of `Γ'`, then
the value on `g • x - x` lies in `hodgeFil n` for every `g` in `k.galMonoid`. -/
lemma valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem {μ : L.Functional}
    {c : localFieldOf k.subgroup}
    (hx : x ∈ L.kisinLocAinf) (hμ : μ ∈ L.forms) (h_close : valueAt a μ x - c ∈ hodgeFil n)
    (g : k.galMonoid) : valueAt a μ (g • x - x) ∈ hodgeFil n := by
  -- `g` fixes `c`, so the value is `g • (v - c) - (v - c)` for `v = valueAt a μ x`.
  simpa only [valueAt_smul_sub hx hμ, smul_sub, galMonoid_smul_localFieldOf,
    sub_sub_sub_cancel_right] using sub_mem (galMonoid_smul_mem_hodgeFil g h_close) h_close

/-- Let `i` be a letter and let `x` lie in `L.kisinLocAinf`, the `A_inf`-span of the Kisin module
`L.kisinLoc` (all `φ^a E` inverted) in `W(C^♭) ⊗ L`, and in `L.letterPart i`. Then `x` is in
`invariantsMod (L.withOrders i o)`, that is, `g x - x` has orders `o` at `i` for every `g` in the
Galois group `Γ'` of the chart, if and only if the following holds for every `a`, every `u` in the
finite set `L.jumpSet j` of jumps at the letter `j = i.stepBack a` (the one with `j ^ p ^ a = i`)
and every form `μ` of type `u` at `j` (a linear map to `B_dR`, `Γ'`-equivariant on `1 ⊗ L`, sending
its projection to `j` into `hodgeFil (-u)`): the value `valueAt a μ x = μ (φ^{-a} x)` is congruent
modulo `hodgeFil (o a u) = t^(o a u)B_dR⁺` to a constant in the fixed field of `Γ'`. -/
lemma mem_invariantsMod_withOrders_iff {i : Letter} {x : L.Ambient} {o : ℕ → ℤ → ℤ}
    (h_span : x ∈ L.kisinLocAinf) (h_letter : x ∈ L.letterPart i) :
    x ∈ invariantsMod (L.withOrders i o) ↔
      ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), ∀ μ ∈ L.formsOfType (i.stepBack a) u,
        ∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil (o a u) := by
  refine ⟨fun h_inv a u hu μ hμ ↦ ?_, fun h_const g ↦ mem_withOrders_iff.2
    ⟨sub_mem (galMonoid_smul_mem_kisinLocAinf h_span) h_span,
      sub_mem ((gal_smul_mem_letterPart g).2 h_letter) h_letter, fun a u hu μ hμ ↦ ?_⟩⟩
  · exact exists_valueAt_sub_mem_hodgeFil h_span hμ.1 fun g ↦
      valueAt_mem_hodgeFil_of_mem_withOrders (h_inv g) hu hμ
  · obtain ⟨c, h_close⟩ := h_const a u hu μ hμ
    exact valueAt_smul_sub_mem_hodgeFil_of_sub_const_mem h_span hμ.1 h_close g

/-- Let `i` be a letter and `x` an element of `L.Ambient = W(C^♭) ⊗ L` with orders `lo` at `i`: it
lies in `L.kisinLocAinf` and in the part at `i`, and for all natural numbers `a`, all jumps `u` at
the letter `i.stepBack a` and all forms `μ` of type `u` there, `μ (φ^{-a} x)` lies in
`t^(lo a u)B_dR⁺`. Let `x` be invariant modulo the elements with orders `hi`: `g • x - x` has orders
`hi` at `i` for all `g` in the Galois group `Γ'` of the chart. Then `x` has the orders
`improvedOrders lo hi`. -/
lemma mem_withOrders_improvedOrders {i : Letter} {x : L.Ambient} {lo hi : ℕ → ℤ → ℤ}
    (hx : x ∈ L.withOrders i lo) (h_inv : x ∈ invariantsMod (L.withOrders i hi)) :
    x ∈ L.withOrders i (improvedOrders lo hi) := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  -- The value is a constant `y` modulo `hodgeFil (hi a u)`.
  obtain ⟨y, h_close⟩ : ∃ y : localFieldOf k.subgroup, valueAt a μ x - y ∈ hodgeFil (hi a u) :=
    (mem_invariantsMod_withOrders_iff h_span h_letter).1 h_inv a u hu μ hμ
  -- The constant lies in the step `min (lo a u) (hi a u)`, so it is zero if both are positive.
  have h_min : (y : BdR) ∈ hodgeFil (min (lo a u) (hi a u)) :=
    (sub_mem_iff_right _ (hodgeFil_anti (min_le_left _ _) (h_exp a u hu μ hμ))).1
      (hodgeFil_anti (min_le_right _ _) h_close)
  have h_const : (y : BdR) ∈ hodgeFil (improvedOrders lo hi a u) :=
    coe_mem_hodgeFil_iff.2 fun h_pos ↦
      coe_mem_hodgeFil_iff.1 h_min (min_pos_of_improvedOrders_pos h_pos)
  exact (sub_mem_iff_left _ h_const).1 (hodgeFil_anti improvedOrders_le h_close)

/-- If `t` in `k.galMonoid` (an element of `Γ'`) acts trivially on the ring `S` of the chart modulo
`p_a = k.frobE a`, then it fixes modulo `hodgeFil 1` every `y` of `hodgeFil 0 = B_dR⁺` in the
subfield `valueField a`. -/
lemma smul_sub_mem_hodgeFil_one_of_mem_valueField {t : k.galMonoid} {y : BdR}
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_int : y ∈ hodgeFil 0) : t • y - y ∈ hodgeFil 1 := by
  -- the case of the one-element family `![1]`
  simpa using smul_sub_mem_hodgeFil_of_valueField t ![1] hy_field hy_int (by simpa using ht)

/-- Let `t` in the Galois group `Γ'` multiply `p_a = k.frobE a = φ^a E` by a unit `ω` and act
trivially modulo `p_a` on the ring `k.S = Λ⟦z⟧ ⊆ A_inf` of the Kummer chart. Let `y` lie in the
step `hodgeFil n = Filⁿ B_dR` and in `k.valueField a`, the subfield of `B_dR` generated over the
fixed field of `Γ'` by the images of `k.bicommutant` and of `φ^{-a} S`. Then `t • y` is congruent
modulo `hodgeFil (n + 1)` to `y` times the image `phiInvToBdR a (ω ^ n)` of `φ^{-a} (ω ^ n)`. -/
lemma smul_sub_phiInvToBdR_mul_mem_hodgeFil_succ {a : ℕ} {n : ℤ} {t : k.galMonoid} {ω : Ainfˣ}
    {y : BdR} (hω : t • (k.frobE a).val = ω.val * (k.frobE a).val)
    (ht : ∀ s : k.S, (k.frobE a).val ∣ t • s.val - s.val)
    (hy_field : y ∈ k.valueField a) (hy_fil : y ∈ hodgeFil n) :
    t • y - phiInvToBdR a (ω ^ n).val * y ∈ hodgeFil (n + 1) := by
  -- With `π` the image of `p_a`, the element `w = π ^ (-n) * y` lies in `hodgeFil 0`, so `t` fixes
  -- it modulo `hodgeFil 1`. Multiply by `t π ^ n = ω ^ n π ^ n`.
  let π : BdR := phiInvToBdR a (k.frobE a)
  let w : BdR := π ^ (-n) * y
  have hw : π ^ n * w = y := by simp [w, π, zpow_ne_zero]
  have hw_int : w ∈ hodgeFil 0 := by
    simpa [w, π] using mul_mem_hodgeFil (phiInvToBdR_frobE_zpow_mem_hodgeFil a (-n)) hy_fil
  have h_fix : t • w - w ∈ hodgeFil 1 := smul_sub_mem_hodgeFil_one_of_mem_valueField ht
    (mul_mem (zpow_mem (phiInvToBdR_mem_valueField _) _) hy_field) hw_int
  have h_smul : t • π = phiInvToBdR a ω.val * π := by simp [π, hω]
  have h_unit : phiInvToBdR a (ω ^ n).val = phiInvToBdR a ω.val ^ n :=
    map_zpow ((phiInvToBdR a : Ainf →* BdR).comp (Units.coeHom Ainf)) ω n
  have h_smul_zpow : t • π ^ n = phiInvToBdR a (ω ^ n).val * π ^ n := by
    rw [h_unit, ← mul_zpow, ← h_smul]
    exact map_zpow₀ (MulSemiringAction.toRingHom k.galMonoid BdR t) π n
  have h_scale : t • π ^ n * (t • w - w) = t • y - phiInvToBdR a (ω ^ n).val * y := by
    rw [mul_sub, ← smul_mul', h_smul_zpow, mul_assoc, hw]
  rw [← h_scale]
  exact mul_mem_hodgeFil (galMonoid_smul_mem_hodgeFil t (phiInvToBdR_frobE_zpow_mem_hodgeFil a n))
    h_fix

variable (L) in
/-- The operator `p ^ e + υ ∑ l, (t l - 1) / (τ z)` on `L.Ambient = W(C^♭) ⊗ L`, for `υ` in `A_inf`
and finitely many elements `t l` of the Galois group `Γ'` of the chart. Here `k.zTauUnit` is `τ z`
as a unit of `W(C^♭)`. -/
def depthStepOperator (e : ℕ) (υ : Ainf) {m : ℕ} (t : Fin m → k.galMonoid) (x : L.Ambient) :
    L.Ambient :=
  p ^ e • x + ∑ l : Fin m, υ • k.zTauUnit⁻¹ • (t l • x - x)

lemma depthStepOperator_apply (e : ℕ) (υ : Ainf) {m : ℕ} (t : Fin m → k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ t x = p ^ e • x + ∑ l : Fin m, υ • k.zTauUnit⁻¹ • (t l • x - x) :=
  rfl

lemma depthStepOperator_singleton (e : ℕ) (υ : Ainf) (t : k.galMonoid) (x : L.Ambient) :
    L.depthStepOperator e υ ![t] x = p ^ e • x + υ • k.zTauUnit⁻¹ • (t • x - x) := by
  simp [depthStepOperator_apply]

/-- One step of depth at `p_a = φ^a E` for `n ≠ 0`. There are `t` in the Galois group `Γ'` of the
Kummer chart and `υ` in `A_inf` such that the operator
`L.depthStepOperator e υ ![t] = p ^ e + υ (t - 1) / δ` on `W(C^♭) ⊗ L` has the property below. Here
`δ = k.zTau` is the product of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1`, and
`e = cost a n = v_p(n) + d + 3a`, where `d = k.differentBound` is `0` or `v_p(e_k) + 1` as the
ramification index `e_k` of the chart is `1` or not. Let `x` lie in the Kisin module `L.kisinLoc`
with all `φ^b E` inverted, and let `μ` in `L.forms` be an `A_inf`-linear map from `W(C^♭) ⊗ L` to
`B_dR` that is `Γ'`-equivariant on `1 ⊗ L`. If its value `valueAt a μ x = μ (φ^{-a} x)` is congruent
modulo `hodgeFil n = Filⁿ B_dR` to a constant `c` in the fixed field `localFieldOf k.subgroup`,
then its value on the image of `x` is congruent to `p ^ e • c` modulo `hodgeFil (n + 1)`. -/
lemma exists_valueAt_depthStepOperator_sub_smul_mem {n : ℤ} (a : ℕ) (hn : n ≠ 0) :
    ∃ (t : k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms, ∀ c : localFieldOf k.subgroup,
      valueAt a μ x - c ∈ hodgeFil n →
      valueAt a μ (L.depthStepOperator (cost a n) υ ![t] x) - p ^ cost a n • (c : BdR) ∈
        hodgeFil (n + 1) := by
  -- Put `y = valueAt a μ x - c` and `w = (t x - x) / zTau`. Then `t` acts on `y` by `ω ^ n` to
  -- first order, so `valueAt a μ w ≡ X y`, and `υ X ≡ p ^ cost` cancels `p ^ cost * y`.
  obtain ⟨t, ω, υ, X, hω, ht, h_cost, hX⟩ := exists_isDepthStep (k := k) a hn
  refine ⟨t, -υ, fun x hx μ hμ c h_close ↦ ?_⟩
  set y : BdR := valueAt a μ x - c with hy
  set w : L.Ambient := k.zTauUnit⁻¹ • (t • x - x) with hw
  have hy_field : y ∈ valueField a := sub_mem (valueAt_mem_valueField hμ hx) (by simp)
  have h_eigen : t • y - phiInvToBdR a (ω ^ n).val * y ∈ hodgeFil (n + 1) :=
    smul_sub_phiInvToBdR_mul_mem_hodgeFil_succ hω ht hy_field h_close
  -- Since `zTau w = t x - x`, `t` fixes `c` and `zTau X = ω ^ n - 1`, cancelling `zTau` gives
  -- `valueAt a μ w ≡ X y`.
  have h_cancel : valueAt a μ w - phiInvToBdR a X * y ∈ hodgeFil (n + 1) := by
    have h_zTau_w : phiInvToBdR a k.zTau * valueAt a μ w = t • y - y :=
      calc _ = valueAt a μ (k.zTau • w) := by simp
        _ = valueAt a μ (t • x - x) := by rw [hw, ← zTauUnit_smul, smul_inv_smul]
        _ = t • y - y := by
          rw [valueAt_smul_sub (mem_kisinLocAinf_of_mem_kisinLoc hx) hμ, hy, smul_sub,
            galMonoid_smul_localFieldOf, sub_sub_sub_cancel_right]
    have h_zTau_X : phiInvToBdR a k.zTau * phiInvToBdR a X = phiInvToBdR a (ω ^ n).val - 1 := by
      rw [← map_mul, hX, map_sub, map_one]
    have h_mul : phiInvToBdR a k.zTau * (valueAt a μ w - phiInvToBdR a X * y) =
        t • y - phiInvToBdR a (ω ^ n).val * y := by linear_combination h_zTau_w - y * h_zTau_X
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_zTau a) 1, zpow_one, h_mul]
  -- The claim is about `p ^ cost * y - υ * valueAt a μ w`, and `υ X ≡ p ^ cost` modulo `p_a`.
  have h_value : valueAt a μ (p ^ cost a n • x + -υ • w) - p ^ cost a n • (c : BdR) =
      -(phiInvToBdR a υ * (valueAt a μ w - phiInvToBdR a X * y) +
        y * phiInvToBdR a (υ * X - p ^ cost a n)) := by
    simp [hy]
    ring
  have hυ : phiInvToBdR a υ ∈ hodgeFil 0 := algebraMap_mem_hodgeFil_zero
  rw [depthStepOperator_singleton, ← hw, h_value, neg_mem_iff]
  exact add_mem (by simpa only [zero_add] using mul_mem_hodgeFil hυ h_cancel)
    (mul_mem_hodgeFil h_close (phiInvToBdR_mem_hodgeFil_one_iff.2 h_cost))

/-- Raising depth by one step at `p_a = φ^a E`. There are finitely many elements `t l` of the Galois
group `Γ'` of the Kummer chart and `υ` in `A_inf` such that the operator `L.depthStepOperator e υ
t = p ^ e + υ ∑ l, (t l - 1) / δ` on `W(C^♭) ⊗ L` has the property below. Here `δ = k.zTau` is the
product of the coordinate `z` of the chart with `τ = [ε^{1/p}] - 1`, and
`e = cost a n = v_p(n) + d + 3a`, where `d = k.differentBound` is `0` or `v_p(e_k) + 1` as the
ramification index `e_k` of the chart is `1` or not. Let `x` lie in the Kisin module `L.kisinLoc`
with all `φ^b E` inverted, and let `μ` in `L.forms` be an `A_inf`-linear map from `W(C^♭) ⊗ L` to
`B_dR` that is `Γ'`-equivariant on `1 ⊗ L`. Suppose `valueAt a μ x = μ (φ^{-a} x)` is a constant (in
the fixed field of `Γ'`) modulo `hodgeFil n = Filⁿ B_dR`. Then
`valueAt a μ (L.depthStepOperator e υ t x)` is a constant modulo `hodgeFil (n + 1)`. -/
lemma exists_valueAt_sub_mem_hodgeFil_succ (a : ℕ) (n : ℤ) :
    ∃ (m : ℕ) (t : Fin m → k.galMonoid) (υ : Ainf), ∀ x ∈ L.kisinLoc, ∀ μ ∈ L.forms,
      (∃ c : localFieldOf k.subgroup, valueAt a μ x - c ∈ hodgeFil n) →
      ∃ c : localFieldOf k.subgroup,
        valueAt a μ (L.depthStepOperator (cost a n) υ t x) - c ∈ hodgeFil (n + 1) := by
  obtain hn | rfl := ne_or_eq n 0
  · -- For `n ≠ 0` one element `t` is enough, and the new constant is `p ^ cost a n • c`.
    obtain ⟨t, υ, h_raise⟩ := exists_valueAt_depthStepOperator_sub_smul_mem (L := L) a hn
    exact ⟨1, ![t], υ, fun x hx μ hμ ⟨c, h_close⟩ ↦
      ⟨p ^ cost a n • c, by simpa using h_raise x hx μ hμ c h_close⟩⟩
  · -- For `n = 0` take `υ = zTau`. The image of `x` is `∑ l, t l • x`, for `p ^ cost a 0` elements
    -- `t l` whose sum is invariant on `S` modulo `k.frobE a`. So its value is invariant modulo
    -- `hodgeFil 1`.
    obtain ⟨t, ht⟩ : ∃ t : Fin (p ^ cost a 0) → k.galMonoid, ∀ (g : k.galMonoid) (s : k.S),
        (k.frobE a).val ∣ g • ∑ l, t l • s.val - ∑ l, t l • s.val :=
          exists_frobE_dvd_smul_sum_sub_sum a
    refine ⟨p ^ cost a 0, t, k.zTau, fun x hx μ hμ ⟨c, h_close⟩ ↦ ?_⟩
    have h_int : valueAt a μ x ∈ hodgeFil 0 :=
      (sub_mem_iff_left _ algebraMap_mem_hodgeFil_zero).1 h_close
    have h_value : valueAt a μ (L.depthStepOperator (cost a 0) k.zTau t x) =
        ∑ l, t l • valueAt a μ x := by
      have h_gal (g : k.galMonoid) : valueAt a μ (g • x) = g • valueAt a μ x := by
        simpa using valueAt_smul_sub (g := g) (mem_kisinLocAinf_of_mem_kisinLoc hx) hμ
      simp [depthStepOperator_apply, ← zTauUnit_smul, h_gal]
    have h_fix (g : k.galMonoid) :
        g • ∑ l, t l • valueAt a μ x - ∑ l, t l • valueAt a μ x ∈ hodgeFil 1 :=
      smul_sub_mem_hodgeFil_of_valueField g t (valueAt_mem_valueField hμ hx) h_int (ht g)
    rw [h_value, zero_add]
    exact exists_const_sub_mem_hodgeFil_of_smul_sub_mem h_fix

end New.Lift.KummerChart.JumpLattice

end

end GrhPort3

-- New.Congruences.Lifting.HodgeExpansion
section GrhPort4

/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open Period Submodule Set FrobGroup Module Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

variable (b) in
/-- The `W(C^♭)`-bilinear extension `(W(C^♭) ⊗ A) × (W(C^♭) ⊗ L) → W(C^♭) ⊗ C` of an `O`-bilinear
map `b : A × L → C` of lattices. The tensor products are over `ℤ_p`. -/
abbrev wittPairing : A.Ambient →ₗ[WittCFlat] L.Ambient →ₗ[WittCFlat] C.Ambient :=
  DiagTensor.pair (b.restrictScalars₁₂ ℤ_[p] ℤ_[p])

variable (b) in
/-- The `O`-bilinear map `b : A × L → C` of lattices is equivariant: `b (g y, g x) = g b (y, x)` for
all `g` in `Γ`. -/
def IsEquivariantPairing : Prop :=
  ∀ (g : GroupOverGp.G) (y : A.Carrier) (x : L.Carrier), b (A.ρ g y) (L.ρ g x) = C.ρ g (b y x)

/-- The `W(C^♭)`-bilinear extension of an `O`-bilinear map `b` moves the projector `e_i` onto the
letter `i` from the first argument to the value: `b (e_i y, x) = e_i b (y, x)`. -/
lemma wittPairing_letterProj_left (x : L.Ambient) (y : A.Ambient) :
    wittPairing b (A.letterProj i y) x = C.letterProj i (wittPairing b y x) := by
  induction x using DiagTensor.induction with
  | h_add x x' hx hx' => simp [hx, hx']
  | h_mk a t =>
    induction y using DiagTensor.induction with
    | h_mk a' t' => simp [letterProj]
    | h_add y y' hy hy' => simp [hy, hy']

/-- If the pairing `wittPairing b` maps `s × t` into `Q`, it maps the saturations of `s` and `t` by
the submonoid `T` into the saturation of `Q` by `T`. -/
lemma wittPairing_mem_saturateBy {y : A.Ambient} {T : Submonoid Ainf}
    {s : Submodule Ainf A.Ambient} {t : Submodule Ainf L.Ambient} {Q : Submodule Ainf C.Ambient}
    (hy : y ∈ saturateBy T s) (hx : x ∈ saturateBy T t)
    (h_pair : ∀ {y' : A.Ambient} {x' : L.Ambient}, y' ∈ s → x' ∈ t → wittPairing b y' x' ∈ Q) :
    wittPairing b y x ∈ saturateBy T Q := by
  -- if `r • y ∈ s` and `r' • x ∈ t`, then `r * r'` multiplies the pairing into `Q`
  obtain ⟨r, hr, hry⟩ := hy
  obtain ⟨r', hr', hrx⟩ := hx
  exact ⟨r * r', mul_mem hr hr', by simpa [mul_smul] using h_pair hry hrx⟩

/-- The family of exponents `c` shifted by `l` levels: the value at `(a, u)` is `n` for `a < l` and
`c (a - l) u` for `a ≥ l`. -/
@[simp]
abbrev shiftedOrders (l : ℕ) (n : ℤ) (c : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) : ℤ :=
  if a < l then n else c (a - l) u

/-- A `B_dR`-linear map `D` from functionals to `B_dR` shifts the Hodge filtration by `κ`:
`D μ ∈ t^(m + κ) B_dR⁺` whenever `μ (1 ⊗ L) ⊆ t^m B_dR⁺`. -/
abbrev ShiftsHodgeFil (D : L.Functional →ₗ[BdR] BdR) (κ : ℤ) : Prop :=
  ∀ (μ : L.Functional) (m : ℤ),
    (∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) ∈ hodgeFil m) → D μ ∈ hodgeFil (m + κ)

/-- A `B_dR`-linear map `D` from functionals to `B_dR` respects the action of `Γ'`:
`D μ₂ = g • D μ₁` whenever `μ₂ (1 ⊗ g t) = g • μ₁ (1 ⊗ t)` for all `t` in `L`. -/
abbrev RespectsGaloisAction (D : L.Functional →ₗ[BdR] BdR) : Prop :=
  ∀ (μ₁ μ₂ : L.Functional) (g : k.subgroup),
    (∀ t : L.Carrier, μ₂ (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ₁ (DiagTensor.mk 1 t)) →
      D μ₂ = toGp g • D μ₁

/-- Let `x` lie in `L.fracSpan` and let `μ` be any `A_inf`-linear functional `W(C^♭) ⊗ L → B_dR`. A
form of type `κ` at the letter `i` is a functional that is equivariant for `Γ' = k.subgroup` on
`1 ⊗ L` and sends the projection of `1 ⊗ L` to the letter `i` into `t^(-κ) B_dR⁺`. Then `μ x` lies
in `hodgeFil n = tⁿ B_dR⁺` provided `D μ * ν x` does for every integer `κ`, every form `ν` of type
`κ` at `i`, and every `B_dR`-linear map `D` from functionals to `B_dR` that shifts the Hodge
filtration by `κ` and respects the action of `Γ'`. -/
lemma apply_mem_hodgeFil_of_forall_formsOfType (hx : x ∈ L.fracSpan)
    (h_terms : ∀ κ : ℤ, ∀ ν ∈ L.formsOfType i κ, ∀ D : L.Functional →ₗ[BdR] BdR,
      ShiftsHodgeFil D κ → RespectsGaloisAction D → D μ * ν x ∈ hodgeFil n) :
    μ x ∈ hodgeFil n := by
  -- Take an invariant Hodge basis `hodgeUnit = P * diag (t ^ κ)`, with `P` invertible over
  -- `BdRPlus`, and the forms `ν m` dual to it. Expand `μ x = ∑ m, D m μ * ν m x` and apply the
  -- hypothesis to each term.
  let ι : Type := Fin (finrank ℤ_[p] L.Carrier)
  let e : Basis ι ℤ_[p] L.Carrier := finBasis ℤ_[p] L.Carrier
  obtain ⟨κ, -, -, -, -, P, (h_inv : ∀ g : GroupOverGp.G,
      (repMatrix L.ρ e g).map (algebraMap ℤ_[p] BdR) * toGp g • hodgeMatrix P.val κ =
        hodgeMatrix P.val κ)⟩ := L.inClass.isPotentiallyCrystalline.exists_hodge_basis e
  -- `hodgeUnit` is `hodgeMatrix P κ` as a unit.
  let hodgeUnit : (Matrix ι ι BdR)ˣ := P.map (algebraMap BdRPlus BdR).mapMatrix.toMonoidHom *
    (MulEquiv.piUnits.symm fun m ↦ tUnit ^ κ m).map (diagonalRingHom ι BdR).toMonoidHom
  have h_equivariant (g : GroupOverGp.G) (μ₁ μ₂ : L.Functional) :
      (∀ t : L.Carrier, μ₂ (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ₁ (DiagTensor.mk 1 t)) ↔
        basisValues μ₂ ᵥ* hodgeUnit.val = toGp g • basisValues μ₁ ᵥ* hodgeUnit.val :=
    equivariant_iff_basisValues hodgeUnit.isUnit (h_inv g)
  have h_extend (m : ι) : ∃ ν : L.Functional, ∀ t, ν (DiagTensor.mk 1 t) =
      (finBasis ℤ_[p] (Rep.of (overZp L.ρ))).constr ℕ (hodgeUnit.inv m) t :=
    L.exists_functional_extend _
  choose ν hν using h_extend
  have h_row (m : ι) : basisValues (ν m) = hodgeUnit.inv m :=
    funext (by simp [basisValues, hν])
  let D (m : ι) : L.Functional →ₗ[BdR] BdR :=
    .proj m ∘ₗ hodgeUnit.val.vecMulLinear ∘ₗ basisValues
  have h_expand : μ x = ∑ m, D m μ * ν m x := by
    simpa [D] using apply_eq_of_mem_fracSpan μ (∑ m, (basisValues μ ᵥ* hodgeUnit) m • ν m)
      (by simp [h_row, ← vecMul_eq_sum]) hx
  -- `ν m` is equivariant, as row `m` of `hodgeUnit⁻¹ * hodgeUnit` is fixed by `g`.
  have hν_inv (m : ι) : ν m ∈ L.forms := by
    refine fun t g ↦ (h_equivariant g (ν m) (ν m)).2 ?_ t
    simp [funext_iff, h_row, ← mul_apply_eq_vecMul, Matrix.one_apply]
  -- On the basis of the lattice the values of `ν m` are the entries of `t ^ (-κ m) P⁻¹`.
  have hν_fil (m : ι) : L.ainfLattice ≤ ((hodgeFil (-κ m)).restrictScalars Ainf).comap (ν m) := by
    simp [ainfLattice_eq_span_basis, span_le, range_subset_iff, hν, hodgeUnit, mem_hodgeFil,
      mul_comm]
  have hν_type (m : ι) : ν m ∈ L.formsOfType i (κ m) :=
    ⟨hν_inv m, fun t ↦ hν_fil m (letterProj_mk_mem_ainfLattice t)⟩
  -- `D m μ'` pairs the values of `μ'` with column `m` of `hodgeUnit`, which `t ^ κ m` divides.
  have hD_fil (m : ι) : ShiftsHodgeFil (D m) (κ m) := by
    intro μ' j hμ'
    have h_column (s : ι) : hodgeUnit.val s m ∈ hodgeFil (κ m) :=
      mem_hodgeFil.2 ⟨P.val s m, by simp [hodgeUnit]⟩
    change ∑ s, basisValues μ' s * hodgeUnit.val s m ∈ hodgeFil (j + κ m)
    exact sum_mem fun s _ ↦ mul_mem_hodgeFil (hμ' _) (h_column s)
  have hD_inv (m : ι) : RespectsGaloisAction (D m) :=
    fun μ₁ μ₂ g hg ↦ congrFun ((h_equivariant g μ₁ μ₂).1 hg) m
  rw [h_expand]
  exact sum_mem fun m _ ↦ h_terms (κ m) (ν m) (hν_type m) (D m) (hD_fil m) (hD_inv m)

/-- Let `μ` be a form, that is, a functional equivariant on `1 ⊗ L` for the subgroup
`Γ' = k.subgroup`. Let `y` lie in `L.kisinLocAinf`: some product of the `φ^j(E)` multiplies it into
`L.kisinAinf`. Let `v` lie in `valueField a`, the subfield of `B_dR` generated over the fixed field
of `Γ'` by the products of constants in `k.bicommutant` and images of `φ^(-a) S`, for `S = k.S`. If
the value `valueAt a μ y = μ (φ^(-a) y)` is congruent to `v` modulo `hodgeFil n = tⁿ B_dR⁺`, then so
is the value at `coordRetract y`. -/
lemma valueAt_coordRetract_sub_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf) {v : BdR}
    (hv : v ∈ valueField a) (hy : valueAt a μ y - v ∈ hodgeFil n) :
    valueAt a μ (coordRetract y) - v ∈ hodgeFil n := by
  -- Write `y = ∑ rᵢ wᵢ` with `wᵢ` in `L.kisinLoc`; then `coordRetract y = ∑ k.coord₀ rᵢ • wᵢ`. Both
  -- differences are sums over `Option` with the values `-v`, `valueAt a μ wᵢ` in `valueField a`:
  -- the first has the coefficients `1`, `rᵢ`, the second their images under `k.coord₀`. So
  -- `sum_phiInvToBdR_map_mul_mem_of_mem_valueField` applies.
  obtain ⟨m, r, w, hw⟩ : ∃ (m : ℕ) (r : Fin m → Ainf) (w : Fin m → L.kisinLoc),
      ∑ s, r s • (w s : L.Ambient) = y := mem_span_set'.1 (span_kisinLoc.ge y.property)
  let coeff : Option (Fin m) → Ainf := fun s ↦ s.elim 1 r
  let value : Option (Fin m) → BdR := fun s ↦ s.elim (-v) fun s ↦ valueAt a μ (w s)
  have h_value : ∀ s, value s ∈ valueField a :=
    Option.forall.2 ⟨neg_mem hv, fun s ↦ valueAt_mem_valueField hμ (w s).property⟩
  have h_sum : ∑ s, phiInvToBdR a (coeff s) * value s ∈ hodgeFil n := by
    simpa [coeff, value, ← hw, sub_eq_neg_add] using hy
  have h_sum_coord : ∑ s, phiInvToBdR a (k.coord₀ (coeff s)) * value s ∈ hodgeFil n :=
    sum_phiInvToBdR_map_mul_mem_of_mem_valueField k.coord₀ value coeff h_value h_sum
  rw [coordRetract_sum (fun s ↦ (w s).property) hw]
  simpa [coeff, value, smul_eq_val_smul, sub_eq_neg_add] using h_sum_coord

/-- If `μ` is a form and the value `valueAt a μ y = μ (φ^(-a) y)` at an element `y` of
`L.kisinLocAinf` lies in `hodgeFil n = tⁿ B_dR⁺`, so does the value at `coordRetract y`. -/
lemma valueAt_coordRetract_mem_hodgeFil (hμ : μ ∈ L.forms) (y : L.kisinLocAinf)
    (hy : valueAt a μ y ∈ hodgeFil n) : valueAt a μ (coordRetract y) ∈ hodgeFil n := by
  simpa using valueAt_coordRetract_sub_mem_hodgeFil (v := 0) hμ y (zero_mem _) (by simpa using hy)

/-- If `y` in `L.kisinLocAinf` has exponents `c` at the letter `i`, so does its image under the
coordinate retraction `coordRetract`, which sends `r • w` to `k.coord₀ r • w` for `r` in `A_inf` and
`w` in `L.kisinLoc`. -/
lemma coordRetract_mem_withOrders (y : L.kisinLocAinf) (hy : y.val ∈ L.withOrders i c) :
    (coordRetract y).val ∈ L.withOrders i c := by
  obtain ⟨⟨-, hy_letter⟩, hy_value⟩ := hy
  refine ⟨⟨(coordRetract y).property.1, mem_letterPart_iff_mulZeta.2 ?_⟩, fun a u hu μ hμ ↦ ?_⟩
  · -- `coordRetract` commutes with ζ, which acts on `y` as the scalar `k.letterTeich i`.
    simpa using mulZeta.wittMap_coordRetract y (k.letterTeich i • y)
      (mem_letterPart_iff_mulZeta.1 hy_letter)
  · exact valueAt_coordRetract_mem_hodgeFil hμ.1 y (hy_value a u hu μ hμ)

/-- Let `μ` be a form. Let `x` lie in `L.kisinLocAinf`, that is, a product of elements `φ^j(E)`
multiplies it into `L.kisinAinf`, the module of the `z` in `A_inf[1/τ] ⊗ L` with `ν (φ^j z) ∈ B_dR⁺`
for all forms `ν` and all `j ≥ 1`. Then `μ (φ ^ (m + 1) • x)` lies in `hodgeFil 0 = B_dR⁺`. -/
lemma apply_phi_pow_succ_smul_mem_hodgeFil_zero (hμ : μ ∈ L.forms) (hx : x ∈ L.kisinLocAinf)
    (m : ℕ) : μ (φ ^ (m + 1) • x) ∈ hodgeFil 0 := by
  -- True on `L.kisinAinf` by definition; it remains to cancel a factor `k.frobE j`.
  refine saturateBy_induction hx (fun y ⟨_, hy_int⟩ ↦ hy_int m μ hμ) fun j y hy ↦ ?_
  -- Frobenius turns the factor into `k.frobE (m + 1 + j)`, which `k.frobE 0` does not divide.
  have h_not_dvd : ¬(k.frobE 0 : Ainf) ∣ k.frobE (m + 1 + j) := not_frobE_dvd_frobE_of_ne (by lia)
  have h_factor : φ ^ (m + 1) • (k.frobE j).val • y =
      (k.frobE (m + 1 + j)).val • φ ^ (m + 1) • y := by
    simp [val_frobE, pow_add, mul_smul, frobGroup_smul_smul]
  have h_mul : phiInvToBdR 0 (k.frobE (m + 1 + j)).val * μ (φ ^ (m + 1) • y) ∈ hodgeFil 0 := by
    rwa [h_factor, ← valueAt_zero, map_smulₛₗ, valueAt_zero] at hy
  exact (mul_mem_hodgeFil_iff_of_not_frobE_dvd h_not_dvd 1).1 (by rwa [zpow_one])

/-- Frobenius shifts exponents. If `x` has exponents `c` at `i.stepBack l`, then `φ ^ l • x` has the
following exponents at `i`: `0` at levels `a < l`, and `c (a - l)` at levels `a ≥ l`. -/
lemma phi_pow_smul_mem_withOrders (hx : x ∈ L.withOrders (i.stepBack l) c) :
    φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 c) := by
  obtain ⟨⟨hx_loc, hx_letter⟩, hx_value⟩ := hx
  refine ⟨⟨span_kisinLoc.le <| mapsTo_span (f := semilinearAct (φ ^ l))
    (fun _ ↦ phi_pow_smul_mem_kisinLoc) (span_kisinLoc.ge hx_loc),
    phi_pow_smul_mem_letterPart_iff.2 hx_letter⟩, fun a u hu μ hμ ↦ ?_⟩
  -- The value of φ^l x at level a is μ(φ^{l-a} x).
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, l = a + m + 1 ∨ a = l + m := ⟨max (l - a - 1) (a - l), by lia⟩
  · -- The value is μ(φ^{m+1} x), and the exponent is 0.
    simpa [valueAt, pow_add, mul_smul, Nat.lt_succ_iff] using
      apply_phi_pow_succ_smul_mem_hodgeFil_zero hμ.1 hx_loc m
  · -- The value is that of x at level m.
    rw [show i.stepBack (l + m) = (i.stepBack l).stepBack m by simp [pow_add]] at hu hμ
    simpa [valueAt, pow_add, mul_smul] using hx_value m u hu μ hμ

/-! ### The standard exponents -/

/-- Let `x` have the standard exponents `stdOrders l` at the letter `i`. Let `l ≤ a` and let `r` lie
in `A_inf`. If `r φ^a(E) x` lies in `L.ainfLattice`, the `A_inf`-span of `1 ⊗ L`, so does `r x`.
Here `E = k.E` is the distinguished element of the chart and `k.frobE a = φ^a(E)`. -/
lemma smul_mem_ainfLattice_of_frobE_smul_mem (hx : x ∈ L.withOrders i (stdOrders l))
    (hla : l ≤ a) {r : Ainf} (hr : r • (k.frobE a).val • x ∈ L.ainfLattice) :
    r • x ∈ L.ainfLattice := by
  -- Show that φ^a(E) divides every coordinate `coord s` of r φ^a(E) x in a basis `e` of `L`.
  let e := finBasis ℤ_[p] (Rep.of (overZp L.ρ))
  let ι : Type := Fin (finrank ℤ_[p] (Rep.of (overZp L.ρ)))
  have h_mem {z : L.Ambient} :
      z ∈ L.ainfLattice ↔ ∃ coord : ι → Ainf, ∑ s, coord s • DiagTensor.mk 1 (e s) = z := by
    simp [ainfLattice_eq_span_basis, mem_span_range_iff_exists_fun, e, ι]
  obtain ⟨coord, h_coord⟩ := h_mem.1 (by rwa [smul_comm] at hr)
  -- `μ s` extends the s-th coordinate functional of the basis.
  have h_extend (s : ι) : ∃ μ : L.Functional, ∀ t, μ (DiagTensor.mk 1 t) =
      algebraMap ℤ_[p] BdR (e.coord s t) := L.exists_functional_extend (Algebra.linearMap _ _ ∘ₗ _)
  choose μ hμ using h_extend
  have hx_frac : (φ ^ a)⁻¹ • x ∈ L.fracSpan :=
    smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan (withOrders_le_kisinLocAinf hx))
  -- In a Hodge basis, a term of jump κ is a coefficient of order ≥ κ times a value of order ≥ -κ.
  have h_int (s : ι) : valueAt a (μ s) x ∈ hodgeFil 0 := by
    refine apply_mem_hodgeFil_of_forall_formsOfType (i := i.stepBack a) hx_frac fun κ ν hν D hD _ ↦
      ?_
    have h_coeff : D (μ s) ∈ hodgeFil (0 + κ) :=
      hD (μ s) 0 fun t ↦ by rw [hμ]; exact algebraMap_mem_hodgeFil_zero
    have h_val : ν ((φ ^ a)⁻¹ • x) ∈ hodgeFil (-κ) := valueAt_mem_of_hodgeFil_le _ hx hν
      fun v _ hv ↦ hodgeFil_anti (by simpa [stdOrders, hla.not_gt] using hv)
    simpa using mul_mem_hodgeFil h_coeff h_val
  -- So φ^{-a}(`coord s`) is φ^{-a}(φ^a(E) r) times an integral element; it lies in `hodgeFil 1`,
  -- which means divisibility by φ^a(E).
  have h_dvd (s : ι) : ∃ w : Ainf, coord s = (k.frobE a).val * w := by
    have h_eq : phiInvToBdR a (coord s) = phiInvToBdR a (k.frobE a * r) * valueAt a (μ s) x := by
      simpa [valueAt, hμ, smul_smul, Finsupp.single_apply] using
        congrArg (valueAt a (μ s)) h_coord
    have hE : phiInvToBdR a (k.frobE a * r) ∈ hodgeFil 1 :=
      phiInvToBdR_mem_hodgeFil_one_iff.2 ⟨r, rfl⟩
    exact phiInvToBdR_mem_hodgeFil_one_iff.1 (by simpa [h_eq] using mul_mem_hodgeFil hE (h_int s))
  choose w hw using h_dvd
  -- cancel φ^a(E) in `h_coord`
  exact h_mem.2 ⟨w, by simpa [hw, mul_smul, ← Finset.smul_sum] using h_coord⟩

/-- Let `x` have the standard exponents `stdOrders l` at the letter `i`, a unit of the field with
`p ^ k.f` elements. Then some power of `φ^l(τ)` multiplies `x` into `L.ainfLattice`, the
`A_inf`-span of `1 ⊗ L`. Here `τ = [ε^(1/p)] - 1`. -/
lemma mem_saturateBy_powers_of_mem_withOrders (hx : x ∈ L.withOrders i (stdOrders l)) :
    x ∈ saturateBy (Submonoid.powers (φ ^ l • tau)) L.ainfLattice := by
  -- Induct on the number of factors φ^a(E) that bring x into `L.kisinAinf`.
  have hx_loc : x ∈ L.kisinLocAinf := withOrders_le_kisinLocAinf hx
  revert hx
  refine saturateBy_induction hx_loc ?_ fun a y ih hy ↦ ?_
  · -- No factor: τⁿ x lies in `L.ainfLattice`, and τ divides φ^l(τ).
    rintro x ⟨⟨r, ⟨n, rfl⟩, hn⟩, -⟩ -
    refine mem_saturateBy_of_smul (pow_dvd_pow_of_dvd ?_ n) ⟨n, rfl⟩ (mem_saturateBy_of_mem hn)
    simp [phi_pow_smul, tau, sub_one_dvd_pow_sub_one]
  · -- One more factor: by induction, some power r of φ^l(τ) has r φ^a(E) y in `L.ainfLattice`.
    obtain ⟨r, hr, hry⟩ := ih (smul_mem _ _ hy)
    obtain h_lt | h_ge := lt_or_ge a l
    · -- For a < l, φ^a(E) divides φ^l(τ).
      exact mem_saturateBy_of_smul (frobE_dvd_phi_pow_tau h_lt) (by simp) ⟨r, hr, hry⟩
    · exact ⟨r, hr, smul_mem_ainfLattice_of_frobE_smul_mem hy h_ge hry⟩

/-- An element `x` has the standard exponents `stdOrders l` at the letter `i` if and only if it lies
in `L.letterPart i`, where `ζ` acts by the Teichmüller lift of `i`, and in `L.frobKisinAinf l`, the
image under `φ ^ l` of `L.kisinAinf`. -/
lemma mem_withOrders_stdOrders_iff :
    x ∈ L.withOrders i (stdOrders l) ↔ x ∈ L.frobKisinAinf l ∧ x ∈ L.letterPart i := by
  -- Write the element as φ^l x. The right side then says that x lies in `L.kisinAinf` and in the
  -- letter l steps before i.
  obtain ⟨x, rfl⟩ : ∃ x' : L.Ambient, φ ^ l • x' = x := MulAction.surjective (φ ^ l) x
  suffices φ ^ l • x ∈ L.withOrders i (stdOrders l) ↔
      x ∈ L.kisinAinf ∧ x ∈ L.letterPart (i.stepBack l) by
    simpa [frobKisinAinf, phi_pow_smul_mem_letterPart_iff]
  refine ⟨fun hx ↦ ⟨⟨?_, fun n μ hμ ↦ ?_⟩, ?_⟩, fun ⟨hx_kisin, hx_letter⟩ ↦ ?_⟩
  · -- Forward, the denominator: apply φ^{-l} to φ^l(τ)ⁿ φ^l x ∈ `L.ainfLattice`.
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_saturateBy_powers_of_mem_withOrders hx
    have h_tau : (tau : Ainf) ^ n • x ∈ L.ainfLattice := by
      simpa [frobGroup_smul_smul] using smul_mem_ainfLattice (φ ^ l)⁻¹ hn
    exact ⟨tau ^ n, ⟨n, rfl⟩, h_tau⟩
  · -- Forward, integrality of the values: φ^{n+1} φ^l x has orders 0 at level l. In a Hodge basis
    -- the coefficients of the invariant form μ are fixed by Γ', hence integral, so μ(φ^{n+1} x) is
    -- integral.
    let i' : k.Letter := (k.letterFrob ^ (n + 1)) i
    let z : L.Ambient := φ ^ (n + 1) • φ ^ l • x
    have h_shift : z ∈ L.withOrders i' (shiftedOrders (n + 1) 0 (stdOrders l)) :=
      phi_pow_smul_mem_withOrders (by simpa [i'] using hx)
    have h_int : valueAt l μ z ∈ hodgeFil 0 := by
      refine apply_mem_hodgeFil_of_forall_formsOfType (i := i'.stepBack l)
        (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan (withOrders_le_kisinLocAinf h_shift)))
        fun κ ν hν D _ hD ↦ ?_
      have h_coeff : D μ ∈ hodgeFil 0 := (mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed fun g ↦
        hD μ μ g fun t ↦ hμ t g).1
      have h_exp : ∀ v ∈ L.jumpSet (i'.stepBack l), v ≤ κ →
          hodgeFil (shiftedOrders (n + 1) 0 (stdOrders l) l v) ≤ hodgeFil 0 := by
        grind [hodgeFil_anti.imp]
      have h_value : ν ((φ ^ l)⁻¹ • z) ∈ hodgeFil 0 := valueAt_mem_of_hodgeFil_le _ h_shift hν h_exp
      simpa using mul_mem_hodgeFil h_coeff h_value
    simpa [z, valueAt, smul_smul, pow_mul_comm] using h_int
  · -- Forward, the letter.
    exact phi_pow_smul_mem_letterPart_iff.1 (withOrders_le_letterPart hx)
  · -- Conversely, x has exponents -u: τⁿ x lies in `L.ainfLattice`, and τ is prime to every φ^a(E).
    suffices hx : x ∈ L.withOrders (i.stepBack l) fun (_ : ℕ) (u : ℤ) ↦ -u by
      -- the exponents `-u` shifted by `l` levels are `stdOrders l` by definition
      change φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 fun (_ : ℕ) (u : ℤ) ↦ -u)
      exact phi_pow_smul_mem_withOrders hx
    refine ⟨⟨mem_saturateBy_of_mem hx_kisin, hx_letter⟩, fun a u _ μ hμ ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ : x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice := hx_kisin.1
    have hτ : ¬(k.frobE a : Ainf) ∣ tau := fun h_dvd ↦ not_frobE_dvd_zTau a (h_dvd.mul_right _)
    refine (mul_mem_hodgeFil_iff_of_not_frobE_dvd hτ n).1 ?_
    simpa using valueAt_mem_hodgeFil_of_mem_ainfLattice hμ hn (smul_mem _ _ hx_letter)

/-- An element `x` lies in `L.stdOrdersPart l i`, that is, in `L.kisinLoc` with the standard
exponents `stdOrders l` at the letter `i`, if and only if it lies in the letter `i` and in
`L.frobKisinAinf l`, the image of `L.kisinAinf` under `φ ^ l`, and all forms take values in the
field `valueField 0` on it. -/
lemma mem_stdOrdersPart_iff :
    x ∈ L.stdOrdersPart l i ↔
      x ∈ L.valueFieldPoints (L.frobKisinAinf l) ∧ x ∈ L.letterPart i := by
  refine ⟨fun ⟨⟨_, h_value⟩, h_std⟩ ↦ ?_, fun ⟨⟨h_frob, h_value⟩, h_letter⟩ ↦ ?_⟩
  · obtain ⟨h_frob, h_letter⟩ := mem_withOrders_stdOrders_iff.1 h_std
    exact ⟨⟨h_frob, h_value⟩, h_letter⟩
  · have h_std := mem_withOrders_stdOrders_iff.2 ⟨h_frob, h_letter⟩
    exact ⟨⟨withOrders_le_kisinLocAinf h_std, h_value⟩, h_std⟩

/-- Multiply `x` by the product of the powers `k.frobEUnit b ^ r b` over `b ∈ s`. The result lies in
`L.withOrders i` with orders `stdOrders l a u`, raised by `r a` at each level `a ∈ s`, if and only
if `x` lies in `L.letterPart i` and in `L.frobKisinAinf l`, the image of `L.kisinAinf` under
`φ ^ l`. -/
lemma prod_frobEUnit_zpow_smul_mem_withOrders_stdOrders_add_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈
        L.withOrders i (fun (a : ℕ) (u : ℤ) ↦ stdOrders l a u + if a ∈ s then r a else 0) ↔
      x ∈ L.frobKisinAinf l ∧ x ∈ L.letterPart i := by
  rw [prod_frobEUnit_zpow_smul_mem_withOrders_add_iff, mem_withOrders_stdOrders_iff]

/-- Let `F = ∏_{b ∈ s} p_b ^ r b` be a product of integer powers of the units `p_b = φ^b E`
(`k.frobEUnit b`), and put `r a = 0` for `a ∉ s`. Then `F • x` lies in `L.kisinLoc`, the Kisin
module with all `p_a` inverted, and has at the letter `i` the exponents `r a` at the levels `a < l`
and `r a - u` at the levels `a ≥ l`, if and only if `x` lies in `L.letterPart i` (where `ζ` acts by
the Teichmüller lift of `i`) and in the `k.S`-span of the image of the Kisin module `L.kisinModule`
under `φ ^ l`. To have exponents `c` at `i` means to lie in `L.kisinLocAinf` and `L.letterPart i`
and to be sent by `μ ∘ φ^(-a)` into `t^(c a u) B_dR⁺` for every level `a`, every `u` in
`L.jumpSet (i.stepBack a)` and every form `μ` of type `u` at `i.stepBack a`. -/
lemma prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff (s : Finset ℕ) (r : ℕ → ℤ) :
    (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.kisinLoc ∧
        (∏ b ∈ s, k.frobEUnit b ^ r b) • x ∈ L.withOrders i
          (fun (a : ℕ) (u : ℤ) ↦ stdOrders l a u + if a ∈ s then r a else 0) ↔
      x ∈ span k.S ((fun y : L.Ambient ↦ φ ^ l • y) '' (L.kisinModule : Set L.Ambient)) ∧
        x ∈ L.letterPart i := by
  rw [prod_frobEUnit_zpow_smul_mem_kisinLoc_iff, prod_frobEUnit_zpow_smul_mem_withOrders_add_iff,
    ← valueFieldPoints_frobKisinAinf_eq_span, ← mem_stdOrdersPart_iff, mem_inf,
    restrictScalars_mem]

/-- The projection to the letter `i` of an element of `L.frobKisinAinf l` has the standard
exponents `stdOrders l` at `i`. -/
lemma letterProj_mem_withOrders (hx : x ∈ L.frobKisinAinf l) :
    L.letterProj i x ∈ L.withOrders i (stdOrders l) := by
  -- `letterProj i x` is a multiple of a sum of powers of `letterOp i` applied to `x`, and ζ
  -- preserves `frobKisinAinf l`
  have h_iter (n : ℕ) : L.mulZeta.wittMap^[n] x ∈ L.frobKisinAinf l :=
    MapsTo.iterate (fun _ ↦ mulZeta.wittMap_mem_frobKisinAinf) n hx
  refine mem_withOrders_stdOrders_iff.2 ⟨?_, letterProj_mem_letterPart⟩
  simp [letterProj, letterOp, smul_pow, End.pow_apply, sum_mem, smul_of_tower_mem,
    smul_of_tower_mem _ _ (h_iter _)]

/-- Let `x` lie in `L.frobKisinAinf l`, and let all forms take values in the subfield
`valueField 0` of `B_dR` on `x` (this is membership in `L.valueFieldPoints _`). Then the projection
of `x` to the letter `i` lies in `L.stdOrdersPart l i`: it lies in `L.kisinLoc` and has the
standard exponents `stdOrders l` at `i`. -/
lemma letterProj_mem_stdOrdersPart (hx : x ∈ L.valueFieldPoints (L.frobKisinAinf l)) :
    L.letterProj i x ∈ L.stdOrdersPart l i := by
  obtain ⟨hx_mem, hx_value⟩ := hx
  have h_std : L.letterProj i x ∈ L.withOrders i (stdOrders l) :=
    letterProj_mem_withOrders hx_mem
  exact ⟨⟨withOrders_le_kisinLocAinf h_std,
    fun μ hμ ↦ hx_value _ (comp_letterProj_mem_forms hμ)⟩, h_std⟩

/-- If all members of the finite sets `L.jumpSet i`, which contain the Hodge–Tate jumps of `L` at
the letters `i`, are at most `n`, then `E ^ n` carries `L.kisinAinf` into `L.frobKisinAinf 1`. -/
lemma frobEUnit_pow_smul_mem_frobKisinAinf_one {n : ℕ}
    (h_bound : ∀ (i : Letter) (u : ℤ), u ∈ L.jumpSet i → u ≤ n) (hx : x ∈ L.kisinAinf) :
    k.frobEUnit 0 ^ (n : ℤ) • x ∈ L.frobKisinAinf 1 := by
  -- Split `x` into its letter parts. On each, multiplication by `E ^ n` raises the exponent at
  -- `E = k.frobE 0` on the lines of jump `u` from `-u` to `n - u`, which is at least `0`, the
  -- value of `stdOrders 1` there; at the other `k.frobE a` the exponents stay as they are.
  rw [← L.sum_letterProj x, Finset.smul_sum]
  refine sum_mem fun i _ ↦ ?_
  have h_raised : k.frobEUnit 0 ^ (n : ℤ) • L.letterProj i x ∈ withOrders i (stdOrders 1) := by
    have h_std : L.letterProj i x ∈ withOrders i (stdOrders 0) :=
      letterProj_mem_withOrders (by rwa [frobKisinAinf_zero])
    refine frobEUnit_zpow_smul_mem_withOrders 0 (n : ℤ) h_std fun a u hu ↦ ?_
    rcases a with _ | a
    · simpa [stdOrders] using h_bound _ u hu
    · simp [stdOrders]
  exact (mem_withOrders_stdOrders_iff.1 h_raised).1

end StandardExponents

/-! ### Exponents add -/

/-- Let `b : A × L → C` be an equivariant bilinear map of lattices, `y` any element of `W(C^♭) ⊗ A`,
and `x` an element of `W(C^♭) ⊗ L` that a non-zero element of `A_inf` multiplies into the span of
`1 ⊗ L`. A form is an `A_inf`-linear functional to `B_dR` that is `Γ'`-equivariant on the lattice;
it has type `κ` at the letter `j` if it sends the projection of the lattice to `j` into
`t^(-κ) B_dR⁺`. Let `η` be a form on `C`, `n` an integer and `m` in `FrobGroup Γ = ℤ × Γ`. Then
`η (m • b(y, x))` lies in `hodgeFil n = tⁿ B_dR⁺` if the products `σ (m • y) * ν (m • x)` do, for
every integer `κ`, every form `ν` on `L` of type `κ` at `j`, and every form `σ` on `A` that has type
`u - κ` at `j` in case `η` has type `u` at `j`. -/
lemma apply_smul_wittPairing_mem_hodgeFil {n : ℤ} {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hb : IsEquivariantPairing b) {η : C.Functional}
    (hη : η ∈ C.forms) (hx : x ∈ L.fracSpan) (m : FrobGroup Γ) (j : k.Letter) (u : ℤ)
    (h_terms : ∀ κ : ℤ, ∀ ν ∈ L.formsOfType j κ, ∀ σ ∈ A.forms,
      (η ∈ C.formsOfType j u → σ ∈ A.formsOfType j (u - κ)) →
      σ (m • y) * ν (m • x) ∈ hodgeFil n) :
    η (m • wittPairing b y x) ∈ hodgeFil n := by
  -- Expand the second variable in a Hodge basis of `L`; a coefficient map `D` of the expansion
  -- gives the form `σ = D ∘ β` on `A`, where `β y x = η (b(y, x))`.
  have h_smul : wittPairing b (m • y) (m • x) = m • wittPairing b y x :=
    baseChangePairing_map _ (hb (FrobGroup.snd m)) y x (smul_mul' m)
  rw [← h_smul]
  let β : A.Ambient →ₗ[Ainf] L.Functional :=
    ((wittPairing b).restrictScalars₁₂ Ainf Ainf).compr₂ η
  refine apply_mem_hodgeFil_of_forall_formsOfType (i := j) (μ := β (m • y)) (smul_mem_fracSpan m hx)
    ?_
  intro κ ν hν D (h_fil : ShiftsHodgeFil D κ) (h_inv : RespectsGaloisAction D)
  let σ : A.Functional := D.restrictScalars Ainf ∘ₗ β
  have hσ : σ ∈ A.forms := by
    intro t g
    -- `b` and `η` are equivariant, so `β (1 ⊗ g t) (1 ⊗ g t') = g • β (1 ⊗ t) (1 ⊗ t')`
    have hβ (t' : L.Carrier) : β (.mk 1 (A.ρ g t)) (.mk 1 (L.ρ g t')) =
        toGp g.val • β (.mk 1 t) (.mk 1 t') := by
      simpa [β, hb g t t'] using hη (b t t') g
    exact h_inv (β (.mk 1 t)) (β (.mk 1 (A.ρ g t))) g hβ
  have hσ_type (hu : η ∈ C.formsOfType j u) : σ ∈ A.formsOfType j (u - κ) := by
    refine ⟨hσ, fun t ↦ ?_⟩
    -- `β (e_j (1 ⊗ t)) (1 ⊗ t') = η (e_j (1 ⊗ b (t, t')))`, and `η` has type `u`
    have hβ (t' : Rep.of (overZp L.ρ)) :
        β (A.letterProj j (.mk 1 t)) (.mk 1 t') ∈ hodgeFil (-u) := by
      simpa [β, wittPairing_letterProj_left] using hu.2 (b t t')
    exact hodgeFil_anti (by omega) (h_fil (β (A.letterProj j (.mk 1 t))) (-u) hβ)
  exact h_terms κ ν hν σ hσ hσ_type

/-- The extension `wittPairing b` of a bilinear map `b` of lattices maps
`A.ainfLattice × L.ainfLattice` into `C.ainfLattice`. -/
lemma wittPairing_mem_ainfLattice {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hy : y ∈ A.ainfLattice) (hx : x ∈ L.ainfLattice) :
    wittPairing b y x ∈ C.ainfLattice :=
  LinearMap.BilinMap.apply_apply_mem_of_mem_span C.ainfLattice _ _
    ((wittPairing b).restrictScalars₁₂ Ainf Ainf) (by simp [mk_one_mem_ainfLattice]) y x hy hx

/-- The extension of an equivariant bilinear map `b` of lattices maps `A.kisinAinf × L.kisinAinf`
into `C.kisinAinf`. -/
lemma wittPairing_mem_kisinAinf {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient}
    (hb : IsEquivariantPairing b) (hy : y ∈ A.kisinAinf) (hx : x ∈ L.kisinAinf) :
    wittPairing b y x ∈ C.kisinAinf := by
  have hx_frac : x ∈ L.fracSpan := kisinAinf_le_fracSpan hx
  obtain ⟨hy_sat, hy_int⟩ := hy
  obtain ⟨hx_sat, hx_int⟩ := hx
  have h_sat : wittPairing b y x ∈ saturateBy (Submonoid.powers tau) C.ainfLattice :=
    wittPairing_mem_saturateBy hy_sat hx_sat wittPairing_mem_ainfLattice
  refine ⟨h_sat, fun n μ hμ ↦ ?_⟩
  show μ (φ ^ (n + 1) • wittPairing b y x) ∈ hodgeFil 0
  -- Products of values of forms are integral; letter and type play no role, any choice will do.
  refine apply_smul_wittPairing_mem_hodgeFil hb hμ hx_frac (φ ^ (n + 1))
    (Classical.arbitrary Letter) 0 fun κ ν hν σ hσ _ ↦ ?_
  simpa using mul_mem_hodgeFil (hy_int n σ hσ) (hx_int n ν hν.1)

/-- Let `b : A × L → C` be an `O`-bilinear equivariant map of crystalline lattices and
`wittPairing b` its `W(C^♭)`-bilinear extension. An element `x` of `L.kisinLocAinf` in the
eigenspace of the letter `i` has exponents `c` if `μ (φ^(-a) x) ∈ t^(c a u) B_dR⁺` for all levels
`a` and all forms `μ` of a type `u ∈ L.jumpSet j` at `j = i.stepBack a`, the letter whose `p^a`-th
power is `i`. If `y`, `x` have exponents `c'`, `c` at `i`, then `wittPairing b y x` has exponents
`c''` at `i`, provided `c'' a v ≤ c a u' + c' a u` for all `a` and all `u ∈ A.jumpSet j`,
`u' ∈ L.jumpSet j`, `v ∈ C.jumpSet j` with `u + u' ≤ v`. -/
lemma wittPairing_mem_withOrders {i : k.Letter} {c : ℕ → ℤ → ℤ} {x : L.Ambient}
    {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier} {y : A.Ambient} (hb : IsEquivariantPairing b)
    {c' c'' : ℕ → ℤ → ℤ} (hy : y ∈ A.withOrders i c') (hx : x ∈ L.withOrders i c)
    (h_exps : ∀ a : ℕ, ∀ u ∈ A.jumpSet (i.stepBack a), ∀ u' ∈ L.jumpSet (i.stepBack a),
      ∀ v ∈ C.jumpSet (i.stepBack a), u + u' ≤ v → c'' a v ≤ c a u' + c' a u) :
    wittPairing b y x ∈ C.withOrders i c'' := by
  have h_loc : wittPairing b y x ∈ C.kisinLocAinf :=
    wittPairing_mem_saturateBy (withOrders_le_kisinLocAinf hy) (withOrders_le_kisinLocAinf hx)
      (wittPairing_mem_kisinAinf hb)
  have h_letter : wittPairing b y x ∈ C.letterPart i := by
    rw [mem_letterPart_iff_letterProj, ← wittPairing_letterProj_left,
      mem_letterPart_iff_letterProj.1 (withOrders_le_letterPart hy)]
  refine ⟨⟨h_loc, h_letter⟩, fun a u hu μ hμ ↦ ?_⟩
  -- It suffices to bound products of values of forms whose types add up to `u`.
  refine apply_smul_wittPairing_mem_hodgeFil hb hμ.1
    (kisinLocAinf_le_fracSpan (withOrders_le_kisinLocAinf hx)) (φ ^ a)⁻¹
    (i.stepBack a) u fun κ ν (hν : ν ∈ L.formsOfType (i.stepBack a) κ) σ _ hσ_of ↦ ?_
  have hσ : σ ∈ A.formsOfType (i.stepBack a) (u - κ) := hσ_of hμ
  change valueAt a σ y * valueAt a ν x ∈ hodgeFil (c'' a u)
  -- `valueAt_mem_of_hodgeFil_le` replaces the first factor by any `z` of order `c' a w` with
  -- `w ≤ u - κ`, then the second by any `z'` of order `c a v` with `v ≤ κ`.
  have h_right (w : ℤ) (hw : w ∈ A.jumpSet (i.stepBack a)) (hw_le : w ≤ u - κ) (z : BdR)
      (hz : z ∈ hodgeFil (c' a w)) : z * valueAt a ν x ∈ hodgeFil (c'' a u) := by
    refine valueAt_mem_of_hodgeFil_le ((hodgeFil (c'' a u)).comap (.mulLeft BdRPlus z)) hx hν
      fun v hv hv_le z' hz' ↦ ?_
    have h_exp : c'' a u ≤ c a v + c' a w := h_exps a w hw v hv u hu (by omega)
    exact hodgeFil_anti (by omega) (mul_mem_hodgeFil hz hz')
  exact valueAt_mem_of_hodgeFil_le
    ((hodgeFil (c'' a u)).comap (.mulRight BdRPlus (valueAt a ν x))) hy hσ h_right

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

section OneStepGain

open Period Submodule FrobGroup Module Finset IsDiscreteValuationRing Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

/-- The system of exponents obtained from `o` by raising the single value `o a u` by 1. -/
@[grind]
def raiseOrder (o : ℕ → ℤ → ℤ) (a : ℕ) (u : ℤ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a ∧ v = u then 1 else 0

/-- The system of exponents obtained from `o` by raising all values `o a v` at level `a` by 1. -/
@[grind]
def raiseOrdersAt (o : ℕ → ℤ → ℤ) (a : ℕ) (b : ℕ) (v : ℤ) : ℤ :=
  o b v + if b = a then 1 else 0

omit [GroupOverGp p] in
/-- Let `t` be an `N × r` matrix over `B_dR⁺`. There are `d ≤ r` rows `s i` such that, modulo the
kernel of `θ : B_dR⁺ → ℂ_p`, every row of `t` is an `A_inf`-combination of the rows `s i`. -/
lemma exists_thetaBdR_sub_sum_smul_eq_zero {N r : ℕ} (t : Fin N → Fin r → BdRPlus) :
    ∃ d ≤ r, ∃ (s : Fin d → Fin N) (A : Fin N → Fin d → Ainf),
      ∀ (j : Fin N) (m : Fin r), thetaBdR (t j m - ∑ i : Fin d, A j i • t (s i) m) = 0 := by
  -- Auerbach's lemma for the column space `U` of the matrix `θ(t)`: a basis `z` with integral
  -- entries, whose coordinates are the entries at the rows `s i`
  let U : Submodule ℂ_[p] (Fin N → ℂ_[p]) := (Matrix.of fun j m ↦ thetaBdR (t j m)).toLin'.range
  let d : ℕ := finrank ℂ_[p] U
  let entry (j : Fin N) : Dual ℂ_[p] U := .proj j ∘ₗ U.subtype
  obtain ⟨s, z, h_coord, h_int⟩ : ∃ (s : Fin d → Fin N) (z : Basis (Fin d) ℂ_[p] U),
      (∀ i, z.coord i = entry (s i)) ∧ ∀ (j : Fin N) (i : Fin d), ‖(z i).val j‖ ≤ 1 :=
    exists_auerbach (finBasis ℂ_[p] U) entry (fun _ hv ↦ Subtype.ext (funext hv)) (RingHom.id ℂ_[p])
      fun _ ↦ continuous_of_discreteTopology
  have h_lift (j : Fin N) (i : Fin d) : ∃ a : Ainf, (theta a : ℂ_[p]) = (z i).val j :=
    (theta_surjective ⟨(z i).val j, by simpa using h_int j i⟩).imp fun a ha ↦ by rw [ha]
  choose A hA using h_lift
  have h_rank : finrank ℂ_[p] U ≤ r := by grw [LinearMap.finrank_range_le, finrank_fin_fun]
  refine ⟨d, h_rank, s, A, fun j m ↦ ?_⟩
  -- expand column `m` in the basis `z` and read the entry in row `j`
  let col : U := ⟨fun i ↦ thetaBdR (t i m), Pi.single m 1, by ext; simp⟩
  have h_expand : col.val j = (∑ i, z.repr col i • z i : U).val j := by rw [z.sum_repr]
  simpa [smul_def', ← z.coord_apply, mul_comm, h_coord, entry, hA, sub_eq_zero, col] using h_expand

/-- Let `o` be a system of exponents. Let `i = l.stepBack b` and assume `o b u < o b v` for all
`v < u` in `L.jumpSet i`. Among points `x j` with exponents `o` at `l` there are `d` points
`x (s m)`, with `d` at most the multiplicity `L.jumpMultiplicity i u` of the jump `u` at `i`. Every
`x j` is an `A_inf`-combination of them modulo an element with exponents `raiseOrder o b u`. -/
lemma exists_sub_sum_smul_mem_withOrders_raiseOrder (o : ℕ → ℤ → ℤ) {u : ℤ} {b N : ℕ} {l : k.Letter}
    (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v) (x : Fin N → L.Ambient)
    (hx : ∀ j : Fin N, x j ∈ L.withOrders l o) :
    ∃ d ≤ L.jumpMultiplicity (l.stepBack b) u, ∃ (s : Fin d → Fin N) (A : Fin N → Fin d → Ainf),
      ∀ j : Fin N, x j - ∑ m : Fin d, A j m • x (s m) ∈
        L.withOrders l (raiseOrder o b u) := by
  -- Modulo type `u - 1` the forms of type `u` are spanned by forms `ν m`. The leading terms of
  -- their values at all `x j` are integral combinations of those at a few points `x (s m)`.
  obtain ⟨r, hr, ν, h_red⟩ := exists_span_formsOfType_mod_pred (L := L) (l.stepBack b) u
  have h_jump_le : ∀ v ∈ L.jumpSet (l.stepBack b), v ≤ u → hodgeFil (o b v) ≤ hodgeFil (o b u) := by
    grind [hodgeFil_anti.imp]
  have h_lead (j : Fin N) (m : Fin r) :
      ∃ t : BdRPlus, algebraMap BdRPlus BdR t * (tUnit ^ o b u).val = valueAt b (ν m).val (x j) :=
    mem_hodgeFil.1 (valueAt_mem_of_hodgeFil_le _ (hx j) (ν m).property h_jump_le)
  choose t ht using h_lead
  obtain ⟨d, hd, s, A, (h_theta : ∀ j m, thetaBdR (t j m - ∑ i, A j i • t (s i) m) = 0)⟩ :=
    exists_thetaBdR_sub_sum_smul_eq_zero t
  refine ⟨d, hd.trans hr, s, fun j m ↦ φ ^ b • A j m, fun j ↦ ?_⟩
  let x' : L.Ambient := x j - ∑ m : Fin d, (φ ^ b • A j m) • x (s m)
  have hx' : x' ∈ L.withOrders l o := sub_mem (hx j) (sum_smul_mem _ _ fun m _ ↦ hx (s m))
  refine mem_withOrders_of_mem_hodgeFil hx' fun a v _ h_lt μ hμ ↦ ?_
  obtain ⟨rfl, rfl⟩ : b = a ∧ u = v := by simpa [raiseOrder, eq_comm] using h_lt.ne
  rw [show raiseOrder o b u b u = 1 + o b u by simp [raiseOrder, add_comm]]
  -- the leading terms of the `ν m` cancel on `x'`
  have h_coeff (a : Ainf) (y : BdR) : phiInvToBdR b (φ ^ b • a) * y = a • y := by
    simp [phiInvToBdR, Algebra.smul_def]
  have h_gen (m : Fin r) : valueAt b (ν m).val x' ∈ hodgeFil (1 + o b u) := by
    have h_eq : valueAt b (ν m).val x' = algebraMap BdRPlus BdR
        (t j m - ∑ i : Fin d, A j i • t (s i) m) * (tUnit ^ o b u).val := by
      simp [x', ← ht, algebraMap.smul, sub_mul, sum_mul, h_coeff, -Units.val_zpow_eq_zpow_val]
    rw [h_eq]
    exact mul_mem_hodgeFil (algebraMap_mem_hodgeFil_one_iff.2 (h_theta j m)) (subset_span rfl)
  -- forms of type `u - 1` have larger exponents, so the `ν m` suffice
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin r → PadicAlgCl p,
      μ - ∑ m : Fin r, κ m • (ν m).val ∈ L.formsOfType (l.stepBack b) (u - 1) := h_red μ hμ
  have h_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v ≤ u - 1 →
      hodgeFil (o b v) ≤ hodgeFil (1 + o b u) := by
    grind [hodgeFil_anti.imp]
  have h_rest : valueAt b μ x' - ∑ m : Fin r, κ m • valueAt b (ν m).val x' ∈
      hodgeFil (1 + o b u) := by
    simpa [valueAt] using valueAt_mem_of_hodgeFil_le _ hx' hκ h_lower
  have h_sum : ∑ m : Fin r, κ m • valueAt b (ν m).val x' ∈ hodgeFil (1 + o b u) :=
    sum_mem fun m _ ↦ smul_of_tower_mem _ (κ m) (h_gen m)
  exact (sub_mem_iff_left _ h_sum).1 h_rest

/-- Let `WittFq k.f = W(𝔽_q)`, `q = p ^ k.f`, be the ring of constants of the chart `k`; it has rank
`k.f` over `ℤ_p`. For `d ≤ n`, any `k.f * n + 1` vectors in `W(𝔽_q)^d` satisfy a `ℤ_p`-linear
relation in which one coefficient is `1`. -/
lemma exists_eq_one_and_sum_smul_eq_zero {d n : ℕ} (hd : d ≤ n)
    (w : Fin (k.f * n + 1) → Fin d → WittFq k.f) :
    ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),
      c j₀ = 1 ∧ ∀ m : Fin d, ∑ j : Fin (k.f * n + 1), c j • w j m = 0 := by
  have h_dep : ¬LinearIndependent ℤ_[p] w := fun h_indep ↦ by
    have h_card : k.f * n + 1 ≤ d * k.f := by
      simpa [finrank_wittFq, finrank_pi_fintype] using h_indep.fintype_card_le_finrank
    nlinarith
  obtain ⟨a, h_rel, j₁, hj₁⟩ := Fintype.not_linearIndependent_iff.1 h_dep
  -- divide the relation by its coefficient `a j₀` of least valuation
  obtain ⟨j₀, h_dvd⟩ : ∃ j₀, ∀ j, ∃ c : ℤ_[p], a j = a j₀ * c := by
    simpa [addVal_le_iff_dvd, dvd_def] using Finite.exists_min (addVal ℤ_[p] ∘ a)
  choose c hc using h_dvd
  have ha₀ : a j₀ ≠ 0 := fun h_zero ↦ hj₁ (by rw [hc j₁, h_zero, zero_mul])
  refine ⟨c, j₀, by simpa [ha₀] using hc j₀, fun m ↦ ?_⟩
  have h_smul : a j₀ • ∑ j, c j • w j m = 0 := by
    simpa [smul_sum, ← mul_smul, ← hc] using congrFun h_rel m
  simpa [ha₀] using h_smul

/-- If the Kummer chart `k` is unramified (`h_unram`), every `r` in `k.S` is congruent modulo `k.E`
to a constant: there are `w` in `WittFq k.f` and `y` in `k.S` with `r - w • 1 = k.E * y`. -/
lemma exists_sub_smul_one_eq_E_mul (h_unram : k.IsUnramified) (r : k.S) :
    ∃ (w : WittFq k.f) (y : k.S), r - w • 1 = k.E * y := by
  obtain ⟨-, h_e, -⟩ := h_unram
  obtain ⟨w, y, hy⟩ : ∃ w : Fin 1 → WittFq k.f, k.frobE 0 ∣ r - ∑ i, w i • k.z ^ i.val :=
    k.exists_dvd_sub_sum_z_pow 0 (by simp [h_e]) r
  exact ⟨w 0, y, by simpa [Chart.frobE] using hy⟩

/-- Let `L` be a lattice over an unramified Kummer chart `k` with constants `W(𝔽_q)`, `q = p ^ k.f`.
Let `i = l.stepBack b` have at most `n` Hodge–Tate jumps equal to `u`, counted with multiplicity,
and let `o b u < o b v` for all `v < u` in `L.jumpSet i`, the finite set that contains the jumps at
`i`. Among `k.f * n + 1` points of `L.kisinLoc` (the Kisin module with all `φ^a E` inverted) with
exponents `o` at `l`, some combination over `ℤ_p` with one coefficient equal to `1` is the sum of
two points of `L.kisinLoc`: one with all exponents `o 0 v` at level `0` raised by one
(`raiseOrdersAt o 0`), and one with `o b u` raised by one (`raiseOrder o b u`). -/
lemma exists_sum_smul_mem_locKisinPart_sup (o : ℕ → ℤ → ℤ) (h_unram : k.IsUnramified) {u : ℤ}
    {n : ℕ} (b : ℕ) (l : k.Letter) (hn : L.jumpMultiplicity (l.stepBack b) u ≤ n)
    (h_lt_lower : ∀ v ∈ L.jumpSet (l.stepBack b), v < u → o b u < o b v)
    (x : Fin (k.f * n + 1) → L.kisinLoc)
    (hx : ∀ j : Fin (k.f * n + 1), (x j : L.Ambient) ∈ L.withOrders l o) :
    ∃ (c : Fin (k.f * n + 1) → ℤ_[p]) (j₀ : Fin (k.f * n + 1)),
      -- (a) the combination is primitive: one coefficient is `1`
      c j₀ = 1 ∧
      -- (b) it gains a step, partly on all lines at level `0`, partly on line `u` at level `b`
      ∑ j : Fin (k.f * n + 1), c j • x j ∈
        locKisinPart (L.withOrders l (raiseOrdersAt o 0)) ⊔
          locKisinPart (L.withOrders l (raiseOrder o b u)) := by
  -- Up to a raised exponent, each `x j` is a combination of `d ≤ n` points `x (s m)`. Modulo `E`
  -- the coefficients lie in `WittFq k.f`, of rank `f` over `ℤ_p`, so the `f n + 1` coefficient
  -- vectors satisfy a relation, which gives `c`.
  obtain ⟨d, hd, s, A, (h_up : ∀ j : Fin (k.f * n + 1),
      (x j : L.Ambient) - ∑ m : Fin d, A j m • (x (s m) : L.Ambient) ∈
        L.withOrders l (raiseOrder o b u))⟩ :=
    exists_sub_sum_smul_mem_withOrders_raiseOrder o h_lt_lower (fun j ↦ x j) hx
  -- division of the coefficients by `E`, with remainders `w j m`
  have h_rem (j : Fin (k.f * n + 1)) (m : Fin d) :
      ∃ (w : WittFq k.f) (y : k.S), k.coord₀ (A j m) - w • 1 = k.E * y :=
    exists_sub_smul_one_eq_E_mul h_unram (k.coord₀ (A j m))
  choose w y hw using h_rem
  obtain ⟨c, j₀, hc_one, (hc_rel : ∀ m : Fin d, ∑ j, c j • w j m = 0)⟩ :=
    exists_eq_one_and_sum_smul_eq_zero (hd.trans hn) w
  refine ⟨c, j₀, hc_one, ?_⟩
  have h_comb (a : Fin d → Ainf) : ∑ m, a m • (x (s m) : L.Ambient) ∈ L.withOrders l o :=
    sum_smul_mem _ a fun m _ ↦ hx (s m)
  let point (j : Fin (k.f * n + 1)) : L.kisinLocAinf :=
    ⟨x j, withOrders_le_kisinLocAinf (hx j)⟩
  let comb (a : Fin d → Ainf) : L.kisinLocAinf :=
    ⟨∑ m, a m • x (s m), withOrders_le_kisinLocAinf (h_comb a)⟩
  have h_point (j : Fin (k.f * n + 1)) : coordRetract (point j) = x j := by
    ext; simp [point, coordRetract_of_mem_kisinLoc]
  have h_ret (a : Fin d → Ainf) : coordRetract (comb a) = ∑ m, k.coord₀ (a m) • x (s m) :=
    Subtype.ext (by simpa using coordRetract_sum (fun m ↦ (x (s m)).property) rfl)
  -- `x j` is `E • ∑ m, y j m • x (s m)`, plus the image under `coordRetract` of the element of
  -- `h_up`, plus `∑ m, w j m • x (s m)`; the last terms cancel in the combination by `hc_rel`
  have h_term (j : Fin (k.f * n + 1)) :
      k.E • ∑ m, y j m • x (s m) + coordRetract (point j - comb (A j)) =
        x j - ∑ m, (w j m • (1 : k.S)) • x (s m) := by
    simp only [map_sub, h_point, h_ret, smul_sum, smul_smul, ← hw, sub_smul, sum_sub_distrib]
    abel
  have h_cancel : ∑ j, c j • ∑ m, (w j m • (1 : k.S)) • x (s m) = 0 := by
    calc
      _ = ∑ m, ((∑ j, c j • w j m) • (1 : k.S)) • x (s m) := by
        simp only [smul_sum, sum_smul, ← smul_assoc]
        exact sum_comm
      _ = 0 := by simp [hc_rel]
  have h_sum : ∑ j, c j • x j =
      ∑ j, c j • (k.E • ∑ m, y j m • x (s m) + coordRetract (point j - comb (A j))) := by
    simp only [h_term, smul_sub, sum_sub_distrib, h_cancel, sub_zero]
  rw [h_sum]
  refine sum_smul_mem _ c fun j _ ↦
    add_mem_sup ?_ (coordRetract_mem_withOrders (point j - comb (A j)) (h_up j))
  -- multiplication by `E` raises all exponents at level `0`
  have h_E : k.frobEUnit 0 ^ (1 : ℤ) • ∑ m, (y j m : Ainf) • (x (s m) : L.Ambient) ∈
      L.withOrders l (raiseOrdersAt o 0) :=
    frobEUnit_zpow_smul_mem_withOrders 0 1 (h_comb _) fun a v _ ↦ by simp [raiseOrdersAt, eq_comm]
  simpa [smul_eq_val_smul, Chart.frobE] using h_E

end OneStepGain

end New.Lift.KummerChart.JumpLattice

end

end GrhPort4
