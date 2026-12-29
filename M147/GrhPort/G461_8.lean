module

public import GrhPort.G454_6
public import Lib.General.Algebra.IntegralPowerSeries
public import New.Congruences.Lifting.FewLowJumps
public import GrhPort.G010_9
public import GrhPort.G395_9
public import GrhPort.G404_7
public import GrhPort.G418_11
public import GrhPort.G441_8
public import GrhPort.G411_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- New.Congruences.Lifting.TameCharts
section GrhPort0

/-!
# Tame Kummer charts and the power of p that kills cokernels of Kisin modules

A tame chart `New.Lift.TameChart` is a Kummer chart `New.Lift.KummerChart`, with coordinate `z` and
exponent `e`, together with an element `s` of inertia. The power `s ^ k` multiplies `z` by `ξ ^ k`,
for some `ξ` in Λ = W(𝔽_{p^f}) that is a primitive e-th root of unity modulo `p`. The degree of a
polynomial that kills the operator induced by `s` bounds the power of `p` that kills the cokernel of
the map of Kisin modules attached to an extension of a trivial lattice `C` by a lattice `Y`. The
file also shows that, if Γ maps onto G_p, tame charts exist for each ramification index e dividing
p^f − 1, when p does not divide f.

## Main definitions and results

* `New.Lift.TameChart.exists_z_smul_eq_sum_tameGen`: if a polynomial `q` over `ℤ_p` kills the
  operator β induced by `s`, then `q(s)` maps the Kisin module into `z` times
  `New.Lift.KummerChart.JumpLattice.kisinAinf`.
* `New.Lift.TameChart.killsCokernel_of_isKilledBy`: if `Y` is potentially crystalline and a monic
  `q` kills β on `Y`, then `p ^ κ` kills the cokernel, that is, multiplies the constants of `C` into
  the image, as soon as `m (deg q + 1) ≤ κ`, `e ≤ p ^ m` and `p` is large against `κ` and the jumps.
* `New.Lift.exists_tameChart`: tame charts exist.

Notions from other files:
* `New.Lift.WittFq`: The ring Λ = W(𝔽_{p^f}) of constants, 𝔽_{p^f} taken inside the tilt O^♭.
* `New.Period.linearFrob`: For s in inertia, `linearFrob ρ s 0` is the B-linear operator β on B ⊗ T
  (B = `Bmax`) that acts as s on the vectors fixed by the elements of Γ near 1.
* `New.Lift.KummerChart.Letter`: A letter is a unit i of 𝔽_{p^f}. The coefficient ring O carries an
  element ζ with ζ^{p^f−1} = 1, and the letter-i part of W(C^♭) ⊗ L is where ζ acts as [i].

## Relation to the literature

See `New.Congruences.Lifting.CupOrthogonalityBounds` for related work.
-/

namespace New.Lift

/-!
## Tame charts and the power of p killing the cokernel of Kisin modules

Idea of the proof of `New.Lift.TameChart.killsCokernel_of_isKilledBy`: start from a power `z ^ ν`,
`ν < e`, in the ideal of multipliers and lower the exponent one step at a time.
-/

section TameKiller

open KummerChart JumpLattice Period WittVector Submodule FrobGroup Module Finset Polynomial
  LinearMap PairingSide algebraMap

/-- A tame Kummer chart for `Γ → G_p`. A Kummer chart gives constants `Λ = W(𝔽_{p^f})`, a
coordinate `z = chart.z ∈ A_inf`, an exponent `e` and a subgroup `Γ'` of `Γ` that fixes `Λ` and
`θ(z)`. A tame chart has `Γ'` normal and `p ∤ e`, an element `ϖ ∈ ℚ̄_p` fixed by `Γ'` with
`ϖ ^ e = p`, and an element `s ∈ Γ` with image in inertia (`IsWeilPair (toGp s) 0`) whose powers fix
`Λ` pointwise in `A_inf` (`FixesLambda`), such that `s ^ k` multiplies `z` by `ξ ^ k`. Here `ξ ∈ Λ`
is, modulo `p`, a primitive `e`-th root of unity. -/
class TameChart {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p)) extends
    KummerChart Γ where
  /-- The element ξ of Λ = W(𝔽_{p^f}) by which the tame generator multiplies z. -/
  tameMultiplier : WittFq f
  /-- The tame generator s, an element of Γ. -/
  tameGen : Γ
  /-- Modulo p, ξ is a primitive e-th root of unity, e the exponent of the chart. -/
  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) e
  /-- s^k z = ξ^k z. -/
  tameGen_pow_smul_z (k : ℕ) : toGp (tameGen ^ k) • chart.z.val = ↑(tameMultiplier ^ k) * chart.z
  /-- s lies in inertia. -/
  isWeilPair_tameGen : IsWeilPair (toGp tameGen) 0
  /-- Every power of s fixes Λ. -/
  fixesLambda_tameGen_pow (k : ℕ) : FixesLambda f (toGp (tameGen ^ k))
  /-- An element ϖ, an e-th root of p. -/
  ϖ : PadicAlgCl p
  /-- Every element of Γ' fixes ϖ. -/
  apply_varpi (g : subgroup) : toGp g.val ϖ = ϖ
  /-- ϖ^e = p. -/
  varpi_pow_eq : ϖ ^ e = p
  /-- p does not divide e. -/
  tame : ¬p ∣ e
  /-- Γ' is normal in Γ. -/
  [normal : subgroup.Normal]

namespace TameChart

open scoped TensorProduct

/-- Let `Γ` be a group with a map to `G_p = Gal(ℚ̄_p/ℚ_p)` of open image, and let `d` be a tame
chart for it. In particular, `d` gives a normal subgroup `Γ'` of `Γ` of index prime to `p`. Let `O`
be a finite free `ℤ_p`-algebra and `L` a finite free `O`-module with an action of `Γ` whose
restriction to `Γ'` is crystalline. Let `μ : W(C^♭) ⊗ L → B_dR` be a crystalline form: it is
`A_inf`-linear, `Γ'`-equivariant on `1 ⊗ L`, and its values on `1 ⊗ L` come from a `ℤ_p`-linear map
`L → Bmax`. Then its conjugate `x ↦ g⁻¹ μ(g x)` by `g ∈ Γ` is a crystalline form. -/
lemma conjForm_mem_crysForms {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {d : TameChart Γ}
    {O : d.Coeffs} {L : d.JumpLattice O}
    {μ : L.Functional} (hμ : μ ∈ L.crysForms) (g : Γ) : _root_.New.Lift.KummerChart.JumpLattice.conjForm μ g ∈ L.crysForms := by
  obtain ⟨h_equiv, l, hl⟩ : μ ∈ L.forms ∧ ∃ l : L.Carrier →ₗ[ℤ_[p]] Bmax,
      ∀ t : L.Carrier, μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t) := hμ
  have h_normal : ∀ h ∈ d.subgroup, g * h * g⁻¹ ∈ d.subgroup := fun h hh ↦ d.normal.conj_mem h hh g
  -- The values of the conjugate form on `1 ⊗ L` come from the conjugate `t ↦ g⁻¹ l(g t)` of `l`.
  let l' : L.Carrier →ₗ[ℤ_[p]] Bmax :=
    DistribSMul.toLinearMap ℤ_[p] Bmax (toGp g)⁻¹ ∘ₗ l ∘ₗ overZp L.ρ g
  have hl' (t : L.Carrier) : _root_.New.Lift.KummerChart.JumpLattice.conjForm μ g (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l' t) := by
    simp [l', hl]
  exact ⟨conjForm_mem_forms h_normal h_equiv, l', hl'⟩

/-- Let `d` be a tame chart for a group `Γ → G_p`, with subgroup `Γ'` and inertia element
`s = d.tameGen`. Let `O` be a finite free `ℤ_p`-algebra and `L` a finite free `O`-module with an
action of `Γ` that is crystalline over `Γ'`.
* `β = linearFrob L.ρ s 0` is the `Bmax`-linear operator on `Bmax ⊗ L` that acts as `s` on the
  vectors fixed by the elements of `Γ` near `1`, and `q = ∑ q_k X ^ k` is a polynomial over `ℤ_p`
  with `q(β) = 0`.
* `μ : W(C^♭) ⊗ L → B_dR` is a crystalline form: it is `A_inf`-linear, `Γ'`-equivariant on `1 ⊗ L`,
  and its values on `1 ⊗ L` come from a `ℤ_p`-linear map `L → Bmax`.
* `x` lies in `L.kisinAinf`: it lies in `A_inf[1/τ] ⊗ L`, `τ = [ε^{1/p}] - 1`, and every
  `A_inf`-linear map to `B_dR` that is `Γ'`-equivariant on `1 ⊗ L` sends `φ ^ n x` into `B_dR⁺` for
  all `n ≥ 1`, with `φ` the Frobenius.

Then `∑ q_k • μ_k x = 0`, where `μ_k = _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (s ^ k)` is the conjugate `y ↦ s⁻ᵏ μ(sᵏ y)`. -/
lemma sum_coeff_smul_conjForm_apply_eq_zero {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {μ : L.Functional} (hμ_crys : μ ∈ L.crysForms)
    {x : L.Ambient} (hx_mem : x ∈ L.kisinAinf) :
    ∑ k ∈ range (q.natDegree + 1), q.coeff k • _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k) x = 0 := by
  -- The conjugates of `μ` define linear forms `ℓ g` on `Bmax ⊗ L` with `ℓ 1 ∘ β ^ k = ℓ (s ^ k)`,
  -- so `q(β) = 0` gives a relation among the `ℓ (s ^ k)`, which is carried back to the `μ_k`.
  obtain ⟨hμ_equiv, l, hl⟩ : μ ∈ L.forms ∧ ∃ l : L.Carrier →ₗ[ℤ_[p]] Bmax,
      ∀ t : L.Carrier, μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t) := hμ_crys
  have h_crys : IsPotentiallyCrystalline L.ρ := L.inClass.isPotentiallyCrystalline
  let ℓ (g : Γ) : Bmax ⊗[ℤ_[p]] L.Carrier →ₗ[Bmax] Bmax :=
    (DistribSMul.toLinearMap ℤ_[p] Bmax (toGp g)⁻¹ ∘ₗ l ∘ₗ overZp L.ρ g).liftBaseChange Bmax
  have hℓ_tmul (g : Γ) (t : L.Carrier) :
      algebraMap Bmax BdR (ℓ g (1 ⊗ₜ t)) = _root_.New.Lift.KummerChart.JumpLattice.conjForm μ g (DiagTensor.mk 1 t) := by
    simp [ℓ, hl]
  have hℓ_act (g g' : Γ) (y : Bmax ⊗[ℤ_[p]] L.Carrier) :
      ℓ g' (tensorAction Bmax (toGp g) (L.ρ g) y) = toGp g • ℓ (g' * g) y := by
    induction y with
    | tmul b t => simp [ℓ, tensorAction, mul_smul]
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
  have hℓ_coset (u : Γ) (g : d.subgroup) : ℓ (u * g) = ℓ u := by
    ext t
    have h_equiv : _root_.New.Lift.KummerChart.JumpLattice.conjForm μ u (DiagTensor.mk 1 (L.ρ g t)) =
        toGp g.val • _root_.New.Lift.KummerChart.JumpLattice.conjForm μ u (DiagTensor.mk 1 t) :=
      conjForm_mem_forms (fun h hh ↦ d.normal.conj_mem h hh u) hμ_equiv t g
    simpa [ℓ, hl, mul_smul, inv_smul_eq_iff, -map_pow] using h_equiv
  -- The relation is tested on the vectors `y` fixed near `1`, which span.
  have hℓ_rel : ∑ k ∈ range (q.natDegree + 1), q.coeff k • ℓ (d.tameGen ^ k) = 0 := by
    refine ext_on h_crys fun y hy ↦ ?_
    have h_fixed (u : Γ) : ∀ᶠ g in nearOne Γ, toGp g • ℓ u y = ℓ u y := by
      -- It suffices to consider `g ∈ Γ'`, since `Γ'` contains the elements near `1`.
      refine Filter.Eventually.mp hy (d.nearOne_le fun g hg ↦ ?_)
      calc toGp g.val • ℓ u y
          = ℓ u (tensorAction Bmax (toGp g.val) (L.ρ g) y) := by rw [hℓ_act, hℓ_coset]
        _ = ℓ u y := congrArg (ℓ u) hg
    -- `ℓ (s ^ k) y` is fixed near `1`, hence by the inertia element `s ^ k`.
    have h_beta (k : ℕ) : ℓ 1 (linearFrob L.ρ (d.tameGen ^ k) 0 y) = ℓ (d.tameGen ^ k) y := by
      have hs : IsWeilPair (toGp (d.tameGen ^ k)) 0 := d.isWeilPair_tameGen.pow k
      have h_frob : linearFrob L.ρ (d.tameGen ^ k) 0 y =
          tensorAction Bmax (toGp (d.tameGen ^ k)) (L.ρ (d.tameGen ^ k)) y :=
        linearFrob_apply h_crys hs hy
      calc ℓ 1 (linearFrob L.ρ (d.tameGen ^ k) 0 y)
          = toGp (d.tameGen ^ k) • ℓ (d.tameGen ^ k) y := by rw [h_frob, hℓ_act, one_mul]
        _ = ℓ (d.tameGen ^ k) y := hs.smul_eq_of_fixed_nearOne (h_fixed (d.tameGen ^ k))
    have h_eval : ℓ 1 (aeval (linearFrob L.ρ d.tameGen 0) q y) = 0 := by simp [hq_kills]
    simpa [h_beta, ← linearFrob_pow h_crys d.isWeilPair_tameGen, aeval_eq_sum_range] using h_eval
  -- Forms that agree on `1 ⊗ L` agree on `kisinAinf`.
  have h_values :
      basisValues (∑ k ∈ range (q.natDegree + 1), q.coeff k • _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k)) =
        basisValues 0 := by
    ext i
    have h_rel (t : L.Carrier) : algebraMap Bmax BdR
        ((∑ k ∈ range (q.natDegree + 1), q.coeff k • ℓ (d.tameGen ^ k)) (1 ⊗ₜ t)) = 0 := by
      simp [hℓ_rel]
    simpa [basisValues, algebraMap.smul, hℓ_tmul] using h_rel _
  simpa using apply_eq_of_mem_fracSpan _ 0 h_values (kisinAinf_le_fracSpan hx_mem)

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)` with a tame chart `d`: this gives an element
`z = d.z` of `A_inf`, a subgroup `Γ'` of `Γ`, and an element `s = d.tameGen` with image in inertia
that multiplies `z` by a constant. Let `L` be a finite free module over a finite free `ℤ_p`-algebra,
with an action of `Γ` that is crystalline over `Γ'`. Let `q` over `ℤ_p` kill the operator
`β = linearFrob L.ρ s 0` that `s` induces on `Bmax ⊗ L`.

The `A_inf`-module `L.kisinAinf` consists of the `y` in `A_inf[1/τ] ⊗ L`, `τ = [ε^{1/p}] - 1`, such
that every `Γ'`-equivariant form sends `φ ^ n y` into `B_dR⁺` for all `n ≥ 1`, with `φ` the
Frobenius. Such a `y` is in `L.kisinModule` if, moreover, these forms take at `y` values in the
subfield `valueField 0` of `B_dR`, which the chart generates over the field fixed by `Γ'`.

Then, for `x` in `L.kisinModule`, `∑ q_k • s ^ k • x` is `z` times an element of `L.kisinAinf`. -/
lemma exists_z_smul_eq_sum_tameGen {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {d : TameChart Γ}
    {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf,
      d.z.val • y =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • FrobGroup.inr (d.tameGen ^ k) • x := by
  -- Write `μ_k` for the conjugate by `s ^ k` of a crystalline form `μ`. As `∑ q_k • μ_k x = 0`, the
  -- value of `μ` on the sum is `∑ q_k • (s ^ k - 1) (μ_k x)`, and `s ^ k - 1` produces a factor `z`
  -- once the denominators, powers of `E`, are cleared.
  have hx_ainf : x ∈ L.kisinAinf := hx.1
  obtain ⟨-, n, h_denominators⟩ := mem_kisinModule_iff_crysForms.mp hx
  set w : L.Ambient := ∑ k ∈ range (q.natDegree + 1), q.coeff k • inr (d.tameGen ^ k) • x with hw
  have hw_mem : w ∈ L.kisinAinf := sum_mem fun k _ ↦ smul_of_tower_mem _ (q.coeff k) <|
    smul_mem_kisinAinf (fun h hh ↦ d.normal.conj_mem h hh _) hx_ainf
  rw [← mem_smul_pointwise_iff_exists]
  refine mem_smul_kisinAinf_of_crysForms d.z_dvd_of_dvd_E_pow_mul hw_mem (n := 2 * n)
    fun μ hμ ↦ ?_
  have h_term (k : ℕ) :
      d.E.val ^ (2 * n) •
          (toGp (d.tameGen ^ k) • _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k) x - _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k) x) ∈
        BPlus ∙ algebraMap Ainf BdR d.z.val :=
    pow_smul_gal_sub_mem_span_of_dvd (d.z_dvd_sub (d.fixesLambda_tameGen_pow k))
      (h_denominators _ (conjForm_mem_crysForms hμ _))
  have h_value :
      μ w = ∑ k ∈ range (q.natDegree + 1), q.coeff k •
        (toGp (d.tameGen ^ k) • _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k) x - _root_.New.Lift.KummerChart.JumpLattice.conjForm μ (d.tameGen ^ k) x) := by
    simp only [smul_sub, sum_sub_distrib,
      sum_coeff_smul_conjForm_apply_eq_zero hq_kills hμ hx_ainf]
    simp [hw]
  simpa only [h_value, smul_sum, smul_comm (d.E.val ^ (2 * n))] using
    sum_mem fun k _ ↦ smul_of_tower_mem _ (q.coeff k) (h_term k)

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`, `d` a tame chart for it, with tame generator `s`,
and `O` a finite free `ℤ_p`-algebra. A pairing side `S` consists of two lattices `Y` and `C` over
`O` with actions of `Γ` and an `O`-linear map from `C` to the crystalline cocycles of `Y`. It gives
the extension `Ỹ = S.extensionLattice` of `C`, with trivial action, by `Y`.

The hypothesis `IsKilledBy` says that `Y` is potentially crystalline and that `q`, a polynomial over
`ℤ_p` read over `O`, kills the operator `β` induced by `s` on `Bmax ⊗ Y`. Then `q * (X - 1)` kills
the operator `β` on `Bmax ⊗ Ỹ`. -/
lemma aeval_linearFrob_extensionLattice_eq_zero {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O))) :
    aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) (q * (X - 1)) = 0 := by
  -- `β - 1` maps into `Bmax ⊗ Y`, as `β = 1` on the trivial quotient; and there `q(β) = 0`.
  obtain ⟨hY_crys, hq_zero⟩ := hY_killed
  have h_crys : IsPotentiallyCrystalline S.extensionLattice.ρ :=
    S.extensionLattice.inClass.isPotentiallyCrystalline
  set β : End Bmax (Bmax ⊗[ℤ_[p]] S.extensionLattice.Carrier) :=
    linearFrob S.extensionLattice.ρ d.tameGen 0
  let ι : S.Carrier →ₗ[ℤ_[p]] S.extensionLattice.Carrier :=
    LinearMap.inl ℤ_[p] S.Carrier S.paramLattice
  let π : S.extensionLattice.Carrier →ₗ[ℤ_[p]] S.trivialLattice.Carrier :=
    LinearMap.snd ℤ_[p] S.Carrier S.paramLattice
  refine LinearMap.ext fun y ↦ ?_
  have h_triv : linearFrob S.trivialLattice.ρ d.tameGen 0 = 1 := by
    simp [IsCrystalline.linearFrob_eq_one, isAdmissible_of_cyclotomicGp_zpow 0, isWeilPair_tameGen]
  have h_quot : π.baseChange Bmax (β y - y) = 0 := by
    simp [baseChange_linearFrob h_crys d.isWeilPair_tameGen
      S.trivialLattice.inClass.isPotentiallyCrystalline π (by simp [π, extensionRep]), h_triv, β]
  obtain ⟨x, hx⟩ : ∃ x : Bmax ⊗[ℤ_[p]] S.Carrier, ι.baseChange Bmax x = β y - y :=
    (lTensor_exact Bmax .inl_snd snd_surjective _).1 h_quot
  -- The inclusion of `Y` commutes with `β`, hence with its powers.
  have h_comm : Function.Semiconj (ι.baseChange Bmax) (linearFrob S.ρ d.tameGen 0) β :=
    baseChange_linearFrob hY_crys d.isWeilPair_tameGen h_crys ι (by simp [ι, extensionRep])
  have hqY : aeval (linearFrob S.ρ d.tameGen 0) q = 0 := by
    simpa [eval₂_map, coeffEnd, aeval_def] using hq_zero
  calc aeval β (q * (X - 1)) y
      = aeval β q (ι.baseChange Bmax x) := by simp [hx]
    _ = ι.baseChange Bmax (aeval (linearFrob S.ρ d.tameGen 0) q x) := by
      simp [aeval_eq_sum_range, End.pow_apply, h_comm.iterate_right _ x]
    _ = 0 := by simp [hqY]

/-- A tame chart `d` has an exponent `e`, prime to `p`, and an element `ξ = d.tameMultiplier` of
`Λ = W(𝔽_{p^f})` whose residue in `𝔽_{p^f}`, its `constantCoeff`, is a primitive `e`-th root of
unity. So, for a monic polynomial `Q` over `ℤ_p` and `ν ≤ e`, at most `deg Q` of the `k < ν` make
the residue of `Q(ξ ^ k) ∈ Λ` zero. -/
lemma count_constantCoeff_aeval_tameMultiplier_pow_le {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {Q : ℤ_[p][X]}
    (hQ : Q.Monic) {ν : ℕ} (hν : ν ≤ d.e)
    [DecidablePred fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0] :
    ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0) ≤ Q.natDegree := by
  classical
  let red : ℤ_[p] →+* flatFq d.f := constantCoeff.comp (algebraMap ℤ_[p] (WittFq d.f))
  let bad : Finset ℕ := {k ∈ range ν | constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0}
  have h_roots : ∀ k ∈ bad, d.tameMultiplier.coeff 0 ^ k ∈ (Q.map red).roots := by
    simp +contextual [bad, red, aeval_def, hom_eval₂, eval_map, map_monic_ne_zero hQ,
      ← WittVector.constantCoeff_apply]
  have h_inj : Set.InjOn (fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) bad :=
    d.isPrimitiveRoot_tameMultiplier.injOn_pow.mono
      (coe_subset.2 ((filter_subset _ _).trans (range_mono hν)))
  calc ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0)
      = #(bad.image fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) := by
        rw [Nat.count_eq_card_filter_range, card_image_of_injOn h_inj]
    _ ≤ (Q.map red).natDegree := card_le_degree_of_subset_roots (forall_mem_image.2 h_roots)
    _ ≤ Q.natDegree := natDegree_map_le

/-- Let `d` be a tame chart. It gives a coordinate `z = d.z ∈ A_inf` and a tame generator `s`, an
element of inertia that multiplies `z` by the constant
`ξ = d.tameMultiplier ∈ W(𝔽_{p^f}) = WittFq d.f`. Let `Ỹ` be the extension of `C` by `Y` given by
the pairing side `S`, and let `Q` over `ℤ_p`, with `Q(1) = 0`, kill the operator induced by `s` on
`Bmax ⊗ Ỹ`.

The ideal `S.liftIdeal r 0 i` of `A_inf` is generated by the natural number `r` and by the elements
that multiply the letter-`i` part of `A_inf ⊗ C` into the image of the letter-`i` part of
`S.extensionLattice.kisinAinf`, the Kisin module of `Ỹ` over `A_inf`: this consists of the elements
of `A_inf[1/τ] ⊗ Ỹ`, `τ = [ε^{1/p}] - 1`, whose images by all positive powers of Frobenius are sent
into `B_dR⁺` by the equivariant forms.

If `p ^ t * z ^ (k + 1)` lies in this ideal, then so does `Q(ξ ^ (k + 1)) * p ^ t * z ^ k`. -/
lemma aeval_tameMultiplier_pow_mul_mem_liftIdeal {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {Q : ℤ_[p][X]} {S : d.PairingSide O}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0) (hQ_one : Q.eval 1 = 0)
    {r t k : ℕ} {i : d.Letter} (h_mem : p ^ t * d.z.val ^ (k + 1) ∈ S.liftIdeal r 0 i) :
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) ∈
      S.liftIdeal r 0 i := by
  -- Lift `(p ^ t * z ^ (k + 1) - r * u) * c` to the extension, apply `Q(s)` and divide by `z`.
  obtain ⟨u, hu⟩ : ∃ u : d.S, ∀ y ∈ S.trivialLattice.stdOrdersPart 0 i,
      ∃ x ∈ S.extensionLattice.stdOrdersPart 0 i,
        S.projTrivial.wittMap x = (p ^ t * d.z ^ (k + 1) - r • u).val • y :=
    S.exists_lift_of_mem_liftIdeal h_mem
  -- Write `u = w + z * v` with `w ∈ Λ`; then `s ^ j` sends `u` to `w + ξ ^ j * z * s ^ j v`.
  obtain ⟨w, v, rfl⟩ := d.exists_eq_const_add_z_mul u
  let ξ : Ainf := algebraMap (WittFq d.f) Ainf d.tameMultiplier
  let w' : Ainf := algebraMap (WittFq d.f) Ainf w
  -- `a j` is the image of the multiplier under `s ^ j`, and `Q(s)` sends the multiplier to `z * b`.
  let v' (j : ℕ) : Ainf := toGp (d.tameGen ^ j) • v.val * ξ ^ j
  let a (j : ℕ) : Ainf := p ^ t * (ξ ^ j * d.z) ^ (k + 1) - r • (w' + d.z * v' j)
  let b : Ainf :=
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) -
      r • ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j
  -- The terms in `w` cancel because `Q(1) = 0`.
  have h_sum : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • a j = d.z * b := by
    have h_coeff : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j = 0 := by
      simpa [eval_eq_sum_range] using hQ_one
    calc ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • a j
        = ∑ j ∈ range (Q.natDegree + 1), (d.z * (Q.coeff j • (ξ ^ (k + 1)) ^ j * (p ^ t * d.z ^ k) -
            r • Q.coeff j • v' j) - Q.coeff j • r • w') := by
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [a, Algebra.smul_def]
          ring
      _ = d.z * b := by
          simp [b, ξ, ← mul_sum, ← sum_smul, h_coeff, aeval_eq_sum_range, sum_mul, smul_sum,
            algebraMap.smul, -nsmul_eq_mul]
  refine mem_liftIdeal_iff.2 ⟨∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j, fun c ↦ ?_⟩
  obtain ⟨x, ⟨hx_loc, hx_exp⟩, hx_proj⟩ := hu _ (constantAt_mem_stdOrdersPart c)
  have hx : x ∈ S.extensionLattice.kisinModule :=
    ⟨frobKisinAinf_zero.le (mem_withOrders_stdOrders_iff.1 hx_exp).1, hx_loc.2⟩
  -- `z • y` is the image of `x` under `Q(s)`.
  obtain ⟨y, hy, hzy⟩ := exists_z_smul_eq_sum_tameGen hQ_kills hx
  -- `s ^ j` fixes the constant `c` and `w`, and multiplies `z` by `ξ ^ j`.
  have h_act (j : ℕ) :
      S.trivialLattice.letterProj i (S.projTrivial.wittMap (FrobGroup.inr (d.tameGen ^ j) • x)) =
        a j • S.constantAt i c := by
    have h_fix : FrobGroup.inr (d.tameGen ^ j) • S.constantAt i c = S.constantAt i c := by
      simp [constantAt, smul_letterProj (m := inr _) (d.fixesLambda_tameGen_pow j _), -map_pow]
    have hz : toGp (d.tameGen ^ j) • d.z.val = ξ ^ j * d.z := by
      simpa [ξ, -map_pow, ← map_pow (algebraMap (WittFq d.f) Ainf)] using
        d.tameGen_pow_smul_z j
    have h_scalar : toGp (d.tameGen ^ j) •
        (p ^ t * d.z ^ (k + 1) - r • (algebraMap (WittFq d.f) d.S w + d.z * v)).val = a j := by
      simp [a, v', w', -map_pow, hz, fixesLambda_tameGen_pow, smul_sub, mul_assoc, mul_comm,
        mul_left_comm]
    have h_letter : S.trivialLattice.letterProj i (S.constantAt i c) = S.constantAt i c :=
      mem_letterPart_iff_letterProj.1 letterProj_mem_letterPart
    simp [hx_proj, frobGroup_smul_smul, h_fix, ← h_scalar, h_letter, -map_pow]
  refine ⟨S.extensionLattice.letterProj i y, letterProj_mem_withOrders (frobKisinAinf_zero.ge hy),
    ?_⟩
  -- Cancel `z`, which is a unit of `W(C^♭)`.
  suffices h : d.z.val • S.projTrivial.wittMap (S.extensionLattice.letterProj i y) =
      d.z.val • b • S.constantAt i c from
    (isUnit_algebraMap_wittCFlat_of_not_p_dvd d.not_p_dvd_z).smul_left_cancel.1
      (by simpa [b] using h)
  calc d.z.val • S.projTrivial.wittMap (S.extensionLattice.letterProj i y)
      = S.trivialLattice.letterProj i (S.projTrivial.wittMap (d.z.val • y)) := by simp
    _ = (∑ j ∈ range (Q.natDegree + 1), Q.coeff j • a j) • S.constantAt i c := by
      simp only [hzy, map_sum, LinearMap.map_smul_of_tower, h_act, sum_smul, smul_assoc]
    _ = d.z.val • b • S.constantAt i c := by simp [h_sum, mul_smul]

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`. Let `d` be a tame chart for it: a coordinate
`z ∈ A_inf` of exponent `e` prime to `p`, with an element `s` of inertia that multiplies `z` by a
constant `ξ`, a primitive `e`-th root of unity modulo `p`. Let `O` be a finite free `ℤ_p`-algebra
with its element `O.ζ`, `ζ ^ (p ^ f - 1) = 1`. Let `S` be a pairing side over `O`: lattices `Y`, `C`
with a map from `C` to the crystalline cocycles of `Y`, hence an extension `Ỹ` of the trivial
lattice `C` by `Y`. For a letter `i ∈ 𝔽_{p^f}ˣ`, the finite set `S.jumpSet i` holds the jumps of the
Hodge filtration of `Y` at the embeddings of `O` that send `O.ζ` to the Teichmüller lift of `i`.

Suppose that all these jumps are `≤ n`, that `Y` is potentially crystalline and that a monic `q`
over `ℤ_p` kills the operator induced by `s` on `Bmax ⊗ Y`; the last two conditions are
`IsKilledBy`, whose `0` is the power of Frobenius composed with `s`. If `e ≤ p ^ m`,
`m (deg q + 1) ≤ κ` and `n + κ + 2 < p`, then `S.KillsCokernel i κ 0`: multiplication by
`p ^ κ * E ^ 0 = p ^ κ`, `E` the generator of `ker θ`, kills the cokernel at `i`. -/
lemma killsCokernel_of_isKilledBy {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {n m : ℕ} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O)))
    (h_jumps : ∀ i : d.Letter, ∀ u ∈ S.jumpSet i, u ≤ n) (hq_monic : q.Monic)
    (he_le : d.e ≤ p ^ m) {κ : ℕ} {i : d.Letter} (h_small : n + κ + 2 < p)
    (h_cost : m * (q.natDegree + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by
  classical
  -- Start from `z ^ ν`, `ν < e`, in the ideal of modulus `p ^ (κ + 1)` and lower the exponent
  -- one step at a time. With `Q = q * (X - 1)`, the step from `k` is free if
  -- `Q(tameMultiplier ^ k)` is a unit and costs a factor `p ^ m` if not; at most `deg Q` steps are
  -- costly.
  obtain ⟨ν, hzν, hν_le⟩ : ∃ ν : ℕ, (∀ i : Letter, d.z.val ^ ν ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) ∧
      (p - 1) * ν ≤ d.e * (n + κ) :=
    exists_z_pow_mem_liftIdeal h_jumps κ
  have hν : ν < d.e := by nlinarith [NeZero.pos d.e, (by omega : n + κ < p - 1)]
  let Q : ℤ_[p][X] := q * (X - Polynomial.C 1)
  have hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0 := by
    simpa only [Q, C_1] using aeval_linearFrob_extensionLattice_eq_zero hY_killed
  let bad (k : ℕ) : Prop := constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0
  have h_count : m * (ν + 1).count bad ≤ κ := by
    have h_deg : (ν + 1).count bad ≤ Q.natDegree :=
      count_constantCoeff_aeval_tameMultiplier_pow_le (hq_monic.mul (monic_X_sub_C 1)) hν
    grw [h_deg, natDegree_mul_le, natDegree_X_sub_C, h_cost]
  suffices descent : ∀ k < d.e, ∀ t : ℕ, m * (k + 1).count bad + t ≤ κ →
      p ^ t * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i → S.KillsCokernel i κ 0 from
    descent ν hν 0 h_count (by simpa using hzν i)
  intro k hk t ht h_ideal
  induction k generalizing t with
  | zero =>
    -- As `t ≤ κ`, `p ^ κ` lies in the ideal, and Nakayama's lemma removes the modulus.
    refine killsCokernel_of_p_pow_mem_liftIdeal (Ideal.mem_of_dvd _ ?_ h_ideal)
    simpa using pow_dvd_pow (p : Ainf) (le_of_add_le_right ht)
  | succ k ih =>
    rw [Nat.count_succ] at ht
    split_ifs at ht with h_bad
    · -- Costly step: going down from `z ^ (k + 1)` to `z ^ k` costs `v_p(k + 1) + 1` factors `p`,
      -- at most `m` since `k + 1 < p ^ m`.
      have h_val : padicValNat p (k + 1) < m := by
        simpa [Nat.padicValNat_def] using
          (padicValNat_le_nat_log (k + 1)).trans_lt
            (Nat.log_lt_of_lt_pow (by simp) (hk.trans_le he_le))
      have h_down : p ^ (t + padicValNat p (k + 1) + 1) * d.z.val ^ k ∈
          S.liftIdeal (p ^ (κ + 1)) 0 i :=
        p_pow_mul_z_pow_pred_mem_liftIdeal k.succ_pos h_ideal
      have h_lower : p ^ (t + m) * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _) h_down
      exact ih hk.le (t + m) (by lia) h_lower
    · -- Free step: `Q(tameMultiplier ^ (k + 1))` is a unit.
      have h_unit : IsUnit (algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q)) :=
        (isUnit_of_coeff_zero_ne_zero _ h_bad).map _
      have h_mul : algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) *
          (p ^ t * d.z.val ^ k) ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        aeval_tameMultiplier_pow_mul_mem_liftIdeal hQ_kills (eval_mul_X_sub_C 1) h_ideal
      have h_lower : p ^ t * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        (Ideal.unit_mul_mem_iff_mem _ h_unit).1 h_mul
      exact ih hk.le t ht h_lower

end TameChart

end TameKiller

/-!
## Existence of tame Kummer charts of given ramification index
-/

section TameChartExists

open Period WittVector Selmer NeZero Function PadicComplex QuotientGroup

/-- Let `f` be a positive integer prime to `p`, let `e` divide `p ^ f - 1`, and let `ϖ ^ e = p` in
`ℚ̄_p`. The elements of `Gp p = Gal(ℚ̄_p/ℚ_p)` that fix `ϖ` and the image of the Witt vectors
`W(𝔽_{p^f})` in `A_inf` (`FixesLambda f`) form an open normal subgroup of index prime to `p`. -/
lemma exists_normal_fixer_index_coprime {p e : ℕ} [hp : ThePrime p] {f : ℕ+} (hf : ¬p ∣ f)
    (he : e ∣ p ^ f.val - 1) {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) :
    ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p := by
  -- `U` is the stabiliser of `ϖ` in the fixer `V` of the `N`-th roots of unity, `N = p ^ f - 1`.
  -- The exponent of `G_p / U` divides `f * N`, which is prime to `p`.
  have hN : ¬p ∣ p ^ f.val - 1 := not_dvd_pow_sub_one
  have ϖ_ne : ϖ ≠ 0 :=
    ne_zero_pow (ne_zero_of_dvd_ne_zero (NeZero.ne _) he) (hϖ.trans_ne (NeZero.ne _))
  set N : ℕ := p ^ f.val - 1
  have quot_pow (g : Gp p) : (g ϖ / ϖ) ^ N = 1 := by
    obtain ⟨m, hm⟩ := he
    simp [hm, hϖ, pow_mul, div_pow, ← map_pow, hp.out.ne_zero]
  let V : Subgroup (Gp p) := (cyclotomicCharMod (Γ := Gp p) (PadicAlgCl p) N).ker
  have mem_V {g : Gp p} : g ∈ V ↔ ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → g ζ = ζ := by
    simpa [V, Units.val_eq_one] using
      cyclotomicCharMod_eq_iff (Ω := PadicAlgCl p) (N := N) (g := g) (a := 1)
  let U : OpenSubgroup (Gp p) := ⟨V, isOpen_ker_cyclotomicCharMod.out⟩ ⊓
    ⟨MulAction.stabilizer (Gp p) ϖ, isLocalGalois_padic.isOpen_stabilizer ϖ⟩
  have mem_U {g : Gp p} : g ∈ U ↔ g ∈ V ∧ g ϖ = ϖ := .rfl
  -- An element `n` of `U` fixes `ϖ` and the root of unity `g⁻¹ ϖ / ϖ`, so it fixes `g⁻¹ ϖ`.
  have U_normal : U.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨hn_V, hn_ϖ⟩ := mem_U.mp hn
    have h_fix : n (g.symm ϖ / ϖ) = g.symm ϖ / ϖ := mem_V.mp hn_V _ (quot_pow g.symm)
    refine mem_U.mpr ⟨(MonoidHom.normal_ker _).conj_mem n hn_V g, ?_⟩
    simpa [← g.eq_symm_apply, hn_ϖ, ϖ_ne] using h_fix
  -- An element of `V` multiplies `ϖ` by the root of unity `g ϖ / ϖ`, which it fixes.
  have pow_mem_U {g : Gp p} (hg : g ∈ V) : g ^ N ∈ U := by
    have pow_apply_varpi (n : ℕ) : (g ^ n) ϖ = (g ϖ / ϖ) ^ n * ϖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, mem_V.mp hg _ (quot_pow g),
          pow_succ, mul_assoc, div_mul_cancel₀ _ ϖ_ne]
    exact mem_U.mpr ⟨pow_mem hg N, by rw [pow_apply_varpi, quot_pow, one_mul]⟩
  -- Every `g` raises a root of unity `ζ` to some power `p ^ n`, and `p ^ f ≡ 1`, so `g ^ f ∈ V`.
  have pow_mem_V (g : Gp p) : g ^ f.val ∈ V := by
    refine mem_V.mpr fun ζ hζ ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, g ζ = ζ ^ p ^ n := exists_apply_eq_pow hN hζ g
    have pow_apply (j : ℕ) : (g ^ j) ζ = ζ ^ (p ^ j) ^ n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, AlgEquiv.mul_apply, hn, map_pow, ih, ← pow_mul, pow_succ, mul_pow]
    have h_mod : (p ^ f.val) ^ n ≡ 1 ^ n [MOD N] := (Nat.modEq_sub one_le).pow n
    rw [pow_apply, pow_eq_pow_of_modEq h_mod hζ, one_pow, pow_one]
  -- `f * N` kills the finite group `G_p / U`, whose order then divides a power of `f * N`.
  have h_exp (x : Gp p ⧸ U.toSubgroup) : x ^ (f.val * N) = 1 := by
    obtain ⟨g, rfl⟩ := mk_surjective x
    rw [← mk_pow, eq_one_iff, pow_mul]
    exact pow_mem_U (pow_mem_V g)
  have h_pgroup : IsPGroup (f * N) (Gp p ⧸ U.toSubgroup) := fun x ↦ ⟨1, by simpa using h_exp x⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, U.index ∣ (f * N) ^ m := by
    simpa [Subgroup.index_eq_card] using h_pgroup.exists_card_dvd_pow
  have h_coprime : p.Coprime (f * N) := hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul hf hN)
  refine ⟨U, fun g ↦ ?_, U_normal, .of_dvd_left hm (h_coprime.symm.pow_left m)⟩
  rw [mem_U, mem_V, fixes_roots_iff_fixesLambda]

/-- A chart is given by constants `W(𝔽_{p^f})`, an exponent `e` and an element `ϖ^♭` of the tilt of
`O_{ℂ_p}`, with coordinate `z = [ϖ^♭]`. If `ϖ ^ e = p`, some chart with the given `f` and `e` has
a `ϖ^♭` that untilts to `ϖ`. -/
lemma exists_chart_untilt_varpiFlat_eq {p e : ℕ} [ThePrime p] (f : ℕ+) {ϖ : OC} (hϖ : ϖ ^ e = p) :
    ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ := by
  obtain ⟨_, -, charts⟩ := exists_chart_of_pow_mul_eq_neg f (x := ϖ) (e := e) (-1) (by simp [hϖ])
  obtain ⟨c, hc_f, -, hc_untilt, hc_e, -⟩ := charts (-1) (by simp)
  exact ⟨c, hc_f, hc_e, hc_untilt⟩

/-- Inertia is transitive on towers of roots of `p`: if `ϖ^♭` of a chart `c` (with coordinate
`z = [ϖ^♭]`) and `x` both untilt to `e`-th roots of `p`, an element of inertia maps `z` to `[x]`. -/
lemma exists_inertia_smul_z_eq_teichmuller {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {x : OFlat}
    (hx_untilt_pow : x.untilt ^ c.e = p) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p), s • c.z.val = teichmuller p x := by
  have h_trans {a b : PadicAlgCl p} {n : ℕ} (hn : 0 < n) (ha : a ^ n = p) (hb : b ^ n = a ^ n) :
      ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • a = b :=
    isLocalGalois_padic.exists_inertia_smul_eq_of_pow_eq isUniformiser_ell hn (by simpa) hb
  rw [c.z_eq_teichmuller]
  exact exists_smul_teichmuller_eq _ h_trans c.varpiFlat x c.e (by simp [hc_untilt_pow])
    (hx_untilt_pow.trans hc_untilt_pow.symm)

/-- An element of inertia fixes the constants `W(𝔽_{p^f})`. -/
lemma fixesLambda_of_mem_inertiaGroup {p : ℕ} [ThePrime p] (f : ℕ+) {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) : FixesLambda f g :=
  (fixes_roots_iff_fixesLambda g).1 (apply_eq_self_of_mem_inertiaGroup not_dvd_pow_sub_one hg)

/-- Let `ϖ^♭` of the chart `c` (with coordinate `z = [ϖ^♭]` and exponent `e`) untilt to an `e`-th
root of `p`, and let `a ∈ 𝔽_{p^f}` be an `e`-th root of unity. Then an element of inertia multiplies
`z` by the constant `[a]`. -/
lemma exists_inertia_smul_z_eq_teichmuller_mul {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {a : flatFq c.f} (ha : a ^ c.e = 1) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p),
      s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val := by
  have h_root : (a * c.varpiFlat : OFlat).untilt ^ c.e = p := by
    simp [← hc_untilt_pow, ← map_pow, mul_pow, ← Subring.coe_pow, ha]
  have h_teich :
      algebraMap (WittFq c.f) Ainf (teichmuller p a) = teichmuller p (a : OFlat) := by
    change _ = teichmuller p (algebraMap (flatFq c.f) OFlat a)
    simp [RingHom.algebraMap_toAlgebra]
  simpa [h_teich, map_mul, c.z_eq_teichmuller] using
    exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow h_root

/-- If `g` fixes the constants `W(𝔽_{p^f})` of the chart `c` and multiplies its coordinate `z` by a
constant `ξ`, then `g ^ n` multiplies `z` by `ξ ^ n`. -/
lemma pow_smul_z_eq_pow_mul {p : ℕ} [ThePrime p] {c : Chart} {g : Gp p} {ξ : WittFq c.f}
    (hg : FixesLambda c.f g) (hz : g • c.z.val = algebraMap (WittFq c.f) Ainf ξ * c.z.val)
    (n : ℕ) : g ^ n • c.z.val = algebraMap (WittFq c.f) Ainf (ξ ^ n) * c.z.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, smul_mul', hg, hz, pow_succ, map_mul, mul_assoc]

/-- An `e`-th root `ϖ` of `p` in `ℚ̄_p`, `e ≠ 0`, is an element of the ring of integers of `ℂ_p`. -/
lemma exists_coe_eq_of_pow_eq_p {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p := by
  have h_norm : ‖ϖ‖ ≤ 1 := by
    simpa [← pow_le_one_iff_of_nonneg (norm_nonneg ϖ) he, ← norm_pow, hϖ] using norm_p_lt_one.le
  exact ⟨⟨ϖ, by simpa using h_norm⟩, rfl, Subtype.ext (by simp [coe_eq, ← map_pow, hϖ])⟩

/-- Let the structure map `Γ → G_p = Gal(ℚ̄_p/ℚ_p)` be surjective and `f` a positive integer prime
to `p`. Let `e` divide `p ^ f - 1`, so that `𝔽_{p^f}` contains a primitive `e`-th root of unity.
Then there is a tame chart for `Γ` of exponent (ramification index) `e`. -/
lemma exists_tameChart {p e : ℕ} [hp : ThePrime p] [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) :
    ∃ d : TameChart Γ, d.e = e := by
  -- Idea: take the chart at a root `ϖ` of `X ^ e - p` and let `U` be the fixer of `ϖ` and of the
  -- constants. Inertia permutes the towers of roots of `p`; this gives the Kummer elements and the
  -- tame generator `s`.
  have : NeZero e := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (p ^ f.val - 1)) he⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : PadicAlgCl p, ϖ ^ e = p := IsSepClosed.exists_pow_nat_eq _ e
  obtain ⟨a, ha⟩ : ∃ a : flatFq f, IsPrimitiveRoot a e :=
    (HasEnoughRootsOfUnity.of_dvd (flatFq f) he).prim
  obtain ⟨U, hU, U_normal, index_coprime⟩ : ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p :=
    exists_normal_fixer_index_coprime hf he hϖ
  obtain ⟨ϖ', h_coe, hϖ'⟩ : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p :=
    exists_coe_eq_of_pow_eq_p (NeZero.ne e) hϖ
  obtain ⟨c, rfl, rfl, h_untilt⟩ : ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ' :=
    exists_chart_untilt_varpiFlat_eq f hϖ'
  have hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p := by rw [h_untilt, hϖ']
  have mem_U {g : Gp p} : g ∈ U ↔ c.FixesThetaZ g := by
    rw [hU g]
    exact and_congr_right' (by simp [c.z_eq_teichmuller, h_untilt, h_coe, Subtype.ext_iff])
  -- An inertial `t` with `t z = [ε] ^ l z` fixes the constants, and `θ z` since `θ [ε] = 1`.
  have exists_kummer (l : ℕ) :
      ∃ t : Γ, toGp t ∈ U ∧ toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
    obtain ⟨t, ht_inertia, ht⟩ := hsurj.exists.1
      (exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow
        (x := epsTilt ^ l * c.varpiFlat) (by simp [hc_untilt_pow]))
    have hz : toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z := by
      rw [ht, map_mul, map_pow, c.z_eq_teichmuller]
    exact ⟨t, mem_U.2 ⟨fixesLambda_of_mem_inertiaGroup c.f ht_inertia,
      by simp [← theta_smul, hz]⟩, hz⟩
  let kummer : KummerChart Γ :=
    { chart := c
      subgroup := .comap toGp U
      index_coprime := by rwa [U.index_comap_of_surjective hsurj]
      fixes g := mem_U.1 g.property
      isChartOf := hsurj.forall.2 fun g hg ↦ ⟨⟨g, mem_U.2 hg⟩, rfl⟩
      nearOne_le := by
        rw [Filter.map_top, Filter.le_principal_iff, Subgroup.coe_subtype, Subtype.range_coe]
        exact Filter.preimage_mem_comap U.mem_nhds_one
      exists_smul_z l := by simpa using exists_kummer l }
  -- The tame generator `s` multiplies `z` by the root of unity `[a]` of order `e`.
  obtain ⟨s, hs_inertia, hz⟩ : ∃ s : Γ, toGp s ∈ inertiaGroup (Gp p) (intQpBar p) ∧
      toGp s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val :=
    hsurj.exists.1 (exists_inertia_smul_z_eq_teichmuller_mul c hc_untilt_pow ha.pow_eq_one)
  have h_pow_z (n : ℕ) :
      toGp (s ^ n) • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a ^ n) * c.z.val := by
    simpa using pow_smul_z_eq_pow_mul (fixesLambda_of_mem_inertiaGroup c.f hs_inertia) hz n
  exact ⟨{ kummer with
    tameMultiplier := teichmuller p a
    tameGen := s
    isPrimitiveRoot_tameMultiplier := ha
    tameGen_pow_smul_z := h_pow_z
    isWeilPair_tameGen := isWeilPair_zero_iff.2 hs_inertia
    fixesLambda_tameGen_pow n := by
      rw [map_pow]
      exact fixesLambda_of_mem_inertiaGroup c.f (pow_mem hs_inertia n)
    ϖ := ϖ
    apply_varpi g := ((hU (toGp g.val)).1 g.property).2
    varpi_pow_eq := hϖ
    tame h := not_dvd_pow_sub_one (h.trans he)
    normal := U_normal.comap _ }, rfl⟩

end TameChartExists

end New.Lift

end GrhPort0

-- New.Congruences.Lifting.CupOrthogonalityBounds
section GrhPort1

/-!
# From sides to lattices: few low jumps, b-letters and tame types

Bounds for the power of p that makes the crystalline cocycles `New.Period.crysCocycles` of a lattice
L orthogonal (`New.Lift.cupOrthogonal`, under cup product) to a class of lattices
`New.Lift.InClass`. The class is given by admissibility, jump sets and polynomials that kill
inertia. The estimates themselves are proved for sides (`New.Lift.KummerChart.PairingSide`) over a
Kummer chart `New.Lift.KummerChart`. This file passes to lattices.

* `New.Lift.KummerChart.universalSide`,
  `New.Lift.KummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary`: the side of all
  crystalline cocycles of L, and orthogonality from the relation
  `New.Lift.Pairing.IsScaledCupCoboundary` for all paired sides.
* `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le`: the defect `New.Lift.dualDefect` is 0
  if there is no small negative jump, and is bounded if there are few low jumps.
* `New.Lift.KummerChart.hasCupExponent_any_pattern`,
  `New.Lift.KummerChart.hasCupExponent_sparse_thick`: explicit exponents (`New.Lift.HasCupExponent`)
  for any pattern of b-letters and for sparse b-letters.
* `New.Lift.hasCupExponent_of_isTameType`: an explicit exponent for tame inertial types
  (`New.Lift.IsTameType`).

Jumps lie in windows `New.Lift.FitsWindows` = [−η, η] ∪ ε[b, b + W]. An embedding g of O lies
over the letter i if g ζ = θ(ω(i)), where ζ is a root of unity in O and ω(i) is the Teichmüller lift
of i. The jump set `New.Lift.KummerChart.letterJumps` at i collects 0 and the sets U g for the g
over i.

Notions from other files:
* `New.Lift.KummerChart.LetterRoot`: The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the
  number of letters of the chart.
* `New.Lift.KummerChart.Letter`: The letters of a Kummer chart: the multiplicative group of the
  field with p^f elements in the tilt of the ring of integers of C_p.
* `New.Period.theta`: Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p,
  sending the Teichmüller lift [x] to x^♯.

## Relation to the literature

Over Q_p, take potentially crystalline lattices of tame inertial type with weights in two windows
small against p. For these, a power of p makes Bloch–Kato classes cup to zero with those of
congruent dual lattices. The exponent, used in the Selmer bound, depends on the sizes of the types
and windows but not on the ramification index. Small ramification, the tame potentially
Barsotti–Tate case and Kisin modules with descent data for generic tame types are treated in the
literature. Related work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015;
Nekovář, Compatibility of arithmetic and algebraic local constants II, 2018; Le–Le Hung–Levin–Morra,
Local models for Galois deformation rings, 2023.

Work over unramified p-adic fields with p ≥ 5, where p divides no non-zero integer near 0 or the
large weights. There, crystalline classes modulo those cupping to zero with congruent dual lattices
have length O(1 + large weight/p) per low weight plus O(rank × (window width + 1)), times the
residue degree and the length of O/p, and zero length absent small negative weights. This bounds the
loss above p in the Selmer bound. No loss for weights below p−1, exact Breuil–Kisin sequences for
weights of one sign, and torsion located by weights modulo p are known in the literature. Related
work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Čoupek–Gazaki–Marmora,
Exactness of Breuil–Kisin functors, 2026; Gao–Liu, Integral filtered Sen theory and applications,
2024.
-/

namespace New.Lift

open Period Polynomial Module Finset KummerChart JumpLattice Function IsLocalRing Topology Selmer
  Filter

variable {p : ℕ} [l : ThePrime p] [Γ : GroupOverGp p] {O : Type} [CommRing O] {r N : ℕ}
  [PadicIntegerRing O p] {L : GalLattice O Γ}
  {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} (k : KummerChart Γ) (ζ : k.LetterRoot O)

variable (p r N) in
/-- `K` holds for `X ^ e - 1`, with `e` the least common multiple of the `p ^ i - 1` for
`1 ≤ i ≤ r`, and for some monic polynomial over `ℤ_[p]` of degree at most `N`. -/
def IsTameType (K : O[X] → Prop) : Prop :=
  K (X ^ ((Icc 1 r).lcm fun i ↦ p ^ i - 1) - 1) ∧
  ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O))

open scoped Classical in
/-- The jump set at the letter `i`: the union of `{0}` and the sets `U g` for the embeddings `g` of
`O` with `g ζ = θ(ω(i))`, where `ω(i)` is the Teichmüller lift `k.letterTeich i`. -/
noncomputable def KummerChart.letterJumps (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (i : k.Letter) :
    Finset ℤ :=
  insert 0 (Finset.biUnion {g : O →ₐ[ℤ_[p]] ℂ_[p] | g ζ = (theta (k.letterTeich i) : ℂ_[p])} U)

/-- Let the sets of the filter F contain the subgroup `k.subgroup` of the chart, and let L lie in
the class (`New.Lift.InClass`) along F with jump sets U. The side (a lattice with jump sets at the
letters and a parametrised module of cocycles) is formed by L, the parameter lattice Z_f(L) of all
crystalline cocycles, and the jump sets `New.Lift.KummerChart.letterJumps` of U at the letters.
Membership in the class makes L potentially crystalline, so Z_f(L) is finitely generated. -/
noncomputable abbrev KummerChart.universalSide {F : Filter Γ}
    (hF : Filter.map k.subgroup.subtype ⊤ ≤ F) (h : InClass F ⊥ U L) : PairingSide ⟨O, ζ⟩ :=
  have : Module.Finite O (crysCocycles L.ρ) := crysCocycles.fg h.isPotentiallyCrystalline
  { toGalLattice := L
    jumpSet := k.letterJumps ζ U
    embJumps := U
    inClass := ⟨h.isAdmissible.mono (by gcongr), h.mem_of_jump_ne_zero, h.isKilledBy_of_isWeilPair⟩
    embJumps_subset := fun {g} {_} hg _ hu ↦
      mem_insert_of_mem (mem_biUnion.2 ⟨g, by simpa using hg, hu⟩)
    -- the module of all crystalline cocycles, with the trivial action
    paramLattice := ⟨crysCocycles L.ρ, 1⟩
    cocycleMap := LinearMap.id
    zero_mem := by simp [letterJumps] }

/-- The jumps at the letter `i` are `0` and the elements of the sets `U g` of the embeddings `g`
with `g ζ = theta (k.letterTeich i)`, the image under `theta` of the Teichmüller lift of `i`. -/
lemma KummerChart.mem_letterJumps {i : k.Letter} {u : ℤ} :
    u ∈ k.letterJumps ζ U i ↔
      u = 0 ∨ ∃ g : O →ₐ[ℤ_[p]] ℂ_[p], g ζ = (theta (k.letterTeich i) : ℂ_[p]) ∧ u ∈ U g := by
  simp [letterJumps]

/-- If the sets `U g` of all embeddings `g` lie in a window `[-η, η] ∪ ε [b, b + W]`, then so does
the jump set `letterJumps` at each letter. -/
lemma KummerChart.fitsWindows_letterJumps {η b W : ℕ} {ε : ℤˣ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η ε b W (U g)) (i : k.Letter) :
    FitsWindows η ε b W (k.letterJumps ζ U i) := by
  intro u hu
  obtain rfl | ⟨g, -, hg⟩ := (k.mem_letterJumps ζ).1 hu
  · exact Or.inl ⟨neg_nonpos.mpr (Nat.cast_nonneg η), Nat.cast_nonneg η⟩
  · exact hU g u hg

/-- Let the set `V` lie in `[-η, η] ∪ -ε [b, b + W]` and `V'` in `[-η, η] ∪ ε [b, b + W]`, for a
sign `ε` and `η ≤ b`. Then `-(v + v') - 1 ≤ b + W + η` for `v ∈ V` and `v' ∈ V'`, since `v` and `v'`
cannot both lie in `-[b, b + W]`. -/
lemma FitsWindows.neg_add_sub_one_le {η b W : ℕ} {ε : ℤˣ} {V V' : Finset ℤ}
    (hV : FitsWindows η (-ε) b W V) (hV' : FitsWindows η ε b W V') (hηb : η ≤ b)
    {v v' : ℤ} (hv : v ∈ V) (hv' : v' ∈ V') : -(v + v') - 1 ≤ b + (W + η : ℕ) := by
  have h_window : (-η ≤ v ∧ v ≤ η) ∨ (-(ε : ℤ) = 1 ∧ b ≤ v ∧ v ≤ b + W) ∨
      (-(ε : ℤ) = -1 ∧ b ≤ -v ∧ -v ≤ b + W) := hV v hv
  have h_window' : (-η ≤ v' ∧ v' ≤ η) ∨ ((ε : ℤ) = 1 ∧ b ≤ v' ∧ v' ≤ b + W) ∨
      ((ε : ℤ) = -1 ∧ b ≤ -v' ∧ -v' ≤ b + W) := hV' v' hv'
  omega

/-- Let `P` pair the lattices of the sides `S` and `S'`. The jumps at the letter `i` of the side
`P.tateDualSide` of the Tate dual of their tensor product are `0` and the `-(v + v') - 1`, with `v`
and `v'` jumps of `S` and `S'` at `i`; so a common bound `B ≥ 0` for these bounds its jump set. -/
lemma KummerChart.le_of_mem_jumpSet_tateDualSide {S S' : k.PairingSide ⟨O, ζ⟩}
    (P : S.SidePairing S') {i : k.Letter} {B : ℤ} (hB : 0 ≤ B)
    (h_le : ∀ v ∈ S.jumpSet i, ∀ v' ∈ S'.jumpSet i, -(v + v') - 1 ≤ B)
    (u : ℤ) (hu : u ∈ P.tateDualSide.jumpSet i) : u ≤ B := by
  simp only [mem_insert, mem_image, mem_image₂] at hu
  grind

open scoped Classical in
/-- Write `ω(i)` for the Teichmüller lift `k.letterTeich i` and `θ` for Fontaine's map `theta` from
`A_inf` to `O_C`. Let `ζ` be an element of `O` with `ζ ^ (p ^ k.f - 1) = 1`. An embedding `g` of `O`
into `ℂ_[p]` satisfies `g ζ = θ(ω(i))` for at most one letter `i`, so the numbers of such `g` for
the different letters add up to at most the rank of `O` over `ℤ_[p]`. -/
lemma KummerChart.sum_card_algHom_le_finrank (k : KummerChart Γ) (ζ : k.LetterRoot O) :
    ∑ i : k.Letter, #{g : O →ₐ[ℤ_[p]] ℂ_[p] | g ζ = (theta (k.letterTeich i) : ℂ_[p])} ≤
      finrank ℤ_[p] O := by
  -- Different letters have Teichmüller lifts that differ by a unit, so their images differ.
  have theta_ne {i i' : k.Letter} (hi : i ≠ i') :
      (theta (k.letterTeich i) : ℂ_[p]) ≠ (theta (k.letterTeich i') : ℂ_[p]) := fun h_eq ↦ by
    have h_unit : IsUnit (theta (k.letterTeich i : Ainf) - theta (k.letterTeich i' : Ainf)) := by
      simpa using ((PairingSide.isUnit_letterTeich_sub hi).map (algebraMap _ Ainf)).map theta
    exact h_unit.ne_zero (sub_eq_zero.2 (Subtype.ext h_eq))
  -- So the sets of embeddings above different letters are disjoint.
  rw [← card_biUnion fun i _ i' _ hi ↦
    disjoint_filter.2 fun g _ hg hg' ↦ theta_ne hi (hg.symm.trans hg')]
  exact (card_le_univ _).trans_eq card_algHom_eq_finrank

omit [GroupOverGp p] in
/-- The length of `O / p` over `O` times the residue degree of `O` is the rank of `O` over
`ℤ_[p]`. -/
lemma length_quotient_mul_length_residueField :
    length O (O ⧸ Ideal.span {(p : O)}) * length (ResidueField ℤ_[p]) (ResidueField O) =
      finrank ℤ_[p] O := by
  let _ : DivisionRing (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := Ideal.Quotient.divisionRing _
  have span_eq : Ideal.span {(p : O)} = (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] O) := by
    simp [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]
  -- Over `ℤ_[p]` the left side is the length of `O / p`, which is a vector space over `ℤ_[p] / p`.
  rw [← length_restrictScalars, span_eq,
    length_eq_of_surjective residue_surjective (R := ℤ_[p] ⧸ maximalIdeal ℤ_[p])
      (M := O ⧸ (maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] O)),
    length_eq_finrank, finrank_quotient_map]

/-- For a lattice `L` in the class `InClass F K U` and an embedding `g : O →ₐ[ℤ_[p]] ℂ_[p]`, the
Hodge–Tate jumps of `L` at `g` in a finite set `J`, counted with multiplicity (`jump L.ρ g u`),
number at most `finrank O L`. -/
lemma InClass.sum_jump_le_finrank {F : Filter Γ} {K : Γ → O[X] → Prop} (hL : InClass F K U L)
    (J : Finset ℤ) (g : O →ₐ[ℤ_[p]] ℂ_[p]) : ∑ u ∈ J, jump L.ρ g u ≤ finrank O L := by
  obtain ⟨M, card_M, hM⟩ := hL.isPotentiallyCrystalline.exists_hasJumps g
  calc ∑ u ∈ J, jump L.ρ g u = ∑ u ∈ J, M.count u := sum_congr rfl fun u _ ↦ hM u
    _ ≤ ∑ u ∈ M.toFinset, M.count u := sum_le_sum_of_ne_zero (by simp)
    _ = finrank O L := M.toFinset_sum_count_eq.trans card_M

/-- For `q > 1`, the least common multiple of the `q ^ i - 1` for `1 ≤ i ≤ r` is at most
`q ^ r ^ 2`. -/
lemma lcm_pow_sub_one_le {q : ℕ} (hq : 1 < q) (r : ℕ) :
    ((Icc 1 r).lcm fun i : ℕ ↦ q ^ i - 1) ≤ q ^ r ^ 2 := by
  calc ((Icc 1 r).lcm fun i ↦ q ^ i - 1) ≤ ∏ i ∈ Icc 1 r, (q ^ i - 1) :=
        Nat.le_of_dvd (prod_pos fun i hi ↦ Nat.sub_pos_of_lt (Nat.one_lt_pow (by grind) hq))
          (lcm_dvd_prod _ _)
    _ ≤ ∏ _ ∈ Icc 1 r, q ^ r :=
        prod_le_prod fun i hi ↦ (Nat.sub_le _ _).trans (Nat.pow_le_pow_right hq.le (by grind))
    _ = q ^ r ^ 2 := by simp [← pow_mul, sq]

open scoped Classical in
/-- Let the sets of the filter `F` contain the subgroup `k.subgroup` (`hF`), and let `L` lie in the
class `InClass F ⊥ U` (`h`). Suppose that at each embedding `g` the jumps of `L` in `J`, counted
with multiplicity, number at most `n`. Then the jumps in `J` of the side `k.universalSide ζ hF h` at
the letter `i`, counted with multiplicity, number at most `n` times the number of embeddings `g`
with `g ζ = theta (k.letterTeich i)`. -/
lemma KummerChart.sum_jumpMultiplicity_le {F : Filter Γ}
    (hF : Filter.map k.subgroup.subtype ⊤ ≤ F) (h : InClass F ⊥ U L) {J : Finset ℤ} {n : ℕ}
    (hn : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ∑ u ∈ J, jump L.ρ g u ≤ n) (i : k.Letter) :
    ∑ u ∈ J, (k.universalSide ζ hF h).jumpMultiplicity i u ≤
      #{g : O →ₐ[ℤ_[p]] ℂ_[p] | g ζ = (theta (k.letterTeich i) : ℂ_[p])} * n := by
  rw [sum_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun g _ ↦ hn g

/-- Let `Γ → Gp p = Gal(ℚ̄_p / ℚ_p)` be an open embedding and `F` a filter on `Γ` whose sets contain
the subgroup `k.subgroup` of the chart. Let the lattices `Y` with property `Q` lie in
`InClass F ⊥ U` and `L` in `InClass F ⊥ U'`. Let `x` be a crystalline cocycle of `L` such that, for
all such `Y`, all pairings `P` and all crystalline cocycles `c` of `Y`, the cup product of `c` and
`p ^ e • x` is a coboundary. Then `p ^ e • x` lies in the annihilator `cupOrthogonal Q L` of these
lattices under cup products. -/
lemma KummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary [TopologicalSpace Γ]
    (k : KummerChart Γ) (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp)
    {F : Filter Γ} (hF : Filter.map k.subgroup.subtype ⊤ ≤ F)
    {Q : GalLattice O Γ → Prop} (hQ : Q ≤ InClass F ⊥ U) (hL : InClass F ⊥ U' L) (e : ℕ)
    (x : crysCocycles L.ρ)
    (h_cup : ∀ (Y : GalLattice O Γ) (hY : Q Y)
      (P : (k.universalSide ζ hF (hQ Y hY)).SidePairing (k.universalSide ζ hF hL))
      (c : crysCocycles Y.ρ), P.IsScaledCupCoboundary e c x) :
    (p : O) ^ e • (x : Γ → L) ∈ cupOrthogonal Q L :=
  fun Y P hY y hy ↦ mod_cast h_cup Y hY P ⟨y, hy⟩ ho

/-- Let `Γ → Gp p = Gal(ℚ̄_p / ℚ_p)` be an open embedding, let the chart `k` be unramified and
`p ≥ 5`, and at each letter `i` let `b i + W + η ≤ (p - 3) a`, `6 (a + η + W) < b i`, and let `p`
divide no nonzero integer within `6 (a + η + W)` of `0` or `± b i` (`NoMultipleNear`). Let `L` be
crystalline with Hodge–Tate jumps in `U'`, and at each letter let the jump sets of `U` and `U'` lie
in `[-η, η] ∪ ∓ε i [b i, b i + W]`, with opposite signs. If `U` and `U'` avoid `[-a, 0)`, or `U'`
lies in `[-η, 0]`, then every crystalline cocycle of `L` lies in `cupOrthogonal`: its cup product
with every crystalline cocycle of a crystalline lattice with jumps in `U` is a coboundary. -/
lemma KummerChart.crysCocycles_le_cupOrthogonal_of_no_small_neg_jump [TopologicalSpace Γ]
    (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) (hk : k.IsUnramified)
    (hp : 5 ≤ p) {a η W : ℕ} {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (h_height : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a)
    (h_far : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (h_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i)) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (k.letterJumps ζ U' i))
    (h_small : (∀ (g : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), u ∈ U g ∨ u ∈ U' g → u ∉ Ico (-a : ℤ) 0) ∨
      ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], U' g ⊆ Icc (-η : ℤ) 0) :
    crysCocycles L.ρ ≤ cupOrthogonal (InClass ⊤ ⊥ U) L := by
  -- All jumps of the three sides are at most `(p - 3) * a`, so `E ^ a` kills the cokernels, where
  -- `E = z + p` is the Eisenstein polynomial of the chart. Then
  -- `isScaledCupCoboundary_of_killsCokernel` applies, with exponent `0` since
  -- `k.differentBound = 0`.
  intro x hx
  rw [← one_smul O x, ← pow_zero (p : O)]
  refine k.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_top le_rfl hL 0 ⟨x, hx⟩
    fun Y hY P c ↦ ?_
  have height_le (i : k.Letter) : (b i : ℤ) + (W + η : ℕ) ≤ ((p - 3) * (0 + a) : ℕ) := by
    grind [h_height i]
  have kills {S : k.PairingSide ⟨O, ζ⟩} (h_le : ∀ i, ∀ u ∈ S.jumpSet i, u ≤ b i + (W + η : ℕ))
      (i : k.Letter) : S.KillsCokernel i 0 a :=
    PairingSide.killsCokernel_of_isUnramified 0 a
      (fun j u hu ↦ (h_le j u hu).trans (height_le j)) hk hp
  -- The jumps of the Tate dual side are `0` and the `-(v + v') - 1`, with `v` and `v'` in opposite
  -- windows.
  have tateDual_le (i : k.Letter) : ∀ u ∈ P.tateDualSide.jumpSet i, u ≤ b i + (W + η : ℕ) :=
    k.le_of_mem_jumpSet_tateDualSide ζ P (by positivity) fun v hv v' hv' ↦
      (hU i).neg_add_sub_one_le (hU' i) (le_trans (by omega) (h_far i).le) hv hv'
  -- The two cases of `h_small` pass from the embeddings to the letters.
  have h_small_letters :
      (∀ (i : k.Letter) (u : ℤ), u ∈ k.letterJumps ζ U i ∨ u ∈ k.letterJumps ζ U' i →
        u ∉ Ico (-a : ℤ) 0) ∨
      k.IsUnramified ∧ ∀ i : k.Letter, k.letterJumps ζ U' i ⊆ Icc (-η : ℤ) 0 := by
    refine h_small.imp (fun h_avoid i u hu ↦ ?_) fun h_low ↦ ⟨hk, fun i u hu ↦ ?_⟩
    · rcases hu with hu | hu
      · rcases (k.mem_letterJumps ζ).1 hu with rfl | ⟨g, -, hg⟩
        · simp
        · exact h_avoid g u (Or.inl hg)
      · rcases (k.mem_letterJumps ζ).1 hu with rfl | ⟨g, -, hg⟩
        · simp
        · exact h_avoid g u (Or.inr hg)
    · obtain rfl | ⟨g, -, hg⟩ := (k.mem_letterJumps ζ).1 hu
      exacts [by simp, h_low g hg]
  have differentBound_eq : k.differentBound = 0 := hk.right.right
  refine P.isScaledCupCoboundary_of_killsCokernel (κ := 0) (kills tateDual_le) (kills ?_) (kills ?_)
    h_gap hU hU' h_small_letters (by simp [differentBound_eq]) c ⟨x, hx⟩
  · exact fun i _ ↦ (hU i).le_add le_rfl
  · exact fun i _ ↦ (hU' i).le_add le_rfl

/-- Few low jumps. Let `Γ → Gp p` be an open embedding, let the chart be unramified, `p ≥ 5`,
`η ≥ 1`, and at each letter `i` let `b i + W + η ≤ (p - 3) a`, `6 (a + η + W) < b i`, and let `p`
divide no nonzero integer within `6 (a + η + W)` of `0` or `± b i` (`NoMultipleNear`). Let `L` be
crystalline with jumps in `U'`, and at each letter let the jump sets of `U` and `U'` lie in
`[-η, η]` and in far windows `[b i, b i + W]` of opposite signs. If `L` has at most `m` jumps in
`[-η, η]` at each embedding, then the defect `dualDefect`, the length of the crystalline cocycles of
`L` modulo those orthogonal to the crystalline lattices with jumps in `U`, is at most
`11 f (m (a + 1) + rank L · (W + 1))` times the length of `O / p`, where `f = k.f`. -/
lemma KummerChart.dualDefect_le_of_few_low_weights [TopologicalSpace Γ] (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) (hk : k.IsUnramified) (hp : 5 ≤ p)
    {a η W m : ℕ} {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (h_height : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a) (hη : 1 ≤ η)
    (h_far : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (h_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i)) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (k.letterJumps ζ U' i))
    (hm : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ∑ u ∈ Icc (-η : ℤ) η, jump L.ρ g u ≤ m) :
    dualDefect (InClass ⊤ ⊥ U) L ≤
      (11 * (k.f * (m * (a + 1) + finrank O L * (W + 1))) : ℕ) *
        length O (O ⧸ Ideal.span {(p : O)}) := by
  classical
  -- `exists_relLength_le_and_isScaledCupCoboundary` gives a `ℤ_[p]`-submodule `V` of
  -- `crysCocycles L.ρ` of small colength that satisfies `Pairing.IsScaledCupCoboundary` with
  -- exponent `0`, so `V` lies in `cupOrthogonal`. First pass to lengths over `ℤ_[p]`, where `O / p`
  -- has length `finrank ℤ_[p] O`.
  rw [dualDefect, relLength]
  refine (ENat.mul_le_mul_right_iff
    (length_pos (R := ResidueField ℤ_[p]) (M := ResidueField O)).ne' length_ne_top).1 ?_
  rw [← length_restrictScalars, mul_assoc, length_quotient_mul_length_residueField]
  let S : k.PairingSide ⟨O, ζ⟩ := k.universalSide ζ le_top hL
  -- `S.jumpMultiplicity i u` sums the multiplicities of the jump `u` over the `d i` embeddings
  -- above the letter `i`.
  let d (i : k.Letter) : ℕ := #{g : O →ₐ[ℤ_[p]] ℂ_[p] | g ζ = (theta (k.letterTeich i) : ℂ_[p])}
  have sum_le {J : Finset ℤ} {n : ℕ} (hn : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ∑ u ∈ J, jump L.ρ g u ≤ n)
      (i : k.Letter) : ∑ u ∈ J, k.f * S.jumpMultiplicity i u ≤ k.f * (d i * n) := by
    grw [← mul_sum, k.sum_jumpMultiplicity_le ζ le_top hL hn i]
  obtain ⟨V, V_length, V_cup⟩ : ∃ V : Submodule ℤ_[p] S.paramLattice,
      relLength ⊤ V ≤ (11 * ∑ i : k.Letter,
        (k.f * (d i * m) * (a + 1) + k.f * (d i * finrank O L) * (W + 1)) : ℕ) ∧
      ∀ (S' : k.PairingSide ⟨O, ζ⟩) (P : S'.SidePairing S) (c : S'.paramLattice),
        (∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (S'.jumpSet i)) →
        ∀ x ∈ V, P.IsScaledCupCoboundary 0 c x :=
    S.exists_relLength_le_and_isScaledCupCoboundary hk hp h_height h_far h_gap hU' (sum_le hm)
      (fun i ↦ sum_le (hL.sum_jump_le_finrank _) i) hη
  let T : Submodule ℤ_[p] (crysCocycles L.ρ) :=
    ((cupOrthogonal (InClass ⊤ ⊥ U) L).submoduleOf (crysCocycles L.ρ)).restrictScalars ℤ_[p]
  have V_le : V ≤ T := fun (x : crysCocycles L.ρ) hx ↦
    show (x : Γ → L) ∈ cupOrthogonal (InClass ⊤ ⊥ U) L by
      simpa using k.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_top le_rfl hL 0 x
        fun Y hY P c ↦ V_cup _ P c hU x hx
  calc length ℤ_[p] (crysCocycles L.ρ ⧸ T) = relLength ⊤ T := by
        rw [relLength_eq_length_map_mkQ, Submodule.map_top, Submodule.range_mkQ, length_top]
    _ ≤ relLength ⊤ V := relLength_mono le_rfl V_le
    _ ≤ (11 * (k.f * (m * (a + 1) + finrank O L * (W + 1)) * ∑ i : k.Letter, d i) : ℕ) := by
        refine V_length.trans_eq (congrArg _ ?_)
        simp only [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ (11 * (k.f * (m * (a + 1) + finrank O L * (W + 1))) : ℕ) * finrank ℤ_[p] O := by
        rw [← mul_assoc]
        exact_mod_cast Nat.mul_le_mul_left _ (k.sum_card_algHom_le_finrank ζ)

/-- The defect at generic primes. Let `Γ → Gp p` be an open embedding, and let the root `ζ` assign
the embeddings of `O` to the letters of the chart `k`. Let `k` be unramified, `p ≥ 5`, `η ≥ 1`, and
at each letter `i` let `b i + W + η ≤ (p - 3) a`, `6 (a + η + W) < b i`, and let `p` divide no
nonzero integer within `6 (a + η + W)` of `0` or `± b i`. Let `L` be crystalline with jumps in `U'`,
where `U` and `U'` lie at each letter in `[-η, η]` and in the opposite far windows
`∓ε i [b i, b i + W]`.

The defect `dualDefect` is the length of the crystalline cocycles of `L` modulo those orthogonal to
the crystalline lattices with jumps in `U`. It vanishes if `U` and `U'` avoid `[-a, 0)` or `U'` lies
in `[-η, 0]`. If `L` has at most `m` jumps in `[-η, η]` at each embedding, it is at most
`11 f (m (a + 1) + rank L · (W + 1))` times the length of `O / p`, where `f = k.f`. -/
lemma KummerChart.dualDefect_eq_zero_and_dualDefect_le [TopologicalSpace Γ] (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) (hk : k.IsUnramified) (hp : 5 ≤ p)
    {a η W : ℕ} {b : k.Letter → ℕ} {ε : k.Letter → ℤˣ}
    (h_height : ∀ i : k.Letter, b i + W + η ≤ (p - 3) * a) (hη : 1 ≤ η)
    (h_far : ∀ i : k.Letter, 6 * (a + η + W) < b i)
    (h_gap : ∀ i : k.Letter, NoMultipleNear p (6 * (a + η + W)) (b i)) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows η (-ε i) (b i) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows η (ε i) (b i) W (k.letterJumps ζ U' i)) :
    -- (a) the defect vanishes, if `U` and `U'` avoid `[-a, 0)` or `U'` lies in `[-η, 0]`
    ((∀ (g : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), u ∈ U g ∨ u ∈ U' g → u ∉ Ico (-a : ℤ) 0) ∨
        (∀ g : O →ₐ[ℤ_[p]] ℂ_[p], U' g ⊆ Icc (-η : ℤ) 0) →
      dualDefect (InClass ⊤ ⊥ U) L = 0) ∧
    -- (b) a bound for the defect, if at most `m` jumps lie in `[-η, η]`
    ∀ m : ℕ, (∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ∑ u ∈ Icc (-η : ℤ) η, jump L.ρ g u ≤ m) →
      dualDefect (InClass ⊤ ⊥ U) L ≤
        (11 * (k.f * (m * (a + 1) + finrank O L * (W + 1))) : ℕ) *
          length O (O ⧸ Ideal.span {(p : O)}) :=
  ⟨fun h_small ↦ dualDefect_eq_zero_iff.2 (k.crysCocycles_le_cupOrthogonal_of_no_small_neg_jump
      ζ ho hk hp h_height h_far h_gap hL hU hU' h_small),
    fun _ hm ↦ k.dualDefect_le_of_few_low_weights ζ ho hk hp h_height hη h_far h_gap hL hU hU' hm⟩

/-- Let `Γ → Gp p` be an open embedding, and let the root `ζ` assign the embeddings of `O` to the
letters of the chart `k`. Let `k` be unramified, `p ≥ 7`, `η ≥ 1` and `V + 4 η ≤ M`. Let `L` be
crystalline with jumps in `U'`, where `U` and `U'` lie at each letter in `[-η, η]` and in opposite
far windows of width `V`, which start at `b` at the b-letters (those with `IsBLetter i`) and at `G`
at the others, with `0 < G ≤ b`. If `b < K p ^ 2`, `2 G < K p` and `M ≤ K`, then
`p ^ (10⁴ (K + ⌊log_p (2 (b + M))⌋))` times any crystalline cocycle of `L` is orthogonal under cup
products to the crystalline cocycles of the crystalline lattices with jumps in `U`. -/
lemma KummerChart.hasCupExponent_any_pattern [TopologicalSpace Γ] (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) (hk : k.IsUnramified) (hp : 7 ≤ p)
    {η V M G b K : ℕ} {IsBLetter : k.Letter → Prop} [DecidablePred IsBLetter] {ε : k.Letter → ℤˣ}
    (hη : 1 ≤ η) (hM : V + 4 * η ≤ M) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter,
      FitsWindows η (-ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U' i))
    (hG_pos : 0 < G) (hGb : G ≤ b) (hbK : b < K * p ^ 2) (hGK : 2 * G < K * p) (hMK : M ≤ K) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K + p.log (2 * (b + M)))) :=
  fun x hx ↦ k.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_top le_rfl hL _ ⟨x, hx⟩
    fun _ _ P c ↦
    P.isScaledCupCoboundary_any_pattern hη hM hU hU' hk hp hG_pos hGb hbK hGK hMK c ⟨x, hx⟩

/-- Let `Γ → Gp p` be an open embedding, and let the root `ζ` assign the embeddings of `O` to the
letters of the chart `k`. Let `η ≥ 1`, and let `L` be crystalline with jumps in `U'`, where `U` and
`U'` lie at each letter in `[-η, η]` and in opposite far windows of width `V`, which start at `b` at
the b-letters (those with `IsBLetter i`) and at `G` at the others, with `G + V ≤ η`; so the low
window `[-η, η]` contains the far windows of the other letters. Suppose that no three b-letters
follow one another along the orbits of `letterFrob : i ↦ i ^ p` with both gaps between `1` and
`J ≥ 1`. Suppose also that either the chart is unramified with `p ≥ 7` and `10 p ^ J η ≤ b`, or the
sign `ε` is constant and `8 e ≤ p ^ (J + 1)`. Let `2 e (b + 5 η) ≤ p ^ (J + 1) δ` and
`20 (J + 1 + d) η + ⌊log_p (2 (b + 5 η))⌋ ≤ M`, where `e = k.e` is the ramification index and
`d = k.differentBound` is `0` for `e = 1` and `v_p(e) + 1` otherwise. Then
`p ^ (10³ (δ + (J + 1) M))` times any crystalline cocycle of `L` is orthogonal under cup products to
the crystalline cocycles of the crystalline lattices with jumps in `U`. -/
lemma KummerChart.hasCupExponent_sparse_thick [TopologicalSpace Γ] (k : KummerChart Γ)
    (ζ : k.LetterRoot O) (ho : IsOpenEmbedding Γ.overGp.toGp) {η V G b J M δ : ℕ}
    {IsBLetter : k.Letter → Prop} [DecidablePred IsBLetter] {ε : k.Letter → ℤˣ} (hη : 1 ≤ η)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter,
      FitsWindows η (-ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (ε i) (if IsBLetter i then b else G) V (k.letterJumps ζ U' i))
    (hG : G + V ≤ η) (hJ : 1 ≤ J)
    (h_sparse : ∀ i : k.Letter, ∀ s ∈ Icc 1 J, ∀ t ∈ Icc 1 J,
      IsBLetter i → IsBLetter ((k.letterFrob ^ s) i) → ¬IsBLetter ((k.letterFrob ^ (s + t)) i))
    (h_unramified_or_sign : (k.IsUnramified ∧ 7 ≤ p ∧ 10 * p ^ J * η ≤ b) ∨
      ((∀ i i' : k.Letter, ε i = ε i') ∧ 8 * k.e ≤ p ^ (J + 1)))
    (h_depth : k.e * (2 * (b + 5 * η)) ≤ p ^ (J + 1) * δ)
    (hM : 20 * (J + 1 + k.differentBound) * η + p.log (2 * (b + 5 * η)) ≤ M) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 3 * (δ + (J + 1) * M)) :=
  fun x hx ↦ k.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_top le_rfl hL _ ⟨x, hx⟩
    fun _ _ P c ↦ P.isScaledCupCoboundary_sparse_thick hη hU hU' hG hJ h_sparse
      h_unramified_or_sign h_depth hM c ⟨x, hx⟩

/-- Let `Γ → Gp p` be injective. Restricting a lattice `Y` to the subgroup `k.subgroup` of a chart
does not change the operator `linearFrob` of `(s, m)` on the potentially crystalline periods. -/
lemma KummerChart.linearFrob_comp_subtype (h_inj : Injective Γ.overGp.toGp)
    (Y : GalLattice O Γ) (s : k.subgroup) (m : ℕ) :
    linearFrob (MonoidHom.comp Y.ρ k.subgroup.subtype) s m = linearFrob Y.ρ s m := by
  have Dpcris_eq : Dpcris (MonoidHom.comp Y.ρ k.subgroup.subtype) = Dpcris Y.ρ := by
    rw [Dpcris, Dpcris, ← map_nearOne k.subgroup.subtype h_inj OverGp.isOpen_range]
    rfl
  rw [linearFrob, linearFrob, Dpcris_eq]
  rfl

/-- Let `Γ → Gp p` be bijective, let `d` be a tame chart with subgroup `d.subgroup` and ramification
index `d.e`, and let `Y` be potentially crystalline. The elements `s` of inertia
(`IsWeilPair (toGp s) 0`) act on the periods of `Y` by `linearFrob Y.ρ s 0`. If `X ^ d.e - 1` kills
all these operators (`IsKilledBy`), then those of inertia elements in `d.subgroup` are trivial. -/
lemma TameChart.linearFrob_eq_one (d : TameChart Γ) (h_bij : Bijective Γ.overGp.toGp)
    {Y : GalLattice O Γ} (hY : IsPotentiallyCrystalline Y.ρ)
    (h_killed : ∀ s : Γ, IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 (X ^ d.e - 1))
    (s : d.subgroup) (hs : IsWeilPair (toGp (s : Γ)) 0) : linearFrob Y.ρ s 0 = 1 := by
  -- On inertia `β = linearFrob Y.ρ · 0` is a homomorphism with open kernel that is killed by `d.e`.
  -- By tame inertia theory it is trivial on the stabiliser of the root `d.ϖ` of the uniformiser
  -- in inertia, which contains the inertia elements of `d.subgroup`.
  let J : Γ.G ≃* Gp p := .ofBijective toGp h_bij
  have toGp_symm (g : Gp p) : toGp (J.symm g) = g := J.apply_symm_apply g
  have weil (g : inertiaGroup (Gp p) (intQpBar p)) : IsWeilPair (toGp (J.symm g)) 0 := by
    simpa only [toGp_symm] using isWeilPair_zero_iff.2 g.prop
  let β : inertiaGroup (Gp p) (intQpBar p) →* End Bmax (TensorProduct ℤ_[p] Bmax Y) :=
    { toFun g := linearFrob Y.ρ (J.symm g) 0
      map_one' := by simpa using linearFrob_pow hY d.isWeilPair_tameGen 0
      map_mul' g g' := by simpa using linearFrob_mul hY (weil g) (weil g') }
  have ker_open : β.ker.IsOpen := by
    refine β.ker.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [continuous_subtype_val.tendsto 1
      (mem_comap'.1 hY.eventually_linearFrob_eq_one)] with g hg using hg (toGp_symm g) (weil g)
  have β_pow (g : inertiaGroup (Gp p) (intQpBar p)) : β g ^ d.e = 1 := by
    simpa [β, sub_eq_zero] using (h_killed _ (weil g)).2
  have stabilizer_le : MulAction.stabilizer (inertiaGroup (Gp p) (intQpBar p)) d.ϖ ≤ β.ker :=
    (isLocalGalois_padic.tame_inertia isUniformiser_ell (valuation_natCast_eq_one d.tame)
      d.varpi_pow_eq β ker_open β_pow).left
  simpa [β] using (stabilizer_le (d.apply_varpi s) : β ⟨J s, isWeilPair_zero_iff.1 hs⟩ = 1)

/-- Descent along a tame chart. Let `Γ → Gp p` be a surjective open embedding, `F` any filter on
`Γ`, and `d` a tame chart with subgroup `d.subgroup` and ramification index `d.e`. Let the lattice
`Y` lie in `InClass F K U`: its periods fixed near `1` and on a set of `F` span, its jumps at each
embedding `g` lie in `U g`, and each polynomial allowed by `K s` kills `s` on the periods, for `s`
in inertia. If `K s` allows `X ^ d.e - 1` at every `s` in inertia, then `Y` is crystalline over
`d.subgroup` with jumps in `U`: it lies in the class of the filter of the sets containing
`d.subgroup` and the empty relation `⊥`. -/
lemma TameChart.inClass_of_pow_sub_one [TopologicalSpace Γ]
    (ho : IsOpenEmbedding Γ.overGp.toGp) {F : Filter Γ}
    (d : TameChart Γ) (h_surj : Surjective Γ.overGp.toGp)
    {K : Γ → O[X] → Prop} (hK : ∀ s : Γ, IsWeilPair (toGp s) 0 → K s (X ^ d.e - 1))
    (Y : GalLattice O Γ) (hY : InClass F K U Y) : InClass (map d.subgroup.subtype ⊤) ⊥ U Y := by
  have h_inertia (s : d.subgroup) (hs : IsWeilPair (toGp s) 0) :
      linearFrob (MonoidHom.comp Y.ρ d.subgroup.subtype) s 0 = 1 := by
    rw [d.linearFrob_comp_subtype ho.injective, d.linearFrob_eq_one ⟨ho.injective, h_surj⟩
      hY.isPotentiallyCrystalline (fun t ht ↦ hY.isKilledBy_of_isWeilPair (hK t ht) ht) s hs]
  -- A potentially crystalline lattice on which inertia acts trivially is crystalline.
  have h_adm : IsAdmissible Y.ρ (map d.subgroup.subtype ⊤) :=
    (isAdmissible_comp_iff d.subgroup.subtype OverGp.isOpen_range).1
      ((hY.isPotentiallyCrystalline.comp d.subgroup.subtype).isCrystalline_of_inertia_fixes
        h_inertia)
  exact ⟨h_adm.mono (sup_le d.nearOne_le le_rfl), hY.mem_of_jump_ne_zero, fun _ _ ↦ False.elim⟩

/-- If `Γ` maps onto `Gp p` and the number `r` is less than the prime `p`, there is a tame chart
whose ramification index is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`. -/
lemma exists_tameChart_e_eq_lcm (h_surj : Surjective Γ.overGp.toGp) (hr : r < p) :
    ∃ d : TameChart Γ, d.e = (Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 := by
  refine exists_tameChart h_surj ⟨r.factorial, r.factorial_pos⟩
    (fun h_dvd ↦ hr.not_ge (l.out.dvd_factorial.1 h_dvd)) (Finset.lcm_dvd fun i hi ↦ ?_)
  exact Nat.pow_sub_one_dvd_pow_sub_one p (Nat.dvd_factorial (by grind) (mem_Icc.1 hi).2)

/-- The number `differentBound` of a tame chart is at most `1`, since `p` does not divide the
ramification index. -/
lemma TameChart.differentBound_le_one (d : TameChart Γ) : d.differentBound ≤ 1 := by
  have h0 : padicValNat p d.e = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd d.tame
  rw [KummerChart.differentBound]
  split_ifs
  · exact zero_le_one
  · omega

/-- If `b + n < q`, then `q` divides no nonzero integer within distance `n` of `0`, `b` or `-b`. -/
lemma noMultipleNear_of_add_lt {q n b : ℕ} (h_lt : b + n < q) : NoMultipleNear q n b :=
  fun _ hy_ne hy_near h_dvd ↦ hy_ne (Int.eq_zero_of_abs_lt_dvd h_dvd (by grind))

/-- An element of `[-η, η] ∪ ε [b, b + W]` is at most `b + W + η`. -/
lemma FitsWindows.le_add_add {η b W : ℕ} {ε : ℤˣ} {V : Finset ℤ}
    (hV : FitsWindows η ε b W V) {u : ℤ} (hu : u ∈ V) : u ≤ b + W + η := by
  grind

/-- Let the set `V` lie in `[-η, η] ∪ -ε [b, b + W]` and `V'` in `[-η, η] ∪ ε [b, b + W]`, for a
sign `ε`. At most one of `v ∈ V` and `v' ∈ V'` is below `-η`, so `-(v + v') ≤ b + W + 2 η`. -/
lemma FitsWindows.neg_add_le_of_opposite {η b W : ℕ} {ε : ℤˣ} {V V' : Finset ℤ}
    (hV : FitsWindows η (-ε) b W V) (hV' : FitsWindows η ε b W V') {v v' : ℤ}
    (hv : v ∈ V) (hv' : v' ∈ V') : -(v + v') ≤ b + W + 2 * η := by
  have h_window : (-η ≤ v ∧ v ≤ η) ∨ (-(ε : ℤ) = 1 ∧ b ≤ v ∧ v ≤ b + W) ∨
      (-(ε : ℤ) = -1 ∧ b ≤ -v ∧ -v ≤ b + W) := hV v hv
  have h_window' : (-η ≤ v' ∧ v' ≤ η) ∨ ((ε : ℤ) = 1 ∧ b ≤ v' ∧ v' ≤ b + W) ∨
      ((ε : ℤ) = -1 ∧ b ≤ -v' ∧ -v' ≤ b + W) := hV' v' hv'
  omega

/-- Let `Γ → Gp p = Gal(ℚ̄_p / ℚ_p)` be a surjective open embedding. For each `s` in inertia let
`K s` be a tame type: it holds for `X ^ e - 1`, with `e` the least common multiple of the
`p ^ i - 1` for `1 ≤ i ≤ r`, and for a monic polynomial over `ℤ_[p]` of degree at most `N`. A
lattice lies in `InClass F K U` if its periods fixed on a neighbourhood of `1` that belongs to the
filter `F` span, its Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`, and each polynomial
allowed by `K s` kills `s` on its periods, for `s` in inertia. Let `L` lie in the class for `U'` and
`s ↦ K s⁻¹`. If `U` and `U'` lie at each embedding in `[-η, η]` and in the opposite far windows
`∓ε [b, b + W]`, and `p > b + 6 (W + η) + r² (N + 1)² + 2`, then
`p ^ (3 r² (N + 1)² + 150 (η + W + 1))` times any crystalline cocycle of `L` has cup product a
coboundary with every crystalline cocycle of a lattice in `InClass F K U` paired with `L`. -/
lemma hasCupExponent_of_isTameType [TopologicalSpace Γ] (ho : IsOpenEmbedding Γ.overGp.toGp)
    (h_surj : Surjective Γ.overGp.toGp) {F : Filter Γ} {K : Γ → O[X] → Prop}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (hK : ∀ s : Γ, IsWeilPair (toGp s) 0 → IsTameType p r N (K s)) {η W b : ℕ} {ε : ℤˣ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η (-ε) b W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], FitsWindows η ε b W (U' g))
    (hp : b + 6 * (W + η) + r ^ 2 * (N + 1) ^ 2 + 2 < p) :
    HasCupExponent (InClass F K U) L (3 * (r ^ 2 * (N + 1) ^ 2) + 150 * (η + W + 1)) := by
  -- Take a tame chart `d` of ramification index `e = lcm (p ^ i - 1)`, `1 ≤ i ≤ r`, over which all
  -- lattices of the class become crystalline, and apply `isScaledCupCoboundary_of_killsCokernel`
  -- with `a = 0` and `κ = r ^ 2 * (N + 1) ^ 2`. The three cokernels are killed by `p ^ κ` thanks to
  -- `TameChart.killsCokernel_of_isKilledBy`, which asks for a monic `q` killing the tame
  -- generator, `e ≤ p ^ r ^ 2` and `r ^ 2 * (q.natDegree + 1) ≤ κ`.
  have r_le : r ≤ r ^ 2 * (N + 1) ^ 2 :=
    (Nat.le_self_pow two_ne_zero r).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨d, he⟩ : ∃ d : TameChart Γ, d.e = (Icc 1 r).lcm fun i : ℕ ↦ p ^ i - 1 :=
    exists_tameChart_e_eq_lcm h_surj (by omega)
  have he_le : d.e ≤ p ^ r ^ 2 := he.trans_le (lcm_pow_sub_one_le l.out.one_lt r)
  have h_pow (s : Γ) (hs : IsWeilPair (toGp s) 0) : K s (X ^ d.e - 1) := by
    simpa only [he] using (hK s hs).left
  -- Monic polynomials of degree at most `N` in `K s` and `K s⁻¹`, `s` the tame generator: `q` kills
  -- `s` on the lattices `Y` of the class, `q'` kills `s` on `L`.
  obtain ⟨-, q, hq, hq_deg, hKq⟩ : IsTameType p r N (K d.tameGen) := hK _ d.isWeilPair_tameGen
  obtain ⟨-, q', hq', hq'_deg, hKq'⟩ : IsTameType p r N (K d.tameGen⁻¹) :=
    hK _ d.isWeilPair_tameGen.inv
  have class_le : InClass F K U ≤ InClass (map d.subgroup.subtype ⊤) ⊥ U :=
    d.inClass_of_pow_sub_one ho h_surj h_pow
  have hL_crys : InClass (map d.subgroup.subtype ⊤) ⊥ U' L :=
    d.inClass_of_pow_sub_one ho h_surj (fun s hs ↦ h_pow s⁻¹ hs.inv) L hL
  let ζ : d.LetterRoot O := ⟨1, one_pow _⟩
  refine fun x hx ↦ d.toKummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary ζ ho le_rfl
    class_le hL_crys _ ⟨x, hx⟩ fun Y hY P c ↦ ?_
  -- A monic polynomial `q''` of degree at most `N ^ 2` kills the generator on the dual of `Y ⊗ L`.
  obtain ⟨q'', hq'', hq''_deg, h_killed⟩ : ∃ q'' : ℤ_[p][X], q''.Monic ∧
      q''.natDegree ≤ q'.natDegree * q.natDegree ∧
      IsKilledBy (Y.tensor L).tateDual.ρ d.tameGen 0 (q''.map (algebraMap ℤ_[p] O)) := by
    simpa only [inv_inv] using exists_isKilledBy_tateDual_tensor hY hL
      d.isWeilPair_tameGen.inv hq' hq hKq' (by rwa [inv_inv])
  have h_window (i : d.Letter) : FitsWindows η (-ε) b W (d.letterJumps ζ U i) :=
    d.fitsWindows_letterJumps ζ hU i
  have h_window' (i : d.Letter) : FitsWindows η ε b W (d.letterJumps ζ U' i) :=
    d.fitsWindows_letterJumps ζ hU' i
  -- All jumps of the three sides are at most `b + 6 (W + η)`.
  have window_le {s : ℤˣ} {V : Finset ℤ} (hV : FitsWindows η s b W V) :
      ∀ u ∈ V, u ≤ (b + 6 * (W + η) : ℕ) := fun u hu ↦ (hV.le_add_add hu).trans (by omega)
  -- The jumps of the Tate dual side are `0` and the `-(v + v') - 1`.
  have tateDual_le (i : d.Letter) :
      ∀ u ∈ P.tateDualSide.jumpSet i, u ≤ (b + 6 * (W + η) : ℕ) := by
    refine d.le_of_mem_jumpSet_tateDualSide ζ P (by positivity) fun v hv v' hv' ↦ ?_
    have neg_add_le : -(v + v') ≤ b + W + 2 * η :=
      (h_window i).neg_add_le_of_opposite (h_window' i) hv hv'
    omega
  have cost_le {n : ℕ} (hn : n ≤ N * N + N) : r ^ 2 * (n + 1) ≤ r ^ 2 * (N + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h_gap : NoMultipleNear p (6 * (0 + η + W)) b := noMultipleNear_of_add_lt (by omega)
  refine P.isScaledCupCoboundary_of_killsCokernel (a := 0) (κ := r ^ 2 * (N + 1) ^ 2)
    (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun _ ↦ h_gap) h_window h_window' (.inl (by simp))
    ?_ c ⟨x, hx⟩
  · exact d.killsCokernel_of_isKilledBy h_killed tateDual_le hq'' he_le hp (cost_le (by nlinarith))
  · exact d.killsCokernel_of_isKilledBy (hY.isKilledBy_of_isWeilPair hKq d.isWeilPair_tameGen)
      (fun i ↦ window_le (h_window i)) hq he_le hp (cost_le (by omega))
  · exact d.killsCokernel_of_isKilledBy (hL.isKilledBy_of_isWeilPair hKq' d.isWeilPair_tameGen)
      (fun i ↦ window_le (h_window' i)) hq' he_le hp (cost_le (by omega))
  · show 3 * (r ^ 2 * (N + 1) ^ 2 + (8 * (6 * (0 + η + W)) + 4) * d.differentBound) ≤
      3 * (r ^ 2 * (N + 1) ^ 2) + 150 * (η + W + 1)
    grw [d.differentBound_le_one]
    lia

end New.Lift

end GrhPort1

-- New.Congruences.LocalLoss.CrystallineCocycles
section GrhPort2

/-!
# Crystalline cocycles and the defect of a crystalline lattice at a place above ℓ

This file gives local estimates at a place above ℓ for the module `New.Period.crysCocycles` of
crystalline cocycles of a Galois lattice `L` over a coefficient ring `O`. Throughout, the instance
`OverGp Γ ℓ` gives a homomorphism j from `Γ` to G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ) with open image.
`New.CoeffRing.normLength` normalises lengths so that `O / ℓ` has length `1`. For a crystalline
lattice, the defect `New.Lift.dualDefect` for a class of lattices is the length of the cocycles
modulo those in the annihilator `New.Lift.cupOrthogonal` of the lattices in the class. This file
computes the rank of the crystalline cocycles and bounds the normalised defect of a lattice whose
jumps lie in windows, under the size conditions `New.Selmer.CrystallineSizes`.

## Main definitions and results

* `New.Selmer.finrank_crysCocycles_eq_add_neg_jumps`: the rank is `rank L` plus the number of
  negative Hodge–Tate jumps at the embeddings that belong to the place.
* `New.Selmer.normLength_dualDefect_le_of_hasCupExponent`: if a power ℓ^k carries the cocycles into
  the annihilator of a class of lattices, as `New.Lift.HasCupExponent` says, then the defect is
  bounded in terms of k.
* `New.Selmer.normLength_dualDefect_le_of_crystallineSizes`: the defect is bounded in terms of the
  crystalline loss `New.Selmer.crystallineLoss`, uniformly in `ℓ`.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.crysCocycles`: Z_f(T), the module, over the coefficient ring, of maps c: Γ → T such
  that some y in B⊗T has 1⊗c(g) = gy − y for all g.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.

## Relation to the literature

See `New.Congruences.LocalLoss.CrystallineDefect` for related work.
-/

/-!
## Rank of crystalline cocycles and a length bound

`New.Period.HasJumps ρ γ J` says that `J` is the multiset of jumps at the coefficient embedding `γ`.
-/

namespace New.Selmer

export Lift (InClass)

open Lift Period crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ : Type} {n : Type} [Group Γ] [Fintype n]
  [DecidableEq n] [𝒥 : OverGp Γ ℓ] {R : Type} [CommRing R] [Algebra ℤ_[ℓ] R] [TopologicalSpace Γ]
  {L : GalLattice O Γ}

/-- The Γ-lattice over R given by the module R^n with Γ acting through the matrix representation
ρ. -/
noncomputable abbrev matrixLattice (ρ : Γ →* Matrix n n R) : GalLattice R Γ where
  Carrier := n → R
  ρ := actionRep R (n → R) ρ

open scoped Classical in
/-- Let `E` be a CM field containing a primitive `5040`-th root of unity, `e` an embedding of `E`
into `ℚ̄_ℓ`, and let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of
`G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E` (`h_group`). Let `O` be the ring of integers of a finite
Galois extension of `ℚ_ℓ` and `L` a potentially crystalline `O`-lattice with action of `Γ`. For `g`
in `G_ℓ`, `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O` into `ℂ_ℓ`, and
`complexEmbeddingOf e g` is the complex embedding `ι⁻¹ ∘ g⁻¹ ∘ e` of `E`, with `ι : ℂ ≃ ℚ̄_ℓ` the
isomorphism fixed by `PadicIso ℓ`. Suppose that for each `g` the Hodge–Tate jumps of `L` at the
first are the multiset `J` at the second. Then the rank of the module of crystalline cocycles of `L`
is `rank L` plus the number of negative jumps, summed over the distinct embeddings `ι⁻¹ ∘ g⁻¹ ∘ e`
of `E`.

A case of the Bloch–Kato rank formula for crystalline cocycles. -/
lemma finrank_crysCocycles_eq_add_neg_jumps {E : Type*} [Field E] [CMFieldWithRoot5040 E]
    {e : E →+* PadicAlgCl ℓ} [PadicIso ℓ] (h_group : IsCompletionGroup e 𝒥.toGp)
    (h_crys : IsPotentiallyCrystalline L.ρ) {J : (E →+* ℂ) → Multiset ℤ}
    (hJ : ∀ g : Gp ℓ, HasJumps L.ρ (coefficientEmbedding O g) (J (complexEmbeddingOf e g))) :
    finrank O (crysCocycles L.ρ) =
      finrank O L + ∑ σ : E →+* ℂ with ∃ g : Gp ℓ, complexEmbeddingOf e g = σ,
        (J σ).countP (· < 0) := by
  -- Apply the rank formula over `ℤ_ℓ`, count the jumps in two ways, and divide by `[O : ℤ_ℓ]`.
  have : Module.Finite O (crysCocycles L.ρ) := fg h_crys
  -- Every embedding `φ` of `O` is `coefficientEmbedding O (s φ)`; `K φ` are the jumps at `φ`.
  choose s hs using coefficientEmbedding_surjective (O := O)
  choose K hK using fun φ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦
    (h_crys.exists_hasJumps φ).imp fun _ h_jumps ↦ h_jumps.2
  -- `r σ` is an element of the Galois group with `complexEmbeddingOf e (r σ) = σ`.
  let r : range (complexEmbeddingOf e) → Gp ℓ := rangeSplitting (complexEmbeddingOf e)
  -- Over `ℤ_ℓ` the jumps are those at all the embeddings of `O` together.
  have jumps_sum : HasJumps (overZp L.ρ) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) (∑ φ, K φ) := fun u ↦ by
    simpa [← h_crys.sum_jump_eq_jump_overZp.1 u, count_sum'] using
      sum_congr rfl fun φ _ ↦ hK φ u
  have K_eq (g : Gp ℓ) : K (coefficientEmbedding O g) = J (complexEmbeddingOf e g) :=
    ext' fun u ↦ (hK (coefficientEmbedding O g) u).symm.trans (hJ g u)
  -- `φ ↦ coefficientEmbedding O (g * s φ)` permutes the embeddings of `O`.
  have sum_K (g : Gp ℓ) : ∑ φ, K (coefficientEmbedding O (g * s φ)) = ∑ φ, K φ := by
    refine (Function.Injective.bijective_of_finite fun φ ψ h_eq ↦ ?_).sum_comp K
    -- Both sides are `g` applied to the values of `s φ` and `s ψ`, and `g` is injective.
    rw [← hs φ, ← hs ψ]
    simpa [coefficientEmbedding, ext_iff] using h_eq
  -- `σ ↦ complexEmbeddingOf e (r σ * g)` permutes the embeddings of the place.
  have sum_J (g : Gp ℓ) :
      ∑ σ, J (complexEmbeddingOf e (r σ * g)) = ∑ σ : range (complexEmbeddingOf e), J σ := by
    let perm (σ : range (complexEmbeddingOf e)) : range (complexEmbeddingOf e) :=
      ⟨complexEmbeddingOf e (r σ * g), r σ * g, rfl⟩
    refine (Function.Injective.bijective_of_finite (f := perm) fun σ τ ↦ ?_).sum_comp (J ·)
    simp [perm, r, Subtype.ext_iff, ← apply_rangeSplitting, h_group.complexEmbeddingOf_eq_iff]
  -- Sum the jumps at `coefficientEmbedding O (r σ * s φ)` first over `φ`, then over `σ`; there are
  -- `𝒥.toGp.range.index` embeddings `σ` and `finrank ℤ_[ℓ] O` embeddings `φ`.
  have double_count :
      𝒥.toGp.range.index • ∑ φ, K φ = finrank ℤ_[ℓ] O • ∑ σ : range (complexEmbeddingOf e), J σ :=
    calc _ = ∑ σ, ∑ φ, K (coefficientEmbedding O (r σ * s φ)) := by
          simp [sum_K, h_group.index_eq_card_range]
      _ = ∑ φ, ∑ σ, K (coefficientEmbedding O (r σ * s φ)) := sum_comm
      _ = _ := by simp [K_eq, sum_J, card_algHom_eq_finrank]
  -- Multiplied by `[O : ℤ_ℓ]`, the ranks become ranks over `ℤ_ℓ`. There `crysCocycles.finrank_eq`
  -- gives the rank of `L` plus the index times the number of negative jumps, which `double_count`
  -- evaluates.
  have h_neg : 𝒥.toGp.range.index * (∑ φ, K φ).countP (· < 0) =
      finrank ℤ_[ℓ] O *
        ∑ σ : E →+* ℂ with ∃ g : Gp ℓ, complexEmbeddingOf e g = σ, (J σ).countP (· < 0) := by
    simpa [← coe_countPAddMonoidHom, sum_set_coe, ← filter_mem_univ_eq_toFinset] using
      congrArg (countP (· < 0)) double_count
  refine Nat.mul_left_cancel (finrank_pos (R := ℤ_[ℓ]) (M := O)) ?_
  rw [mul_add, finrank_mul_finrank, finrank_mul_finrank, (finrank_eq h_crys jumps_sum).2, h_neg]

/-- From an exponent to the defect. Let `L` be potentially crystalline, and let `ℓ ^ k` carry the
crystalline cocycles of `L` into `cupOrthogonal 𝒬 L`, the functions orthogonal to the lattices in
`𝒬` under the cup product (this is `HasCupExponent 𝒬 L k`). The defect `dualDefect 𝒬 L` is the
length of the crystalline cocycles modulo `cupOrthogonal 𝒬 L`. Then this defect, normalised so that
`O / ℓ` has length `1` (`normLength`), is at most `y` times the index of the image of `Γ` under
`𝒥.toGp` in `G_ℓ`, for any `y ≥ 2 k · rank L`. -/
lemma normLength_dualDefect_le_of_hasCupExponent {k : ℕ} (hL : IsPotentiallyCrystalline L.ρ)
    {𝒬 : GalLattice O Γ → Prop} {y : NNReal}
    (hy : finrank O L * (2 * k) ≤ y) (h_exp : HasCupExponent 𝒬 L k) :
    O.normLength (dualDefect 𝒬 L) ≤ 𝒥.toGp.range.index * y := by
  -- The defect is the length of a quotient of `crysCocycles / ℓ ^ k`, that is of `(O / ℓ ^ k) ^ r`,
  -- with `r` the `O`-rank of `crysCocycles`; this has normalised length `r * k`. Bloch–Kato bounds
  -- `r` by `2 * index * rank L`.
  have : Module.Finite O (crysCocycles L.ρ) := fg hL
  obtain ⟨K, hK_card, hK⟩ := hL.exists_hasJumps (ρ := overZp L.ρ) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ])
  set m : ℕ := 𝒥.toGp.range.index
  have hm : 0 < m := (𝒥.toGp.range.quotient_finite_of_isOpen 𝒥.isOpen_range.out).card_pos
  -- The rank over `ℤ_ℓ`: at most `rank L` of the jumps `K` are negative.
  have h_rankZ : finrank ℤ_[ℓ] (crysCocycles L.ρ) ≤ 2 * (m * finrank ℤ_[ℓ] L) :=
    calc _ = finrank ℤ_[ℓ] L + m * K.countP (· < 0) := (finrank_eq hL hK).2
      _ ≤ finrank ℤ_[ℓ] L + m * finrank ℤ_[ℓ] L := by grw [countP_le_card, hK_card]
      _ ≤ _ := by linarith [Nat.le_mul_of_pos_left (finrank ℤ_[ℓ] L) hm]
  -- The rank over `O`: divide by the degree of `O` over `ℤ_ℓ`.
  have h_rank : finrank O (crysCocycles L.ρ) ≤ 2 * (m * finrank O L) := by
    rw [← finrank_mul_finrank ℤ_[ℓ] O, ← finrank_mul_finrank ℤ_[ℓ] O L] at h_rankZ
    exact le_of_mul_le_mul_left (by linarith) (finrank_pos (R := ℤ_[ℓ]) (M := O))
  let I : Ideal O := Ideal.span {(ℓ : ↑O) ^ k}
  have h_sub : I • ⊤ ≤ (cupOrthogonal 𝒬 L).submoduleOf (crysCocycles L.ρ) := by
    rw [ideal_span_singleton_smul]
    rintro _ ⟨c, -, rfl⟩
    exact h_exp _ c.2
  calc _ ≤ O.normLength (length O (crysCocycles L.ρ ⧸ I • (⊤ : Submodule O _))) := by
        grw [dualDefect, relLength, length_le_of_surjective _ (factor_surjective h_sub)]
    _ = finrank O (crysCocycles L.ρ) * k := by
      rw [← (quotTensorEquivQuotSMul (crysCocycles L.ρ) I).length_eq,
        (equivFinsuppOfBasisRight (M := O ⧸ I) (finBasis O (crysCocycles L.ρ))).length_eq]
      simp [I]
    _ ≤ m * (finrank O L * (2 * k)) := mod_cast by linarith [Nat.mul_le_mul_right k h_rank]
    _ ≤ m * y := mul_le_mul_right (mod_cast hy) _

end New.Selmer

/-!
## The defect of a crystalline lattice with jumps in a window

`New.Lift.FitsWindows η ε b W U` says that the jump set `U` lies in the union of the low window
`[-η, η]` and the far window `ε [b, b + W]`.
-/

section CrystallineBound

open New Lift Nat Module Finset Period Real

/-- The crystalline loss `crystallineLoss h b ℓ` is the `ℓ`-adic valuation of `(2 b)!` times the
`h³`-th power of the product of the positive integers in `(b - 30 h³, b + 30 h³]`. If `ℓ ^ n`
divides this number, then `n ≤ crystallineLoss h b ℓ`. -/
lemma New.Selmer.le_crystallineLoss_of_pow_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : ℓ ^ n ∣ (2 * b)! * (∏ k ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), k) ^ h ^ 3) :
    n ≤ crystallineLoss h b ℓ := by
  rwa [crystallineLoss, Nat.padicValNat_def,
    ← multiplicity_dvd_iff_le (by simp [factorial_ne_zero, prod_eq_zero_iff])]

/-- The bound `2 b < ℓ (crystallineLoss h b ℓ + 1)` on the crystalline loss `crystallineLoss h b ℓ`,
the `ℓ`-adic valuation of `(2 b)! (∏ k) ^ h³`, where `k` runs over the positive integers in
`(b - 30 h³, b + 30 h³]`. The factor `(2 b)!` alone gives it. -/
lemma New.Selmer.two_mul_lt_mul_crystallineLoss_succ {ℓ : ℕ} [hp : ThePrime ℓ] (h b : ℕ) :
    2 * b < ℓ * (crystallineLoss h b ℓ + 1) := by
  have h_val : padicValNat ℓ (2 * b)! ≤ crystallineLoss h b ℓ := by
    rw [Nat.padicValNat_def]
    exact le_crystallineLoss_of_pow_dvd ((pow_multiplicity_dvd ℓ (2 * b)!).mul_right _)
  have h_div : 2 * b / ℓ ≤ padicValNat ℓ (2 * b)! := by
    rw [Nat.padicValNat_def, ← multiplicity_mul_div_factorial, multiplicity_factorial_mul]
    exact Nat.le_add_left _ _
  calc 2 * b < ℓ * (2 * b / ℓ + 1) := lt_mul_div_succ _ hp.out.pos
    _ ≤ ℓ * (crystallineLoss h b ℓ + 1) := by grw [h_div, h_val]

/-- If `ℓ` divides some positive integer in `(b - 30 h³, b + 30 h³]`, then the crystalline loss
`crystallineLoss h b ℓ` is at least `h³`. -/
lemma New.Selmer.cube_le_crystallineLoss_of_dvd {ℓ h b n : ℕ} [ThePrime ℓ]
    (hn : n ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)) (hℓ : ℓ ∣ n) : h ^ 3 ≤ crystallineLoss h b ℓ :=
  le_crystallineLoss_of_pow_dvd
    ((pow_dvd_pow_of_dvd (hℓ.trans (dvd_prod_of_mem _ hn)) _).mul_left _)

/-- If `H ≤ 4 b` and `2 log (4 b) < m`, then `⌊log_ℓ H⌋ < m`, because `log ℓ ≥ 1 / 2`. -/
lemma New.Selmer.natLog_lt_of_two_mul_log_lt {ℓ H b m : ℕ} [hp : ThePrime ℓ]
    (hm : 2 * Real.log (4 * b : ℝ) < m) (hH : H ≤ 4 * b) : ℓ.log H < m := by
  have h_half : (2 : ℝ)⁻¹ ≤ Real.log ℓ := by
    grw [← hp.out.two_le, cast_two, ← one_sub_inv_le_log_of_pos two_pos]
    norm_num
  have h_nonneg : 0 ≤ Real.log (4 * b : ℝ) := by exact_mod_cast log_natCast_nonneg (4 * b)
  rw [← Nat.cast_lt (α := ℝ)]
  calc (ℓ.log H : ℝ) ≤ ℓ.log (4 * b) := by grw [hH]
    _ ≤ logb ℓ (4 * b : ℕ) := natLog_le_logb _ _
    _ = Real.log (4 * b : ℝ) / Real.log ℓ := by simp [logb]
    _ ≤ Real.log (4 * b : ℝ) / 2⁻¹ := by gcongr
    _ = 2 * Real.log (4 * b : ℝ) := by ring
    _ < m := hm

/-- Suppose that `ℓ > G + δ + n` divides no integer in `(b - c, b + c]` and that `δ + n < c`. Then
`NoMultipleNear ℓ n a` holds for `a = b + δ` and for `a = G + δ`: `ℓ` divides no nonzero integer
within `n` of `0` or `± a`. -/
lemma New.Selmer.noMultipleNear_of_forall_not_dvd {ℓ n G b c δ a : ℕ} (h_large : G + δ + n < ℓ)
    (hc : δ + n < c) (h_not : ∀ u ∈ Ioc (b - c) (b + c), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    Lift.NoMultipleNear ℓ n a := by
  intro u hu₀ hu h_dvd
  -- a nonzero multiple of `ℓ` is too large for the windows at `0` and `± (G + δ)`
  have h_le : ℓ ≤ u.natAbs := Int.natAbs_le_of_dvd_ne_zero h_dvd hu₀
  refine h_not u.natAbs ?_ (Int.natCast_dvd.mp h_dvd)
  simp only [abs_le, mem_Ioc] at hu ⊢
  omega

/-- The size conditions of the crystalline bound: `Q² ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `log b ≪ m` and
`Q η ≪ h³`, with `δ < η`. Here `A ≪ B` stands for `99 A ≤ B`, except in the logarithmic one. -/
structure New.Selmer.CrystallineSizes (Q m h G b δ η W : ℕ) : Prop where
  /-- The bound `Q` for small primes is positive. -/
  bound_pos : 0 < Q
  /-- `Q² ≪ h`, with room for the width `W` of the far windows and for `m`. -/
  sq_le : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h
  /-- `h³ ≪ G`. -/
  cube_le : 99 * h ^ 3 ≤ G
  /-- `h³ G ≪ b`. -/
  mul_cube_le : 99 * (G * h ^ 3 + G) ≤ b
  /-- `2 log (4 b) < m`. -/
  log_lt : 2 * Real.log (4 * b : ℝ) < m
  /-- The shift `δ` of the far windows is less than the radius `η` of the low window. -/
  shift_lt : δ < η
  /-- `Q η ≪ h³`, with room for `W Q` and `h`. -/
  low_le : 99 * ((η + W) * Q + η + h) ≤ h ^ 3

/-- The lattice `L` has few low jumps: at each embedding the negative members of `U` and `U'` are
at most `-h / 2`, and at most `μ` jumps of `L` lie in `[-η, η]`. -/
structure New.Selmer.HasFewLowJumps {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ]
    {O : CoeffRing ℓ} (L : GalLattice O Γ) (h μ η : ℕ) (U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) :
    Prop where
  /-- The negative members of `U g` and `U' g` are at most `-h / 2`. -/
  two_mul_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) (hu : u < 0) (h_mem : u ∈ U g ∨ u ∈ U' g) :
    2 * u ≤ -h
  /-- At most `μ` jumps of `L` at `g`, counted with multiplicity, lie in `[-η, η]`. -/
  sum_jump_le (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∑ u ∈ Icc (-η : ℤ) η, jump L.ρ g u ≤ μ

/-- `LettersReadThick k letter th ε Q h T s`: for embeddings `g` indexed by `ι`, with thickness
`th g` and sign `ε g`, the value `letter g` in `ℂ_ℓ` determines both by the functions `T` and `s`,
at thick `g` and, if `Q < ℓ`, at every `g`. Here `k` is a Kummer chart, the prime `ℓ` is small if
`ℓ ≤ Q`, and `h` bounds the ramification. The degree of `k` is the index of `Γ`, the chart is
unramified with `ℓ ≥ 7`, or `ℓ ≤ Q` and all signs agree; for `ℓ ≤ Q` thick letters are sparse. -/
structure New.Selmer.LettersReadThick {ℓ : ℕ} [ThePrime ℓ] {Γ : GroupOverGp ℓ}
    (k : KummerChart Γ) {ι : Type} (letter : ι → ℂ_[ℓ]) (th : ι → Prop) (ε : ι → ℤˣ) (Q h : ℕ)
    (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ) : Prop where
  /-- The degree `e f` of the chart is the index of the image of `Γ` in `G_ℓ`. -/
  e_mul_f_eq_index : k.e * k.f = Γ.overGp.toGp.range.index
  /-- The ramification `e` of the chart is at most `h`. -/
  e_le : k.e ≤ h
  /-- The letter reads thickness at thick embeddings, and at all embeddings if `Q < ℓ`. -/
  thick_iff (g : ι) (hg : th g ∨ Q < ℓ) : th g ↔ T (letter g)
  /-- The letter reads the sign at thick embeddings, and at all embeddings if `Q < ℓ`. -/
  sign_eq (g : ι) (hg : th g ∨ Q < ℓ) : ε g = s (letter g)
  /-- The chart is unramified with `ℓ ≥ 7`, or `ℓ ≤ Q` and all letters have the same sign. -/
  isUnramified_or_sign_eq : k.IsUnramified ∧ 7 ≤ ℓ ∨ ℓ ≤ Q ∧ ∀ z z' : ℂ_[ℓ], s z = s z'
  /-- For `ℓ ≤ Q` no three thick letters, that is letters with `T`, follow one another at
  distances `≤ log_ℓ h³` in an orbit of `z ↦ z ^ ℓ`. -/
  not_thick_pow (hℓ : ℓ ≤ Q) (z : ℂ_[ℓ]) (a : ℕ) (ha : a ∈ Icc 1 (ℓ.log (h ^ 3))) (a' : ℕ)
    (ha' : a' ∈ Icc 1 (ℓ.log (h ^ 3))) (hz : T z) (hz' : T (z ^ ℓ ^ a)) : ¬T (z ^ ℓ ^ (a + a'))

open scoped Classical in
/-- Let `k` be a Kummer chart of `Γ`. Its letters `i` are the units of `𝔽_{ℓ^f}`, and
`ω = theta (k.letterTeich i)` is the root of unity in `ℂ_ℓ` that Fontaine's map `θ` gives to the
Teichmüller lift of `i`; `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`. `FitsWindows η ε a W V` says
`V ⊆ [-η, η] ∪ ε · [a, a + W]`. Let the jump sets `U g` fit the windows with sign `ε g`, with
`a = b + δ` at thick `g` (`th g`) and `a = G + δ` at thin ones, and let `g ζ` determine thickness
and sign through `T` and `s` at thick `g`, and at all `g` if `Q < ℓ`. Then `k.letterJumps ζ U i`,
the union of `{0}` and the `U g` with `g ζ = ω`, fits the windows given by `T ω` and `s ω`, with the
low window widened to `[-2 G, 2 G]` if `ℓ ≤ Q`: it holds the old low window as `η ≤ G`, and the far
windows of the thin `g` as `δ + W ≤ G`. -/
lemma New.Selmer.fitsWindows_letterJumps {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    {O : CoeffRing ℓ} {k : KummerChart Γ} {ζ : k.LetterRoot O} {Q G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_thick : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → (th g ↔ T (g ζ)))
    (h_sign : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], th g ∨ Q < ℓ → ε g = s (g ζ))
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U g))
    (hη : η ≤ G) (hW : δ + W ≤ G) (i : k.Letter) :
    FitsWindows (if ℓ ≤ Q then 2 * G else η) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i) := by
  intro u hu
  obtain rfl | hu := mem_insert.1 hu
  · exact .inl ⟨by omega, by omega⟩
  obtain ⟨g, h_letter, hu_g⟩ :
      ∃ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], g ζ = theta (k.letterTeich i) ∧ u ∈ U g := by
    simpa using mem_biUnion.1 hu
  -- `u` is in the low window or in the far window of `g`, as `FitsWindows` says.
  have h_win := hU g u hu_g
  rw [← h_letter]
  by_cases h_read : th g ∨ Q < ℓ
  · -- The letter reads `th g` and `ε g`, so only the low window changes.
    simp only [← h_sign g h_read, ← h_thick g h_read, ← ite_add]
    exact h_win.imp_left fun h_low ↦ by split_ifs <;> omega
  · -- The embedding is thin and `ℓ ≤ Q`: both windows of `g` lie in `[-2 G, 2 G]`.
    obtain ⟨h_thin, hℓ⟩ := not_or.1 h_read
    rw [ite_eq_right h_thin] at h_win
    rw [ite_eq_left (not_lt.1 hℓ)]
    omega

/-- Assume the size conditions `CrystallineSizes`, that the ramification index `e` of the Kummer
chart `k` is at most `h`, and that `2 (b + δ) < h² K`. Then `20 (⌊log_ℓ h³⌋ + 1 + d) · 2 G + ⌊log_ℓ
(2 (b + δ + 10 G))⌋ ≤ K`, where `d = k.differentBound` is `0` if `e = 1` and `v_ℓ(e) + 1`
otherwise. -/
lemma New.Selmer.CrystallineSizes.differentBound_mul_add_log_le {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] {k : KummerChart Γ} {Q m h G b δ η W K : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (he : k.e ≤ h) (hK : 2 * (b + δ) < h ^ 2 * K) :
    20 * (ℓ.log (h ^ 3) + 1 + k.differentBound) * (2 * G) +
      ℓ.log (2 * (b + δ + 5 * (2 * G))) ≤ K := by
  -- The bracket is at most `h`, the logarithm at most `h G`, and `41 G h ≤ K` because
  -- `198 G h³ ≤ 2 b < h² K`.
  have ⟨_, (hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h), (hG : 99 * h ^ 3 ≤ G),
    (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have h_log {H : ℕ} (hH : H ≤ 4 * b) : ℓ.log H < m :=
    natLog_lt_of_two_mul_log_lt h_sizes.log_lt hH
  have h_bracket : ℓ.log (h ^ 3) + 1 + k.differentBound ≤ h := by
    have h_cube : ℓ.log (h ^ 3) < m := h_log (by omega)
    have h_val : padicValNat ℓ k.e < m := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_le_nat_log k.e).trans_lt (h_log (by omega))
    grw [KummerChart.differentBound, ite_le_sup]
    omega
  have h_last : ℓ.log (2 * (b + δ + 5 * (2 * G))) ≤ h * G :=
    calc _ ≤ m := (h_log (by omega)).le
      _ ≤ h := by omega
      _ ≤ h * G := Nat.le_mul_of_pos_right h (by omega)
  grw [h_bracket, h_last]
  nlinarith only [hK, hb]

/-- The exponent for small primes `ℓ ≤ Q`. Let `Γ → G_ℓ` be an open embedding. The hypothesis
`h_sizes` is the list of inequalities `Q² ≪ h`, `m ≪ h`, `W Q ≪ h`, `h³ ≪ G`, `h³ G ≪ b`,
`Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`. `InClass ⊤ ⊥ U` is the class of crystalline lattices
whose Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`; let `L` lie in the class for `U'`.
Let `k` be a Kummer chart of `Γ`. The letters `i` of `k` are the units of `𝔽_{ℓ^f}`; `ζ` in `O` has
`ζ ^ (ℓ ^ f - 1) = 1`, and `k.letterJumps ζ U i` is the union of `{0}` and the sets `U g` for the
embeddings `g : O → ℂ_ℓ` such that `g ζ` is the Teichmüller root of unity of `i`. The predicate `T`
(thick) and the sign `s` on `ℂ_ℓ` satisfy `LettersReadThick`: the ramification of `k` is at most
`h`, the chart is unramified with `ℓ ≥ 7` or `s` is constant, and thick values are sparse along
`z ↦ z ^ ℓ`; `ι`, `letter`, `th`, `ε` enter only through `h_chart`. At each letter let the jumps
from `U` and `U'` lie in the union of `[-2 G, 2 G]` and opposite far windows of width `W`, starting
at `b + δ` if the letter is thick and at `G + δ` otherwise. If `2 (b + δ) < h² K`, then
`ℓ ^ (10⁴ K (⌊log_ℓ h³⌋ + 1))` times any crystalline cocycle of `L` is orthogonal under cup products
to the class for `U`. -/
lemma New.Selmer.LettersReadThick.hasCupExponent_of_le {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} {k : KummerChart Γ} {ι : Type} {letter : ι → ℂ_[ℓ]}
    {th : ι → Prop} {ε : ι → ℤˣ} {Q m h G b δ η W K : ℕ} {T : ℂ_[ℓ] → Prop} [DecidablePred T]
    {s : ℂ_[ℓ] → ℤˣ} (h_chart : LettersReadThick k letter th ε Q h T s)
    (h_sizes : CrystallineSizes Q m h G b δ η W) (hℓ : ℓ ≤ Q) (hK : 2 * (b + δ) < h ^ 2 * K)
    (ζ : k.LetterRoot O) (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ i : k.Letter, FitsWindows (2 * G) (-s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter, FitsWindows (2 * G) (s (theta (k.letterTeich i)))
      (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U' i)) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * (ℓ.log (h ^ 3) + 1))) := by
  -- The thick letters are sparse, with gaps measured up to `J = ⌊log_ℓ h³⌋`, so
  -- `hasCupExponent_sparse_thick` applies with low window `[-2 G, 2 G]` and costs `2 K` and `K`.
  have ⟨_, hQ, (hG : 99 * h ^ 3 ≤ G), (hb : 99 * (G * h ^ 3 + G) ≤ b), _, hδ, hη⟩ := h_sizes
  have he : k.e ≤ h := h_chart.e_le
  have h_pow : h ^ 3 ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) := (lt_pow_succ_log_self hp.out.one_lt _).le
  have h_depth : k.e * (2 * (b + δ + 5 * (2 * G))) ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) * (2 * K) := by
    have h_le : 2 * (b + δ + 5 * (2 * G)) ≤ 2 * (2 * (b + δ)) := by omega
    grw [← h_pow, h_le, hK, he]
    linarith
  have h_far : 10 * ℓ ^ ℓ.log (h ^ 3) * (2 * G) ≤ b + δ := by
    grw [pow_log_le_self _ (by omega)]
    linarith
  have h_sign : k.IsUnramified ∧ 7 ≤ ℓ ∧ 10 * ℓ ^ ℓ.log (h ^ 3) * (2 * G) ≤ b + δ ∨
      (∀ i i' : k.Letter, s (theta (k.letterTeich i)) = s (theta (k.letterTeich i'))) ∧
        8 * k.e ≤ ℓ ^ (ℓ.log (h ^ 3) + 1) := by
    obtain ⟨h_un, h_seven⟩ | ⟨-, h_same⟩ := h_chart.isUnramified_or_sign_eq
    · exact .inl ⟨h_un, h_seven, h_far⟩
    · exact .inr ⟨fun i i' ↦ h_same _ _, h_pow.trans' (by omega)⟩
  have h_gaps : 1 ≤ ℓ.log (h ^ 3) := Nat.log_pos hp.out.one_lt (by omega)
  have h_sparse (i : k.Letter) : ∀ a ∈ Icc 1 (ℓ.log (h ^ 3)), ∀ a' ∈ Icc 1 (ℓ.log (h ^ 3)),
      T (theta (k.letterTeich i)) → T (theta (k.letterTeich ((k.letterFrob ^ a) i))) →
        ¬T (theta (k.letterTeich ((k.letterFrob ^ (a + a')) i))) := by
    -- The Frobenius on letters is `z ↦ z ^ ℓ`.
    have h_shift (t : ℕ) : ⇑(k.letterFrob ^ t) = fun i ↦ i ^ ℓ ^ t :=
      (k.letterFrob.coe_pow t).trans (pow_iterate ℓ t)
    simpa [h_shift] using h_chart.not_thick_pow hℓ (theta (k.letterTeich i))
  have h_exp : HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 3 * (2 * K + (ℓ.log (h ^ 3) + 1) * K)) :=
    k.hasCupExponent_sparse_thick ζ h_open (by omega) hL hU hU' (by omega) h_gaps h_sparse h_sign
      h_depth (h_sizes.differentBound_mul_add_log_le he hK)
  exact h_exp.mono (by lia)

/-- The exponent for large primes `ℓ > Q` and large loss `v ≥ h³`. Let `Γ → G_ℓ` be an open
embedding and `ℓ ≥ 7`. The hypothesis `h_sizes` is the list of inequalities `Q² ≪ h`, `m ≪ h`,
`W Q ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`. `InClass ⊤ ⊥ U` is the
class of crystalline lattices whose Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`; let
`L` lie in the class for `U'`. Let `k` be a Kummer chart of `Γ`, unramified. The letters `i` of `k`
are the units of `𝔽_{ℓ^f}`; `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`, and `k.letterJumps ζ U i` is the
union of `{0}` and the sets `U g` for the embeddings `g : O → ℂ_ℓ` such that `g ζ` is the
Teichmüller root of unity of `i`. At each letter let the jumps from `U` and `U'` lie in the union of
`[-η, η]` and the far windows `-s i · [a, a + W]` and `s i · [a, a + W]`, where `a = b + δ` if `T i`
holds and `a = G + δ` otherwise. If `2 b < ℓ (v + 1)` and `2 v < (K + 1) Q`, then `ℓ ^ (10⁴ K m)`
times any crystalline cocycle of `L` is orthogonal under cup products to the class for `U`. -/
lemma New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le {ℓ : ℕ} [ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h G b δ η W v K : ℕ} {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) {k : KummerChart Γ} (h_un : k.IsUnramified)
    (h_seven : 7 ≤ ℓ) (hℓ : Q < ℓ) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : h ^ 3 ≤ v) (hK : 2 * v < K * Q + Q) :
    HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K * m)) := by
  have ⟨_, hQ, hG, (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have hQ_le : Q ≤ h ^ 3 := by omega
  -- `K` is large enough for `hasCupExponent_any_pattern`.
  have hbK : b + δ < K * ℓ ^ 2 := by nlinarith only [h_loss, hℓ, hb, hη, hδ, hv, hK, hQ_le]
  have hGK : 2 * (G + δ) < K * ℓ := by nlinarith only [h_loss, hℓ, hb, hη, hδ, hv, hK, hQ_le]
  have hWK : W + 4 * η ≤ K := by nlinarith only [hη, hv, hK, hQ_le]
  have h_exp :
      HasCupExponent (InClass ⊤ ⊥ U) L (10 ^ 4 * (K + ℓ.log (2 * (b + δ + (W + 4 * η))))) :=
    k.hasCupExponent_any_pattern ζ h_open h_un h_seven (by omega) le_rfl hL hU hU' (by omega)
      (Nat.add_le_add_right (by omega) δ) hbK hGK hWK
  have h_log : ℓ.log (2 * (b + δ + (W + 4 * η))) < m :=
    natLog_lt_of_two_mul_log_lt h_sizes.log_lt (by omega)
  have hK_pos : 1 ≤ K := by omega
  have h_add : K + ℓ.log (2 * (b + δ + (W + 4 * η))) ≤ K * m := by nlinarith only [h_log, hK_pos]
  exact h_exp.mono (Nat.mul_le_mul_left _ h_add)

/-- The gap condition for small loss. Under the size conditions `h_sizes`, let `2 b < ℓ (v + 1)`
with `v < h³`, and let `ℓ` divide no integer in `(b - 30 h³, b + 30 h³]`. Then `ℓ` divides no
nonzero integer within `6 (2 (v + 1) + η + W)` of `0` or `± a`, for `a = b + δ` and `a = G + δ`. -/
lemma New.Selmer.CrystallineSizes.noMultipleNear {ℓ Q m h G b δ η W v a : ℕ}
    (h_sizes : CrystallineSizes Q m h G b δ η W) (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3)
    (h_not : ∀ u ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3), ¬ℓ ∣ u) (ha : a = b + δ ∨ a = G + δ) :
    NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) a := by
  have ⟨_, (hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h), (hG : 99 * h ^ 3 ≤ G),
    (hb : 99 * (G * h ^ 3 + G) ≤ b), _, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have h_large : 9 * G ≤ ℓ := by nlinarith only [h_loss, hv, hb]
  have h_lt : G + δ + 6 * (2 * (v + 1) + η + W) < ℓ := by omega
  exact noMultipleNear_of_forall_not_dvd h_lt (by omega) h_not ha

/-- Let `Γ → G_ℓ` be an open embedding, `ℓ ≥ 7`, and `O` the ring of integers of a finite Galois
extension of `ℚ_ℓ`. The hypothesis `h_sizes` is the list of inequalities `Q² ≪ h`, `m ≪ h`,
`W Q ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`. `InClass ⊤ ⊥ U` is the
class of crystalline lattices whose Hodge–Tate jumps at each embedding `g` of `O` lie in `U g`; let
the `O`-lattice `L` lie in the class for `U'`. Let `k` be a Kummer chart of `Γ`, unramified and with
`f = [G_ℓ : Γ]`. The letters `i` of `k` are the units of `𝔽_{ℓ^f}`; `ζ` in `O` has
`ζ ^ (ℓ ^ f - 1) = 1`, and `k.letterJumps ζ U i` is the union of `{0}` and the sets `U g` for the
embeddings `g : O → ℂ_ℓ` such that `g ζ` is the Teichmüller root of unity of `i`. Assume:
* `hU`, `hU'`: at each letter the jumps from `U` and `U'` lie in the union of `[-η, η]` and the far
  windows `-s i · [a, a + W]` and `s i · [a, a + W]`, where `a = b + δ` if `T i` holds and
  `a = G + δ` otherwise;
* `h_jumps`: either the negative members of all `U g` and `U' g` are at most `-h / 2` and at most
  `μ` jumps of `L` at each `g` lie in `[-η, η]`, or every `U' g` lies in `[-η, 0]`;
* `2 b < ℓ (v + 1)`, `v < h³` and `2 v < (K + 1) Q`;
* `h_gap`: `ℓ` divides no nonzero integer within `6 (2 (v + 1) + η + W)` of `0` or `± a`.

Then the defect of `L` for the class of `U`, the length of the crystalline cocycles modulo those
orthogonal, under cup products, to the crystalline cocycles of the lattices in the class, normalised
so that `O / ℓ` has length `1`, is at most `[G_ℓ : Γ] · y` for any
`y ≥ 10⁵ (rank L · K m + μ v)`. -/
lemma New.Selmer.normLength_dualDefect_le_of_noMultipleNear {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ} {Q m h μ G b δ η W v K : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
    (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ * (v + 1)) (hv : v < h ^ 3) (hK : 2 * v < K * Q + Q)
    (h_gap : ∀ i : k.Letter,
      NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T i then b + δ else G + δ : ℕ))
    {y : NNReal} (hy : (10 ^ 5 * (finrank O L * (K * m) + μ * v) : ℕ) ≤ y) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by
  have ⟨hQ_pos, (hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h), (hG : 99 * h ^ 3 ≤ G),
    (hb : 99 * (G * h ^ 3 + G) ≤ b), h_log, (hδ : δ < η),
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)⟩ := h_sizes
  have h_height (i : k.Letter) :
      (if T i then b + δ else G + δ) + W + η ≤ (ℓ - 3) * (2 * (v + 1)) := by
    grw [ite_le_sup, mul_left_comm, tsub_mul]
    omega
  have h_far (i : k.Letter) : 6 * (2 * (v + 1) + η + W) < if T i then b + δ else G + δ := by
    split_ifs <;> omega
  -- The two bounds of `dualDefect_eq_zero_and_dualDefect_le`, for the length `2 (v + 1)`. The
  -- defect vanishes if `U` and `U'` avoid `[-2 (v + 1), 0)` or `U'` lies in `[-η, 0]`. If at most
  -- `n` jumps lie in `[-η, η]`, it is at most `11 f (n (2 (v + 1) + 1) + rank L · (W + 1))` times
  -- the length of `O / ℓ`.
  obtain ⟨h_zero, h_defect_le⟩ :=
    k.dualDefect_eq_zero_and_dualDefect_le ζ h_open h_un (by omega) h_height (by omega) h_far h_gap
      hL hU hU'
  by_cases h_few : h / 5 ≤ v ∧ HasFewLowJumps L h μ η U U'
  · -- At most `μ` low jumps, and `⌊h / 5⌋ ≤ v`: the bound `h_defect_le` is at most
    -- `11 f (6 μ v + rank L · K)` times the length of `O / ℓ`, and `f` is the index.
    obtain ⟨hv_large, h_low⟩ := h_few
    have hW_lt_K : W + 1 ≤ K := Nat.le_of_mul_le_mul_right (by omega) hQ_pos
    have hm_pos : 1 ≤ m :=
      Nat.zero_lt_of_lt (natLog_lt_of_two_mul_log_lt (ℓ := ℓ) h_log (Nat.zero_le _))
    have h_bound : 11 * (k.f * (μ * (2 * (v + 1) + 1) + finrank O L * (W + 1))) ≤
        k.f * (10 ^ 5 * (finrank O L * (K * m) + μ * v)) := by
      grw [show 2 * (v + 1) + 1 ≤ 6 * v by omega, ← hm_pos, hW_lt_K]
      ring_nf
      omega
    -- The normalised length of `O / ℓ` is `1`.
    grw [h_defect_le μ h_low.sum_jump_le, O.normLength_natCast_mul, ← hy, ← h_index, h_bound]
    simp
  · -- Otherwise `U` and `U'` avoid `[-2 (v + 1), 0)`, since `h / 2 > 2 (v + 1)`, or `U'` lies in
    -- `[-η, 0]`; in both cases the defect vanishes.
    have h_vanish : dualDefect (InClass ⊤ ⊥ U) L = 0 := by
      refine h_zero (h_jumps.imp_left fun h_low g u h_mem hu ↦ ?_)
      have hv_small : v < h / 5 := not_le.1 fun hv' ↦ h_few ⟨hv', h_low⟩
      obtain ⟨hu_ge, hu_neg⟩ : -(2 * (v + 1) : ℕ) ≤ u ∧ u < 0 := mem_Ico.1 hu
      have hu_le : 2 * u ≤ -h := h_low.two_mul_le g u hu_neg h_mem
      omega
    simp [h_vanish]

open scoped Classical in
/-- Let `Γ → G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` be an open embedding (`h_open`), `O` the ring of integers of a
finite Galois extension of `ℚ_ℓ`, and `L` a finite free `O`-module with an action of `Γ`. Each
embedding `g` of `O` into `ℂ_ℓ` is thick (`th g`) or thin, has a sign `ε g`, and has finite sets
`U g` and `U' g` of allowed Hodge–Tate jumps; `InClass ⊤ ⊥ U` is the class of crystalline lattices
whose jumps at each `g` lie in `U g`. Assume:
* `h_sizes`: `Q² ≪ h`, `h³ ≪ G`, `h³ G ≪ b`, `Q η ≪ h³`, `2 log (4 b) < m` and `δ < η`, in the
  explicit form of `CrystallineSizes`;
* `hU`, `hU'`: with `a = b + δ` at thick `g` and `a = G + δ` at thin `g`, the set `U g` lies in
  `[-η, η] ∪ -ε g · [a, a + W]` and `U' g` lies in `[-η, η] ∪ ε g · [a, a + W]`;
* `hL`: `L` is crystalline with jumps in `U'`;
* `h_jumps`: either the negative members of all `U g` and `U' g` are at most `-h / 2` and at most
  `μ` jumps of `L` at each `g` lie in `[-η, η]`, or every `U' g` lies in `[-η, 0]`;
* `h_chart`: `k` is a Kummer chart of `Γ` of degree `e f = [G_ℓ : Γ]` and ramification `e ≤ h`, and
  `ζ` in `O` has `ζ ^ (ℓ ^ f - 1) = 1`. At thick `g`, and at all `g` if `Q < ℓ`, thickness is
  `T (g ζ)` and the sign is `s (g ζ)`. The chart is unramified with `ℓ ≥ 7`, or `ℓ ≤ Q` and `s` is
  constant. If `ℓ ≤ Q`, no three values with `T` follow one another at distances at most `log_ℓ h³`
  along `z ↦ z ^ ℓ`;
* `hy`: `y ≥ 10⁵ (rank L · ⌊2 λ / Q⌋ · m + μ λ)`, where `λ = crystallineLoss h b ℓ` is the `ℓ`-adic
  valuation of `(2 b)! (∏ n) ^ h³`, with `n` over the positive integers in `(b - 30 h³, b + 30 h³]`.

The defect `dualDefect (InClass ⊤ ⊥ U) L` is the length of the crystalline cocycles of `L` modulo
those orthogonal, under cup products, to the crystalline cocycles of all lattices in the class.
Normalised so that `O / ℓ` has length `1`, it is at most `[G_ℓ : Γ] · y`. -/
lemma New.Selmer.normLength_dualDefect_le_of_crystallineSizes {ℓ : ℕ} [hp : ThePrime ℓ]
    [Γ : GroupOverGp ℓ] [TopologicalSpace Γ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (Q m h μ : ℕ) {G b δ η W : ℕ} {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ} (h_sizes : CrystallineSizes Q m h G b δ η W)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], FitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (hL : InClass ⊤ ⊥ U' L)
    (h_jumps : HasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Icc (-η : ℤ) 0)
    {y : NNReal}
    (hy : (10 ^ 5 * (finrank O L * (2 * crystallineLoss h b ℓ / Q * m) +
      μ * crystallineLoss h b ℓ) : ℕ) ≤ y)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (k : KummerChart Γ) (ζ : k.LetterRoot O) {T : ℂ_[ℓ] → Prop} {s : ℂ_[ℓ] → ℤˣ}
    (h_chart : LettersReadThick k (fun g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ g ζ) th ε Q h T s) :
    O.normLength (dualDefect (InClass ⊤ ⊥ U) L) ≤ Γ.overGp.toGp.range.index * y := by
  -- Write `v = crystallineLoss h b ℓ` and `K = ⌊2 v / Q⌋`. If `ℓ ≤ Q` or `v ≥ h³`, a power
  -- `ℓ ^ (10⁴ K x)` with `x ≤ m` carries `crysCocycles` into the annihilator, which gives the
  -- bound. Otherwise `ℓ` divides no nonzero integer near the windows, and
  -- `normLength_dualDefect_le_of_noMultipleNear` applies.
  have hQ : 99 * (Q * Q + (W + 1) * Q + Q + W + m) ≤ h := h_sizes.sq_le
  have hG : 99 * h ^ 3 ≤ G := h_sizes.cube_le
  have hb : 99 * (G * h ^ 3 + G) ≤ b := h_sizes.mul_cube_le
  have hδ : δ < η := h_sizes.shift_lt
  have hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3 := h_sizes.low_le
  have hη_le : η ≤ G := by omega
  have hW_le : δ + W ≤ G := by omega
  -- Besides `hy`, only these facts about `v` and `K` are used below.
  have h_loss : 2 * b < ℓ * (crystallineLoss h b ℓ + 1) := two_mul_lt_mul_crystallineLoss_succ h b
  have h_cube {n : ℕ} (hn : n ∈ Ioc (b - 30 * h ^ 3) (b + 30 * h ^ 3)) (h_dvd : ℓ ∣ n) :
      h ^ 3 ≤ crystallineLoss h b ℓ := cube_le_crystallineLoss_of_dvd hn h_dvd
  have hK : 2 * crystallineLoss h b ℓ < 2 * crystallineLoss h b ℓ / Q * Q + Q :=
    lt_div_mul_add h_sizes.bound_pos
  generalize crystallineLoss h b ℓ = v at *
  generalize 2 * v / Q = K at *
  -- The windows in terms of the letters.
  have h_winU (i : k.Letter) :
      FitsWindows (if ℓ ≤ Q then 2 * G else η) (-s (theta (k.letterTeich i)))
        (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U i) :=
    fitsWindows_letterJumps (s := fun z ↦ -s z) h_chart.thick_iff
      (fun g hg ↦ congrArg Neg.neg (h_chart.sign_eq g hg)) hU hη_le hW_le i
  have h_winU' (i : k.Letter) :
      FitsWindows (if ℓ ≤ Q then 2 * G else η) (s (theta (k.letterTeich i)))
        (if T (theta (k.letterTeich i)) then b + δ else G + δ) W (k.letterJumps ζ U' i) :=
    fitsWindows_letterJumps h_chart.thick_iff h_chart.sign_eq hU' hη_le hW_le i
  -- An exponent `10⁴ K x` with `x ≤ m` is small enough for the bound.
  have h_exp {x : ℕ} (hx : x ≤ m) : finrank O L * (2 * (10 ^ 4 * (K * x) : ℕ)) ≤ y := by
    refine hy.trans' (mod_cast ?_)
    grw [hx]
    ring_nf
    omega
  by_cases hℓ : ℓ ≤ Q
  · -- For small `ℓ` the thick letters are sparse.
    simp only [hℓ, ite_true] at h_winU h_winU'
    have hbK : 2 * (b + δ) < h ^ 2 * K := by
      have h_add : h + δ ≤ b := by omega
      nlinarith only [hK, h_loss, hℓ, hQ, h.le_mul_self, h_add]
    have h_log : ℓ.log (h ^ 3) < m := natLog_lt_of_two_mul_log_lt h_sizes.log_lt (by omega)
    exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline (h_exp h_log)
      (h_chart.hasCupExponent_of_le h_sizes hℓ hbK ζ h_open hL h_winU h_winU')
  -- From now on `ℓ > Q`, so the chart is unramified and `ℓ ≥ 7`.
  simp only [hℓ, ite_false] at h_winU h_winU'
  obtain ⟨h_un, h_seven⟩ : k.IsUnramified ∧ 7 ≤ ℓ :=
    h_chart.isUnramified_or_sign_eq.resolve_right fun ⟨h_le, _⟩ ↦ hℓ h_le
  by_cases hv : h ^ 3 ≤ v
  · exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline (h_exp le_rfl)
      (h_sizes.hasCupExponent_of_cube_le h_un h_seven (not_le.1 hℓ) ζ h_open hL h_winU h_winU'
        h_loss hv hK)
  -- If `v < h³`, then `ℓ` divides no integer near `b`.
  have h_gap (z : ℂ_[ℓ]) :
      NoMultipleNear ℓ (6 * (2 * (v + 1) + η + W)) (if T z then b + δ else G + δ : ℕ) :=
    h_sizes.noMultipleNear h_loss (not_le.1 hv) (fun u hu h_dvd ↦ hv (h_cube hu h_dvd))
      (ite_eq_or_eq (T z) (b + δ) (G + δ))
  have h_index : k.f = Γ.overGp.toGp.range.index := by
    obtain ⟨-, he_one : k.e = 1, -⟩ := h_un
    rw [← h_chart.e_mul_f_eq_index, he_one, one_mul]
  exact normLength_dualDefect_le_of_noMultipleNear h_sizes h_un h_seven h_index ζ h_open hL
    h_winU h_winU' h_jumps h_loss (not_le.1 hv) hK (fun i ↦ h_gap (theta (k.letterTeich i))) hy

end CrystallineBound

end GrhPort2

-- New.Congruences.LocalLoss.CrystallineDefect
section GrhPort3

/-!
# The defect of the dual of a summand at a place above ℓ

This file bounds, at a place above ℓ, the normalised defect of the Tate dual of a summand whose
class is adapted to the summands of the data `D`. Here `New.Selmer.IsCompletionGroup` identifies Γ
with the Galois group of a completion of E, and `complexEmbeddingOf e g` is the complex embedding of
E read by g in G_ℓ. This file checks that the data satisfy the size conditions of the crystalline
bound, treats the tame case at the primes `D.levelPrime n`, and compares both bounds with the local
loss `New.Selmer.defectBound`.

## Main definitions and results

* `New.Selmer.IsSummandClass`: The lattices `L i` are the summands at a place above `ℓ`, and `F`,
  `K`, `U` are the data of a class `New.Lift.InClass F K U` adapted to them. The summand `L none` is
  the main summand, of rank `r` and with jumps `J g` at `coefficientEmbedding O g`; the summand
  `L (some c)` has the single jump `c < t`.
* `New.Selmer.summand_defect_le_at_place`: let `D` be the data, take the coefficient ring `O`
  sufficiently large, and consider summands consisting of one lattice of rank r, the main summand,
  and further lattices with a single jump each. If a summand lies in a tame or crystalline class
  adapted to the summands, then the defect of its dual is at most [G_ℓ :
  j(Γ)] · rank · `New.Selmer.defectBound` / x, where x = 1 for the main summand and x = D.t
  otherwise.

Notions from other files:
* `New.Lift.GalLattice`: A finite free O-module with a compatible ℤ_ℓ-module structure, together
  with an O-linear representation of the group Γ on it.
* `New.Period.IsPotentiallyCrystalline`: for a representation on T and the crystalline period ring
  B, the elements of B⊗T fixed by all g with j(g) near 1 span B⊗T over B.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over ℚ̄_ℓ (zero
  if infinite) of the space `New.Period.hodgeTateMaps`.
* `New.Data.t`: The natural number t = 5r, where r is the rank in the data.
* `New.Selmer.CrystallineSizes`: the size conditions of the crystalline bound on its eight
  parameters.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work. See `Lib.PadicHodge.BlochKato` for
sources.
-/

section OnePlaceDefect

open New Period Lift CoeffRing Module Nat NeZero NumberField Data Finset

/-- The start of the far window at the embedding `σ` that holds the jumps near `∓ w_i`: it is
`D.natB` if the place of `σ` lies in `D.bPlaces` and `D.offWeight` otherwise, plus `i Δ + h₂ - 2 t`
with `Δ = D.gap`, `h₂ = D.halfGap` and `t = D.t`. -/
noncomputable abbrev New.Selmer.farWindowStart {P : Parameters} (D : Data P) (i : ℕ)
    (σ : D.E →+* ℂ) : ℕ :=
  ite (InfinitePlace.mk σ ∈ D.bPlaces)
  (h := Classical.dec (InfinitePlace.mk σ ∈ D.bPlaces)) D.natB D.offWeight +
    (i * D.gap + D.halfGap - 2 * D.t)

/-- Let `w_i = D.liftWeight i` be the `i`-th weight at the place of `σ`, and let `ε = cmSign σ` be
`1` if `σ` is in the CM type and `-1` otherwise. Let each member of `J` be low
(`Δ / 4 ≤ |u| ≤ 2 m Δ` with `Δ = D.gap`) or within `D.t` of `-ε w_i`, and let each member of `U` lie
in `J` or in `[0, t)`, with `t ≤ D.t`. Put `η = h₂² + 1` with `h₂ = D.halfGap`, and let
`S = farWindowStart D i σ`, which equals `w_i - 2 D.t`. Then `U` lies in the union of `[-η, η]` and
`-ε [S, S + 4 D.t]`, and the dual jumps `-u - 1` lie in the union of `[-η, η]` and
`ε [S, S + 4 D.t]`. -/
lemma New.Selmer.fitsWindows_and_image_neg_sub_one {P : Parameters} {D : Data P} {t i : ℕ}
    {σ : D.E →+* ℂ} {J : Multiset ℤ} {U : Finset ℤ} (ht : t ≤ D.t)
    (hJ : ∀ u ∈ J, D.gap ≤ 4 * u.natAbs ∧ u.natAbs ≤ 2 * D.m * D.gap ∨
      |cmSign σ * u + D.liftWeight i (InfinitePlace.mk σ)| ≤ D.t)
    (hU : ∀ u ∈ U, u ∈ J ∨ ∃ c < t, u = (c : ℕ)) :
    FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) U ∧
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t)
        (U.image fun u : ℤ ↦ -u - 1) := by
  have ht_pos : 0 < D.t := D.t_odd.pos
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have h_low_le : 2 * D.m * D.gap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  set S : ℕ := farWindowStart D i σ with hS
  have hw : D.liftWeight i (.mk σ) = S + 2 * D.t := by
    simp only [hS, liftWeight_eq, weight_eq_ite, farWindowStart]
    split_ifs <;> omega
  -- A member of `U` is low, or `∓ u` lies within `D.t` of `w_i = S + 2 D.t`.
  have h_range (u : ℤ) (hu : u ∈ U) :
      u.natAbs ≤ D.halfGap ^ 2 ∨
      ((cmSign σ : ℤ) = 1 ∧ S + D.t ≤ -u ∧ -u ≤ S + 3 * D.t) ∨
      ((cmSign σ : ℤ) = -1 ∧ S + D.t ≤ u ∧ u ≤ S + 3 * D.t) := by
    obtain huJ | ⟨c, hc, rfl⟩ := hU u hu
    · obtain ⟨-, h_low⟩ | h_high := hJ u huJ
      · exact .inl (h_low.trans h_low_le)
      have hσ : (cmSign σ : ℤ) = 1 ∨ (cmSign σ : ℤ) = -1 := Int.isUnit_iff.1 (cmSign σ).isUnit
      rw [hw, abs_le] at h_high
      lia
    · rw [sq]
      have h_sq : D.halfGap ≤ D.halfGap * D.halfGap := D.halfGap.le_mul_self
      omega
  refine ⟨fun u hu ↦ ?_, forall_mem_image.2 fun u hu ↦ ?_⟩
  · specialize h_range u hu
    rw [Units.val_neg]
    omega
  · specialize h_range u hu
    omega

/-- If `2 ≤ h²`, the members `a` of `J` whose dual jump `-a - 1` lies in `[-h² - 1, h² + 1]` are
at most as many as those with `|a| ≤ 2 h²`, both counted with multiplicity. -/
lemma New.Selmer.sum_count_neg_sub_one_le {h : ℕ} (hh : 2 ≤ h ^ 2) (J : Multiset ℤ) :
    ∑ u ∈ Finset.Icc (-1 + -(h : ℤ) ^ 2) ((h : ℤ) ^ 2 + 1), Multiset.count (-u - 1) J ≤
      J.countP (·.natAbs ≤ 2 * h ^ 2) := by
  induction J using Multiset.induction with
  | empty => simp
  | cons a J ih =>
    -- The new member `a` is counted on the left at `u = -a - 1` only.
    have h_iff (u : ℤ) : -u - 1 = a ↔ u = -a - 1 := by omega
    simp only [Multiset.count_cons, Multiset.countP_cons, sum_add_distrib, h_iff, sum_ite_eq',
      mem_Icc]
    lia

/-- A relation between two letters determines the action on roots of unity: if `ζ` in `O` is a
primitive `N`-th root of unity and `g' ζ = (g ζ) ^ n`, then `g' g⁻¹` raises every `N`-th root of
unity to the power `n`. -/
lemma New.Selmer.smul_eq_pow_of_coefficientEmbedding_eq_pow {ℓ N n : ℕ} [ThePrime ℓ] [NeZero N]
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ N) {g g' : Gp ℓ}
    (h_pow : coefficientEmbedding O g' ζ = coefficientEmbedding O g ζ ^ n) :
    ∀ z : PadicAlgCl ℓ, z ^ N = 1 → (g' * g⁻¹) • z = z ^ n := by
  have h_prim : IsPrimitiveRoot (g ζ) N :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ).map_of_injective g.injective
  have h_smul : (g' * g⁻¹) • g ζ = g ζ ^ n := by simpa [coefficientEmbedding, ← map_pow] using h_pow
  exact cyclotomicCharMod_eq_iff.mp (cyclotomicCharMod_eq_of_isPrimitiveRoot h_prim h_smul)

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`. Let `k` be a Kummer chart of `Γ` (a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`)
that is unramified, with `f = k.f`, and let `ζ` in `O` be a primitive `(ℓ ^ f - 1)`-th root of
unity. If `g ζ = g' ζ`, where `coefficientEmbedding O g` is the embedding `x ↦ g x` of `O ⊆ ℚ̄_ℓ`
into `ℂ_ℓ`, then `g` and `g'` give the same complex embedding of `E`. -/
lemma New.Selmer.complexEmbeddingOf_eq_of_coefficientEmbedding_eq {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) {k : KummerChart ⟨Γ⟩}
    (h_un : k.IsUnramified) {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ k.f.val - 1))
    {g g' : Gp ℓ} (h_eq : coefficientEmbedding O g ζ = coefficientEmbedding O g' ζ) :
    complexEmbeddingOf e g = complexEmbeddingOf e g' := by
  -- The element `g g'⁻¹` fixes the constants `W(𝔽_{ℓ^f})` of the chart (`FixesLambda`) and the
  -- image `theta k.z = -ℓ` of its variable, so it lies in the image of `Γ`.
  have h_roots : ∀ z : PadicAlgCl ℓ, z ^ (ℓ ^ k.f.val - 1) = 1 → (g * g'⁻¹) • z = z ^ 1 :=
    smul_eq_pow_of_coefficientEmbedding_eq_pow hζ (h_eq.trans (pow_one _).symm)
  have h_const : FixesLambda k.f (g * g'⁻¹) :=
    (fixes_roots_iff_fixesLambda _).mp (by simpa using h_roots)
  have h_z : (g * g'⁻¹) • theta k.z = theta k.z := by
    obtain ⟨hE : k.E = k.z + ℓ, -⟩ := h_un
    rw [← sub_eq_iff_eq_add.mpr hE]
    simp [k.theta_E]
  have h_mem : g * g'⁻¹ ∈ 𝒥.toGp.range := k.chart_isChartOf _ ⟨h_const, h_z⟩
  exact h_group.complexEmbeddingOf_eq_iff.mpr h_mem

/-- If a Frobenius `F` for `ℓ ^ f` (`IsFrob (intQpBar ℓ) (ℓ ^ f) F`) fixes a primitive `N`-th root
of unity `z`, then `z ^ ℓ ^ v` is an `(ℓ ^ f - 1)`-th root of unity. Here `v = N.factorization ℓ` is
the `ℓ`-adic valuation of `N`, so `z ^ ℓ ^ v` has order prime to `ℓ`. -/
lemma New.Selmer.pow_ordProj_pow_sub_one_eq_one {ℓ N : ℕ} [hp : ThePrime ℓ] [NeZero N] {f : ℕ+}
    {F : Gp ℓ} (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) {z : PadicAlgCl ℓ}
    (hz : IsPrimitiveRoot z N) (h_fix : F z = z) :
    (z ^ ℓ ^ N.factorization ℓ) ^ (ℓ ^ f.val - 1) = 1 := by
  set ξ : PadicAlgCl ℓ := z ^ ℓ ^ N.factorization ℓ with hξ
  have h_prim : IsPrimitiveRoot ξ (N / ℓ ^ N.factorization ℓ) :=
    hz.pow_of_dvd (NeZero.ne _) (ordProj_dvd N ℓ)
  have h_frob : F ξ = ξ ^ ℓ ^ f.val :=
    apply_eq_pow_of_isFrob hF (not_dvd_ordCompl hp.out (NeZero.ne N)) h_prim.pow_eq_one
  have h_mul : ξ ^ (ℓ ^ f.val - 1) * ξ = ξ := by
    rw [pow_sub_one_mul (NeZero.ne _), ← h_frob, hξ, map_pow, h_fix]
  exact (mul_eq_right₀ (pow_ne_zero _ (hz.ne_zero (NeZero.ne N)))).1 h_mul

/-- No three b-places follow one another closely along `z ↦ z ^ ℓ`, for `ℓ ≤ D.k * D.t`. Here
`D.bPlaces` is the sparse set of infinite places of `E = D.E` of weight `D.natB`. Let `j : Γ → G_ℓ`
be an open embedding onto the elements that fix `e E`, let its image contain `F` acting as
`x ↦ x ^ ℓ ^ f` on the residue field of the valuation ring `intQpBar ℓ` of `ℚ̄_ℓ`, and let `ζ` in
`O` be a primitive `(ℓ ^ f - 1)`-th root of unity. Write `g ζ` for `coefficientEmbedding O g ζ`. If
`g₁ ζ = (g₀ ζ) ^ ℓ ^ a` and `g₂ ζ = (g₀ ζ) ^ ℓ ^ (a + b)` with `1 ≤ a, b ≤ ⌊log_ℓ (D.halfGap ^ 3)⌋`,
and the complex embeddings `complexEmbeddingOf e g` of `E` for `g = g₀` and `g = g₂` lie at places
in `D.bPlaces`, then that for `g = g₁` does not. -/
lemma New.Selmer.notMem_bPlaces_of_coefficientEmbedding_eq_pow {P : Parameters} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ} (hj : IsCompletionGroup e j) {f : ℕ+} {F : Gp ℓ}
    (hF_mem : F ∈ j.range) (hF : IsFrob (intQpBar ℓ) (ℓ ^ f.val) F) (hℓ : ℓ ≤ D.k * D.t)
    {O : CoeffRing ℓ} {ζ : ↑O} (hζ : IsPrimitiveRoot ζ (ℓ ^ f.val - 1)) {a b : ℕ}
    (ha : a ∈ Icc 1 (ℓ.log (D.halfGap ^ 3))) (hb : b ∈ Icc 1 (ℓ.log (D.halfGap ^ 3)))
    {g₀ g₁ g₂ : Gp ℓ} (hg₁ : coefficientEmbedding O g₁ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ a)
    (hg₂ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₀ ζ ^ ℓ ^ (a + b))
    (h_mem₀ : InfinitePlace.mk (complexEmbeddingOf e g₀) ∈ D.bPlaces)
    (h_mem₂ : InfinitePlace.mk (complexEmbeddingOf e g₂) ∈ D.bPlaces) :
    InfinitePlace.mk (complexEmbeddingOf e g₁) ∉ D.bPlaces := by
  -- By `notMem_bPlaces_of_short_arc` it suffices that `g₂ g₀⁻¹` and `g₂ g₁⁻¹` raise `ξ` to the
  -- powers `ℓ ^ (a + b)` and `ℓ ^ b`, with `a + b < l₀`. Here `ξ` is the prime-to-`ℓ` part of the
  -- `q₁`-th root of unity `P.ζ D.towerExp`.
  let ξ : PadicAlgCl ℓ := e (P.ζ D.towerExp) ^ ℓ ^ (P.q₁ D.towerExp).factorization ℓ
  obtain ⟨-, h_range : ∀ g : Gp ℓ, g ∈ j.range ↔ ∀ x : D.E, g (e x) = e x⟩ := hj
  have hξ : ξ ^ (ℓ ^ f.val - 1) = 1 :=
    pow_ordProj_pow_sub_one_eq_one hF (P.isPrimitiveRoot_zeta.map_of_injective e.injective)
      ((h_range F).1 hF_mem _)
  have h_log : ℓ.log (D.halfGap ^ 3) ≤ D.towerExp * 12 := by
    have h_size : D.halfGap ^ 3 ≤ (2 ^ D.towerExp) ^ 12 := D.nat_le_of_hasLogBound
    simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_size
  have hg₂₁ : coefficientEmbedding O g₂ ζ = coefficientEmbedding O g₁ ζ ^ ℓ ^ b := by
    rw [hg₂, hg₁, pow_add, pow_mul]
  obtain ⟨hb_pos, hb_lt, h_short⟩ : 0 < b ∧ b < a + b ∧ a + b ≤ 27 * D.towerExp := by
    rw [mem_Icc] at ha hb
    omega
  exact notMem_bPlaces_of_short_arc h_mem₀ h_mem₂
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂ ξ hξ)
    (smul_eq_pow_of_coefficientEmbedding_eq_pow hζ hg₂₁ ξ hξ) hℓ hb_pos hb_lt
    (h_short.trans_lt (mul_lt_l₀ D.towerExp))

/-- Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that
fix `e E`, where `E = D.E`, and put `Q = D.k * D.t`. For `O` large there are a Kummer chart of `Γ`
(a subring `W(𝔽_{ℓ^f})⟦z⟧` of `A_inf` adapted to `Γ`, of ramification `k.e` and with `f = k.f`) `k`,
an element `ζ` of `O` with `ζ ^ (ℓ ^ f - 1) = 1`, a predicate `T` and a sign `s` on `ℂ_ℓ` with the
following properties, the clauses of `LettersReadThick`. The degree `k.e * k.f` is `[G_ℓ : Γ]` and
`k.e ≤ h₂ = D.halfGap`. Write `g ζ` for `coefficientEmbedding O g ζ` and
`σ = complexEmbeddingOf e g`. The place of `σ` lies in the set `D.bPlaces` of places of weight
`D.natB` if and only if `T (g ζ)`, and the sign `cmSign σ` of `σ` for the CM type is `s (g ζ)`; this
holds for every `g` if `Q < ℓ`, and otherwise for the `g` at b-places. The chart is unramified with
`7 ≤ ℓ`, or else `ℓ ≤ Q` and `s` is constant. For `ℓ ≤ Q` no three values with `T` follow one
another at distances `≤ log_ℓ h₂³` along `z ↦ z ^ ℓ`. -/
lemma New.Selmer.eventually_exists_lettersReadThick {P : Parameters} {D : Data P} {ℓ : ℕ}
    [hp : ThePrime ℓ] [PadicIso ℓ] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[ℓ] → Prop) (s : ℂ_[ℓ] → ℤˣ),
        LettersReadThick k (fun g : Gp ℓ ↦ coefficientEmbedding O g ζ)
          (fun g : Gp ℓ ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces)
          (fun g : Gp ℓ ↦ cmSign (complexEmbeddingOf e g)) (D.k * D.t) D.halfGap T s := by
  -- The letter of `g` is `g ζ`, with `ζ` a primitive `(ℓ^f - 1)`-th root of unity. If `ℓ` is prime
  -- to the conductor, the chart is unramified and the letter determines the embedding of `g`.
  -- Otherwise `ℓ` is small and all b-place embeddings have the same sign.
  obtain ⟨k, -, h_index : k.e * k.f = 𝒥.toGp.range.index,
      h_unram : inertiaGroup (Gp ℓ) (intQpBar ℓ) ≤ 𝒥.toGp.range → k.IsUnramified,
      F, hF_mem : F ∈ 𝒥.toGp.range, hF : IsFrob (intQpBar ℓ) (ℓ ^ k.f.val) F⟩ :=
    exists_kummerChart Γ
  have h_small (h_cond : ℓ ∣ D.cyclotomicConductor) : ℓ ≤ D.k * D.t :=
    (le_of_dvd one_le (hp.out.dvd_of_dvd_pow (h_cond.trans P.q₁_mul_d_dvd_q₂))).trans
      D.nat_le_of_hasLogBound
  -- If `ℓ` is prime to the conductor, inertia fixes `E`, so the chart is unramified.
  have h_un (h_cond : ¬ℓ ∣ D.cyclotomicConductor) : k.IsUnramified :=
    h_unram fun g hg ↦ (h_group.2 g).mpr
      (fixes_emb_of_fixes_rootsOfUnity (apply_eq_self_of_mem_inertiaGroup h_cond hg))
  filter_upwards [eventually_exists_isPrimitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, hζ⟩
  have h_root : ζ ^ Nat.card (k.Letter (Γ := ⟨Γ⟩)) = 1 := by
    simp [KummerChart.Letter, Nat.card_units, card_flatFq, hζ.pow_eq_one]
  let letter (g : Gp ℓ) : ℂ_[ℓ] := coefficientEmbedding O g ζ
  have h_emb (h_cond : ¬ℓ ∣ D.cyclotomicConductor) (g g' : Gp ℓ)
      (h_letter : letter g = letter g') :
      complexEmbeddingOf e g = complexEmbeddingOf e g' :=
    complexEmbeddingOf_eq_of_coefficientEmbedding_eq h_group (h_un h_cond) hζ h_letter
  -- A letter is a b-place letter if it is the letter of a `g` at a b-place. The sign of a letter
  -- `z` is read at a chosen `g` with `reads z g`.
  let reads (z : ℂ_[ℓ]) (g : Gp ℓ) : Prop :=
    if ℓ ∣ D.cyclotomicConductor then .mk (complexEmbeddingOf e g) ∈ D.bPlaces else letter g = z
  refine ⟨k, ⟨ζ, h_root⟩, fun z ↦ ∃ g : Gp ℓ,
    .mk (complexEmbeddingOf e g) ∈ D.bPlaces ∧ letter g = z,
    fun z ↦ cmSign (complexEmbeddingOf e (Classical.epsilon (reads z))),
    ⟨h_index, ?_, fun g hg ↦ ?_, fun g hg ↦ ?_, ?_, ?_⟩⟩
  · -- The index `e f` counts the embeddings in an orbit, so it is at most the degree of `E`.
    have h_card : Nat.card (D.E →+* ℂ) ≤ D.halfGap := by
      simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, h_index, h_group.index_eq_card_range,
      Finite.card_subtype_le, h_card]
  · -- The letters read whether `g` is a b-place: a `g` that is not a b-place has `Q < ℓ`, so its
    -- letter determines its embedding.
    refine ⟨fun h_thick ↦ ⟨g, h_thick, rfl⟩, fun ⟨g', h_thick, h_letter⟩ ↦ ?_⟩
    obtain h_thick' | hℓ := hg
    · exact h_thick'
    · rwa [← h_emb (fun h ↦ hℓ.not_ge (h_small h)) g' g h_letter]
  · -- The letters read the sign.
    by_cases h_cond : ℓ ∣ D.cyclotomicConductor
    · -- Here `ℓ` is small, so `g` is a b-place, and b-place embeddings have one sign.
      have h_thick : InfinitePlace.mk (complexEmbeddingOf e g) ∈ D.bPlaces :=
        hg.resolve_right (h_small h_cond).not_gt
      have h_reads : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, (ite_eq_left h_cond).mpr h_thick⟩
      exact cmSign_eq_of_mem_bPlaces h_thick ((ite_eq_left h_cond).mp h_reads) h_cond
    · -- Here the letter determines the embedding.
      have h_reads : reads (letter g) (Classical.epsilon (reads (letter g))) :=
        Classical.epsilon_spec ⟨g, (ite_eq_right h_cond).mpr rfl⟩
      rw [h_emb h_cond _ g ((ite_eq_right h_cond).mp h_reads)]
  · -- The chart is unramified, or all letters have one sign.
    by_cases h_cond : ℓ ∣ D.cyclotomicConductor
    · -- Here `reads z` does not depend on `z`.
      exact .inr ⟨h_small h_cond, by simp [reads, h_cond]⟩
    · -- The primes up to 7 divide the conductor.
      refine .inl ⟨h_un h_cond, le_of_not_ge fun h_le ↦ h_cond ?_⟩
      have h_dvd : ℓ ∣ P.q₀ := (hp.out.dvd_primorial_iff.mpr h_le).trans (.trans (by cbv) P.dvd_q₀)
      exact (h_dvd.mul_right _).mul_right _
  · -- No three letters of b-places are close.
    rintro hℓ z a ha b hb ⟨g₀, h_mem₀, rfl⟩ ⟨g₁, h_mem₁, hg₁⟩ ⟨g₂, h_mem₂, hg₂⟩
    exact notMem_bPlaces_of_coefficientEmbedding_eq_pow h_group hF_mem hF hℓ hζ ha hb hg₁ hg₂
      h_mem₀ h_mem₂ h_mem₁

/-- Let `j : Γ → Gp ℓ` identify `Γ` with the completion group of an embedding `e` of `D.E`
(`IsCompletionGroup e j`). If `ℓ ≡ 1` modulo `D.cyclotomicConductor`, then all of `Gp ℓ` fixes the
image of `E`, so `j` is onto. -/
lemma New.Selmer.mem_range_of_modEq_one {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {e : D.E →+* PadicAlgCl ℓ} {j : Γ →* Gp ℓ}
    (hj : IsCompletionGroup e j) (hℓ : ℓ ≡ 1 [MOD D.cyclotomicConductor]) (g : Gp ℓ) :
    g ∈ j.range := by
  refine (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦ ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, g z = z ^ ℓ ^ a :=
    exists_apply_eq_pow (P.not_dvd_q₁_mul_d_of_modEq_one hℓ) hz g
  simp [ha, pow_eq_pow_of_modEq (hℓ.pow a) hz]

/-- Every jump `u` of a main summand, that is every member of a multiset `J σ` that satisfies
`New.Selmer.IsMainSummandWeights`, has `|u| ≥ h₂ / 2` with `h₂ = D.halfGap`: either it is low, so
that `|u| ≥ Δ / 4` with `Δ = D.gap = 2 h₂`, or it lies within `D.t` of the weight `∓ w_i` of the
data, signed by the CM type (`cmSign`), and `w_i ≥ h₂ ≥ 3 D.t`. -/
lemma New.Selmer.IsMainSummandWeights.le_two_mul_natAbs {P : Parameters} {D : Data P} {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} (hJ : IsMainSummandWeights D r t J) {σ : D.E →+* ℂ} {u : ℤ}
    (hu : u ∈ J σ) : D.halfGap ≤ 2 * u.natAbs := by
  obtain ⟨i, -, h_mem⟩ := hJ.low_or_high
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  have hw : D.halfGap ≤ D.liftWeight i (InfinitePlace.mk σ) := by grind
  obtain ⟨h_low, -⟩ | h_high := h_mem σ u hu
  · grind [Data.gap]
  · have ht_pos : 0 < D.t := D.t_odd.pos
    have h_lt : D.halfGap / 2 < u.natAbs := lt_natAbs_of_abs_add_liftWeight_le (by omega) h_high
    omega

/-- Let `ℓ = D.levelPrime n` be one of the two level primes of the data `D`, let `r = D.r` be the
rank, `t = D.t = 5 r` and `0 < x ≤ t`. The number `3 r² ((r + t) r + 1)² + 150 (h₂² + 4 t + 2)` is
the exponent of `ℓ` that `New.Lift.hasCupExponent_of_isTameType` gives at the sizes of the data.
Twice this number is at most `defectBound D ℓ / x`, with
`defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The term `10⁶ (m / k) b v_ℓ(M) / x` suffices. -/
lemma New.Selmer.two_mul_tame_exponent_le_defectBound {P : Parameters} (D : Data P) (n : Fin 2)
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    2 * ((3 * (D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2) +
      150 * (D.halfGap ^ 2 + 1 + 4 * D.t + 1) : ℕ) : NNReal) ≤
      defectBound D (D.levelPrime n) / x := by
  have h_val : 1 ≤ padicValNat (D.levelPrime n) D.M := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd out (by fin_cases n <;> simp [M])
  calc _ ≤ (10 ^ 6 * (D.m / D.k * (D.natB * 1)) / D.t : NNReal) := by
         -- A comparison of sizes, read off the logarithmic scales of the data.
         rify
         exact D.le_of_hasLogBound
    _ ≤ defectBound D (D.levelPrime n) / x := by
      grw [defectBound, ← h_val, ← le_self_add, hx_le]
      simp

/-- Let `t = D.t = 5 D.r` and `0 < x ≤ t`. Then
`10⁵ (ρ ⌊2 λ / (k t)⌋ m + ⌊ρ m / (k x)⌋ λ) ≤ ρ · defectBound D ℓ / x`, with
`defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where `m = D.m`,
`k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the product of the
two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. The left side is the bound of
`New.Selmer.normLength_dualDefect_le_of_crystallineSizes` for a lattice of rank `ρ`, with `Q = k t`
and `μ = ⌊ρ m / (k x)⌋`. -/
lemma New.Selmer.crystalline_bound_le_defectBound {P : Parameters} (D : Data P) (ℓ ρ : ℕ) {x : ℕ}
    (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    ((10 ^ 5 * (ρ * (2 * crystallineLoss D.halfGap D.natB ℓ / (D.k * D.t) * D.m) +
      ρ * D.m / (D.k * x) * crystallineLoss D.halfGap D.natB ℓ) : ℕ) : NNReal) ≤
      ρ * (defectBound D ℓ / x) := by
  have hk_pos : 0 < D.k := D.k_pos
  set v : ℕ := crystallineLoss D.halfGap D.natB ℓ with hv
  have h_div : ((2 * v / (D.k * D.t) : ℕ) : NNReal) ≤ 2 * v / (D.k * x) := by
    grw [cast_div_le, ← hx_le]
    simp
  have h_low : ((ρ * D.m / (D.k * x) : ℕ) : NNReal) ≤ ρ * D.m / (D.k * x) :=
    cast_div_le.trans_eq (by simp)
  calc _ ≤ (10 ^ 5 * (ρ * (2 * v / (D.k * x) * D.m) + ρ * D.m / (D.k * x) * v) : NNReal) := by
         push_cast
         gcongr
         norm_num
    _ = 3 * 10 ^ 5 * ρ * D.m * v / (D.k * x) := by
      field_simp
      ring
    _ ≤ 10 ^ 6 * ρ * D.m * (D.natB * padicValNat ℓ D.M + v) / (D.k * x) := by
      grw [← le_add_self]
      gcongr
      norm_num
    _ = ρ * (defectBound D ℓ / x) := by
      rw [defectBound, ← hv]
      field_simp

/-- The lattices `L i` are the summands at a place above `ℓ`, and `F`, `K`, `U` are the data of a
class `New.Lift.InClass F K U` adapted to them. The summand `L none` is the main summand, of rank
`r` and with jumps `J g` at `coefficientEmbedding O g`; the summand `L (some c)` has the single jump
`c < t`. -/
structure New.Selmer.IsSummandClass {P : Parameters} (D : Data P) {ℓ : ℕ} [ThePrime ℓ] {Γ : Type}
    [Group Γ] [𝒥 : OverGp Γ ℓ] {O : CoeffRing ℓ} (r : ℕ) (J : Gp ℓ → Multiset ℤ) {t : ℕ}
    (L : Option (Fin t) → GalLattice O Γ) (F : Filter Γ) (K : Γ → Polynomial O → Prop)
    (U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) : Prop where
  /-- The class is tame, with `ℓ` one of the primes `D.levelPrime n`, or crystalline with no
  condition on inertia. -/
  tame_or_crystalline :
    (∃ n : Fin 2, ℓ = D.levelPrime n ∧
      ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
    (F = ⊤ ∧ K = ⊥)
  /-- Every jump allowed by `U` is a jump of one of the summands. -/
  exists_jump_ne_zero (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) (hu : u ∈ U γ) :
    ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0
  /-- The main summand has the jumps `J`. -/
  hasJumps_none (g : Gp ℓ) : HasJumps (L none).ρ (coefficientEmbedding O g) (J g)
  /-- The summand `L (some c)` has the single jump `c`. -/
  hasJumps_some (c : Fin t) (g : Gp ℓ) : HasJumps (L (some c)).ρ (coefficientEmbedding O g)
    {(c : ℤ)}
  /-- The main summand has rank `r`. -/
  finrank_none : finrank O (L none) = r

/-- The data satisfy the size conditions `CrystallineSizes` with `Q = D.k * D.t`, `m = D.m`,
`h = D.halfGap`, `G = D.offWeight`, `b = D.natB`, `η = h² + 1`, `W = 4 D.t` and the shift
`δ = i D.gap + h - 2 D.t`, for `i ≤ D.m`; each condition is a comparison of logarithmic scales. -/
lemma New.Selmer.crystallineSizes_data {P : Parameters} (D : Data P) {i : ℕ} (hi : i ≤ D.m) :
    CrystallineSizes (D.k * D.t) D.m D.halfGap D.offWeight D.natB
      (i * D.gap + D.halfGap - 2 * D.t) (D.halfGap ^ 2 + 1) (4 * D.t) := by
  have h_shift : i * D.gap + D.halfGap - 2 * D.t < D.halfGap ^ 2 + 1 := by
    grw [sub_le, hi]
    exact D.nat_lt_of_hasLogBound
  exact ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound, D.lt_of_hasLogBound, h_shift, D.nat_le_of_hasLogBound⟩

/-- Put `h₂ = D.halfGap`, `m = D.m` and `k = D.k = D.r + 1 - m`. Let the multisets `J σ`, for the
complex embeddings `σ` of `D.E`, be the weights of a main summand. Let `L` be a potentially
crystalline lattice over the ring of integers `O` of a finite Galois extension of `ℚ_ℓ`, with an
action of `Γ → G_ℓ`, whose Hodge–Tate jumps at each embedding `γ` of `O`, with multiplicity
`jump L.ρ γ u`, are `J (σ γ)`. Let `U γ` consist of members of `J (σ γ)` and integers in `[0, t)`,
and `U' γ` of jumps of the Tate dual of `L`. Then the dual has few low jumps (`HasFewLowJumps`): the
negative members of `U γ` and `U' γ` are at most `-h₂ / 2`, and at most `⌊r m / k⌋` of its jumps at
`γ` lie in `[-h₂² - 1, h₂² + 1]`. -/
lemma New.Selmer.hasFewLowJumps_tateDual_of_isMainSummandWeights {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ}
    {L : GalLattice O Γ} (hL : IsPotentiallyCrystalline L.ρ) {r t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) {σ : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → D.E →+* ℂ}
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u (J (σ γ)))
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ))
    (hU' : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U' γ, jump L.tateDual.ρ γ u ≠ 0) :
    HasFewLowJumps L.tateDual D.halfGap (r * D.m / D.k) (D.halfGap ^ 2 + 1) U U' := by
  refine ⟨fun γ u hu_neg h_mem ↦ ?_, fun γ ↦ ?_⟩
  · obtain hu | hu := h_mem
    · -- A negative member of `U γ` is a jump of the main summand.
      have h_main : u ∈ J (σ γ) := (hU γ u hu).resolve_right fun ⟨_, _, hc⟩ ↦ by omega
      have h_size : D.halfGap ≤ 2 * u.natAbs := hJ.le_two_mul_natAbs h_main
      omega
    · have h_main : -u - 1 ∈ J (σ γ) := by simpa [jump_tateDual hL, h_jumps] using hU' γ u hu
      have h_size : D.halfGap ≤ 2 * (-u - 1).natAbs := hJ.le_two_mul_natAbs h_main
      omega
  · have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
    have h_sq : 2 ≤ D.halfGap ^ 2 := by nlinarith [D.t_odd.pos]
    suffices (∑ u ∈ Finset.Icc (-1 + -(D.halfGap : ℤ) ^ 2) ((D.halfGap : ℤ) ^ 2 + 1),
        Multiset.count (-u - 1) (J (σ γ))) * D.k ≤ r * D.m by
      simpa [jump_tateDual hL, h_jumps, le_div_iff_mul_le D.k_pos] using this
    grw [sum_count_neg_sub_one_le h_sq, hJ.card_small_le]

/-- If the lattice `L` is potentially crystalline with the single Hodge–Tate jump `c < D.t`, then
every jump of its Tate dual, which is `-c - 1`, lies in `[-h₂² - 1, 0]`, where `h₂ = D.halfGap`. -/
lemma New.Selmer.subset_Icc_of_jump_eq_single {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] {O : CoeffRing ℓ} {L : GalLattice O Γ}
    (hL : IsPotentiallyCrystalline L.ρ) {c : ℕ} (hc : c < D.t)
    (h_jumps : ∀ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ), jump L.ρ γ u = Multiset.count u {(c : ℤ)})
    {γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {U : Finset ℤ} (hU : ∀ u ∈ U, jump L.tateDual.ρ γ u ≠ 0) :
    U ⊆ Finset.Icc (-(D.halfGap ^ 2 + 1 : ℕ) : ℤ) 0 := by
  intro u hu
  have hu_eq : -u - 1 = c := by simpa [jump_tateDual hL, h_jumps] using hU u hu
  have ht_small : 3 * D.t ≤ D.halfGap := D.nat_le_of_hasLogBound
  exact mem_Icc.2 ⟨by push_cast; nlinarith, by omega⟩

/-- The tame case, at one of the two level primes `ℓ = D.levelPrime n` of the data `D`. Here `D.r`
is the rank parameter of the data and `D.t = 5 D.r`; the rank of the lattice `L` is arbitrary.
Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the elements of
`G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. A lattice lies in `InClass F K U` if its
crystalline periods fixed on a neighbourhood of `1` that belongs to the filter `F` span, its
Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and each polynomial allowed by `K s`
kills `s` on its periods, for `s` in inertia. Assume:
* `hL`: `L` lies in the class for `F`, `s ↦ K s⁻¹` and `U'`;
* `h_tame`: for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on polynomials
  holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for `1 ≤ a ≤ D.r`,
  and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r` (`IsTameType`);
* `hU`, `hU'`: with `η = h₂² + 1`, the sign `ε = cmSign σ` of a complex embedding `σ` for the CM
  type, and `S = farWindowStart D i σ` (the `i`-th lift weight at `σ` minus `2 D.t`, `i ≤ D.m`),
  each `U γ` lies in `[-η, η] ∪ -ε · [S, S + 4 D.t]` and each `U' γ` in
  `[-η, η] ∪ ε · [S, S + 4 D.t]`.

Then the defect of `L` for the class `InClass F K U`, the length of the crystalline cocycles modulo
those orthogonal, under cup products, to the crystalline cocycles of the lattices in the class,
normalised so that `O / ℓ` has length `1`, is at most `[G_ℓ : Γ] · rank L · defectBound D ℓ / x` for
`0 < x ≤ D.t`. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType {P : Parameters} {D : Data P}
    {n : Fin 2} [ThePrime (D.levelPrime n)] [PadicIso (D.levelPrime n)] {Γ : Type} [Group Γ]
    [𝒥 : OverGp Γ (D.levelPrime n)] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl (D.levelPrime n)} (h_group : IsCompletionGroup e 𝒥.toGp)
    {O : CoeffRing (D.levelPrime n)} {L : GalLattice O Γ} {F : Filter Γ}
    {K : Γ → Polynomial O → Prop} {U U' : (O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n]) → Finset ℤ}
    (hL : InClass F (fun s : Γ ↦ K s⁻¹) U' L)
    (h_tame : ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 →
      IsTameType (D.levelPrime n) D.r ((D.r + D.t) * D.r) (K s))
    {i : ℕ} (hi : i ≤ D.m) {σ : D.E →+* ℂ}
    (hU : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign σ) (farWindowStart D i σ) (4 * D.t) (U γ))
    (hU' : ∀ γ : O →ₐ[ℤ_[D.levelPrime n]] ℂ_[D.levelPrime n],
      FitsWindows (D.halfGap ^ 2 + 1) (cmSign σ) (farWindowStart D i σ) (4 * D.t) (U' γ))
    {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ D.t) :
    O.normLength (dualDefect (InClass F K U) L) ≤
      𝒥.toGp.range.index * ↑(finrank O L * (defectBound D (D.levelPrime n) / x)) := by
  -- `ℓ` exceeds the bound that `hasCupExponent_of_isTameType` asks for, at b-places and at the
  -- other places.
  have h_large : farWindowStart D i σ + 6 * (4 * D.t + (D.halfGap ^ 2 + 1)) +
      D.r ^ 2 * ((D.r + D.t) * D.r + 1) ^ 2 + 2 < D.levelPrime n := by
    grw [farWindowStart, sub_le, hi]
    split_ifs <;> exact D.nat_lt_of_hasLogBound
  exact normLength_dualDefect_le_of_hasCupExponent hL.isPotentiallyCrystalline
    (by grw [two_mul_tame_exponent_le_defectBound D n hx_pos hx_le])
    (hasCupExponent_of_isTameType (Γ := ⟨Γ⟩) h_group.1
      (mem_range_of_modEq_one h_group (D.levelPrime_modEq_one n)) hL h_tame hU hU' h_large)

/-- The defect bound at one place above `ℓ`. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto the
elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`; each `g` in `G_ℓ` gives a
complex embedding `complexEmbeddingOf e g` of `E`. Let the multisets `J σ` be the weights of a main
summand (`IsMainSummandWeights`): `1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has
`h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies within `D.t` of `∓ w_i(σ)` for one lift weight
`w_i = D.liftWeight i` with `i ≤ m`, at most `r m / k` members have `|u| ≤ 2 h₂²`, and at most `r`
members of `J σ` and `J σ̄` together are negative. Here `O` runs over the rings of integers of
finite Galois extensions of `ℚ_ℓ`, and large means containing a given one. Let `O` be large. A
lattice lies in `InClass F K U` if its crystalline periods fixed on a neighbourhood of `1` that
belongs to the filter `F` span, its Hodge–Tate jumps at each embedding `γ` of `O` lie in `U γ`, and
each polynomial allowed by `K s` kills `s` on its periods, for `s` in inertia. Let the class be
adapted to the lattices `L c` (`IsSummandClass`): it is tame with `ℓ` a level prime of `D`, or
crystalline (`F = ⊤`, `K = ⊥`); each member of `U γ` is a jump of some `L c`; the main summand
`L none` has rank `r` and jumps `J (complexEmbeddingOf e g)` at the embedding `a ↦ g a` of `O`; and
`L (some c)` has the single jump `c`. If `L c` lies in the class, then the defect of its Tate dual,
the length of the crystalline cocycles modulo those orthogonal, under cup products, to the
crystalline cocycles of the lattices in the class, normalised so that `O / ℓ` has length `1`, is at
most `[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and
`x = D.t` otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals,
where `m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is
the product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`; the division by `x` is exact. -/
lemma New.Selmer.normLength_dualDefect_le_of_isSummandClass {P : Parameters} {ℓ : ℕ} {Γ : Type}
    {D : Data P} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hJ : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ},
      IsSummandClass D r (fun g : Gp ℓ ↦ J (complexEmbeddingOf e g)) L F K U →
      ∀ c : Option (Fin t), InClass F K U (L c) →
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  -- In the tame case the bound is `normLength_dualDefect_le_defectBound_of_isTameType`; in the
  -- crystalline case it is `normLength_dualDefect_le_of_crystallineSizes`, with the sizes of the
  -- data checked by `crystallineSizes_data`.
  filter_upwards [eventually_exists_lettersReadThick (D := D) h_group] with
    O h_chart L F K U ⟨h_type, h_jump, h_main, h_char, h_rank⟩ c h_in
  subst h_rank
  set x : ℕ := if c = none then 1 else D.t
  obtain ⟨i, hi, h_mem⟩ := hJ.low_or_high
  obtain ⟨hx_le, hx_pos⟩ : x ≤ D.t ∧ 0 < x := by have := D.t_odd.pos; lia
  -- Every coefficient embedding is given by an element of `G_ℓ`.
  choose lift h_lift using
    (coefficientEmbedding_surjective : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∃ g : Gp ℓ,
      coefficientEmbedding O g = γ)
  let σ (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : D.E →+* ℂ := complexEmbeddingOf e (lift γ)
  have h_count (b : Option (Fin t)) (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
      jump (L b).ρ γ u = Multiset.count u (b.elim (J (σ γ)) fun c : Fin t ↦ {↑c}) := by
    cases b with
    | none => simpa only [h_lift, Option.elim_none] using h_main (lift γ) u
    | some c => simpa only [h_lift, Option.elim_some] using h_char c (lift γ) u
  -- A jump of the class is a jump of the main summand or of one of the characters.
  have hU : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ, u ∈ J (σ γ) ∨ ∃ c < t, u = (c : ℕ) := by
    simpa [h_count, Option.exists, Fin.exists_iff] using h_jump
  -- The jumps of the class and of its dual lie in opposite windows.
  have h_win (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) :
      FitsWindows (D.halfGap ^ 2 + 1) (-cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          (U γ) ∧
        FitsWindows (D.halfGap ^ 2 + 1) (cmSign (σ γ)) (farWindowStart D i (σ γ)) (4 * D.t)
          ((U γ).image fun u : ℤ ↦ -u - 1) :=
    fitsWindows_and_image_neg_sub_one hJ.t_le (h_mem (σ γ)) (hU γ)
  have h_dual : InClass F (fun s : Γ ↦ K s⁻¹)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ (U γ).image fun u : ℤ ↦ -u - 1) (L c).tateDual := h_in.dual
  obtain ⟨n, rfl, h_tame⟩ | ⟨rfl, rfl⟩ := h_type
  · -- Tame case, `ℓ = D.levelPrime n`. As `ℓ ≡ 1` modulo the conductor, all `g` read the same
    -- embedding.
    have h_emb (g : Gp (D.levelPrime n)) : complexEmbeddingOf e g = complexEmbeddingOf e 1 :=
      h_group.complexEmbeddingOf_eq_iff.2
        (mem_range_of_modEq_one h_group (D.levelPrime_modEq_one n) _)
    simp only [σ, h_emb] at h_win
    simpa only [finrank_linearMap_self] using
      normLength_dualDefect_le_defectBound_of_isTameType h_group h_dual h_tame hi
        (fun γ ↦ (h_win γ).1) (fun γ ↦ (h_win γ).2) hx_pos hx_le
  -- Crystalline case: `normLength_dualDefect_le_of_crystallineSizes` with `Q = k t`, `h = h₂`,
  -- `G = offWeight`, `b = natB` and at most `μ = rank · m / (k x)` low jumps.
  obtain ⟨k, ζ, T, s, h_reads⟩ := h_chart
  -- The class of the dual is kept with its true jumps only.
  let U' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
    ((U γ).image fun u : ℤ ↦ -u - 1).filter (jump (L c).tateDual.ρ γ · ≠ 0)
  have hU' (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : ∀ u ∈ U' γ, jump (L c).tateDual.ρ γ u ≠ 0 :=
    fun _ hu ↦ (mem_filter.1 hu).2
  have h_dual' : InClass ⊤ ⊥ U' (L c).tateDual := h_dual.imp_right (by simp +contextual [U'])
  have h_reads' : LettersReadThick k (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ γ ζ)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ InfinitePlace.mk (σ γ) ∈ D.bPlaces)
      (fun γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] ↦ cmSign (σ γ)) (D.k * D.t) D.halfGap T s :=
    { h_reads with
      thick_iff := fun γ hγ ↦ by simpa only [h_lift] using h_reads.thick_iff (lift γ) hγ
      sign_eq := fun γ hγ ↦ by simpa only [h_lift] using h_reads.sign_eq (lift γ) hγ }
  refine normLength_dualDefect_le_of_crystallineSizes (Γ := ⟨Γ⟩) (D.k * D.t) D.m D.halfGap
    (finrank O (L c) * D.m / (D.k * x)) (crystallineSizes_data D hi) (fun γ ↦ (h_win γ).1)
    (fun γ u hu ↦ (h_win γ).2 u (filter_subset _ _ hu)) h_dual' ?_ ?_ h_group.1 k ζ h_reads'
  · cases c with
    | none =>
      -- The main summand: the negative jumps are at most `-h₂ / 2`, and few jumps are low.
      refine .inl ?_
      simpa [x] using hasFewLowJumps_tateDual_of_isMainSummandWeights h_in.isPotentiallyCrystalline
        hJ (h_count none) hU hU'
    | some c =>
      -- A character: the only jump is `-c - 1`, which is low and negative.
      exact .inr fun γ ↦ subset_Icc_of_jump_eq_single h_in.isPotentiallyCrystalline
        (c.2.trans_le hJ.t_le) (h_count (some c)) (hU' γ)
  · simpa only [finrank_linearMap_self] using
      crystalline_bound_le_defectBound D ℓ (finrank O (L c)) hx_pos hx_le

/-- The bound of `New.Selmer.normLength_dualDefect_le_of_isSummandClass`, with the clauses of
`New.Selmer.IsSummandClass` as separate hypotheses. Let `𝒥.toGp : Γ → G_ℓ` be an open embedding onto
the elements of `G_ℓ = Gal(ℚ̄_ℓ / ℚ_ℓ)` that fix `e E`, where `E = D.E`. Let the multisets `J σ`,
for the complex embeddings `σ` of `E`, be the weights of a main summand (`IsMainSummandWeights`):
`1 ≤ r ≤ D.r`, `t ≤ D.t = 5 D.r`, each member `u` of `J σ` has `h₂ / 2 ≤ |u| ≤ 4 m h₂` or lies
within `D.t` of `∓ w_i(σ)` for one lift weight `w_i = D.liftWeight i` with `i ≤ m`, at most
`r m / k` members have `|u| ≤ 2 h₂²`, and at most `r` members of `J σ` and `J σ̄` together are
negative. Let the coefficient ring `O` be large. The class `InClass F K U` of lattices (given by
admissibility along `F`, polynomial conditions `K s` on inertia and allowed Hodge–Tate jumps `U γ`)
is crystalline without condition on inertia, or tame: `ℓ` is one of the two level primes
`D.levelPrime n`, and for each `s` in inertia (`IsWeilPair (𝒥.toGp s) 0`) the condition `K s` on
polynomials holds for `X ^ e' - 1`, with `e'` the least common multiple of the `ℓ ^ a - 1` for
`1 ≤ a ≤ D.r`, and for a monic polynomial over `ℤ_ℓ` of degree at most `(D.r + D.t) D.r`
(`IsTameType`). Each member of `U γ` is a jump of a summand `L i`. At the embedding
`coefficientEmbedding O g : a ↦ g a` of `O`, the main summand `L none`, of rank `r`, has the jumps
`J σ` for the complex embedding `σ = complexEmbeddingOf e g` given by `g`, and `L (some c)` has the
single jump `c`. If `L c` lies in the class, the defect of its Tate dual, the length of the
crystalline cocycles modulo those orthogonal, under cup products, to the crystalline cocycles of the
lattices in the class, normalised so that `O / ℓ` has length `1`, is at most
`[G_ℓ : Γ] · rank (L c) · defectBound D ℓ / x`, where `x = 1` for the main summand and `x = D.t`
otherwise. Here `defectBound D ℓ = 10⁶ (m / k) (b v_ℓ(M) + λ)` in the nonnegative reals, where
`m = D.m`, `k = D.k = D.r + 1 - m`, `b = D.natB` is the weight at the b-places, `M = D.M` is the
product of the two level primes, and `λ = crystallineLoss h₂ b ℓ` is the `ℓ`-adic valuation of
`(2 b)! (∏ a) ^ h₂³`, with `a` over the positive integers in `(b - 30 h₂³, b + 30 h₂³]` and
`h₂ = D.halfGap = D.r ^ 8`. -/
lemma New.Selmer.summand_defect_le_at_place {P : Parameters} {ℓ : ℕ} {Γ : Type} {D : Data P}
    [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_weights : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
        (_h_tame_or_crystalline : (∃ n : Fin 2, ℓ = D.levelPrime n ∧
            ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
          (F = ⊤ ∧ K = ⊥))
        (_h_class_jump : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ,
          ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0)
        (_h_jumps : ∀ (i : Option (Fin t)) (g : Gp ℓ), HasJumps (L i).ρ (coefficientEmbedding O g)
          (i.elim (J (complexEmbeddingOf e g)) fun c : Fin t ↦ {↑c}))
        (_h_rank : finrank O (L none) = r) (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  filter_upwards [normLength_dualDefect_le_of_isSummandClass h_weights h_group] with
    O h_bound L F K U h_type h_jump h_jumps h_rank
  exact h_bound ⟨h_type, h_jump, h_jumps none, fun c ↦ h_jumps (some c), h_rank⟩

end OnePlaceDefect

end GrhPort3

-- New.Congruences.LocalLoss.LocalLattices
section GrhPort4

/-!
# Tame classes from roots of unity and lattices read at a place above ℓ

This file passes local properties of an ℓ-adic representation R of the Galois group of E to lattices
over a coefficient ring O. Classes of polynomials defined by roots of unity are shown to be tame.
Conjugate self-dual representations of given level are shown to be trivial on inertia away from ℓ, M
and their level, where M = p₀p₁ is the product of the primes p₀, p₁ of the data.

## Main definitions and results

* `New.Selmer.isTameType_of_roots`: a class of polynomials containing those that vanish on a given
  multiset of at most N roots of unity of orders dividing ℓ^a - 1, 1 ≤ a ≤ r, is
  `New.Lift.IsTameType`.
* `New.Selmer.localLattice`: a lattice restricted to the decomposition group at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.hasJumps_localLattice`: a lattice in a conjugate self-dual
  representation of given level has the jumps of the representation at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.inClass_localLattice`: a lattice in a conjugate self-dual
  representation of given level inherits admissibility at a place above ℓ and, if the place divides
  M, the polynomials that kill inertia.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁ = 3^c 2^s q₀, for the
  exponent s of the data.
* `New.Selmer.AbsGal`: The absolute Galois group of the field E of the data D: automorphisms of an
  algebraic closure of E fixing E.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.
* `New.Selmer.IsConjSelfDualOfLevel`: R is conjugate self-dual, and at every place outside the level
  S or above ℓ M it is of finite type, has the prescribed jumps, and is good away from M.
* `New.Lift.InClass`: a lattice over O at a place above ℓ is admissible along the supremum of a
  given filter and the filter near 1, has its jumps in given sets, and inertia elements are killed
  on its periods by given polynomials.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

namespace New.Selmer

open Period Lift Polynomial GaloisRep Multiset minpoly Pi Filter Function

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
  {n : Type} [Fintype n] [DecidableEq n]

/-- Let M be a multiset of at most N elements of ℚ̄_ℓ, each a root of X^(ℓ^a − 1) − 1 for some
1 ≤ a ≤ r, and K a property of polynomials over O that holds for all those vanishing on M. Then
`IsTameType ℓ r (N * r) K` holds, that is, K holds for X^e − 1, with e the least common multiple of
the ℓ^i − 1 for 1 ≤ i ≤ r, and for (the image over O of) some monic polynomial over ℤ_ℓ of degree
at most Nr. -/
lemma isTameType_of_roots {N r : ℕ} {K : O[X] → Prop} {M : Multiset (PadicAlgCl ℓ)}
    (h_card : card M ≤ N) (h_root : ∀ y ∈ M, ∃ a ∈ Set.Icc 1 r, y ^ (ℓ ^ a - 1) = 1)
    (hK : ∀ Q : O[X], (∀ y ∈ M, Q.aeval y = 0) → K Q) :
    Lift.IsTameType ℓ r (N * r) K := by
  -- A root of `y ^ (ℓ ^ a - 1) = 1` is a Teichmüller lift in the unramified ring of degree `a ≤ r`,
  -- so its minimal polynomial over `ℤ_[ℓ]` is monic of degree at most `r`; take their product.
  have h_minpoly (y : PadicAlgCl ℓ) (hy : y ∈ M) :
      (minpoly ℤ_[ℓ] y).Monic ∧ (minpoly ℤ_[ℓ] y).natDegree ≤ r := by
    obtain ⟨a, ⟨ha_pos, ha_le⟩, hya⟩ := h_root y hy
    obtain ⟨x, hx⟩ : ∃ x : flatFq (a.toPNat ha_pos),
        wittToQpBar (WittVector.teichmuller ℓ x) = y :=
      exists_flatFq_teichmuller_eq (f := a.toPNat ha_pos) wittToQpBar.toRingHom y fun _ ↦ hya
    rw [← hx, minpoly.algHom_eq _ wittToQpBar_injective]
    refine ⟨minpoly.monic (.of_finite ℤ_[ℓ] _), ?_⟩
    calc
      _ ≤ Module.finrank ℤ_[ℓ] (WittFq (a.toPNat ha_pos)) := minpoly.natDegree_le _
      _ ≤ a := KummerChart.JumpLattice.finrank_wittFq.le
      _ ≤ r := ha_le
  let q : ℤ_[ℓ][X] := (M.map (minpoly ℤ_[ℓ])).prod
  have hq_monic : q.Monic := monic_multiset_prod_of_monic _ _ fun y hy ↦ (h_minpoly y hy).1
  have hq_natDegree : q.natDegree ≤ N * r :=
    calc
      q.natDegree ≤ ((M.map (minpoly ℤ_[ℓ])).map natDegree).sum := natDegree_multiset_prod_le _
      _ ≤ card M * r := by
        simpa using sum_map_le_sum_map _ (fun _ ↦ r) fun y hy ↦ (h_minpoly y hy).2
      _ ≤ N * r := by gcongr
  refine ⟨hK _ fun y hy ↦ ?_, q, hq_monic, hq_natDegree, hK _ fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hya⟩ := h_root y hy
    obtain ⟨c, hc⟩ : ℓ ^ a - 1 ∣ (Finset.Icc 1 r).lcm fun i : ℕ ↦ ℓ ^ i - 1 :=
      Finset.dvd_lcm (by simpa)
    simp [hc, pow_mul, hya]
  · simpa [q, map_multiset_prod] using ⟨y, hy, minpoly.aeval ℤ_[ℓ] y⟩

/-- The lattice of `ρ` restricted to the decomposition group at the place `v` above `ℓ`. -/
noncomputable abbrev localLattice {m : Type} [Fintype m] [DecidableEq m]
    (ρ : AbsGal D →* Matrix m m O) (v : placesDividing D.E ℓ) :
    Lift.GalLattice O (decompGroup (AbsGal D) (placeOver v.val)) :=
  matrixLattice (ρ.comp (decompGroup (AbsGal D) (placeOver v.val)).subtype)

/-- Let u be a lattice in R, that is, conjugate to R over ℚ̄_ℓ. Then there is an injective map F
from Oⁿ to ℚ̄_ℓⁿ that is semilinear for the inclusion `O.val.val` of O, sends the standard basis to
a basis, and carries the action of u to that of R. -/
lemma IsLatticeIn.exists_equivariant_embedding {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) :
    ∃ (F : (n → ↑O) →ₗ[ℤ_[ℓ]] (n → PadicAlgCl ℓ))
      (b : Module.Basis n (PadicAlgCl ℓ) (n → PadicAlgCl ℓ)),
      (∀ x : n → ↑O, F x = 0 → x = 0) ∧
      (∀ (a : ↑O) (x : n → ↑O), F (a • x) = O.val.val a • F x) ∧
      (∀ i : n, F (basisFun O n i) = b i) ∧
      ∀ (g : AbsGal D) (x : n → ↑O), F ((u g).mulVec x) = matrixRep R g (F x) := by
  -- `F` is the inclusion `O ^ n → ℚ̄_ℓ ^ n` followed by the change of basis `B`.
  obtain ⟨B, hB⟩ := hu
  let L : (n → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ] (n → PadicAlgCl ℓ) := B.toLin.toLinearEquiv
  let F : (n → ↑O) →ₗ[ℤ_[ℓ]] (n → PadicAlgCl ℓ) :=
    L.toLinearMap.restrictScalars ℤ_[ℓ] ∘ₗ O.val.val.toLinearMap.compLeft n
  refine ⟨F, (basisFun (PadicAlgCl ℓ) n).map L, by simp [F, funext_iff],
    fun a x ↦ L.map_smul (O.val.val a) (O.val.val ∘ x), fun i ↦ ?_, fun g x ↦ ?_⟩
  · simp [F, funext_iff, single_apply, apply_ite]
  · calc
      F ((u g).mulVec x) = L (((u g).map O.val.val).mulVec (O.val.val ∘ x)) :=
        congrArg L (funext (O.val.val.toRingHom.map_mulVec (u g) x))
      _ = matrixRep R g (L (O.val.val ∘ x)) := by
        -- `-Subalgebra.coe_val` keeps `O.val.val` in the form in which `hB` states it
        simp [← hB, L, matrixRep, mul_assoc, -Subalgebra.coe_val]

/-- Let u be a lattice in R over O, w a place of E above ℓ, and 𝓕 a filter on the decomposition
group at w that is coarser than `nearOne`, the filter of neighbourhoods of 1 pulled back from
Gal(ℚ̄_ℓ/ℚ_ℓ). A representation on T is admissible along 𝓕 if the elements of B_max ⊗ T fixed by
𝓕-almost all group elements span it over B_max. If R at w is admissible along 𝓕, then so is u at
w. -/
lemma IsLatticeIn.isAdmissible_localLattice {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) {w : placesDividing D.E ℓ}
    {𝓕 : Filter (decompGroup (AbsGal D) (placeOver w.val))}
    (h_le : nearOne (decompGroup (AbsGal D) (placeOver w.val)) ≤ 𝓕)
    (h_adm : Period.IsAdmissible (decompRep R (placeOver w.val)) 𝓕) :
    Period.IsAdmissible (localLattice u w).ρ 𝓕 := by
  obtain ⟨F, -, F_inj, -, -, F_mulVec⟩ := hu.exists_equivariant_embedding
  -- the family of jointly injective maps consists of the single map `F`
  exact .of_jointly_injective h_le (fun _ : Unit ↦ h_adm) (fun _ ↦ F)
    (fun _ ↦ .of_forall fun s ↦ F_mulVec s) fun x hx ↦ F_inj x (hx ())

/-- Let u be a lattice in R over O and w a place of E above ℓ. Let (s, m) be a Weil pair: s, in the
decomposition group at w, acts on the residue field of ℚ̄_ℓ as x ↦ x^(1/ℓ^m). A polynomial kills (s,
m) on a representation ρ on T (`IsKilledBy`) if ρ is potentially crystalline and the polynomial
vanishes at the B_max-linear operator on B_max ⊗ T that extends φ^m s ⊗ ρ(s), with φ the Frobenius,
from the elements fixed by all g near 1. If the polynomial Q over O, read in ℚ̄_ℓ, kills (s, m) on R
at w, then Q kills (s, m) on u at w. -/
lemma IsLatticeIn.isKilledBy_localLattice {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n}
    (hu : IsLatticeIn R u) {w : placesDividing D.E ℓ}
    {s : decompGroup (AbsGal D) (placeOver w.val)} {m : ℕ} {Q : O[X]}
    (hs : IsWeilPair (OverGp.toGp s : Gp ℓ) m)
    (h_kills : IsKilledBy (decompRep R (placeOver w.val)) s m (Q.map O.val.val)) :
    IsKilledBy (localLattice u w).ρ s m Q := by
  obtain ⟨F, -, F_inj, F_smul, -, F_mulVec⟩ := hu.exists_equivariant_embedding
  -- the family of jointly injective maps consists of the single map `F`, equivariant for all `g`
  exact .of_jointly_injective hs (fun _ ↦ F) (fun _ ↦ .of_forall fun g ↦ F_mulVec g)
    (fun x hx ↦ F_inj x (hx ())) le_top (fun _ : Unit ↦ h_kills) rfl fun _ ↦ F_smul

variable [PadicIso ℓ]

/-- Fix an isomorphism ℂ ≅ ℚ̄_ℓ (`PadicIso ℓ`), let p₀, p₁ be the primes of the data D and M = p₀p₁,
so that `placesAboveM D` is the set of places of E above p₀ or p₁. Let R be a conjugate self-dual
representation of level S: R is conjugate self-dual up to a twist given by t, and local conditions
hold at the places outside S or dividing ℓM, among them the jumps τ, read through this isomorphism.
Then R is trivial on every inertia group above a place of E that is outside S and does not divide
ℓM. -/
lemma IsConjSelfDualOfLevel.eq_one_of_mem_inertiaAbove {τ : (D.E →+* ℂ) → Multiset ℤ} {t : ℕ}
    {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E n} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) :
    ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ S)ᶜ, R g = 1 := by
  -- at such a place `GaloisRep.IsGoodAt R A` holds and `ℓ` is a unit, so `R` is trivial on inertia
  rintro g ⟨v, hv, A, hA, hg⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hv
  obtain ⟨⟨hvℓ, hvM⟩, hvS⟩ := hv
  obtain ⟨-, -, h_good⟩ := h_selfDual.local_conditions v (by simp [hvS]) hA
  have h_unit : A.valuation (ℓ : Ω) = 1 := by
    simpa [hA.valuation_natCast_eq_one_iff, placesDividing] using hvℓ
  obtain ⟨h_unramified, -⟩ := h_good hvM
  exact h_unramified h_unit g hg

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, where e : E → ℚ̄_ℓ is the embedding attached to the
place w above ℓ, g is in Gal(ℚ̄_ℓ/ℚ_ℓ), and ι is the isomorphism ℂ ≅ ℚ̄_ℓ of `PadicIso ℓ`. -/
noncomputable abbrev complexEmbeddingAt (w : placesDividing D.E ℓ) (g : Gp ℓ) : D.E →+* ℂ :=
  complexEmbeddingOf ((localChart ℓ D.E w).e.comp (algebraMap D.E Ω)) g

/-- The filter `⊥` if the place w above ℓ lies above p₀ or p₁, and `⊤` otherwise. A conjugate
self-dual representation of given level is admissible at w along its supremum with the filter near
1: potentially crystalline in the first case, crystalline in the second. -/
noncomputable def crystallinityFilter (w : placesDividing D.E ℓ) :
    Filter (decompGroup (AbsGal D) (placeOver w.val)) :=
  ⨅ _ : w.val ∈ placesAboveM D, ⊥

/-- The place w lies above one of the primes p₀, p₁ of the data, and the polynomial Q over O kills
the pair (s, 0) on every representation in the class 𝓡, restricted to the decomposition group at w
(`New.Period.IsKilledBy`). -/
def KillsAboveM (𝓡 : GalRep ℓ D.E n → Prop) (w : placesDividing D.E ℓ)
    (s : decompGroup (AbsGal D) (placeOver w.val)) (Q : O[X]) : Prop :=
  w.val ∈ placesAboveM D ∧
    ∀ R : GalRep ℓ D.E n, 𝓡 R → IsKilledBy (decompRep R (placeOver w.val)) s 0 (Q.map O.val.val)

/-- The set of members of τ at `complexEmbeddingAt w g`, for a chosen g in Gal(ℚ̄_ℓ/ℚ_ℓ) that
induces the embedding γ of O. -/
noncomputable def jumpSetAt (τ : (D.E →+* ℂ) → Multiset ℤ) (w : placesDividing D.E ℓ)
    (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
  (τ (complexEmbeddingAt w (surjInv coefficientEmbedding_surjective γ))).toFinset

/-- Fix an isomorphism ι : ℂ ≅ ℚ̄_ℓ (`PadicIso ℓ`). Let R be a conjugate self-dual representation of
given level with jumps τ, u a lattice in R over O, w a place of E above ℓ with its chosen embedding
e : E → ℚ̄_ℓ, and g in Gal(ℚ̄_ℓ/ℚ_ℓ). Then the Hodge–Tate jumps of u at w, at the embedding x ↦ g(x)
of O in ℂ_ℓ and with multiplicity, are the value of τ at the complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E
(`complexEmbeddingAt w g`). -/
lemma IsConjSelfDualOfLevel.hasJumps_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)}
    (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hu : IsLatticeIn R u)
    (w : placesDividing D.E ℓ) (g : Gp ℓ) :
    HasJumps (localLattice u w).ρ (coefficientEmbedding O g) (τ (complexEmbeddingAt w g)) := by
  -- Jumps are unchanged by extension of scalars from `O` to `ℚ̄_ℓ`.
  obtain ⟨-, h_jump, -⟩ := h_selfDual.local_conditions w.val (by simp) w.val.isPlaceOver_placeOver
  obtain ⟨F, b, -, F_smul, F_basis, F_mulVec⟩ := hu.exists_equivariant_embedding
  have F_equivariant (s : decompGroup (AbsGal D) (placeOver w.val)) (x : n → ↑O) :
      F ((localLattice u w).ρ s x) = decompRep R (placeOver w.val) s (F x) := F_mulVec s x
  intro i
  -- `coefficientEmbedding O g` is the restriction to `O` of the map that reads `ℚ̄_ℓ` in `ℂ_ℓ`
  -- through `g`
  rw [coefficientEmbedding, ← jump_baseChange ⟨F.toAddHom, F_smul⟩ (basisFun O n) b F_basis
    (.of_forall F_equivariant)]
  exact (h_jump (g := g) (fun _ ↦ rfl) i).symm

/-- Fix an isomorphism ℂ ≅ ℚ̄_ℓ (`PadicIso ℓ`), and let p₀, p₁ be the primes of the data D. Let R be
a conjugate self-dual representation of level S with jumps τ that belongs to a class 𝓡 of
representations, u a lattice in R over O, and w a place of E above ℓ. Then u at w satisfies the
three conditions of `New.Lift.InClass`.
* It is potentially crystalline, and crystalline unless w lies above p₀ or p₁.
* At each embedding γ of O in ℂ_ℓ, its Hodge–Tate jumps lie in `jumpSetAt τ w γ`: the set of members
  of the multiset τ at the complex embedding `complexEmbeddingAt w g`, for a chosen g in
  Gal(ℚ̄_ℓ/ℚ_ℓ) that induces γ.
* Suppose w lies above p₀ or p₁ and s is in the inertia group at w. Let Q be a polynomial over O
  such that every member of 𝓡 is potentially crystalline at w and Q vanishes at its operator of s,
  the B_max-linear map on B_max ⊗ T that extends the action of s on the elements fixed by some open
  subgroup of the Galois group (`KillsAboveM 𝓡 w s Q`; T is the space of the representation, B_max
  the period ring `Bmax`). Then Q vanishes at the operator of s for u. -/
lemma IsConjSelfDualOfLevel.inClass_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O} {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)}
    {𝓡 : GalRep ℓ D.E n → Prop} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) (w : placesDividing D.E ℓ) :
    InClass (crystallinityFilter w) (KillsAboveM 𝓡 w) (jumpSetAt τ w) (localLattice u w) := by
  refine ⟨?_, fun γ i hi ↦ ?_, fun s Q ⟨_, h_kills⟩ hs ↦ ?_⟩
  · -- `R` is potentially crystalline at `w`, and crystalline if `w` is not in `placesAboveM D`
    obtain ⟨⟨-, h_potCrys⟩, -, h_good⟩ :=
      h_selfDual.local_conditions w.val (by simp) w.val.isPlaceOver_placeOver
    refine hu.isAdmissible_localLattice le_sup_left ?_
    by_cases hw : w.val ∈ placesAboveM D
    · simp [crystallinityFilter, hw, h_potCrys]
    · obtain ⟨-, h_crys⟩ := h_good hw
      simp [crystallinityFilter, hw, h_crys]
  · -- a jump of nonzero multiplicity at `γ` is a member of `τ` at any `g` that induces `γ`
    let g : Gp ℓ := surjInv coefficientEmbedding_surjective γ
    have hg : coefficientEmbedding O g = γ := surjInv_eq coefficientEmbedding_surjective γ
    have h_count : jump (localLattice u w).ρ γ i = count i (τ (complexEmbeddingAt w g)) := by
      simpa only [hg] using h_selfDual.hasJumps_localLattice hu w g i
    rwa [jumpSetAt, mem_toFinset, ← count_ne_zero, ← h_count]
  · -- `Q` kills `s` on every member of `𝓡`, in particular on `R`
    exact hu.isKilledBy_localLattice hs (h_kills R hR)

/-- Let R be a conjugate self-dual representation of level S with jumps τ that belongs to a class 𝓡
of representations, u a lattice in R over O and w a place of E above ℓ. Then for each g in
Gal(ℚ̄_ℓ/ℚ_ℓ) the Hodge–Tate jumps of u at w, at the embedding x ↦ g(x) of O, are the value of τ at
`complexEmbeddingAt w g`. Also u at w satisfies `New.Lift.InClass`: it is potentially crystalline,
and crystalline unless w lies above one of the primes p₀, p₁ of the data; its jumps lie in the sets
`jumpSetAt τ w` of members of τ; and if w lies above p₀ or p₁, a polynomial over O that kills an
inertia element on every member of 𝓡 kills it on u. -/
lemma hasJumps_and_inClass_localLattice {τ : (D.E →+* ℂ) → Multiset ℤ}
    {u : AbsGal D →* Matrix n n O}
    {R : GalRep ℓ D.E n} {t : ℕ} {S : Set (FinPlace D.E)} (w : placesDividing D.E ℓ)
    {𝓡 : GalRep ℓ D.E n → Prop} (h_selfDual : IsConjSelfDualOfLevel D t τ S R) (hR : 𝓡 R)
    (hu : IsLatticeIn R u) :
    (∀ g : Gp ℓ, HasJumps (localLattice u w).ρ (coefficientEmbedding O g)
      (τ (complexEmbeddingAt w g))) ∧
      InClass (crystallinityFilter w) (KillsAboveM 𝓡 w) (jumpSetAt τ w) (localLattice u w) :=
  ⟨h_selfDual.hasJumps_localLattice hu w, h_selfDual.inClass_localLattice hR hu w⟩

end New.Selmer

end GrhPort4

-- New.Congruences.LocalLoss.TateDualBound
section GrhPort5

/-!
# A bound for non-crystalline cocycles modulo `ℓ ^ m` by the Tate dual lattice

This file proves a local estimate at a place above `ℓ`, by Tate duality. The group `Γ` maps to the
absolute Galois group of `ℚ_ℓ` (`OverGp Γ ℓ`), `R` is the integer ring of a finite extension of
`ℚ_ℓ` (`PadicIntegerRing R ℓ`), and `L = R ^ d` is the lattice of a matrix representation of `Γ`
(`matrixLattice`). `QuotSpan a` is the ring `R / a`.

* `New.Selmer.ComesFromClass`: a map with values modulo `ℓ ^ m` is the image of a crystalline
  cocycle of a lattice of a given class.
* `New.Selmer.relLength_le_of_comesFromClass`: if the map of `Γ` to the Galois group is an open
  embedding and `L` lies in the class, a module of maps that come from the class, modulo the
  reductions of the crystalline cocycles of `L`, is at most as long as the crystalline cocycles of
  the Tate dual of `L` modulo those orthogonal to the class.
* `New.Selmer.comesFromClass_of_mem_ribetCocycles`: let `η : Γ →* G`, and let the lattices of all
  `u x ∘ η` lie in the class. Then the restriction along `η` of a cocycle in `ribetCocycles u ρ`
  comes from the class.
* `New.Selmer.relLength_ribetCocycles_le`: if the map of `Γ` to the Galois group is an open
  embedding and the lattices of `ρ ∘ η` and of all `u x ∘ η` lie in the class, the same bound holds
  for `ribetCocycles u ρ` modulo the cocycles whose restriction along `η` obeys the linear
  relations that hold on the crystalline cocycles of the lattice `L` of `ρ ∘ η`.

Notions from other files:
* `New.Lift.InClass F K U`: the class of `Γ`-lattices `Y` over `R` (`GalLattice R Γ`) with three
  properties: the periods of `Y` that are fixed by almost all elements of `Γ` near `1` and along the
  filter `F` on `Γ` span; at each algebra map `ι : R → ℂ_ℓ` the Hodge–Tate jumps of `Y` lie in the
  finite set `U ι`; and on the periods of `Y` the polynomial `Q` over `R`, evaluated at the action
  of an element `s` of `Γ`, is zero whenever `s` is in inertia and `K s Q` holds. Such lattices
  are potentially crystalline.
* `New.Period.crysCocycles`: the module `Z_f(T)` of maps `c : Γ → T` that become coboundaries in
  `Bmax ⊗ T`.
* `New.Lift.cupOrthogonal 𝒬 L`: the maps `c : Γ → L` whose cup product with every crystalline
  cocycle of every `Y` in `𝒬` is a coboundary, for every `k` and every pairing `Y × L → ℤ/ℓᵏ(1)`
  given by a `New.Lift.Pairing`.
* `New.Selmer.ribetCocycles u ρ a`: the cocycles for `ρ` with values modulo `a` that obey the
  linear relations among the families `(u x g - 1)_x`.

The estimate bounds the non-crystalline defect above `ℓ` of the cocycles used in
`New.Congruences.FirstOrder.RibetElement`.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

open New Matrix Period Lift Module Function Topology Submodule crysCocycles Ideal.Quotient
  NeZero LinearMap LE DistribSMul

/-- Let `Γ` be a group with a map to the absolute Galois group of `ℚ_ℓ` with open image
(`OverGp Γ ℓ`), let `R` be the integer ring of a finite extension of `ℚ_ℓ`, and let `Γ` act through
the matrix representation `σ` on vectors over `R / ℓ ^ m`. A map `s` from `Γ` to such vectors comes
from the class of lattices `𝒬` if `s = t ∘ a` for a lattice `Y` in `𝒬`, a `Γ`-equivariant `R`-linear
map `t : Y → (R / ℓ ^ m) ^ d` and a crystalline cocycle `a` of `Y` (a map `Γ → Y` that becomes a
coboundary after tensoring with `Bmax`). -/
def New.Selmer.ComesFromClass {ℓ : ℕ} [ThePrime ℓ] {R Γ d : Type} [CommRing R]
    [PadicIntegerRing R ℓ] [Group Γ] [Fintype d] [DecidableEq d] [OverGp Γ ℓ]
    (𝒬 : GalLattice R Γ → Prop) (σ : Γ →* Matrix d d R) (m : ℕ)
    (s : Γ → d → QuotSpan (ℓ ^ m : R)) : Prop :=
  ∃ Y : GalLattice R Γ, 𝒬 Y ∧ ∃ t : Y →ₗ[R] d → QuotSpan (ℓ ^ m : R),
    (∀ (g : Γ) (x : Y), t (Y.ρ g x) = σ g • t x) ∧ ∃ a ∈ crysCocycles Y.ρ, t ∘ a = s

/-- A vector over `R` reduces to `0` modulo `ℓ ^ m` exactly if it lies in `ℓ ^ m R ^ d`. -/
lemma New.Selmer.ker_compLeft_mkQ_eq_pPowMultiples {ℓ : ℕ} [ThePrime ℓ] {R d : Type} [CommRing R]
    [Algebra ℤ_[ℓ] R] (m : ℕ) :
    ((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).toAddMonoidHom.ker = Period.pPowMultiples (d → R) m := by
  ext x
  -- Both sides say that every coordinate of `x` is divisible by `ℓ ^ m`.
  change (mkQ (R ∙ (ℓ : R) ^ m)).compLeft d x = 0 ↔ ∃ y : d → R, (ℓ : ℤ_[ℓ]) ^ m • y = x
  simp [Algebra.smul_def, funext_iff, eq_zero_iff_mem, mem_span_singleton, Classical.skolem,
    mul_comm]

/-- Let `Y` and `L` be `R`-lattices with an action of `Γ`, and let the `R`-linear map `q : Y → L` be
equivariant modulo `ℓ ^ m L` (`pPowMultiples L m`). Let `ψ` be the form `y ⊗ φ ↦ φ (q y)` on
`Y ⊗ L^∨(1)`. Then the coboundary `g ↦ g ψ - ψ` is `ℓ ^ m` times a crystalline cocycle of the Tate
dual of `Y ⊗ L^∨(1)`. -/
lemma New.Selmer.exists_crysCocycles_pow_smul_eq_coboundary {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type}
    [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [OverGp Γ ℓ] {Y L : GalLattice R Γ} {m : ℕ}
    {q : Y →ₗ[R] L} (hq : ∀ (g : Γ) (y : Y), L.ρ g (q y) - q (Y.ρ g y) ∈ Period.pPowMultiples L m) :
    let ψ : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ q)
    ∃ c ∈ crysCocycles (Y.tensor L.tateDual).tateDual.ρ,
      ∀ g : Γ, ℓ ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
  intro ψ
  -- Divide: `g q - q = ℓ ^ m δ g` for linear maps `δ g : Y → L`.
  let mul : L →ₗ[R] L := toLinearMap R L ((ℓ : ℤ_[ℓ]) ^ m)
  have exists_δ (g : Γ) : ∃ δ : Y →ₗ[R] L, ∀ y : Y, mul (δ y) = (Y.ρ.linHom L.ρ g q - q) y := by
    have h_range (y : Y) : (Y.ρ.linHom L.ρ g q - q) y ∈ LinearMap.range mul := by
      simpa [mul] using hq g (Y.ρ g⁻¹ y)
    exact ⟨_, codRestrictOfInjective_comp_apply _ mul (smul_right_injective L NeZero.out) h_range⟩
  choose δ hδ using exists_δ
  -- The forms `c g : y ⊗ φ ↦ φ (δ g y)` give the cocycle, as `crysCocycles` is saturated.
  let c (g : Γ) : (Y.tensor L.tateDual).tateDual := TensorProduct.lift (Dual.eval R L ∘ₗ δ g)
  have c_cob (g : Γ) : (ℓ : ℤ_[ℓ]) ^ m • c g = (Y.tensor L.tateDual).tateDual.ρ g ψ - ψ := by
    ext y φ
    simpa [c, ψ, mul] using congrArg φ (hδ g y)
  refine ⟨c, crysCocycles.mem_of_smul_mem (a := (ℓ : ℤ_[ℓ]) ^ m) NeZero.out ?_, mod_cast c_cob⟩
  rw [show (ℓ : ℤ_[ℓ]) ^ m • c = _ from funext c_cob]
  exact coboundary_mem ψ

/-- Let the map `𝒥.toGp` from `Γ` to the absolute Galois group of `ℚ_ℓ` be an open embedding, and
let `R` be the integer ring of a finite extension of `ℚ_ℓ`. Let `InClass F K U` be the class of
potentially crystalline `Γ`-lattices `Y` over `R` such that `Bmax ⊗ Y` is spanned by the periods
fixed near `1` and along the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie in `U ι`,
and `Q(s) = 0` on the periods for `s` in inertia with `K s Q`. Let the lattice `L = R ^ d` of
`σ` lie in the class. Let `N` be a module of maps `Γ → L / ℓ ^ m`, each of the form `t ∘ a` for a
crystalline cocycle `a` of a lattice `Y` of the class and a `Γ`-equivariant `R`-linear map
`t : Y → L / ℓ ^ m` (`ComesFromClass`). Then the length of `N` modulo the reductions of the
crystalline cocycles of `L` is at most the length of the crystalline cocycles of the Tate dual
`L^∨(1)` modulo those whose cup products with the crystalline cocycles of all lattices of the class
are coboundaries (`dualDefect`). Here `relLength S T` is the length of `S / (S ∩ T)`. -/
lemma New.Selmer.relLength_le_of_comesFromClass {ℓ : ℕ} [ThePrime ℓ] {R Γ d : Type} [CommRing R]
    [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Fintype d]
    [DecidableEq d] [𝒥 : OverGp Γ ℓ] (h_emb : IsOpenEmbedding 𝒥.toGp) {σ : Γ →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hL : InClass F K U (matrixLattice σ)) {m : ℕ}
    {N : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R))}
    (hN : ∀ s ∈ N, ComesFromClass (InClass F K U) σ m s) :
    relLength N ((crysCocycles (matrixLattice σ).ρ).map
        (((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).compLeft Γ)) ≤
      dualDefect (InClass F K U) (matrixLattice σ).tateDual := by
  -- Apply local duality modulo `ℓ ^ m`. Each member of `N`, like each reduction of a crystalline
  -- cocycle of `L`, comes from the class, so it is orthogonal to `cupOrthogonal`.
  let L : GalLattice R Γ := matrixLattice σ
  -- `f` turns the evaluation pairing of the dual and `L` into a perfect pairing `b` over `ℤ_[ℓ]`.
  obtain ⟨f, hf⟩ : ∃ f : Dual ℤ_[ℓ] R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R ℤ_[ℓ]).compr₂ f) :=
    exists_perfect_pairing
  let b : L.tateDual ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L := .ofBijective _ hf
  let : TopologicalSpace (QuotSpan (ℓ ^ m : R)) := ⊥
  have : DiscreteTopology (QuotSpan (ℓ ^ m : R)) := discreteTopology_bot _
  -- The reduction `τ` modulo `ℓ ^ m` is onto, has the kernel `ℓ ^ m L` and is equivariant.
  let τ : (d → R) →ₗ[R] d → QuotSpan (ℓ ^ m : R) := (mkQ (R ∙ (ℓ : R) ^ m)).compLeft d
  have τ_surj : Surjective τ := mk_surjective.comp_left
  have τ_ker : τ.toAddMonoidHom.ker = Period.pPowMultiples L m :=
    ker_compLeft_mkQ_eq_pPowMultiples m
  have τ_equiv (g : Γ) (x : L) : τ (L.ρ g x) = σ g • τ x :=
    funext fun i ↦ map_sum (mkQ (R ∙ (ℓ : R) ^ m)) (fun j : d ↦ σ g i j * x j) Finset.univ
  -- A crystalline cocycle of a lattice of the class, mapped to `L / ℓ ^ m`, is continuous.
  have cont_red {Y : GalLattice R Γ} (hY : InClass F K U Y) (q : Y →ₗ[R] L) {a : Γ → Y}
      (ha : a ∈ crysCocycles Y.ρ) : Continuous ((τ ∘ₗ q) ∘ a) :=
    continuous_comp h_emb hY.isPotentiallyCrystalline (τ ∘ₗ q).toAddMonoidHom
      (fun y ↦ funext fun i ↦ nsmul_quot_eq_zero dvd_rfl (τ (q y) i)) ha
  -- So `L / ℓ ^ m` is a discrete `Γ`-module: `g ↦ g • τ x` is a coboundary plus a constant.
  let V : DiscreteModule ℤ_[ℓ] Γ := .of (actionRep ℤ_[ℓ] (d → QuotSpan (ℓ ^ m : R)) σ) <| by
    suffices ∀ x : L, Continuous fun g : Γ ↦ σ g • τ x by
      simpa [τ_surj.forall, continuous_prod_of_discrete_right]
    intro x
    simpa [τ_equiv] using (cont_red (Y := L) hL .id (coboundary_mem x)).add_const (τ x)
  let A : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) := (crysCocycles L.ρ).map (τ.compLeft Γ)
  let H : Submodule R (Γ → L.tateDual) := cupOrthogonal (InClass F K U) L.tateDual
  -- A map that comes from the class is a continuous cocycle, and its cup products with the members
  -- of `H` are coboundaries.
  have orthogonal (s : Γ → V) (hs : ComesFromClass (InClass F K U) σ m s) :
      IsCupOrthogonal b m (V := V) (τ.restrictScalars ℤ_[ℓ]) H.toAddSubgroup s := by
    obtain ⟨Y, hY, t, t_equiv, a, ha, rfl⟩ := hs
    -- Lift `t` to a linear map `q : Y → L`, which is equivariant modulo `ℓ ^ m`.
    obtain ⟨q, rfl⟩ := projective_lifting_property τ t τ_surj
    have q_equiv (g : Γ) (y : Y) : τ (q (Y.ρ g y)) = σ g • τ (q y) := t_equiv g y
    -- The pairing `(y, φ) ↦ f (φ (q y))` modulo `ℓ ^ m` is one of those tested in `cupOrthogonal`.
    obtain ⟨c, hc, c_cob⟩ := exists_crysCocycles_pow_smul_eq_coboundary (q := q) (m := m)
      fun g y ↦ τ_ker.le (by simp [τ_equiv, q_equiv])
    let P : Pairing Y L.tateDual :=
      { exponent := m, integralForm := TensorProduct.lift (Dual.eval R L ∘ₗ q), toZp := f,
        cocycle := ⟨c, hc⟩, pow_smul_cocycle := c_cob }
    have cocycle_eq (g h : Γ) : τ (q (a (g * h))) = τ (q (a g)) + σ g • τ (q (a h)) := by
      rw [apply_mul ha, map_add, map_add, q_equiv]
    -- The cup product of `q ∘ a` and `z` under `b` is that of `a` and `z` under `P`.
    exact ⟨⟨cont_red hY q ha, cocycle_eq⟩, q ∘ a, rfl, fun z hz ↦ hz Y P hY a ha⟩
  -- Local duality: `[N : N ∩ A]` divides the index of `H ∩ Z` in the crystalline cocycles `Z` of
  -- the dual. The reduction of a crystalline cocycle of `L` comes from the class by `τ` itself.
  have index_dvd : A.toAddSubgroup.relIndex N.toAddSubgroup ∣
      H.toAddSubgroup.relIndex (crysCocycles L.tateDual.ρ).toAddSubgroup :=
    IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal h_emb hL.isPotentiallyCrystalline
      hL.dual.isPotentiallyCrystalline b
      (by simp [b, ← map_mul]) (V := V) (q := τ.restrictScalars ℤ_[ℓ]) τ_equiv τ_surj τ_ker
      (fun z hz ↦ orthogonal (τ ∘ z) ⟨L, hL, τ, τ_equiv, z, hz, rfl⟩)
      fun s hs ↦ orthogonal s (hN s hs)
  -- A relative index is the cardinality of the quotient whose length is `relLength`.
  change relLength N A ≤ relLength (crysCocycles L.tateDual.ρ) H
  exact length_le_of_card_dvd ℓ index_dvd

/-- Let `Γ` be a group with a map to the absolute Galois group of `ℚ_ℓ` with open image
(`OverGp Γ ℓ`), and let `R` be the integer ring of a finite extension of `ℚ_ℓ`. Let `InClass F K U`
be the class of potentially crystalline `Γ`-lattices `Y` over `R` such that `Bmax ⊗ Y` is spanned by
the periods fixed near `1` and along the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie
in `U ι`, and `Q(s) = 0` on the periods for `s` in inertia with `K s Q`. Let `η : Γ →* G`, let `u x`
be matrix representations of `G` of size `n`, and let the lattices `R ^ n` of all `u x ∘ η` lie in
the class. Let `w` be a cocycle of `G` for the matrix representation `ρ`, with values in
`(R / ℓ ^ m) ^ d`, that obeys the linear relations among the families `(u x g - 1)_x`
(`ribetCocycles`). Then `w ∘ η` is the image of a crystalline cocycle of a lattice `Y` of the class
under an `R`-linear map `Y → (R / ℓ ^ m) ^ d` that is equivariant for `ρ ∘ η` (`ComesFromClass`). -/
lemma New.Selmer.comesFromClass_of_mem_ribetCocycles {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type}
    [Fintype X] [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [Group G]
    [Fintype d] [DecidableEq d] [OverGp Γ ℓ] {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R} {F : Filter Γ} {K : Γ → Polynomial R → Prop}
    {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) {m : ℕ}
    {w : G → d → QuotSpan (ℓ ^ m : R)} (hw : w ∈ ribetCocycles u ρ (ℓ ^ m)) :
    ComesFromClass (InClass F K U) (ρ.comp η) m (w ∘ η) := by
  -- `Y` is a subrepresentation of (families of matrices) × (values), determined by its first
  -- component (`Y_inj`), that contains all `(u g - 1 + (ℓ ^ m) ^ k • v, w g)` (`hY`).
  obtain ⟨k, Y, Y_inj, hY⟩ : ∃ (k : ℕ) (Y : Subrepresentation
        ((actionRep R (X → Matrix n n R) (MonoidHom.pi u)).prod
          (actionRep R (d → QuotSpan (ℓ ^ m : R)) ρ))),
      Injective (fun y : Y.toSubmodule ↦ y.val.fst) ∧ ∀ (g : G) (v : X → Matrix n n R),
        ((fun x : X ↦ u x g - 1) + (ℓ ^ m : R) ^ k • v, w g) ∈ Y :=
    ribetCocycles.exists_graph_subrepresentation u ρ hw
  have : IsTorsionFree R Y.toSubmodule := Y_inj.moduleIsTorsionFree _ fun _ _ ↦ rfl
  let Y' : GalLattice R Γ := ⟨Y.toSubmodule, Y.toRepresentation.comp η⟩
  -- The second component `t` is equivariant and maps `a` to the restriction of `w`.
  let t : Y' →ₗ[R] d → QuotSpan (ℓ ^ m : R) :=
    LinearMap.snd R (X → Matrix n n R) (d → QuotSpan (ℓ ^ m : R)) ∘ₗ Y.toSubmodule.subtype
  let a : Γ → Y' := fun g ↦ ⟨((fun x ↦ u x (η g) - 1) + (ℓ ^ m : R) ^ k • 0, w (η g)), hY (η g) 0⟩
  refine ⟨Y', ?_, t, fun _ _ ↦ rfl, a, ?_, rfl⟩
  · -- The columns of the first component embed `Y'` in a sum of the lattices of the `u x ∘ η`.
    let col (c : X × n) : Y' →ₗ[R] matrixLattice ((u c.1).comp η) :=
      { toFun y i := y.val.fst c.1 i c.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    refine .of_jointly_injective (fun c : X × n ↦ hu c.1) col (fun _ _ _ ↦ rfl) fun y hy ↦ Y_inj ?_
    exact funext fun x ↦ Matrix.ext fun i j ↦ congrFun (hy (x, j)) i
  · -- `(ℓ ^ m) ^ k • a` is the coboundary of `y₀`, whose first component equals
    -- `(ℓ ^ m) ^ k • 1` as `u x 1 = 1`, and `crysCocycles` is saturated.
    let y₀ : Y' := ⟨((fun x ↦ u x 1 - 1) + (ℓ ^ m : R) ^ k • 1, w 1), hY 1 1⟩
    have cob_eq : (fun g : Γ ↦ Y'.ρ g y₀ - y₀) = ((ℓ : ℤ_[ℓ]) ^ m) ^ k • a := by
      refine funext fun g ↦ Y_inj (funext fun x ↦ ?_)
      change u x (η g) * (u x 1 - 1 + (ℓ ^ m : R) ^ k • 1) - (u x 1 - 1 + (ℓ ^ m : R) ^ k • 1) =
        ((ℓ : ℤ_[ℓ]) ^ m) ^ k • (u x (η g) - 1 + (ℓ ^ m : R) ^ k • 0)
      rw [← algebraMap_smul R (((ℓ : ℤ_[ℓ]) ^ m) ^ k)]
      simp [smul_sub]
    refine crysCocycles.mem_of_smul_mem (a := ((ℓ : ℤ_[ℓ]) ^ m) ^ k) NeZero.out ?_
    rw [← cob_eq]
    exact coboundary_mem y₀

/-- Let the map `𝒥.toGp` from `Γ` to the absolute Galois group of `ℚ_ℓ` be an open embedding, let
`R` be the integer ring of a finite extension of `ℚ_ℓ`, and let `η : Γ →* G`. Let `u x` (`x : X`)
and `ρ` be matrix representations of `G` over `R` of sizes `n` and `d`. Let the lattices of all
`u x ∘ η` and the lattice `L` of `ρ ∘ η` lie in `InClass F K U`, the class of potentially
crystalline `Γ`-lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods fixed near `1` and along
the filter `F`, the Hodge–Tate jumps at each `ι : R → ℂ_ℓ` lie in `U ι`, and `Q(s) = 0` on the
periods for `s` in inertia with `K s Q`. Take the cocycles of `G` for `ρ` with values modulo `ℓ ^ m`
that obey the linear relations among the families `(u x g - 1)_x` (`ribetCocycles`), modulo those
whose restriction along `η` obeys (`obeying`) all linear relations that hold on the crystalline
cocycles of `L` (`relationsOn`). The length of this quotient is at most that of the crystalline
cocycles of the Tate dual `L^∨(1)` modulo those whose cup products with the crystalline cocycles of
all lattices of the class are coboundaries (`dualDefect`). -/
lemma New.Selmer.relLength_ribetCocycles_le {ℓ : ℕ} [ThePrime ℓ] {X n R Γ G d : Type} [Fintype X]
    [Fintype n] [DecidableEq n] [CommRing R] [PadicIntegerRing R ℓ] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Group G] [Fintype d] [DecidableEq d] [𝒥 : OverGp Γ ℓ]
    (h_emb : IsOpenEmbedding 𝒥.toGp) {η : Γ →* G} {u : X → G →* Matrix n n R}
    {ρ : G →* Matrix d d R}
    {F : Filter Γ} {K : Γ → Polynomial R → Prop} {U : (R →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ x : X, InClass F K U (matrixLattice ((u x).comp η))) (m : ℕ)
    (hL : InClass F K U (matrixLattice (ρ.comp η))) :
    relLength (ribetCocycles u ρ (ℓ ^ m))
        ((obeying (relationsOn (crysCocycles (matrixLattice (ρ.comp η)).ρ))
          (QuotSpan (ℓ ^ m : R))).comap (LinearMap.funLeft R (d → QuotSpan (ℓ ^ m : R)) η)) ≤
      dualDefect (InClass F K U) (matrixLattice (ρ.comp η)).tateDual := by
  let L : GalLattice R Γ := matrixLattice (ρ.comp η)
  let restrict : (G → d → QuotSpan (ℓ ^ m : R)) →ₗ[R] Γ → d → QuotSpan (ℓ ^ m : R) :=
    LinearMap.funLeft R (d → QuotSpan (ℓ ^ m : R)) η
  -- `N` holds the restrictions along `η`, `A` the reductions of the crystalline cocycles of `L`,
  -- and `B` the maps that obey the linear relations that hold on these cocycles.
  let N : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) := (ribetCocycles u ρ (ℓ ^ m)).map restrict
  let A : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) :=
    (crysCocycles L.ρ).map (((mkQ (R ∙ (ℓ : R) ^ m)).compLeft d).compLeft Γ)
  let B : Submodule R (Γ → d → QuotSpan (ℓ ^ m : R)) :=
    obeying (relationsOn (crysCocycles L.ρ)) (QuotSpan (ℓ ^ m : R))
  have hN : ∀ s ∈ N, ComesFromClass (InClass F K U) (ρ.comp η) m s :=
    Set.forall_mem_image.2 fun w hw ↦ comesFromClass_of_mem_ribetCocycles hu hw
  calc relLength (ribetCocycles u ρ (ℓ ^ m)) (B.comap restrict)
      = relLength N B := relLength_comap (ribetCocycles u ρ (ℓ ^ m)) restrict
    _ ≤ relLength N A := relLength_mono le_rfl (map_le_iff_le_comap.2 mkQ_mem_obeying_relationsOn)
    _ ≤ dualDefect (InClass F K U) L.tateDual := relLength_le_of_comesFromClass h_emb hL hN

end GrhPort5

-- New.Congruences.FirstOrder.TraceRelations
section GrhPort6

/-!
# Constants, trace relations, lattices and local defects for Ribet's method

This file fixes the constants of Ribet's method: the bound `New.Selmer.oddClassBound` for the odd
classes, the local defect bound, the error term `New.Selmer.denominatorError` and the clearing
bound `New.Selmer.clearingBound`. It checks the trace relations and chooses block diagonal lattices
for representations with the trace of a twisted main summand plus `t` powers of the cyclotomic
character. It adds up the crystalline colengths of the summands and bounds the local defects.
Here `New.ellVal` is the valuation on `ℚ̄_ℓ` with `ellVal ℓ = 1`, with negative values replaced
by 0, and `New.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `New.Selmer.exists_blockDiagonal_lattice`: let the trace form be non-degenerate on the span of the
  image of `R'`, let `R'` have the trace of the twisted main summand `ψ R` plus the characters
  `O(-e)`, `e < t`, and let the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a
  lattice that is block diagonal with summands `ψ' R₀` and the characters.
* `New.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `ℓ` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `ℓ ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character.
* `New.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `ℓ`.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on ℓ bound their total
distance from the crystalline condition, over all summands and places above ℓ, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, Bloch–Kato conjecture for
four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

namespace New.Selmer

section RibetElement

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

/-- A positive integer, at most `2 ^ (4 (N + t + 3) ^ 27) h_E` for the conductor `N` and the class
number `h_E`, whose valuation in large coefficient rings bounds, for each `0 < e < t`, the length of
the odd classes (`shaOdd`) in `(O/ℓ^ν)(-e)`, and for `e = 0` the length of the unramified
homomorphisms. -/
noncomputable def oddClassBound : ℕ :=
  (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose

lemma oddClassBound_ne_zero : oddClassBound D ≠ 0 :=
  (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose_spec.1

/-- The chosen bound for the odd classes is at most `2 ^ (4 (N + t + 3) ^ 27)` times the class
number of `E`, where `N` is the conductor of the cyclotomic field that contains `E`. -/
lemma oddClassBound_le : oddClassBound D ≤
    2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E := by
  obtain ⟨-, h_size, -⟩ :=
    (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose_spec
  exact h_size

/-- For every sufficiently large coefficient ring `O`, the valuation of `oddClassBound D` bounds
the length of the odd classes `shaOdd` in `(O/ℓ^ν)(-e)`, for all `e < t` and all `ν`. -/
lemma eventually_length_shaOdd_le [ThePrime ℓ] : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ e < D.t, ∀ ν : ℕ,
    length O (shaOdd ℓ D.E O e ν) ≤ addVal O (oddClassBound D) := by
  obtain ⟨-, -, h_odd⟩ :=
    (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E D.algebraMap_mem_cycloField).choose_spec
  exact (eventually_exists_isPrimitiveRoot _).mono fun O hO ↦ h_odd ℓ O ⟨hO, inferInstance⟩

/-- The number `loc_ℓ = 4 f defect_ℓ`: a bound, per unit of rank, for the local defect above `ℓ`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_ℓ = defectBound D ℓ` is an
explicit number that depends only on `D` and `ℓ`. -/
noncomputable def localDefectBound : NNReal := 4 * D.f * defectBound D ℓ

/-- The error term `e_ℓ`, with crude constants. Its four terms pay for the class group and the odd
classes, the places above `p₀ p₁` (the principal level `D.M`), the idempotent and the automorphisms,
and the congruences between the characters `O(-e)`. Here `D.f` is the number of infinite places of
`E`, `D.halfGap = D.r ^ 8`, and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields at the chosen places above `p₀` and `p₁`. -/
noncomputable def denominatorError : ℝ≥0∞ :=
  D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
    2 * padicValNat ℓ D.chosenGroupOrder +
    ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder

/-- The error term `denominatorError D ℓ` is the cast of a natural number, a combination of the
`ℓ`-adic valuations of `oddClassBound D` and `D.chosenGroupOrder`. -/
lemma denominatorError_eq_natCast :
    denominatorError D ℓ =
      ((D.t * padicValNat ℓ (oddClassBound D) + 8 * D.f * D.t * padicValNat ℓ D.chosenGroupOrder +
        2 * padicValNat ℓ D.chosenGroupOrder +
        ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * padicValNat ℓ D.chosenGroupOrder : ℕ) :
          ℝ≥0∞) := by
  simp [denominatorError]

lemma denominatorError_ne_top : denominatorError D ℓ ≠ ⊤ :=
  (denominatorError_eq_natCast D ℓ).trans_ne (ENNReal.natCast_ne_top _)

/-- The clearing bound `β_ℓ = loc_ℓ + (1 + 2 t) e'_ℓ + e_ℓ + v_ℓ(N)` per unit of rank of a main
summand at `ℓ`, where `N = D.chosenGroupOrder`. Here `loc_ℓ = localDefectBound D ℓ` bounds the local
defect, `e'_ℓ = twistError ℓ D` is the number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` allowed for the Selmer
length and for the ramification of a twist, and `e_ℓ` is the error term `denominatorError`. -/
noncomputable def clearingBound : NNReal :=
  localDefectBound D ℓ + (1 + 2 * D.t) * twistError ℓ D + (denominatorError D ℓ).toNNReal +
    padicValNat ℓ D.chosenGroupOrder

variable {D ℓ}

/-- Let `1 ≤ r' ≤ D.r` and `t' ≤ D.t`. Let `sel` and `ram` be at most the allowance
`e'_ℓ = twistError ℓ D`. Then `sel + 2 t' ram + r' loc_ℓ + e_ℓ + v_ℓ(N) ≤ r' β_ℓ`. Here
`N = D.chosenGroupOrder` is a product of orders of general linear groups over residue fields,
`loc_ℓ = localDefectBound D ℓ` bounds the local defect above `ℓ` per unit of rank,
`e_ℓ = denominatorError D ℓ` is an error term, and `β_ℓ = clearingBound D ℓ` is by definition
`loc_ℓ + (1 + 2 D.t) e'_ℓ + e_ℓ + v_ℓ(N)`. -/
lemma add_denominatorError_le_mul_clearingBound {r' t' : ℕ} (hr' : r' ∈ Set.Icc 1 D.r)
    (ht' : t' ≤ D.t) {sel ram : ℝ≥0∞} (h_sel : sel ≤ twistError ℓ D)
    (h_ram : ram ≤ twistError ℓ D) :
    sel + 2 * t' * ram + r' * localDefectBound D ℓ + denominatorError D ℓ +
      padicValNat ℓ D.chosenGroupOrder ≤ r' * clearingBound D ℓ := by
  set err : ℝ≥0∞ := ↑(twistError ℓ D)
  set loc : ℝ≥0∞ := ↑(localDefectBound D ℓ)
  set v : ℝ≥0∞ := ↑(padicValNat ℓ D.chosenGroupOrder)
  have h_one : (1 : ℝ≥0∞) ≤ r' := Nat.one_le_cast.2 hr'.1
  calc
    _ ≤ err + 2 * D.t * err + r' * loc + denominatorError D ℓ + v := by gcongr
    _ = r' * loc + 1 * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by ring
    _ ≤ r' * loc + r' * ((1 + 2 * D.t) * err + denominatorError D ℓ + v) := by gcongr
    _ = r' * clearingBound D ℓ := by
      simp [clearingBound, err, loc, v, coe_toNNReal (denominatorError_ne_top D ℓ), mul_add,
        add_assoc]

/-- The cost of `t' ≤ D.t` characters, an inequality between numbers. Let `v` be the `ℓ`-adic
valuation of `D.chosenGroupOrder`, let `h ≤ v` and put `sep = D.halfGap * h`. Let
`(k + nTest) sep ≤ halfGap ^ 22 h` and `nDetect ≤ 2 (k + nTest)`. Let `tame ≤ 2 ram + 8 D.f v` (the
cost of the tame places, and the ramification of the twist). Each character costs the valuation of
`oddClassBound D`, `tame`, and `2 nDetect sep`; a further `(k + 1) sep` is paid once. With `2 v`
this is at most `2 t' ram` plus the error term `denominatorError D ℓ`. -/
lemma mul_padicValNat_add_le_add_denominatorError {t' h k nTest nDetect : ℕ} (ht' : t' ≤ D.t)
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_points : (k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {tame ram : ℝ≥0∞} (h_tame : tame ≤ 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder) :
    t' * padicValNat ℓ (oddClassBound D) + t' * (tame + 2 * nDetect * (D.halfGap * h : ℕ)) +
      (k + 1) * (D.halfGap * h : ℕ) + 2 * padicValNat ℓ D.chosenGroupOrder ≤
      2 * t' * ram + denominatorError D ℓ := by
  unfold denominatorError
  set v : ℕ := padicValNat ℓ D.chosenGroupOrder
  set odd : ℕ := padicValNat ℓ (oddClassBound D)
  -- the multiples of `sep`, counted in `ℕ`
  have h_sep : t' * (2 * nDetect * (D.halfGap * h)) + (k + 1) * (D.halfGap * h) ≤
      ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v := calc
    _ ≤ D.t * (2 * (2 * (k + nTest)) * (D.halfGap * h)) +
        (k + nTest + 1) * (D.halfGap * h) := by
      gcongr
      exact k.le_add_right nTest
    _ = (4 * D.t + 1) * ((k + nTest) * (D.halfGap * h)) + D.halfGap * h := by ring
    _ ≤ (4 * D.t + 1) * (D.halfGap ^ 22 * v) + D.halfGap * v := by grw [h_points, h_le]
    _ = _ := by ring
  calc
    _ = t' * odd + t' * tame + 2 * v +
        (t' * (2 * nDetect * (D.halfGap * h)) + (k + 1) * (D.halfGap * h) : ℕ) := by
      push_cast
      ring
    _ ≤ t' * odd + t' * (2 * ram + 8 * D.f * v) + 2 * v +
        (((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v : ℕ) := by gcongr
    _ = 2 * t' * ram + (t' * odd + 8 * D.f * t' * v + 2 * v +
        ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap) * v) := by
      push_cast
      ring
    _ ≤ _ := by gcongr

end Constants

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

/-- Ribet's cocycles vanish on the kernel of `u`: a cocycle `z` that obeys the linear relations
among the `u x g - 1` vanishes at every `g` with `u x g = 1` for all `x`. -/
lemma ribetCocycles.apply_eq_zero {u : Y → AbsGal D →* Matrix n n O}
    {ρ : AbsGal D →* Matrix r r O} {b : ↑O} {z : AbsGal D → r → QuotSpan b}
    (hz : z ∈ ribetCocycles u ρ b) {g : AbsGal D} (hg : ∀ x : Y, u x g = 1) : z g = 0 := by
  simpa using (mem_ribetCocycles.1 hz).2 (.single g 1) (by simp [funext_iff, hg])

open Ideal IsLocallyConstant in
/-- Let `z` be a cocycle for `ρ` modulo `b` that obeys the linear relations among the `u x g - 1`
(`ribetCocycles`), where the `u x` are continuous and trivial on the inertia groups outside
`S`. Then `z` is continuous and unramified outside `S`, so it lies in the Selmer module for `S`
and for every set `L` of relations that it obeys. -/
lemma ribetCocycles.mem_selmerModule [Fintype Y] {u : Y → AbsGal D →* Matrix n n O}
    (hu_cont : ∀ x : Y, Continuous (u x)) {S : Set (FinPlace D.E)}
    (h_unr : ∀ g : AbsGal D, g ∈ inertiaAbove Sᶜ → ∀ x : Y, u x g = 1)
    {ρ : AbsGal D →* Matrix r r O} {b : ↑O} [NeZero b] {z : AbsGal D → r → QuotSpan b}
    (hz : z ∈ ribetCocycles u ρ b) {L : Set (AbsGal D →₀ Matrix r r O)}
    (hzL : z ∈ obeying L (QuotSpan b)) : z ∈ selmerModule ρ S L (QuotSpan b) := by
  -- By Artin–Rees the pairs `(u g - 1 + b ^ k • v, z g)` lie in a module `W` whose elements are
  -- determined by their first coordinate.
  obtain ⟨k, W, h_inj, hW⟩ := exists_graph_subrepresentation u ρ hz
  have h_determined {g g' : AbsGal D} {v : Y → Matrix n n O}
      (h_eq : (fun x ↦ u x g' - 1) + b ^ k • 0 = (fun x ↦ u x g - 1) + b ^ k • v) : z g' = z g := by
    have h_pair : ((fun x ↦ u x g' - 1) + b ^ k • 0, z g') =
        ((fun x ↦ u x g - 1) + b ^ k • v, z g) :=
      congrArg Subtype.val (h_inj (a₁ := ⟨_, hW g' 0⟩) (a₂ := ⟨_, hW g v⟩) h_eq)
    exact congrArg Prod.snd h_pair
  have h_coc : ∀ g g' : AbsGal D, z (g * g') = z g + ρ g • z g' :=
    mem_obeying_cocycleRelations.1 hz.1
  refine mem_selmerModule_iff.2 ⟨h_coc, fun g hg ↦ apply_eq_zero hz (h_unr g hg), hzL, ?_⟩
  -- So `z g` depends only on `u g` modulo `b ^ k`, which is locally constant in `g`.
  have h_red : IsLocallyConstant fun g x ↦ (u x g).map (span {b ^ k}).mkQ := (iff_continuous _).2
    (continuous_pi fun x ↦ (hu_cont x).matrix_map (span {b ^ k}).continuous_mkQ)
  refine (iff_eventually_eq _).2 fun g ↦ (h_red.eventually_eq g).mono fun g' hg' ↦ ?_
  have h_dvd (x : Y) (i j : n) : b ^ k ∣ u x g' i j - u x g i j :=
    mk_span_eq_iff_dvd_sub.1 (congrFun₃ hg' x i j)
  choose v hv using h_dvd
  refine h_determined (v := fun x ↦ of (v x)) ?_
  ext
  simp [← hv]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let every `u x` be conjugate self-dual with twist `t`. Let `w j` be new places with tame
generators `τ j` and elements `φ j` that fix the `ℓ ^ ν`-th roots of unity. Let `𝒥` be a trace
ideal. Then `𝒥` is also a trace ideal for the doubled families `withConjInv τ`, `withConjInv φ`,
which add the inverses of the conjugates; both copies of `j` use the variable `X j`. -/
lemma isTraceIdeal_withConjInv (hw : IsTameGeneratorFamily ν w τ φ)
    {S : Subalgebra O (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → O[X]}
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν : ↑O) τ φ id H) :
    IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν : ↑O) (withConjInv τ)
      (withConjInv φ) Prod.fst H := by
  -- On the copy `(j, true)` the relation is the old one. On `(j, false)`, duality turns each trace
  -- into a power of `χ = cyclotomicInv` times a trace at `g' = (g ^ c)⁻¹`. As `χ` is `1` at
  -- `τ_j ^ (-c)` and `1` modulo `ℓ ^ ν` at `φ_j ^ (-c)`, the new relation is `χ g ^ (t - 1)` times
  -- the old one at `g'`, up to a combination of the `ℓ ^ ν • trace`.
  refine ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, h𝒥.smul_trace_mem, fun g ⟨j, copy⟩ ↦ ?_⟩
  cases copy
  case true => exact h𝒥.trace_relation_mem g j
  let k : K × Bool := (j, false)
  let g' : AbsGal D := (conjGal g)⁻¹
  let χ : AbsGal D →* O := cyclotomicInv ℓ D.E O
  have h_dual (f : K → AbsGal D) (i : ℕ) (x : Y) :
      (u x (withConjInv f k ^ i * g)).1.trace =
        χ (withConjInv f k ^ i * g) ^ (t - 1) • (u x (f j ^ i * g')).1.trace := by
    simpa [k, g', χ, idOrConjInv, cyclotomicInv, trace_mul_comm _⁻¹, O.1.smul_def] using
      (hu x).trace_conj ((f j)⁻¹ ^ i * conjGal g)
  obtain ⟨hχτ : χ (withConjInv τ k) = 1, hχφ⟩ := hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k
  have h_cong : ∀ i : ℕ, ∃ a : ↑O, χ (withConjInv φ k) ^ i - 1 = ℓ ^ ν * a := hχφ
  choose d hd using h_cong
  have h_one (x : Y) : (u x g).1.trace = χ g ^ (t - 1) • (u x g').1.trace := by
    simpa using h_dual τ 0 x
  have h_τ (x : Y) : ((u x (withConjInv τ k)).1 * u x g).trace =
      χ g ^ (t - 1) • ((u x (τ j)).1 * u x g').trace := by
    simpa [hχτ] using h_dual τ 1 x
  have h_φ (i : ℕ) (x : Y) : ((u x (withConjInv φ k)).1 ^ i * u x g).trace =
      ((1 + ℓ ^ ν * d ((t - 1) * i)) * χ g ^ (t - 1)) • ((u x (φ j)).1 ^ i * u x g').trace := by
    simpa [mul_pow, ← pow_mul', ← hd] using h_dual φ i x
  have h_smul (c : ↑O) {f : Y → MvPolynomial K (PadicAlgCl ℓ)} (hf : f ∈ 𝒥) :
      c • f ∈ 𝒥 := by
    rw [Algebra.smul_def]
    exact 𝒥.smul_mem ⟨_, S.algebraMap_mem c⟩ hf
  -- expand `G` in powers and apply `h_φ` to each of them; `err` collects the multiples of `ℓ ^ ν`
  let G : O[X] := (X - 1) * H j
  let err (x : Y) : PadicAlgCl ℓ := ∑ i ∈ range (G.natDegree + 1),
    (d ((t - 1) * i) * G.coeff i) • (ℓ ^ ν : ↑O) • (u x (φ j ^ i * g')).1.trace
  have h_G (x : Y) : (aeval (u x (withConjInv φ k)).1 G * u x g).trace =
      χ g ^ (t - 1) • ((aeval (u x (φ j)).1 G * u x g').trace + err x) := by
    simp only [err, aeval_eq_sum_range, sum_mul, trace_sum, smul_mul_assoc, trace_smul, h_φ,
      smul_add, smul_sum, smul_smul, ← sum_add_distrib, map_mul, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    ring
  have h_err : (fun x : Y ↦ MvPolynomial.C (err x)) ∈ 𝒥 := by
    have h_expand : (fun x : Y ↦ (.C (err x) : MvPolynomial K (PadicAlgCl ℓ))) =
        ∑ i ∈ range (G.natDegree + 1), (d ((t - 1) * i) * G.coeff i) •
          fun x : Y ↦ .C ((ℓ ^ ν : ↑O) • (u x (φ j ^ i * g')).1.trace) := by
      funext x
      simp [err, Subalgebra.smul_def, MvPolynomial.smul_eq_C_mul]
    rw [h_expand]
    exact sum_mem fun i _ ↦ h_smul _ (h𝒥.smul_trace_mem (φ j ^ i * g'))
  have h_X_err : (fun x : Y ↦ MvPolynomial.X j * MvPolynomial.C (err x)) ∈ 𝒥 :=
    𝒥.smul_mem ⟨_, h𝒥.X_mem j⟩ h_err
  -- `rel a b γ`: the trace of the relation that ties `a` to `b`, multiplied by `γ`
  let rel (a b γ : AbsGal D) (x : Y) : MvPolynomial K (PadicAlgCl ℓ) :=
    .C (((u x a).1 - 1) * u x γ).trace - .X j * .C (aeval (u x b).1 G * u x γ).trace
  have h_old : rel (τ j) (φ j) g' ∈ 𝒥 := h𝒥.trace_relation_mem g' j
  have h_new : rel (withConjInv τ k) (withConjInv φ k) g =
      χ g ^ (t - 1) • (rel (τ j) (φ j) g' - fun x : Y ↦ .X j * .C (err x)) := by
    funext x
    simp only [rel, sub_mul, one_mul, trace_sub, h_one x, h_τ, h_G, Pi.smul_apply, Pi.sub_apply,
      Subalgebra.smul_def, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_sub, map_add, map_mul]
    ring
  change rel (withConjInv τ k) (withConjInv φ k) g ∈ 𝒥
  rw [h_new]
  exact h_smul _ (sub_mem h_old h_X_err)

/-- A subalgebra over the integers of `ℚ̄_ℓ`, read as a subalgebra over a coefficient ring. -/
abbrev restrictToCoeffRing {A : Type} [CommRing A] [Algebra (PadicAlgCl ℓ) A]
    (S : Subalgebra (intQpBar ℓ) A) (O : CoeffRing ℓ) : Subalgebra O A :=
  ⟨S.toSubsemiring, fun a ↦ S.algebraMap_mem ⟨a, norm_le_one a⟩⟩

/-- Let `w j` be new places: `w j` is not above `ℓ`, `τ j` is a tame generator at `w j`, and `φ j`
fixes the `ℓ ^ ν`-th roots of unity. Let `u' x` be lattices over `O` in the conjugate self-dual
`u x`. Let the `S`-module `𝒥` be a trace ideal (`IsTraceIdeal`) for the `u x` over the integers of
`ℚ̄_ℓ`: it contains `ℓ ^ ν` times the traces and the traces of the relations that tie `τ j` to `φ j`
through `X j` and `H j`, and `S` contains the `X j` and the coefficients of the characteristic
polynomials. Let the polynomials `H' j` over `O` be equal to the `H j`. Then `𝒥` is a trace ideal
for the `u' x` over `O` and the doubled families `withConjInv τ`, `withConjInv φ`, which add the
inverses of the conjugates; both copies of `j` use `X j` and `H' j`. -/
lemma IsTraceIdeal.of_isLatticeIn (hw : IsTameGeneratorFamily ν w τ φ)
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {u' : Y → AbsGal D →* Matrix n n O} (hu' : ∀ x : Y, IsLatticeIn (u x) (u' x))
    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → (intQpBar ℓ)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν) τ φ id H)
    {H' : K → O[X]}
    (hH' : ∀ j : K, (H' j).map (algebraMap O (PadicAlgCl ℓ)) = (H j).map (intQpBar ℓ).subtype) :
    IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (ℓ ^ ν) (withConjInv τ)
      (withConjInv φ) Prod.fst H' := by
  -- first change the ring of coefficients and add the conjugates, then pass to the lattices
  have h_conj : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥
      (fun (x : Y) (g : AbsGal D) ↦ (u x g).1) (ℓ ^ ν) (withConjInv τ) (withConjInv φ)
      Prod.fst H' := by
    refine isTraceIdeal_withConjInv hw hu
      ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, fun g ↦ ?_, fun g j ↦ ?_⟩
    · simpa [Algebra.smul_def] using! h𝒥.smul_trace_mem g
    · simpa [hH', ← aeval_map_algebraMap (PadicAlgCl ℓ)] using! h𝒥.trace_relation_mem g j
  -- `F x` carries `u' x` to `u x` and keeps traces
  have h_algHom (x : Y) : ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl ℓ),
      (∀ g : AbsGal D, F (u' x g) = u x g) ∧ ∀ A : Matrix n n O, (F A).trace = A.trace.val := by
    obtain ⟨F, -, hF, hF_det_trace⟩ := (hu' x).exists_algHom
    exact ⟨F, hF, fun A ↦ (hF_det_trace A).2⟩
  choose F hF hF_trace using h_algHom
  refine ⟨h_conj.X_mem, fun g k ↦ ?_, fun g ↦ ?_, fun g k ↦ ?_⟩
  · simpa [↓(hu' _).charpoly_eq_map] using h_conj.charpoly_coeff_mem g k
  · simpa [← (hu' _).trace_eq, O.1.smul_def] using h_conj.smul_trace_mem g
  · simpa [← hF, aeval_algHom_apply (F _), ← map_mul, sub_mul, hF_trace] using
      h_conj.trace_relation_mem g k

/-- The summand `e` of `summandRep T`, the family of a main summand `T` and `t` characters, is the
`1 × 1` matrix of the power `e` of the inverse cyclotomic character `cyclotomicInv`. -/
lemma summandRep_some_apply (T : AbsGal D →* Matrix r r O) (e : Fin t) (g : AbsGal D) :
    summandRep T (some e) g =
      of fun _ _ : SummandCoordIndex r (some e) ↦ cyclotomicInv ℓ D.E O g ^ (e : ℕ) :=
  rfl

/-- The index set of a main summand and `t` characters, as a sum and as a family of summands. -/
def summandCoordIndexEquiv (r : Type) (t : ℕ) :
    r ⊕ Fin t ≃ Sigma (SummandCoordIndex r (t := t)) where
  toFun := Sum.elim (fun a ↦ ⟨none, a⟩) fun e ↦ ⟨some e, ()⟩
  invFun := Sigma.rec (Option.rec .inl fun e _ ↦ .inr e)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

/-- The block diagonal sum of a main summand `T` and the `t` characters `cyclotomicInv ^ e` is the
matrix with `T g` and a diagonal matrix on the diagonal, reindexed by `summandCoordIndexEquiv`. -/
lemma blockDiagonal'_summandRep (T : AbsGal D →* Matrix r r O) (g : AbsGal D) :
    blockDiagonal' (fun i : Option (Fin t) ↦ summandRep T i g) =
      reindex (summandCoordIndexEquiv r t) (summandCoordIndexEquiv r t)
        (fromBlocks (T g) 0 0 (diagonal fun e : Fin t ↦ cyclotomicInv ℓ D.E O g ^ e.val)) := by
  refine (reindex _ _).symm_apply_eq.1 ?_
  ext1 (_ | _) (_ | _)
  · simp [blockDiagonal', summandCoordIndexEquiv]
    rfl
  · simp [blockDiagonal', summandCoordIndexEquiv]
  · simp [blockDiagonal', summandCoordIndexEquiv]
  · simp [blockDiagonal', summandCoordIndexEquiv, summandRep_some_apply, diagonal]
    rfl

/-- Let the trace form be non-degenerate on the span of the image of `R'` (`IsTraceNondeg`). Let
`R'` have the trace of the twisted main summand `ψ R` plus the characters `O(-e)`, `e < t`, and let
the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a lattice that is block
diagonal with summands `ψ' R₀` and the characters (`summandRep`), the summands being placed by
`ϵ`. -/
lemma exists_blockDiagonal_lattice {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E r}
    {R' : GalRep ℓ D.E n} (hR' : IsTraceNondeg R')
    (h_trace : ∀ g : AbsGal D, (R' g).val.trace =
      ψ g * (R g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {R₀ : AbsGal D →* Matrix r r O} (hR₀ : IsLatticeIn R R₀) {ψ' : AbsGal D →* O}
    (hψ' : ∀ g : AbsGal D, ψ' g = ψ g)
    (h_span : Submodule.span O (.range (twistRep (.id O) ψ' R₀)) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn R' v ∧ ∀ g : AbsGal D, v g = reindex ϵ ϵ
      (blockDiagonal' fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) ψ' R₀) i g) := by
  set T : AbsGal D →* Matrix r r O := twistRep (.id O) ψ' R₀
  -- `Φ` puts a family of blocks along the diagonal; `ρ` is the family of summands over `ℚ̄_ℓ`
  let Φ (A : Type) [CommRing A] := (reindexAlgEquiv A A ϵ).toAlgHom.comp blockDiagonalAlgHom
  let ρ : AbsGal D →* ∀ i : Option (Fin t),
      Matrix (SummandCoordIndex r i) (SummandCoordIndex r i) (PadicAlgCl ℓ) :=
    .pi fun i ↦ O.1.val.mapMatrix.toMonoidHom.comp (summandRep T i)
  have h_semi : HasSemiprimeSpan (PadicAlgCl ℓ) ρ := by
    intro y _ hy
    ext (_ | e) a b
    · -- on `T`, `y M y = 0` extends from `M = T g` to all matrices `M`; take an elementary one
      have h_all : LinearMap.mulLeftRight O (y none, y none) ∘ₗ
          (Algebra.linearMap O (PadicAlgCl ℓ)).mapMatrix = 0 :=
        LinearMap.ext_on_range h_span fun g ↦ congrFun (hy g) none
      simpa [Matrix.mul_apply, single_apply, ite_and] using
        congrFun₂ (LinearMap.congr_fun h_all (.single b a 1)) a b
    · -- on a character, `y * y = 0` is an equation between numbers
      let y_e : Matrix Unit Unit (PadicAlgCl ℓ) := y (some e)
      have h_sq_all : y * y = 0 := by simpa using hy 1
      have h_sq : y_e * y_e = 0 := congrFun h_sq_all (some e)
      have h_entry : y_e () () * y_e () () = 0 := by simpa [Matrix.mul_apply] using congrFun₂ h_sq () ()
      exact mul_self_eq_zero.1 h_entry
  -- both traces are the sum of the traces of the summands
  have h_trace_main (g : AbsGal D) : (ρ g none).trace = ψ g * (R g).val.trace := by
    change ((T g).map O.1.val).trace = _
    rw [← hR₀.trace_eq, ← hψ']
    simp [T, twistRep, trace, mul_sum]
  have h_trace_char (g : AbsGal D) (e : Fin t) :
      (ρ g (some e)).trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e.val := by
    change ((summandRep T (some e) g).map O.1.val).trace = _
    rw [summandRep_some_apply]
    simp [trace, cyclotomicInv]
    simp! [map_pow, inv_pow]
  have h_trace_eq (g : AbsGal D) : (R' g).val.trace = (Φ (PadicAlgCl ℓ) (ρ g)).trace := calc
    _ = ∑ i : Option (Fin t), (ρ g i).trace := by
      simp only [h_trace, sum_range, Fintype.sum_option, h_trace_main, h_trace_char]
    _ = _ := by simp [Φ, trace, ← ϵ.sum_comp, Fintype.sum_sigma]
  -- equal traces make `R'` conjugate to `Φ ρ`, which has entries in `O`
  obtain ⟨Z, hZ⟩ := hR'.exists_conj_of_trace_eq ρ (Φ _) h_semi h_trace_eq
  refine ⟨(Φ O).toMonoidHom.comp (.pi (summandRep T)), ⟨Z, fun g ↦ ?_⟩, fun _ ↦ rfl⟩
  have h_map : (Φ O fun i ↦ summandRep T i g).map O.1.val = Φ (PadicAlgCl ℓ) (ρ g) := by
    change _ = Φ (PadicAlgCl ℓ) fun i ↦ (summandRep T i g).map O.1.val
    simp [Φ, ← submatrix_map, blockDiagonal'_map]
  change _ = (Φ O fun i ↦ summandRep T i g).map O.1.val
  rw [h_map]
  simp [hZ, mul_assoc]

/-- Let the representations `u x`, indexed by the type `Y`, have non-degenerate trace form
(`IsTraceNondeg`) and have lattices over `O`, and for `x ∈ 𝓧` let the trace of `u x` be that of the
twisted main summand `ψ (R x)` plus the characters `O(-e)`, `e < t`, where the twisted lattice
`ψ' x R₀ x` spans all matrices. Then there are lattices in all these representations that, for
`x ∈ 𝓧`, are block diagonal with the twisted lattice of the main summand and the characters. -/
lemma exists_blockDiagonal_lattices {u : Y → GalRep ℓ D.E n}
    (hu : ∀ x : Y, IsTraceNondeg (u x))
    (h_lat : ∀ x : Y, ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn (u x) v)
    {ψ : AbsGal D →* PadicAlgCl ℓ} {𝓧 : Set Y} {R : 𝓧 → GalRep ℓ D.E r}
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {R₀ : 𝓧 → AbsGal D →* Matrix r r O} (hR₀ : ∀ x : 𝓧, IsLatticeIn (R x) (R₀ x))
    {ψ' : 𝓧 → AbsGal D →* O} (hψ' : ∀ (x : 𝓧) (g : AbsGal D), ψ' x g = ψ g)
    (h_span : ∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∃ u' : Y → AbsGal D →* Matrix n n O, (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
      ∀ (x : 𝓧) (g : AbsGal D), u' x g = reindex ϵ ϵ (blockDiagonal'
        fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  classical
  have h_block (x : 𝓧) : ∃ v : AbsGal D →* Matrix n n O, IsLatticeIn (u x) v ∧
      ∀ g : AbsGal D, v g = reindex ϵ ϵ (blockDiagonal'
        fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) :=
    exists_blockDiagonal_lattice (hu x) (h_trace x) (hR₀ x) (hψ' x) (h_span x) ϵ
  choose v hv hv_block using h_block
  choose v' hv' using h_lat
  refine ⟨fun x ↦ if hx : x ∈ 𝓧 then v ⟨x, hx⟩ else v' x, fun x ↦ ?_, by simpa using hv_block⟩
  by_cases hx : x ∈ 𝓧
  · simpa [hx] using hv ⟨x, hx⟩
  · simpa [hx] using hv' x

section Model

variable {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E r} {Q : Finset (FinPlace D.E)}
  {γ : AbsGal D} {ζ : intQpBar ℓ} {R₀ : AbsGal D →* Matrix r r O} {ψ' : AbsGal D →* O} {ζ' : ↑O}

/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and `γ` acts on the twisted lattice `ψ' R₀` by the
scalar `ζ'`. Then `ψ' R₀` agrees with `R₀` at every `g` with `ψ g = 1`. -/
lemma IsTwistedLattice.twistRep_apply_eq_of_eq_one (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    {g : AbsGal D} (hg : ψ g = 1) : twistRep (.id O) ψ' R₀ g = R₀ g := by
  ext
  simp [twistRep, h_model.twist_eq, hg]

/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and the inertial element `γ` acts on the twisted
lattice `ψ' R₀` by the scalar `ζ'`. Let `ψ` come from the norm-one torus with modulus `Q`
(`IsFromU1`). Let `R` be a main summand (`IsMainSummandLike`): a conjugate self-dual representation
of twist `t` and empty level, with Hodge–Tate jumps `J` read through the isomorphism `ℂ ≃ ℚ̄_ℓ`
fixed by `PadicIso ℓ`; only that `R` is unramified outside `ℓ p₀ p₁` (`p₀ p₁ = D.M`) is used. Then
`ψ' R₀` is unramified outside `ℓ p₀ p₁`, `Q` and `Q̄`. -/
lemma IsTwistedLattice.twistRep_eq_one_of_mem_inertiaAbove [PadicIso ℓ]
    (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    (hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ) {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_summand : IsMainSummandLike D t J R) (g : AbsGal D)
    (hg : g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ) :
    twistRep (.id O) ψ' R₀ g = 1 := by
  obtain ⟨v, hv, hg⟩ := hg
  rw [h_model.twistRep_apply_eq_of_eq_one (hψ.eq_one_of_mem_inertiaAbove g ⟨v, mt .inr hv, hg⟩)]
  exact h_model.isLatticeIn.eq_one
    (h_summand.eq_one_of_mem_inertiaAbove g ⟨v, by simpa using mt .inl hv, hg⟩)

end Model

/-- Let the `τ j` be tame generators at places `w j` off `ℓ`. Let `u x`, `x : Y`, be finitely many
continuous representations over `O`, unramified outside `ℓ p₀ p₁` (`p₀ p₁ = D.M`), `Q`, the `w j`
and their conjugates, and let `T` be unramified outside `ℓ p₀ p₁`, `Q` and `Q̄`. Consider the
cocycles in `T` modulo `ℓ ^ m` that obey the linear relations among the `u x g - 1`. Those that
vanish at `γ`, at the `τ j` and at the inverses of their conjugates have length at most
`crystallineColength T u m`, the length of all of them modulo those obeying the crystalline
relations above `ℓ`, plus the length of the Selmer cocycles `selmerCocycles T Q m γ`. -/
lemma length_ribetCocyclesVanishingOn_le [Fintype Y] (hw : IsTameGeneratorFamily ν w τ φ)
    {Q : Finset (FinPlace D.E)}
    {u : Y → AbsGal D →* Matrix n n O} (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    {T : AbsGal D →* Matrix r r O}
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ, T g = 1)
    (m : ℕ) (γ : AbsGal D) :
    length O (ribetCocyclesVanishingOn u T (QuotSpan (ℓ ^ m : ↑O)) (.range (withConjInv τ)) γ) ≤
      crystallineColength T u m + length O (selmerCocycles T Q m γ) := by
  set Z : Submodule O (AbsGal D → r → QuotSpan (ℓ ^ m : ↑O)) :=
    ribetCocyclesVanishingOn u T (QuotSpan (ℓ ^ m : ↑O)) (.range (withConjInv τ)) γ
  let Zf : Submodule O (AbsGal D → r → QuotSpan (ℓ ^ m : ↑O)) :=
    obeying (crysRelations T) (QuotSpan (ℓ ^ m : ↑O))
  -- A cocycle that kills the tame generators is unramified at the places `w j`; so the members of
  -- `Z` that lie in `H¹_f` above `ℓ` are Selmer cocycles.
  have h_selmer : Z ⊓ Zf ≤ selmerCocycles T Q m γ := by
    rintro z ⟨hzZ, hz_crys⟩
    obtain ⟨hz, hzτ, hzγ⟩ := (mem_ribetCocyclesVanishingOn u).1 hzZ
    have hz_sel : z ∈ selmerModule T (placesDividing D.E ℓ ∪ placesAboveM D ∪
        (.conjClosure Q ∪ (Set.range w).conjClosure)) (crysRelations T) (QuotSpan (ℓ ^ m : ↑O)) :=
      ribetCocycles.mem_selmerModule hu_cont hu_unr hz hz_crys
    have hz_tame (k : K × Bool) : z (withConjInv τ k) = 0 := hzτ _ ⟨k, rfl⟩
    have hz_unr : z ∈ selmerModule T (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
        (crysRelations T) (QuotSpan (ℓ ^ m : ↑O)) := by
      rw [← Set.union_assoc] at hz_sel
      exact hw.mem_selmerModule_of_tame_eq_zero hz_sel hz_tame .rfl fun g hg _ ↦ hT_unr g hg
    exact ⟨hz_unr, hzγ⟩
  rw [← relLength_add_length_inf Z Zf]
  exact add_le_add (relLength_mono (inf_le_left.trans inf_le_left) le_rfl) (length_mono h_selmer)

open scoped Classical in
/-- Let the places `w j` off `ℓ`, with tame generators `τ j`, elements `φ j` and monotone exponents
`0 < ty j < t`, form a triangle of primes for `g₀` up to `ℓ ^ sep`; `c` bounds `sep` times the
number of places and test points. Let the `u x` be continuous and unramified outside `ℓ p₀ p₁`
(`p₀ p₁ = D.M`), `Q`, the `w j` and their conjugates, and let `e < t`. Let `Z` consist of character
cocycles: cocycles in `O/ℓ^ν(-e)` that obey the relations among the `u x g - 1`, vanish at tame
generators `δ` of places `q` covering the remaining places prime to `ℓ` and at the inverses of their
conjugates, and, if they vanish at `γ`, have their value at `g₀` killed by every `χ g - 1`,
`χ = cyclotomicInv ^ e`. Here `γ` lies in inertia at a place not above `ℓ`. Then `HasTriangleCost`
holds along the `j` with `ty j = e`: for the members `Z₀` of `Z` that vanish on some set, agreement
at the earlier `τ i`, `φ i` and the inverses of their conjugates gives agreement at `τ j` up to
`ℓ ^ sep`, and the length of `Z / Z₀`, plus the length modulo `ℓ ^ sep`-torsion of any submodule of
`Z₀` that vanishes at the tame generators and agrees at the `φ j`, is at most the colength
`crystallineColength` of the crystalline members among Ribet's cocycles plus the length of `shaOdd`,
the cocycles unramified off `ℓ` that change sign under `conjGal`. Moreover a member of `Z` is zero
if it vanishes at the `τ j`, the inverses of their conjugates and on a set `s` that detects the
cocycles unramified outside `ℓ` (`IsDetectedBy`). -/
lemma hasTriangleCost_of_isCharacterCocycle [Fintype Y] [Fintype K] [LinearOrder K]
    {ty : K →o {e : Fin t // 0 < e.val}} {g₀ : AbsGal D} {sep c : ℕ}
    (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty sep c) {u : Y → AbsGal D →* Matrix n n O}
    (hu_cont : ∀ x : Y, Continuous (u x)) {W : Type} {q : W → FinPlace D.E} {δ : W → AbsGal D}
    (hq : IsTameGeneratorFamily 0 q δ 1) {Q : Finset (FinPlace D.E)}
    (hq_cover : placesAboveM D ∪ .conjClosure Q ⊆ placesDividing D.E ℓ ∪ (Set.range q).conjClosure)
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (e : Fin t) {γ : AbsGal D} (hγ : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ)
    {s : Finset (AbsGal D)} (hs : IsDetectedBy
      (selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O))) s)
    {Z : Submodule O (AbsGal D → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hZ : ∀ z ∈ Z, IsCharacterCocycle u (cyclotomicInv ℓ D.E O ^ e.val) (withConjInv δ) γ g₀ z) :
    HasTriangleCost Z τ (fun j : K ↦ (conjGal (τ j))⁻¹) φ (fun j : K ↦ (conjGal (φ j))⁻¹)
      {j : K | (ty j).val = e} (ℓ ^ sep)
      (crystallineColength (tateTwist ℓ D.E O e) u ν + length O (shaOdd ℓ D.E O e ν)) ∧
    IsDetectedBy Z (s ∪ image (withConjInv τ) univ) := by
  have h_cover : placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure) ⊆
      placesDividing D.E ℓ ∪ (Set.range w).conjClosure ∪ (Set.range q).conjClosure := by
    rintro v ((hv | hv) | hv | hv)
    · exact .inl (.inl hv)
    · exact (hq_cover (.inl hv)).imp_left .inl
    · exact (hq_cover (.inr hv)).imp_left .inl
    · exact .inl (.inr hv)
  have h_obey : Z ≤ ribetCocycles u (tateTwist ℓ D.E O e) (ℓ ^ ν) := fun z hz ↦ (hZ z hz).1
  have h_tame : ∀ z ∈ Z, ∀ k : W × Bool, z (withConjInv δ k) = 0 := fun z hz ↦ by
    obtain ⟨-, h_vanish, -⟩ := hZ z hz
    exact h_vanish
  -- A member of `Z` that is unramified off `ℓ` vanishes at `γ`, so `(χ g₀ - 1) z(g₀) = 0`.
  have h_g₀ : ∀ z ∈ Z,
      z ∈ selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)) →
      (cyclotomicInv ℓ D.E O g₀ ^ e.1 - 1) • z g₀ = 0 := by
    intro z hz hz_sel
    obtain ⟨-, h_unram, -⟩ := mem_selmerModule_iff.1 hz_sel
    obtain ⟨-, -, h_kill⟩ := hZ z hz
    exact h_kill (h_unram γ hγ) g₀
  -- The members of `Z` are unramified off `ℓ` and the new places.
  have h_unr : Z ≤ selmerModule (tateTwist ℓ D.E O e)
      (placesDividing D.E ℓ ∪ (Set.range w).conjClosure) ∅ (QuotSpan (ℓ ^ ν : ↑O)) :=
    fun z hz ↦ hq.mem_selmerModule_of_tame_eq_zero
      (ribetCocycles.mem_selmerModule hu_cont hu_unr (h_obey hz) (by simp [obeying]))
      (h_tame z hz) h_cover (by simp +contextual [tateTwist, cyclotomicInv])
  refine ⟨hasTriangleCost_tateTwist h_tri h_unr h_g₀ ?_, fun z hz hzs ↦ hs z ?_ ?_⟩
  · exact add_le_add (relLength_mono h_obey le_rfl) le_rfl
  · -- `z` kills the tame generators at the new places, so it is unramified off `ℓ`
    exact h_tri.isTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero (h_unr hz)
      (fun k ↦ hzs _ (by simp)) .rfl (by simp +contextual [tateTwist, cyclotomicInv])
  · exact fun g hg ↦ hzs g (mem_union_left _ hg)

variable [PadicIso ℓ]

open Period Lift GaloisRep in
/-- Let `V` be a descent pair of ranks `card r < card n`, with type polynomials `c i` over the
residue fields at its chosen places above `p₀` and `p₁`, forming a lift setting for the twist `ϑ`.
Let `t ≤ D.t`, and let `v` be a place above `ℓ` and above `D.levelPrime 0` or `D.levelPrime 1`. Then
`ℓ = D.levelPrime k` for some `k`. Fix any jumps `J`, any level `S` and an element `s` of inertia at
`v` (`IsWeilPair (toGp s) 0`). Consider the conjugate self-dual representations (`IsRepOfType`) with
these jumps and level on which inertia at the chosen places acts through the roots of
`scaledTypePoly V c i * (X - 1) ^ t`, where `scaledTypePoly` rescales the roots of `c i` by the
character of `V`. Let `O ⊆ ℚ̄_ℓ` be a coefficient ring (`CoeffRing ℓ`). The polynomials over `O`
whose images over `ℚ̄_ℓ` kill `s` on all these representations (`IsKilledBy`) satisfy `IsTameType`:
they include `X ^ e - 1`, with `e` the least common multiple of the `ℓ ^ i - 1` for `1 ≤ i ≤ D.r`,
and a monic polynomial over `ℤ_[ℓ]` of degree at most `(D.r + D.t) * D.r`. -/
lemma isTameType_of_mem_placesAboveM {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ) (ht : t ≤ D.t)
    {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
    (v : placesDividing D.E ℓ) (hv : v.1 ∈ placesAboveM D) :
    ∃ k : Fin 2, ℓ = D.levelPrime k ∧
      ∀ s : decompGroup (AbsGal D) (placeOver v.1), IsWeilPair (toGp s) 0 →
      IsTameType ℓ D.r ((D.r + D.t) * D.r) fun Q : O[X] ↦ v.1 ∈ placesAboveM D ∧
        ∀ R : GalRep ℓ D.E n,
          IsRepOfType V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S R →
          IsKilledBy (decompRep R (placeOver v.1)) s 0 (Q.map O.1.val) := by
  have ⟨k, hk⟩ :
      ∃ k : Fin 2, (D.levelPrime k : NumberField.RingOfIntegers D.E) ∈ v.1.asIdeal := hv
  have hℓ : D.levelPrime k = ℓ := (v.1.charP_quotient hk).eq _ (v.1.charP_quotient v.2)
  refine ⟨k, hℓ.symm, fun s hs ↦ ?_⟩
  obtain ⟨γ, -, hγ⟩ := exists_inertiaGroup_isInertiaSpectrum n hc hk v.1.isPlaceOver_placeOver t
  obtain ⟨μ, hμ, -⟩ := hγ s ((localChart ℓ D.E v).isWeilPair_zero_iff.1 hs)
  refine isTameType_of_roots (M := μ) (by grw [hμ.card_eq, hc.rank_le.1, ht])
    (by simpa only [hℓ] using hμ.exists_pow_eq_one) fun Q hQ ↦ ⟨hv, fun R hR ↦ ?_⟩
  -- `∏ (X - y)`, `y ∈ μ`, kills `s` on `R`, and `Q` vanishes on `μ`
  exact (hμ.polyKillsAt hR).isKilledBy_of_roots hs
    (by simpa [eval_multiset_prod, eval_map, sub_eq_zero] using! hQ)

omit [PadicIso ℓ] in
open Period Lift in
/-- Ribet's cocycles above `ℓ`. At each place `v` above `ℓ`, let the restrictions of all `u x` and
of `ρ` lie in the class `InClass (F v) (C v) (U v)` of local lattices. This means three things.
Their periods are admissible along the filter `F v`. Their Hodge–Tate jumps lie in the sets `U v`.
Each inertial `s` is killed by every polynomial `Q` with `C v s Q`. Take the cocycles of `ρ` modulo
`ℓ ^ M` that obey the linear relations among the `u x g - 1`. Those that also obey the crystalline
relations above `ℓ` have colength at most the sum over `v` of the `dualDefect`. This defect is the
length of the crystalline cocycles of the Tate dual of `ρ`, modulo those orthogonal under cup
product to the class. -/
lemma crystallineColength_le_sum_dualDefect [Fintype Y] {u : Y → AbsGal D →* Matrix n n O}
    {ρ : AbsGal D →* Matrix r r O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.1))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.1) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hρ : ∀ v : placesDividing D.E ℓ, InClass (F v) (C v) (U v) (localLattice ρ v)) (M : ℕ) :
    crystallineColength ρ u M ≤ ∑ v : placesDividing D.E ℓ,
      dualDefect (InClass (F v) (C v) (U v)) (localLattice ρ v).tateDual := by
  rw [crystallineColength, obeying_crysRelations]
  exact (relLength_iInf_le _ _).trans (sum_le_sum fun v _ ↦
    relLength_ribetCocycles_le (localChart ℓ D.E v).inducesPlace.2.1 (hu v) M (hρ v))

open Period in
/-- Let `R` be a main summand (`IsMainSummandLike`), in particular conjugate self-dual with
Hodge–Tate jumps `J`, and let `T` agree on the decomposition group at `v` with a lattice `T₀` in
`R`. An element `g` of the absolute Galois group `Gp ℓ` of `ℚ_ℓ` gives an embedding
`coefficientEmbedding O g` of `O` and, through the chart `localChart` at `v`, a complex embedding
`σ` of `E`. At this embedding of `O` the summand `T` has the jumps `J σ`, and `O(-e)` has the single
jump `e`. -/
lemma hasJumps_localLattice_summandRep {J : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r}
    (h_summand : IsMainSummandLike D t J R) {T T₀ : AbsGal D →* Matrix r r O}
    (hT₀ : IsLatticeIn R T₀)
    {v : placesDividing D.E ℓ} (hTT₀ : ∀ g ∈ decompGroup (AbsGal D) (placeOver v.1), T g = T₀ g)
    (i : Option (Fin t)) (g : Gp ℓ) :
    HasJumps (localLattice (summandRep T i) v).ρ (coefficientEmbedding O g)
      (i.elim (J (complexEmbeddingOf ((localChart ℓ D.E v).e.comp (algebraMap D.E Ω)) g))
        fun e : Fin t ↦ {↑e}) := by
  rcases i with _ | e
  · let G := decompGroup (AbsGal D) (placeOver v.1)
    have h_restrict : T.comp G.subtype = T₀.comp G.subtype := MonoidHom.ext fun s ↦ hTT₀ s s.2
    change HasJumps (matrixLattice (T.comp G.subtype)).ρ _ _
    rw [h_restrict]
    exact h_summand.toIsConjSelfDualOfLevel.hasJumps_localLattice hT₀ v g
  · intro a
    rw [hasJumps_of_cyclotomicGp_zpow _ (tateTwist_smul _), finrank_pi]
    simp!

omit [DecidableEq r] in
open NumberField in
/-- At each place `v` above `ℓ`, a summand costs the local degree (the index of the decomposition
group in the absolute Galois group of `ℚ_ℓ`) times its rank times the explicit number
`defectBound D ℓ`, divided by `D.t` for a character. For a main summand of rank `r' = card r ≥ 1`
and `t ≤ D.t` characters the total is at most `r' · localDefectBound D ℓ`. -/
lemma sum_index_mul_defectBound_le (hr : 1 ≤ card r) (ht : t ≤ D.t) :
    ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ,
      ((localChart ℓ D.E v).toGp.range.index : ℝ≥0∞) *
        (card (SummandCoordIndex r i) * (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) :
          NNReal) ≤
      card r * localDefectBound D ℓ := by
  classical
  -- The local degree at `v` counts the embeddings of `E` that belong to `v`, out of `2 f`.
  have h_degrees : ∑ v : placesDividing D.E ℓ, (localChart ℓ D.E v).toGp.range.index ≤ 2 * D.f :=
    calc
      _ = ∑ v : placesDividing D.E ℓ, ∑ σ : D.E →+* ℂ with
            ∃ g : Gp ℓ, complexEmbeddingOf ((localChart ℓ D.E v).e.comp (algebraMap D.E Ω)) g = σ,
              1 := by
        simp [(localChart ℓ D.E _).inducesPlace.2.index_eq_card_range, Fintype.card_subtype]
      _ ≤ 2 * D.f := by
        simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using
          sum_complexEmbeddingOf_le fun _ : D.E →+* ℂ ↦ 1
  -- The main summand costs `r' defectBound`, and the characters together cost at most as much.
  have h_blocks : ∑ i : Option (Fin t),
      (card (SummandCoordIndex r i) * (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) :
        NNReal) ≤
      2 * card r * defectBound D ℓ :=
    calc
      _ = card r * defectBound D ℓ + t * (defectBound D ℓ / D.t) := by simp [SummandCoordIndex]
      _ ≤ card r * defectBound D ℓ + (card r * D.t : ℕ) * (defectBound D ℓ / D.t) := by
        grw [ht, ← Nat.le_mul_of_pos_left D.t hr]
      _ = 2 * card r * defectBound D ℓ := by
        push_cast
        field [Nat.cast_ne_zero.2 D.t_odd.pos.ne']
  calc
    _ = ((∑ v : placesDividing D.E ℓ, (localChart ℓ D.E v).toGp.range.index : ℕ) : ℝ≥0∞) *
          (∑ i : Option (Fin t), card (SummandCoordIndex r i) *
            (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) : NNReal) := by
      rw [Nat.cast_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul_sum, sum_comm]
    _ ≤ ((2 * D.f : ℕ) : ℝ≥0∞) * (2 * card r * defectBound D ℓ : NNReal) := by gcongr
    _ = card r * localDefectBound D ℓ := by
      rw [localDefectBound]
      push_cast
      ring

open Period Lift Function GaloisRep in
/-- Let the descent pair `V`, with type polynomials `c i` at its chosen places, be a lift setting
for the twist `ϑ` (`IsLiftSetting`). Let `R` be a main summand of rank `r' = card r`, and let the
`ρ x` be representations of rank `card n` on which inertia at the chosen places acts through the
roots of `scaledTypePoly V c i * (X - 1) ^ t` (`IsRepOfType`). Over every sufficiently large
coefficient ring `O`, let the `u x` be lattices in the `ρ x`, and for one index `π` let `u π` be
block diagonal with summands `T` and the characters `O(-e)`, `e < t`, placed by `ϵ`, where `T`
agrees above `ℓ` with a lattice `T₀` in `R`. Then at each place `v` above `ℓ` there is a class
`InClass (F v) (C v) (U v)` of local lattices that contains the restrictions of all `u x` and of the
summands of `u π`. The defect `dualDefect` of a summand at `v` is the length of the crystalline
cocycles of its Tate dual modulo those orthogonal to the class; the defects of the `t + 1` summands
at all places above `ℓ`, scaled so that `O/ℓ` has length 1 (`normLength`), add up to at most
`r' · localDefectBound D ℓ`. -/
lemma eventually_exists_inClass_sum_dualDefect_le {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {J J' : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E r}
    {ρ : Y → GalRep ℓ D.E n} (h_summand : IsMainSummandLike D t J R)
    (h_type : ∀ x : Y,
      IsRepOfType V t J' (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (ρ x))
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (π : Y) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∀ (T T₀ : AbsGal D →* Matrix r r O)
      (u : Y → AbsGal D →* Matrix n n O),
      (∀ g : AbsGal D,
        u π g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦ summandRep T i g)) →
      (∀ x : Y, IsLatticeIn (ρ x) (u x)) → IsLatticeIn R T₀ →
      (∀ v ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver v), T g = T₀ g) →
      ∃ (F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val)))
        (C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop)
        (U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ),
        (∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v)) ∧
        (∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
          InClass (F v) (C v) (U v) (localLattice (summandRep T i) v)) ∧
        ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
          (dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
          card r * localDefectBound D ℓ := by
  classical
  -- Fix a place `v` above `ℓ`. The lattices `u x` lie in a class of local lattices, and so do the
  -- summands of `u π`. Then `summand_defect_le_at_place` bounds the defect of each summand at `v`,
  -- and `sum_index_mul_defectBound_le` sums over the summands and the places.
  filter_upwards [eventually_all.2 fun v : placesDividing D.E ℓ ↦ summand_defect_le_at_place
    h_summand.toIsMainSummandWeights (localChart ℓ D.E v).inducesPlace.2]
    with O h_place T T₀ u hπ hu_lat hT₀ hTT₀
  -- `L v i`: the summands at `v`; `f`: the splitting of `u π` into its summands
  let G (v : placesDividing D.E ℓ) : Subgroup (AbsGal D) := decompGroup (AbsGal D) (placeOver v.1)
  let L (v : placesDividing D.E ℓ) (i : Option (Fin t)) : GalLattice O (G v) :=
    localLattice (summandRep T i) v
  let f : (n → ↑O) ≃ₗ[O] ∀ i : Option (Fin t), SummandCoordIndex r i → ↑O :=
    LinearEquiv.funCongrLeft O O ϵ ≪≫ₗ .piCurry O fun _ _ ↦ O
  have hf (v : placesDividing D.E ℓ) (i : Option (Fin t)) (g : G v) (x : n → ↑O) :
      f (u π g *ᵥ x) i = (L v i).ρ g (f x i) := by
    simp [L, f, funext_iff, hπ, mulVec_apply_eq_sum, ← ϵ.sum_comp, Fintype.sum_sigma,
      blockDiagonal'_apply', Sigma.curry]
  -- `σ v g`: the complex embeddings of `E` that belong to `v`. In the class at `v` the jumps are
  -- those of the representations of a type. Above `p₀ p₁` the lattices are potentially crystalline,
  -- and `C v s Q` says that `Q` kills `s` on every representation of the given type; elsewhere they
  -- are crystalline (`F v = ⊤`) and `C v` is empty.
  let σ (v : placesDividing D.E ℓ) : Gp ℓ → D.E →+* ℂ :=
    complexEmbeddingOf ((localChart ℓ D.E v).e.comp (algebraMap D.E Ω))
  let F (v : placesDividing D.E ℓ) : Filter (G v) := ⨅ _ : v.1 ∈ placesAboveM D, ⊥
  let C (v : placesDividing D.E ℓ) (s : G v) (Q : O[X]) : Prop := v.1 ∈ placesAboveM D ∧
    ∀ R₀ : GalRep ℓ D.E n,
      IsRepOfType V t J' (fun i ↦ scaledTypePoly V c i * (X - 1) ^ t) S R₀ →
      IsKilledBy (decompRep R₀ (placeOver v.1)) s 0 (Q.map O.1.val)
  let U (v : placesDividing D.E ℓ) : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ :=
    Multiset.toFinset ∘ (fun g ↦ J' (σ v g)) ∘ surjInv coefficientEmbedding_surjective
  have hu (v : placesDividing D.E ℓ) (x : Y) :
      (∀ g : Gp ℓ, HasJumps (localLattice (u x) v).ρ (coefficientEmbedding O g) (J' (σ v g))) ∧
      InClass (F v) (C v) (U v) (localLattice (u x) v) :=
    hasJumps_and_inClass_localLattice v (h_type x).toIsConjSelfDualOfLevel (h_type x) (hu_lat x)
  -- a summand embeds equivariantly in `u π`, so it belongs to the class
  have hL (v : placesDividing D.E ℓ) (i : Option (Fin t)) : InClass (F v) (C v) (U v) (L v i) := by
    refine InClass.of_jointly_injective (fun _ ↦ (hu v π).2)
      (fun () ↦ f.symm ∘ₗ .single O (fun i ↦ L v i) i) ?_ (by simp)
    simp [f.symm_apply_eq, funext_iff, hf, fun g ↦ Pi.apply_single fun i ↦ (L v i).ρ g]
  -- every jump of `u π` is a jump of some summand
  have h_jump_from (v : placesDividing D.E ℓ) (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (a : ℤ) (ha : a ∈ U v γ) :
      ∃ i : Option (Fin t), jump (L v i).ρ γ a ≠ 0 := by
    obtain ⟨g, rfl, ha'⟩ : ∃ g : Gp ℓ, coefficientEmbedding O g = γ ∧ a ∈ J' (σ v g) :=
      ⟨_, surjInv_eq coefficientEmbedding_surjective γ, by simpa [U] using ha⟩
    have h_jump : jump (localLattice (u π) v).ρ (coefficientEmbedding O g) a ≠ 0 :=
      ((hu v π).1 g a).trans_ne (by simpa using ha')
    exact exists_jump_of_jointly_injective (fun i ↦ (hL v i).isPotentiallyCrystalline)
      (fun i ↦ .proj i ∘ₗ f.toLinearMap) (hf v) (by simp [← funext_iff, ← Pi.zero_def]) h_jump
  have h_defect (i : Option (Fin t)) (v : placesDividing D.E ℓ) :
      O.normLength (dualDefect (InClass (F v) (C v) (U v)) (L v i).tateDual) ≤
      (localChart ℓ D.E v).toGp.range.index *
        (card (SummandCoordIndex r i) * (defectBound D ℓ / (if i = none then 1 else D.t : ℕ)) :
          NNReal) := by
    have h_rank (j : Option (Fin t)) : finrank O (L v j) = card (SummandCoordIndex r j) :=
      finrank_pi _
    rw [← h_rank]
    refine h_place v ?_ (h_jump_from v)
      (hasJumps_localLattice_summandRep h_summand hT₀ (hTT₀ v v.2)) (h_rank none) i (hL v i)
    -- the class is tame above `p₀ p₁` and crystalline elsewhere
    by_cases hv : v.1 ∈ placesAboveM D
    · exact .inl (isTameType_of_mem_placesAboveM hc h_summand.t_le v hv)
    · exact .inr (by simp [F, C, hv, funext_iff])
  refine ⟨F, C, U, fun v x ↦ (hu v x).2, hL, ?_⟩
  exact (sum_le_sum fun i _ ↦ sum_le_sum fun v _ ↦ h_defect i v).trans
    (sum_index_mul_defectBound_le h_summand.rank_mem.1 h_summand.t_le)

open GaloisRep in
/-- Let the descent pair `V` with type polynomials `c i` be a lift setting for `ϑ`, and let `R` be a
representation of a type on which inertia at the chosen places acts through the roots of the scaled
type polynomials times `(X - 1) ^ t`. Then each element `g` of inertia at a place above `p₀ p₁` and
prime to `ℓ` acts on `R` with order dividing `D.chosenGroupOrder`. -/
lemma pow_chosenGroupOrder_eq_one_of_mem_inertiaAbove {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)} {R : GalRep ℓ D.E n}
    (hR : IsRepOfType V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S R)
    {g : AbsGal D} (hg : g ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ)) :
    (R g).val ^ D.chosenGroupOrder = 1 := by
  obtain ⟨v, ⟨⟨i, hvi⟩, hvℓ⟩, A, hA : IsPlaceOver A v, hgA⟩ := hg
  -- `R g` is killed by `∏ (X - y)`, `y ∈ μ`, and the order of each `y` divides some
  -- `D.levelPrime i ^ d - 1`, which divides `chosenGroupOrder`
  obtain ⟨μ, h_roots, h_kill⟩ : ∃ μ : Multiset (PadicAlgCl ℓ),
      (∀ y ∈ μ, ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime i ^ d - 1) = 1) ∧
      PolyKillsAt R A g (μ.map fun y ↦ X - C y).prod := by
    obtain ⟨γ, -, hγ⟩ := exists_inertiaGroup_isInertiaSpectrum n hc hvi hA t
    obtain ⟨μ, hμ, -⟩ := hγ g hgA
    exact ⟨μ, hμ.exists_pow_eq_one, hμ.polyKillsAt hR⟩
  have h_root (y : PadicAlgCl ℓ) (hy : y ∈ μ) : y ^ D.chosenGroupOrder = 1 := by
    obtain ⟨d, ⟨hd_pos, hd_le⟩, hyd⟩ := h_roots y hy
    obtain ⟨m, hm⟩ : D.levelPrime i ^ d - 1 ∣ D.chosenGroupOrder :=
      levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨hd_pos, hd_le.trans D.nat_le_of_hasLogBound⟩
    rw [hm, pow_mul, hyd, one_pow]
  -- inertia acts through a finite group, so a polynomial that vanishes on `μ` kills `R g`
  have h_finite : IsFiniteTypeAt R A := (hR.local_conditions v (·.2 (.inr ⟨i, hvi⟩)) hA).1
  have h_aeval : aeval (R g).1 (X ^ D.chosenGroupOrder - 1 : (PadicAlgCl ℓ)[X]) = 0 :=
    h_finite.aeval_eq_zero_of_roots (hA.valuation_natCast_eq_one_iff.2 hvℓ) hgA h_kill _
      (by simpa [eval_multiset_prod, sub_eq_zero] using h_root)
  simpa [sub_eq_zero] using h_aeval

/-- Let `V` with type polynomials `c i` form a lift setting (`IsLiftSetting`), and let `ψ` be an
auxiliary twist (`IsAuxTwist`): it comes from the norm-one torus with modulus `Q`, the places of `Q`
avoid the places `badPlaces D ℓ` that divide `ℓ p₀ p₁` or the level `D.N`, and the valuations of
`ψ - 1` at tame generators over `Q` add up to at most `ram`. Let the `u x` be representations of a
type with the scaled type polynomials, on which inertia above `Q` and `Q̄` satisfies
`(g - ψ g) (g - 1) = 0`, and let `u' x` and `ψ'` be models over `O`. Then there are finitely many
places `q j` prime to `ℓ`, covering `Q` and the places above `p₀ p₁` prime to `ℓ` up to conjugation,
with tame generators `δ j`. For each `δ` among the `δ j` and the inverses of their conjugates
(`withConjInv δ`) there is a polynomial `o` such that `o(δ) (δ - 1)` vanishes on every `u' x`, and
the valuations of the `o(1)` add up to at most `2 ram + 8 f v_ℓ(N)`, where `f = D.f` is the number
of infinite places of `E` and `N = D.chosenGroupOrder`. -/
lemma exists_tame_relations {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ) {ψ : AbsGal D →* PadicAlgCl ℓ}
    {Q : Finset (FinPlace D.E)} {ram : ℝ≥0∞} (h_twist : IsAuxTwist (badPlaces D ℓ) Q ψ ram)
    {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)} {u : Y → GalRep ℓ D.E n}
    (h_type : ∀ x : Y,
      IsRepOfType V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)
    {u' : Y → AbsGal D →* Matrix n n O} (hu' : ∀ x : Y, IsLatticeIn (u x) (u' x))
    {ψ' : AbsGal D →* O} (hψ' : ∀ g : AbsGal D, ψ' g = ψ g) :
    ∃ (W : Type) (_ : Fintype W) (q : W → FinPlace D.E) (δ : W → AbsGal D) (o : W × Bool → O[X]),
      IsTameGeneratorFamily 0 q δ 1 ∧
      placesAboveM D ∪ .conjClosure Q ⊆ placesDividing D.E ℓ ∪ (Set.range q).conjClosure ∧
      (∀ (k : W × Bool) (x : Y), aeval (u' x (withConjInv δ k)) (o k * (X - 1)) = 0) ∧
      O.normLength (∑ k : W × Bool, addVal O ((o k).eval 1)) ≤
        2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder := by
  -- The places are those of `Q`, with `o = ψ(δ) - X`, and the set `M` of places above `p₀ p₁` prime
  -- to `ℓ`, with `o = (X ^ N - 1) / (X - 1)`.
  obtain ⟨-, hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ, σ, hσ :
    IsTameGeneratorFamily 0 Subtype.val σ 1,
    h_ram : ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ ram⟩ := h_twist
  have h_fin : (placesAboveM D \ placesDividing D.E ℓ).Finite :=
    (badPlaces D ℓ).finite_toSet.subset fun v hv ↦
      placesDividing_union_subset_badPlaces D ℓ (.inr hv.1)
  let M : Finset (FinPlace D.E) := h_fin.toFinset
  have hM (v : M) : v.1 ∈ placesAboveM D \ placesDividing D.E ℓ := h_fin.mem_toFinset.1 v.2
  let q : Q ⊕ M → FinPlace D.E := Sum.elim (↑) (↑)
  let δ : Q ⊕ M → AbsGal D := Sum.elim σ fun v ↦ v.1.isPlaceOver_placeOver.tameGenerator
  have hq : IsTameGeneratorFamily 0 q δ 1 := by
    rintro (v | v)
    · exact hσ v
    · exact ⟨(hM v).2, map_one _, placeOver v.1, v.1.isPlaceOver_placeOver, rfl⟩
  have h_inertia (k : (Q ⊕ M) × Bool) {S : Set (FinPlace D.E)}
      (hS : q k.1 ∈ S ∧ star (q k.1) ∈ S) : withConjInv δ k ∈ inertiaAbove S := by
    obtain ⟨-, -, A, hA : IsPlaceOver A (q k.1), hδA : hA.tameGenerator = δ k.1⟩ := hq k.1
    exact idOrConjInv_mem_inertiaAbove hA (by simp [← hδA]) hS _
  let o (k : (Q ⊕ M) × Bool) : O[X] :=
    k.1.elim (fun _ ↦ C (ψ' (withConjInv δ k)) - X) fun _ ↦ ∑ i ∈ range D.chosenGroupOrder, X ^ i
  refine ⟨Q ⊕ M, inferInstance, q, δ, o, hq, ?_, fun k x ↦ ?_, ?_⟩
  · have h_range : Set.range q = ↑Q ∪ placesAboveM D \ placesDividing D.E ℓ :=
      Set.ext (by simp [q, M])
    rw [h_range]
    rintro v (hv | hv | hv)
    · by_cases hvℓ : v ∈ placesDividing D.E ℓ
      · exact .inl hvℓ
      · exact .inr (.inl (.inr ⟨hv, hvℓ⟩))
    · exact .inr (.inl (.inl hv))
    · exact .inr (.inr (.inl hv))
  · -- it suffices to check the relation on `u x`, which is the image of `u' x` under `F`
    obtain ⟨F, hF_inj : Function.Injective F, hF : ∀ g : AbsGal D, F (u' x g) = u x g, -⟩ :=
      (hu' x).exists_algHom
    apply hF_inj
    obtain ⟨j | j, b⟩ := k
    · -- at `Q` the eigenvalues are `1` and `ψ g`
      set g : AbsGal D := withConjInv δ (.inl j, b) with hg
      have h_prod : (ψ g • 1 - (u x g).1) * ((u x g).1 - 1) = 0 := by
        rw [← neg_sub, neg_mul, h_quad x g (h_inertia _ (by simp [q])), neg_zero]
      have h_scalar : F (algebraMap O (Matrix n n O) (ψ' g)) = ψ g • 1 := by
        rw [F.commutes, ← hψ', Algebra.algebraMap_eq_smul_one, O.1.smul_def]
      simpa [o, ← hg, hF, h_scalar, -AlgHom.commutes] using h_prod
    · -- above `p₀ p₁` the order divides `N`
      have h_pow : (u x (withConjInv δ (.inr j, b))).1 ^ D.chosenGroupOrder = 1 :=
        pow_chosenGroupOrder_eq_one_of_mem_inertiaAbove hc (h_type x)
          (h_inertia _ (by simpa [q] using hM j))
      simpa [o, hF, geom_sum_mul, sub_eq_zero] using h_pow
  · have h_card : (#M : ℝ≥0∞) ≤ 4 * D.f :=
      mod_cast card_le_of_subset_placesAboveM D (T := M) (by simp [M])
    calc
      -- `o(1)` is `ψ (σ k) - 1` at both copies of `k ∈ Q`, `N` at both copies of a place of `M`
      _ = 2 * ∑ k : Q, ellVal (ψ (σ k) - 1) + 2 * #M * padicValNat ℓ D.chosenGroupOrder := by
        simp [o, δ, ellVal_natCast (NeZero.ne D.chosenGroupOrder), hψ', hψ.apply_idOrConjInv,
          sum_prod_type, two_mul, add_mul, sum_add_distrib]
        ring
      _ ≤ 2 * ram + 2 * (4 * D.f) * padicValNat ℓ D.chosenGroupOrder := by gcongr
      _ = 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder := by ring

end RibetElement

end New.Selmer

end GrhPort6

-- New.Congruences.FirstOrder.RibetElement
section GrhPort7

/-!
# Ribet's element for conjugate self-dual representations

This file chooses the coefficient ring: polynomials over the integers of `ℚ̄_ℓ`, and models of the
representations, are defined over every large coefficient ring. It bounds the valuation at the lift
and counts the cocycles of the main summand at the lift by its loss and its Selmer group. It then
constructs Ribet's element for a finite family of conjugate self-dual `ℓ`-adic representations of
the Galois group of `E`, some of which have the trace of a twisted main summand plus `t` powers of
the cyclotomic character.

## Main definitions and results

* `New.Selmer.exists_length_le_loss_add_crystallineSelmerLength`: with divisible coefficients, the
  cocycles of the main summand at the lift are counted by its loss, free of the level, and its
  Selmer group.
* `New.Selmer.ribet_columns`: Ribet's element and the bound on its coefficient of `∏ X j`.

Letters: the new places are `w j`, with tame generators `τ j`, Frobenius elements `φ j` and tied
relations `τ j - 1 - X j * (φ j - 1) * H j (φ j)`. The primes `p₀ = D.levelPrime 0`
and `p₁ = D.levelPrime 1` give the principal level; `g₀` is the element of the Galois group that
separates the characters.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.
* `New.Selmer.IsPrimeTriangle`: a linearly ordered tame generator family `w j` with monotone
  exponents `ty j`. An even class of exponent `ty j` that kills the earlier `τ i`, and the earlier
  `φ i` of the same exponent, has its value at `τ j` killed by `ℓ ^ h`. Finitely many test points
  and `g₀` detect the cocycles unramified off `ℓ`, and `g₀` separates the characters up to `ℓ ^ h`.
* `New.Selmer.IsTameGeneratorFamily`: `w j` is not above `ℓ`, `τ j` is the chosen tame generator at
  a place over `w j`, and `φ j` fixes the `ℓ ^ ν`-th roots of unity.
* `New.Selmer.clearingBound` (in `New.Congruences.FirstOrder.TraceRelations`): the clearing bound
  `β_ℓ` per unit of rank of a main summand at `ℓ`.
* `New.Selmer.denominatorError` (in `New.Congruences.FirstOrder.TraceRelations`): the error term
  `e_ℓ`, with crude constants.

## Relation to the literature

Ribet's method in any rank, with congruent summands and tied primes, gives a Hecke element,
polynomial in the tie parameters, that kills all determinants det (1 - u g) modulo the ties. On
lifts it has no term properly dividing the product of all parameters, and the coefficient of that
product has bounded valuation; the orders of the even classes do not enter. Fitting-ideal forms of
Ribet's method are known for distinct summands in any rank and for congruent characters in rank 2.
Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method
for GL2, 2023; Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009;
Urban, Selmer groups and the Eisenstein–Klingen ideal, 2001.
-/

namespace New.Selmer

section RibetColumns

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype r] [DecidableEq r]

/-- A polynomial over the integers of `ℚ̄_ℓ` is defined over every large coefficient ring. -/
lemma eventually_exists_map_eq (H : (intQpBar ℓ)[X]) : ∀ᶠ O : CoeffRing ℓ in atTop,
    ∃ H' : O[X], H'.map (algebraMap O (PadicAlgCl ℓ)) = H.map (intQpBar ℓ).subtype := by
  filter_upwards [H.finite_range_coeff.eventually_all.2 fun a _ ↦ eventually_mem a.2] with O hO
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun k ↦ ⟨⟨H.coeff k, hO _ ⟨k, rfl⟩⟩, by simp⟩

/-- Finitely many polynomials over the integers of `ℚ̄_ℓ` with value `1` at `1` come from such
polynomials over every large coefficient ring. -/
lemma eventually_exists_map_eq_and_eval_one [Finite K] {H : K → (intQpBar ℓ)[X]}
    (hH : ∀ j : K, (H j).eval 1 = 1) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ H' : K → O[X],
      (∀ j : K, (H' j).map (algebraMap O (PadicAlgCl ℓ)) = (H j).map (intQpBar ℓ).subtype) ∧
      ∀ j : K, (H' j).eval 1 = 1 := by
  filter_upwards [eventually_all.2 fun j ↦ eventually_exists_map_eq (H j)] with O hO
  choose H' hH' using hO
  exact ⟨H', hH', fun j ↦ by simpa [eval_map, hH] using congrArg (eval 1) (hH' j)⟩

/-- Let `τ j` be tame generators at the places `w j` with auxiliary elements `φ j` fixing the
`ℓ ^ ν`-th roots of unity (`IsTameGeneratorFamily ν w τ φ`), and let `H(1) = 1`. The elements `φ j`
and the inverses of their conjugates (`withConjInv φ k`) act on the character `O(-e)` by scalars
that are `1` modulo `ℓ ^ ν`. Hence the values of `H` at these scalars are also `1` modulo
`ℓ ^ ν`. -/
lemma IsTameGeneratorFamily.dvd_eval_cyclotomicInv_sub_one {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {H : O[X]} (hH : H.eval 1 = 1) (e : ℕ) (k : K × Bool) :
    (ℓ ^ ν : ↑O) ∣ H.eval (cyclotomicInv ℓ D.E O (withConjInv φ k) ^ e) - 1 := by
  have h_dvd : (ℓ ^ ν : ↑O) ∣ cyclotomicInv ℓ D.E O (withConjInv φ k) ^ e - 1 :=
    (hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k).2 e
  simpa [hH] using h_dvd.trans (sub_dvd_eval_sub _ 1 H)

lemma normLength_addVal_pow {O : CoeffRing ℓ} (m : ℕ) :
    O.normLength (addVal O (ℓ ^ m)) = m := by
  simp [normLength_addVal]

/-- The valuation at the lift. Let `v` be the `ℓ`-adic valuation of `chosenGroupOrder` and put
`sep = halfGap h`. Let `t' ≤ D.t`, `h ≤ v`, `(k + nTest) sep ≤ halfGap ^ 22 h` and
`nDetect ≤ 2 (k + nTest)`; in the application `k` counts the new places, `nTest` the test points
together with `g₀`, and `nDetect` these elements together with two tame generators for each new
place. Let the valuation of `d` in `O` be at most the sum of the losses `lossT` of the main summand
and `lossχ e` of the `t'` characters, the Selmer length `selT`, the lengths `odd e` of the odd
classes, `t'` times the cost `tame` of the tame places, and `2 t' nDetect + k + 1` times the
valuation of `ℓ ^ sep`. Let each `odd e` be at most the valuation in `O` of the positive integer
`oddClassBound D`. After scaling by `normLength`, which gives `O/ℓ` length 1, let the losses add up
to at most `loc`, `selT ≤ sel` and `tame ≤ 2 ram + 8 D.f v`. Then `ellVal d + 2 v ≤ sel + 2 t'
ram + loc + denominatorError D ℓ`. -/
lemma ellVal_add_le_of_addVal_le {O : CoeffRing ℓ} {t' h k nTest nDetect : ℕ} (ht' : t' ≤ D.t)
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_points : (k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {lossT selT tame : ℕ∞} {lossχ odd : Fin t' → ℕ∞} {loc sel ram : ℝ≥0∞}
    (h_loc : O.normLength lossT + ∑ e : Fin t', O.normLength (lossχ e) ≤ loc)
    (h_sel : O.normLength selT ≤ sel) (h_odd : ∀ e : Fin t', odd e ≤ addVal O (oddClassBound D))
    (h_tame : O.normLength tame ≤ 2 * ram + 8 * D.f * padicValNat ℓ D.chosenGroupOrder) {d : ↑O}
    (hd : addVal O d ≤ lossT + selT + (∑ e : Fin t', (lossχ e + odd e) +
      t' * (tame + 2 * nDetect * addVal O (ℓ ^ (D.halfGap * h))) +
      (k + 1) * addVal O (ℓ ^ (D.halfGap * h)))) :
    ellVal d.1 + 2 * padicValNat ℓ D.chosenGroupOrder ≤
      sel + 2 * t' * ram + loc + denominatorError D ℓ := by
  have h_odd_val (e : Fin t') : O.normLength (odd e) ≤ padicValNat ℓ (oddClassBound D) :=
    (normLength_mono (h_odd e)).trans_eq (by simp [ellVal_natCast (oddClassBound_ne_zero D)])
  have h_val : ellVal d.1 ≤ sel + loc + (t' * padicValNat ℓ (oddClassBound D) +
      t' * (O.normLength tame + 2 * nDetect * (D.halfGap * h : ℕ)) +
      (k + 1) * (D.halfGap * h : ℕ)) := by
    grw [← normLength_addVal d, hd, ← h_sel, ← h_loc]
    simp only [map_add, two_mul, add_mul, one_mul, normLength_natCast_mul, normLength_addVal_pow,
      sum_add_distrib]
    grw [map_sum O.normLength lossχ, map_sum O.normLength odd, h_odd_val]
    rw [sum_const, Finset.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  calc
    _ ≤ sel + loc + (2 * t' * ram + denominatorError D ℓ) := by
      grw [h_val, add_assoc,
        mul_padicValNat_add_le_add_denominatorError ht' h_le h_points h_detect h_tame]
    _ = sel + 2 * t' * ram + loc + denominatorError D ℓ := by ring

/-- Models over a large coefficient ring. Fix an isomorphism `ℂ ≃ ℚ̄_ℓ` (`PadicIso ℓ`); `intQpBar ℓ`
is the ring of integers of `ℚ̄_ℓ`. Let the `u x` be conjugate self-dual, and for `x ∈ 𝓧` let `u x`
have the trace of the twisted main summand `ψ (R x)` plus the characters `O(-e)`, `e < t`. Let each
`x ∈ 𝓧` have, over all large `O`, a model `R₀`, `ψ'`, `ζ'` with a property `Good x O R₀ ψ'`; here
`IsTwistedLattice` says that `R₀` is a lattice in `R x`, that `ψ'` and `ζ'` are `ψ` and `ζ x` with
values in `O`, and that the inertial element `γ x` acts on `ψ' R₀` by the scalar `ζ'`, with `ζ' - 1`
a unit. Then over every large `O` there are such models `R₀ x`, `ψ' x`, `ζ' x`, whose twisted
lattices span all matrices, and lattices `u' x` in all `u x` that are block diagonal for `x ∈ 𝓧`:
the twisted lattice, then the characters. -/
lemma eventually_exists_twistedLattice_and_block_lattices [PadicIso ℓ] {t : ℕ}
    {u : Y → GalRep ℓ D.E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {ψ : AbsGal D →* PadicAlgCl ℓ} {𝓧 : Set Y}
    {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D t (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    {Good : 𝓧 → ∀ O : CoeffRing ℓ, (AbsGal D →* Matrix r r O) → (AbsGal D →* O) → Prop}
    (h_model : ∀ x : 𝓧, ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : AbsGal D →* Matrix r r O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) R₀ ψ' ζ' ∧ Good x O R₀ ψ')
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (R₀ : 𝓧 → AbsGal D →* Matrix r r O) (ψ' : 𝓧 → AbsGal D →* O) (ζ' : 𝓧 → ↑O)
        (u' : Y → AbsGal D →* Matrix n n O),
        (∀ x : 𝓧,
          IsTwistedLattice ψ (R x) (γ x) (ζ x) (R₀ x) (ψ' x) (ζ' x) ∧ Good x O (R₀ x) (ψ' x)) ∧
        (∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤) ∧
        (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
        ∀ (x : 𝓧) (g : AbsGal D), u' x g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦
          summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  filter_upwards [eventually_all.2 fun x ↦ eventually_exists_isLatticeIn (hu x).continuous,
    eventually_all.2 fun x ↦ (h_summand x).eventually_span_eq_top_and_exists_eq_smul_one,
      eventually_all.2 h_model]
    with O h_lat h_span h_model
  choose R₀ ψ' ζ' h_tw h_good using h_model
  -- twisting multiplies the matrices by units, which does not change their span
  have h_span_twist (x : 𝓧) : Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤ :=
    Basis.units_smul_span_eq_top (w := (ψ' x).toHomUnits) (h_span x _ (h_tw x).isLatticeIn).1
  obtain ⟨u', hu', hu'_block⟩ := exists_blockDiagonal_lattices (fun x ↦ (hu x).nondeg) h_lat h_trace
    (fun x ↦ (h_tw x).isLatticeIn) (fun x ↦ (h_tw x).twist_eq) h_span_twist ϵ
  exact ⟨R₀, ψ', ζ', u', fun x ↦ ⟨h_tw x, h_good x⟩, h_span_twist, hu', hu'_block⟩

/-- The determinant `det (1 - R g)` can be computed on a lattice `R₀` in `R`, where `1 - R₀ g` is
the combination of the `R₀ g' - 1` with the single coefficient `-1` at `g`. -/
lemma IsLatticeIn.det_one_sub {O : CoeffRing ℓ} {R : GalRep ℓ D.E n}
    {R₀ : AbsGal D →* Matrix n n O} (hR₀ : IsLatticeIn R R₀) (g : AbsGal D) :
    (1 - (R g).val).det = algebraMap O (PadicAlgCl ℓ)
      ((Finsupp.single g (-1 : ↑O)).linearCombination O fun g' : AbsGal D ↦ R₀ g' - 1).det := by
  obtain ⟨F, -, hF : ∀ g : AbsGal D, F (R₀ g) = R g, hF_det⟩ := hR₀.exists_algHom
  rw [Finsupp.linearCombination_single, neg_one_smul, neg_sub, ← hF, ← map_one F, ← map_sub]
  exact (hF_det _).1

/-- The losses at the lift, with divisible coefficients. Let the `w j` form a tame generator family:
`w j` is not above `ℓ`, `τ j` is the chosen tame generator at a place over `w j`, and `φ j` fixes
the `ℓ ^ ν`-th roots of unity. Over the coefficient ring `O`, let the classes
`InClass (F v) (C v) (U v)` of local lattices at the places `v` above `ℓ` contain the restrictions
of all `u x` and of the summands `summandRep T i`, which are `T` for `i = none` and `O(-e)` for
`i = some e`. Let the defects `dualDefect` of these summands have normalised sum at most
`card r * localDefectBound D ℓ`, an explicit bound (`eventually_exists_inClass_sum_dualDefect_le`).
Let the `u x` be continuous and unramified off `ℓ p₀ p₁`, `Q`, the places `w j` and their
conjugates, and `T` off `ℓ p₀ p₁`, `Q` and `Q̄`. Let `selT = crystallineSelmerLength T Q γ`, the
length of the Selmer group of `T` in `Frac(O) / O` of cocycles zero at `γ`, have normalised value at
most `sel < ∞`. Then the cocycles of `T` in `Frac(O) / O` that obey the relations among the
`u x g - 1` and vanish at the `τ j`, the inverses of their conjugates and `γ` have length at most a
number `b₀ = lossT + selT`, where the loss `lossT` (in the proof, the sum of the defects of `T`
above `ℓ`) and the colengths modulo `ℓ ^ ν` (`crystallineColength`) of the characters `O(-e)`,
`e < t`, have normalised sum at most `card r * localDefectBound D ℓ`. -/
lemma exists_length_le_loss_add_crystallineSelmerLength {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {t : ℕ} {Q : Finset (FinPlace D.E)} {T : AbsGal D →* Matrix r r O}
    {u : Y → AbsGal D →* Matrix n n O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu_cl : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hT_cl : ∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
      InClass (F v) (C v) (U v) (localLattice (summandRep T i) v))
    (h_sum : ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
      (Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
      card r * localDefectBound D ℓ)
    (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ, T g = 1)
    (γ : AbsGal D) {sel : ℝ≥0∞} (h_selT : O.normLength (crystallineSelmerLength T Q γ) ≤ sel)
    (h_fin : sel ≠ ⊤) :
    ∃ (b₀ : ℕ) (lossT : ℕ∞),
      length O (ribetCocyclesVanishingOn u T (DivisibleQuot O) (.range (withConjInv τ)) γ) ≤ b₀ ∧
      (b₀ : ℕ∞) = lossT + crystallineSelmerLength T Q γ ∧
      O.normLength lossT +
          ∑ e : Fin t, O.normLength (crystallineColength (tateTwist ℓ D.E O e) u ν) ≤
        card r * localDefectBound D ℓ := by
  -- the loss of `T`, free of the level: the sum of its defects
  let lossT : ℕ∞ := ∑ v : placesDividing D.E ℓ,
    Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice T v).tateDual
  have h_loc : O.normLength lossT + ∑ e : Fin t,
      O.normLength (crystallineColength (tateTwist ℓ D.E O e) u ν) ≤
      card r * localDefectBound D ℓ := by
    grw [← h_sum, sum_option, map_sum]
    refine add_le_add le_rfl (sum_le_sum fun e _ ↦ ?_)
    rw [← map_sum]
    exact normLength_mono
      (crystallineColength_le_sum_dualDefect hu_cl (fun v ↦ hT_cl v (some e)) ν)
  -- modulo every `ℓ ^ M` the cocycles are counted by the loss and the Selmer group
  have h_main (M : ℕ) : length O (ribetCocyclesVanishingOn u T (QuotSpan (ℓ ^ M : ↑O))
      (.range (withConjInv τ)) γ) ≤ lossT + crystallineSelmerLength T Q γ :=
    (length_ribetCocyclesVanishingOn_le hw hu_cont hu_unr hT_unr M γ).trans
      (add_le_add (crystallineColength_le_sum_dualDefect hu_cl (fun v ↦ hT_cl v none) M)
        (length_selmerCocycles_le_crystallineSelmerLength _ Q M γ))
  -- both are finite, so the bound holds with divisible coefficients
  have h_ne {a : ℕ∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) (hab : O.normLength a ≤ b) : a ≠ ⊤ :=
    fun ha ↦ hb (by simpa [ha, normLength_top] using hab)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, b₀ = lossT + crystallineSelmerLength T Q γ :=
    ENat.ne_top_iff_exists.1 <| WithTop.add_ne_top.2
      ⟨h_ne (by finiteness) (le_self_add.trans h_loc), h_ne h_fin h_selT⟩
  have hℓ_ne : (ℓ : ↑O) ≠ 0 := ne_zero_pow one_ne_zero (NeZero.ne _)
  have hℓ_unit : ¬IsUnit (ℓ : ↑O) := fun h ↦ by
    simpa [IsDiscreteValuationRing.addVal_eq_zero_iff.2 h] using normLength_addVal_pow (O := O) 1
  exact ⟨b₀, lossT, length_ribetCocyclesVanishingOn_divisibleQuot_le u T _ γ hℓ_ne hℓ_unit
    fun M ↦ (h_main M).trans_eq hb₀.symm, hb₀, h_loc⟩

/-- Ribet's element for conjugate self-dual representations, with `t' = V.rankDiff`, the difference
`card n - card r` of the ranks of the descent pair `V`, and `r' = card r`. Let `V` with type
polynomials `c i` over the residue fields at its chosen places above `p₀`, `p₁` form a lift setting
for `ϑ` (`IsLiftSetting`), and let `ψ` be an auxiliary twist of modulus `Q` with ramification at
most `ram` (`IsAuxTwist`). Write `v = ellVal`, `N = D.chosenGroupOrder` and `halfGap = D.r ^ 8`. Let
the places `w j`, with tame generators `τ j`, elements `φ j` and exponents `0 < ty j < t'`, form a
triangle of primes for `g₀` (`IsPrimeTriangle`) up to `ℓ ^ (halfGap h)` with bound `halfGap ^ 22 h`,
where `h ≤ v(N)`. Let `u x`, `x : Y`, be finitely many conjugate self-dual representations with
Hodge–Tate jumps `J'` and level `Q`, the `w j` and their conjugates, on which inertia at the chosen
places acts through the roots of the rescaled polynomials `scaledTypePoly V c i` and `1`
(`IsRepOfType`), and inertia above `Q` and `Q̄` satisfies `(g - ψ g) (g - 1) = 0`. For `x ∈ 𝓧` let
`u x` have the trace of `ψ (R x)` plus the characters `O(-e)`, `e < t'`. Here `R x` is a main
summand, and `ψ (R x)` has a lattice on which `γ x` acts by the scalar `ζ x`. Let `S` be an algebra
of families, indexed by `Y`, of polynomials in variables `X j`, and let the `S`-module `𝒥` contain
`ℓ ^ ν` times the traces and the traces of the relations `τ j - 1 - X j (φ j - 1) H j (φ j)`
(`IsTraceIdeal`), with `H j (1) = 1`. At one `π ∈ 𝓧` let the Selmer group of `ψ (R π)` with
divisible coefficients have length at most `sel < ∞`. Then the determinants `det (1 - u x g)` lie in
`S` and vanish on `𝓧`, and there is one `f ∈ S`, the Ribet element, that multiplies each of them
into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and whose coefficient `d` of `∏ X j` at
`π` satisfies `v(d) + 2 v(N) ≤ sel + 2 t' ram + r' loc + e_ℓ`, with the explicit bounds
`loc = localDefectBound D ℓ` and `e_ℓ = denominatorError D ℓ`. -/
lemma ribet_columns {ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D}
    [PadicIso ℓ] {V : DescentPair D.E r n}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]} {ϑ : D.Twist}
    (hc : IsLiftSetting V c ϑ)
    {ψ : AbsGal D →* PadicAlgCl ℓ} {Q : Finset (FinPlace D.E)} {ram : ℝ≥0∞}
    (h_twist : IsAuxTwist (badPlaces D ℓ) Q ψ ram)
    -- the triangle of new places
    [Fintype K] [LinearOrder K] {ty : K →o {e : Fin V.rankDiff // 0 < e.val}} {g₀ : AbsGal D}
    {h : ℕ} (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w τ φ g₀ V.rankDiff ty (D.halfGap * h) (D.halfGap ^ 22 * h))
    -- the representations of a type
    {u : Y → GalRep ℓ D.E n} {J' : (D.E →+* ℂ) → Multiset ℤ}
    (h_type : ∀ x : Y, IsRepOfType V V.rankDiff J'
      (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ V.rankDiff)
      (.conjClosure Q ∪ (Set.range w).conjClosure) (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)
    -- the lifts and their main summands
    {𝓧 : Set Y} {J : 𝓧 → (D.E →+* ℂ) → Multiset ℤ} {R : 𝓧 → GalRep ℓ D.E r}
    (h_summand : ∀ x : 𝓧, IsMainSummandLike D V.rankDiff (J x) (R x))
    (h_trace : ∀ (x : 𝓧) (g : AbsGal D), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range V.rankDiff, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e)
    {γ : 𝓧 → AbsGal D} {ζ : 𝓧 → intQpBar ℓ}
    (h_lat : ∀ x : 𝓧, HasTwistedLattice ψ (R x) (γ x) (ζ x))
    -- the tied relations
    {S : Subalgebra (intQpBar ℓ) (Y → MvPolynomial K (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl ℓ))} {H : K → (intQpBar ℓ)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (u x g).val) (ℓ ^ ν) τ φ id H)
    (hH : ∀ j : K, (H j).eval 1 = 1)
    -- the lift, and the Selmer group of its twisted main summand with divisible coefficients
    (π : 𝓧) {sel : ℝ≥0∞} (h_sel : HasDivisibleSelmerLengthLe ψ (R π) Q (γ π) (ζ π) sel)
    (h_fin : sel ≠ ⊤) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥 (fun (g : AbsGal D) (x : Y) ↦ (1 - (u x g).val).det) π d ∧
      ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder ≤
        sel + 2 * V.rankDiff * ram + card r * localDefectBound D ℓ + denominatorError D ℓ := by
  classical
  -- Choose a ring `O` that carries all data, check the hypotheses of Ribet's lemma
  -- `exists_isCommonRibetElement_addVal_le` over `O`, and add up the losses in its bound for `d`.
  obtain ⟨-, hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ, -⟩ := id h_twist
  have : NeZero V.rankDiff := .of_pos hc.odd.2.pos
  have ϵ : Sigma (SummandCoordIndex r (t := V.rankDiff)) ≃ n :=
    equivOfCardEq (by simp! [V.rank_lt.le])
  have h_dual (x : Y) : IsConjSelfDual V.rankDiff (u x) := (h_type x).toIsConjSelfDual
  -- the models: at `π` the one of `h_sel`, with its Selmer bound; elsewhere those of `h_lat`
  have h_lat' (x : 𝓧) : ∀ᶠ O : CoeffRing ℓ in atTop,
      ∃ (u : AbsGal D →* Matrix r r O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) u ψ' ζ' ∧
        (x = π → O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q (γ x)) ≤ sel) := by
    obtain rfl | hx := eq_or_ne x π
    · exact Eventually.mono h_sel fun _ ⟨u, ψ', ζ', h_tw, h_le⟩ ↦ ⟨u, ψ', ζ', h_tw, fun _ ↦ h_le⟩
    · exact Eventually.mono (h_lat x) fun _ ⟨u, ψ', ζ', h_tw⟩ ↦ ⟨u, ψ', ζ', h_tw, hx.elim⟩
  obtain ⟨O, h_def, h_odd, ⟨H', hH', hH'_one⟩, R₀, ψ', ζ', u', h_model, hT_span, hu', hu'_block⟩ :=
    (eventually_exists_inClass_sum_dualDefect_le hc (h_summand π) h_type ϵ π |>.and <|
      eventually_length_shaOdd_le D ℓ |>.and <|
      eventually_exists_map_eq_and_eval_one hH |>.and <|
      eventually_exists_twistedLattice_and_block_lattices h_dual h_summand h_trace h_lat' ϵ).exists
  choose h_tw h_selT using h_model
  -- the main summands `T x` of the lattices `u' x`, `x ∈ 𝓧`
  let T (x : 𝓧) : AbsGal D →* Matrix r r O := twistRep (.id O) (ψ' x) (R₀ x)
  have hu'_cont (x : Y) : Continuous (u' x) := (hu' x).continuous (h_type x).continuous
  have hu'_unr (g : AbsGal D) (hg : g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ) (x : Y) : u' x g = 1 :=
    (hu' x).eq_one ((h_type x).eq_one_of_mem_inertiaAbove g hg)
  -- the classes of local lattices above `ℓ`, and the losses and the Selmer group at the lift
  have hT_loc : ∀ v ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver v),
      T π g = R₀ π g := fun v hv g hg ↦ (h_tw π).twistRep_apply_eq_of_eq_one
    (hψ.eq_one_of_mem_decompGroup hv v.isPlaceOver_placeOver hg)
  obtain ⟨F, C, U, hu_cl, hT_cl, h_sum⟩ :=
    h_def (T π) (R₀ π) u' (hu'_block π) hu' (h_tw π).isLatticeIn hT_loc
  replace h_selT : O.normLength (crystallineSelmerLength (T π) Q (γ π)) ≤ sel := h_selT π rfl
  have hw : IsTameGeneratorFamily ν w τ φ := h_tri.isTameGeneratorFamily
  obtain ⟨b₀, lossT, hb₀, hb₀_eq, h_loc⟩ :=
    exists_length_le_loss_add_crystallineSelmerLength hw hu_cl hT_cl h_sum hu'_cont hu'_unr
      ((h_tw π).twistRep_eq_one_of_mem_inertiaAbove hψ (h_summand π)) (γ π) h_selT h_fin
  -- the tame places, and the test points `s`, which detect cocycles together with `g₀`
  obtain ⟨W, _, q, δ, o, hq, hq_cover, hδ, ho⟩ :=
    exists_tame_relations hc h_twist h_type h_quad hu' (h_tw π).twist_eq
  obtain ⟨s, -, hs_card : (card K + (#s + 1)) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h, hs, -⟩ :=
    h_tri.exists_test_points
  have h_detect (e : ℕ) : IsDetectedBy (selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅
      (QuotSpan (ℓ ^ ν : ↑O))) (insert g₀ s) :=
    fun z hz h_zero ↦ hs O e z hz (h_zero g₀ (by simp)) fun g hg ↦ h_zero g (by simp [hg])
  let s' : Finset (AbsGal D) := insert g₀ s ∪ image (withConjInv τ) univ
  have hs'_card : #s' ≤ 2 * (card K + (#s + 1)) := by
    grw [card_union_le, card_insert_le, card_image_le, card_univ, card_prod, card_bool]
    omega
  -- the characters `χ e`, which `g₀` separates up to `ℓ ^ (halfGap h)`
  let χ (e : Fin V.rankDiff) : AbsGal D →* O := cyclotomicInv ℓ D.E O ^ e.1
  have h_sep (e : Fin V.rankDiff) : ∏ e' ∈ {e}ᶜ, (χ e g₀ - χ e' g₀) ∣ ℓ ^ (D.halfGap * h) := by
    simpa [χ, cyclotomicInv] using map_dvd (algebraMap ℤ_[ℓ] O) (h_tri.prod_dvd e)
  let ϵ' : r ⊕ Fin V.rankDiff ≃ n := (summandCoordIndexEquiv r V.rankDiff).trans ϵ
  have h_block (x : 𝓧) (g : AbsGal D) :
      u' x g = reindex ϵ' ϵ' (fromBlocks (T x g) 0 0 (diagonal fun e ↦ χ e g)) := by
    simp [ϵ', χ, T, hu'_block x, blockDiagonal'_summandRep]
  have hχγ (x : 𝓧) (e : Fin V.rankDiff) : χ e (γ x) = 1 := by
    simp [χ, cyclotomicInv, (h_tw x).cyclotomicChar_eq_one]
  have hχδ (k : W × Bool) (e : Fin V.rankDiff) : χ e (withConjInv δ k) = 1 := by
    simp [χ, (hq.cyclotomicInv_withConjInv_eq_one_and_dvd O k).1]
  -- the trace ideal over `O` for the doubled families, whose factors are `1` modulo `ℓ ^ ν`
  have h𝒥' : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (ℓ ^ ν)
      (withConjInv τ) (withConjInv φ) Prod.fst H' := h𝒥.of_isLatticeIn hw h_dual hu' hH'
  have hH'_dvd (e : Fin V.rankDiff) (k : K × Bool) :
      (ℓ ^ ν : ↑O) ∣ (H' k.1).eval (χ e (withConjInv φ k)) - 1 :=
    hw.dvd_eval_cyclotomicInv_sub_one (hH'_one k.1) e k
  -- the cost of the character `χ e`
  let cost (e : Fin V.rankDiff) : ℕ∞ :=
    crystallineColength (tateTwist ℓ D.E O e) u' ν + length O (shaOdd ℓ D.E O e ν)
  have h_cost (e : Fin V.rankDiff) (Z : Submodule O (AbsGal D → Unit → QuotSpan (ℓ ^ ν : ↑O)))
      (hZ : ∀ z ∈ Z, IsCharacterCocycle u' (χ e) (withConjInv δ) (γ π) g₀ z) :
      HasTriangleCost Z τ (fun j ↦ (conjGal (τ j))⁻¹) φ (fun j ↦ (conjGal (φ j))⁻¹)
        {j : K | (ty j).val = e} (ℓ ^ (D.halfGap * h)) (cost e) ∧ IsDetectedBy Z s' :=
    hasTriangleCost_of_isCharacterCocycle h_tri hu'_cont hq hq_cover hu'_unr e
      (h_tw π).mem_inertiaAbove (h_detect e) hZ
  obtain ⟨d, ⟨h_mem, h_zero, f, hf_mem, hf_low, hf_top⟩, hd_le⟩ :=
    exists_isCommonRibetElement_addVal_le u' 𝒥 (S := restrictToCoeffRing S O) ϵ' π T
      (hξ₀ := by simp [χ]) (hu_block := h_block) (hρ_span := hT_span π)
      (hργ := fun x ↦ (h_tw x).apply_eq_smul) (hy_unit := fun x ↦ (h_tw x).isUnit_sub_one)
      (hξγ := hχγ) (hp := NeZero.ne _) (h𝒥 := h𝒥') (hε := hH'_dvd) (a := g₀) (hC_dvd := h_sep)
      (ty := ⟨fun j ↦ ty j, ty.mono⟩) (hb₀ := hb₀) (hξδ := hχδ) (hδ_poly := hδ) (hb := h_cost)
  rw [hb₀_eq] at hd_le
  have ht' : V.rankDiff ≤ D.t := (h_summand π).t_le
  refine ⟨d, ?_, ellVal_add_le_of_addVal_le ht' h_le hs_card hs'_card h_loc h_selT
    (fun e ↦ h_odd e (e.2.trans_le ht') ν) ho hd_le⟩
  -- `det (1 - u x g)` is the determinant of the combination `∑ ω g' (u' x g' - 1)`, where the
  -- coefficient function `ω` is `-1` at `g` and `0` elsewhere
  simp only [(hu' _).det_one_sub]
  exact ⟨fun g ↦ h_mem _, fun g x ↦ h_zero _ x, f, fun g ↦ hf_mem _, hf_low, hf_top⟩

end RibetColumns

end New.Selmer

end GrhPort7
