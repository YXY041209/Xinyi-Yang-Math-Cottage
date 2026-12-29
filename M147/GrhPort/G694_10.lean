module

public import GrhPort.G683_11
public import GrhPort.G430_11
public import GrhPort.G339_9
public import GrhPort.G675_8
public import New.Spanning.RemainingTerms.Box
public import GrhPort.G631_7
public import GrhPort.G441_8
public import GrhPort.G649_10

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Derivatives.Vacuum.StandardDataProducts
section GrhPort0

/-!
# Standard data as products of theta functions of the curve

* `New.IsTightFrame.isResolution`: a tight frame of length `b²` gives a resolution of the identity
  on `Eⁿ`.
* `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`: a product of translates of `θ` by
  `δ`-division points, taken at `δ̄ z`, is a power of a product of copies of `θ` times an integral
  series.
* `New.Parameters.exists_isVacuumExpansion`: the integral vacuum is an integral combination of
  translates of a vector whose theta function is a product of copies of `θ` along a tight frame;
  `New.Parameters.IsVacuumExpansion` collects the properties of this expansion.
* `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`: the theta function of standard data of
  level `δ ≠ 0`, taken at `δ̄ (√(2π / √d) / Ω₀) z` with `d` and `Ω₀` as below, is the power `δ δ̄`
  of the product of `θ` along a resolution of the identity times an integral series in the
  parameters of these copies.

Standard data are integral combinations of translates of the integral vacuum. The proof has three
steps. Fourier inversion writes the integral vacuum through the translates of one product of copies
of `θ`, with a denominator prime to `p`. A translate of this product is a product of translates.
Each translated factor falls under the integrality principle on one curve.

Notions from other files:
* `finiteImage x` is the finite adelic vector `α⁻¹ x` of a rational vector `x`, where `α` is the
  idele of the Weil data of `E`; its coordinates lie in `Ô E` exactly when those of `x` lie in the
  lattice `𝔞₀ = E ∩ α Ô`.
* `V.ϱ (finVec x)` is the Heisenberg translation of `𝒮 V` by the finite adelic vector `α x`, called
  the translation by `x` below, and `V.finHeisenbergOp x` is this translation times a root of unity.
* `intVacuum V`, the integral vacuum, is the vacuum `V.vacElem` (a Gaussian times the signed
  indicator of the standard lattice) times a fixed power of the vacuum scale of the parameters.
* `daggerForms u` are the linear forms `u_j† z` read in `ℂ_p`, and `C.thetaProd μ m` is the product
  `∏ θ(μ_j z) ^ m j` of copies of the theta function of the curve `C`.
* `V.jetSeries c f` is the Taylor series of the theta function of `f` in Fock's coordinates, taken
  at `c z`. Here `P.areaScale` is the number `√(2π / √d)`, where `K = ℚ(√-d)`, and `P.cmPeriod` is
  the fixed period `Ω₀` of `K`: the lattice of the curve `P.cmCurve` is `Ω₀ 𝓞_K`. The factor
  `P.areaScale / P.cmPeriod` passes from Fock's coordinates to those of the curve
  `ℂ / cmPeriod 𝓞_K`.
* `finiteImage id a ∈ Ô E` says that the element `a` of `E` lies in `𝔞₀`; `Φ τ` is the complex
  embedding of the infinite place `τ` in the CM type.
* `IsTightFrame w m M` says that the `w i` lie in `𝔞₀` and that the matrix
  `(∑ m i τ(w i) conj σ(w i))`, indexed by infinite places `τ` and `σ`, is `M` times the identity.
  The number `M` is called the length of the frame.
* `V : Space E n ε` is a hermitian space of rank `n` with signs `ε` at the infinite places, together
  with an adelic point, `𝒮 V` is its Weil model, `V.θ` the theta functional on it, and
  `V.finitePart` the span of the images of the vacuum under the operators `V.finHeisenbergOp x`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` read in `ℂ_p`, and `linearSeries μ` the linear
  form `μ` as a power series. `C.twistedTranslate k a f` is the translate of `f`, of weight `k`, by
  `a` times the factor that keeps it a theta function.
-/

open NumberField ComplexConjugate

namespace New

section Frames
variable {E I n : Type} [DecidableEq n] [Field E] [CMType E]

/-- The vectors `w i / ν`, placed in each copy of `E` in `Eⁿ`: the vector of index `(i, c)` has
`w i / ν` in the coordinate `c` and `0` elsewhere. -/
noncomputable def resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) : n → E :=
  Pi.single j.2 (w j.1 / ν)

/-- The linear form `u† z` of the vector `u` of index `(i, c)` in `resolutionVectors w ν` involves
only the coordinate `c`, with coefficient `conj (τ (w i)) / ν` at the infinite place `τ`. -/
lemma dagger_resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) (x : InfinitePlace E × n) :
    dagger (resolutionVectors w ν j) x = if x.2 = j.2 then conj (Φ x.1 (w j.1)) / ν else 0 := by
  simp [dagger, resolutionVectors, Pi.single_apply, apply_ite (Φ x.1), apply_ite conj]

/-- Let `w` be a tight frame with all multiplicities one and frame bound `b * b ≠ 0`: the matrix
`(∑ Φ τ (w i) * conj (Φ σ (w i)))`, indexed by infinite places `τ` and `σ`, is `b * b` times the
identity. For `k ≠ 0` this gives a resolution of the identity `z = ∑ k² (u† z) u` on `Eⁿ`. Here `u`
runs over the vectors `w i / (b k)` (`resolutionVectors w (b * k)`), placed in each copy of `E`. -/
lemma IsTightFrame.isResolution [WeilData E] [Fintype I] [Fintype n] {w : I → E} {b k : ℕ}
    (hw : IsTightFrame w 1 (b * b)) (hb : b ≠ 0) (hk : k ≠ 0) :
    IsResolution (resolutionVectors (n := n) w (b * k)) fun _ : I × n ↦ k * k := by
  rintro ⟨σ, c⟩ ⟨τ, c'⟩
  have h_tight : ∑ i : I, Φ σ (w i) * conj (Φ τ (w i)) = if σ = τ then (b * b : ℂ) else 0 := by
    simpa using hw.sum_mul_conj σ τ
  have h_term (j : I × n) : (k * k : ℕ) * (Φ σ (resolutionVectors w (b * k) j c) *
      dagger (resolutionVectors w (b * k) j) (τ, c')) =
      if c = j.2 ∧ c = c' then Φ σ (w j.1) * conj (Φ τ (w j.1)) / (b * b) else 0 := by
    rw [dagger_resolutionVectors]
    by_cases hc : c = j.2 <;> by_cases hc' : c' = j.2 <;>
      simp [resolutionVectors, hc, hc', eq_comm (a := j.2), field]
  simp_rw [h_term, Fintype.sum_prod_type]
  by_cases hc : c = c' <;> simp [hc, ← Finset.sum_div, h_tight, apply_ite (· / (b * b : ℂ)), hb]

end Frames

/-- In the field `E = P.E s` of level `s` of the parameters `P` let `ζ = P.ζ s`, a primitive root of
unity of order `q₁ = P.q₁ s`. The vectors `ζ ^ i / q₁` for `0 ≤ i < q₁`, each taken `q₁` times and
placed in each copy of `E`, are a resolution of the identity on `Eⁿ`. -/
lemma Parameters.isResolution_resolutionVectors_zeta_pow (P : Parameters) (s : ℕ) (n : Type)
    [Fintype n] [DecidableEq n] :
    IsResolution (resolutionVectors (n := n)
      (fun x : (Σ _ : Fin (P.q₁ s), Fin (P.q₁ s)) ↦ P.ζ s ^ (x.fst : ℕ)) (P.q₁ s)) fun _ ↦ 1 := by
  -- The powers of `ζ`, each taken `q₁` times, are a tight frame of length `q₁²`.
  simpa only [mul_one] using (P.isTightFrame_zeta_pow s (P.q₁ s)).repeat_vectors.isResolution
    (NeZero.ne (P.q₁ s)) one_ne_zero

/-- Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the
integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. Write `T_y` for the twisted
translation `C.twistedTranslate 1 y`, whose degree `1` is that of the theta function `θ` of `C`. If
`δ y_i` is a period of `C` for every `i`, the product of the `(T_{y_i} θ)(δ̄ z_i)` along linear
forms `z_i = μ_i z` is `∏ θ(z_i) ^ N` times an integral series in the parameters at the `z_i`, an
element of `C.multiSeriesRing μ`. -/
lemma CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p])
    {δ : ℂ} {N : ℕ} (hδ : δ ∈ quadInt d) (hδ_ne : δ ≠ 0) (hN : δ * conj δ = N) {y : I → ℂ}
    (hy : ∀ i : I, δ * y i ∈ C.Λ) :
    ∃ H ∈ C.multiSeriesRing μ,
      ∏ i : I, (taylorVia ιₚ (C.twistedTranslate 1 (y i) C.θ)).subst
        (linearSeries (ιₚ (conj δ) • μ i)) = C.thetaProd μ (fun _ : I ↦ N) * H := by
  have h_isogeny : C.IsIsogeny C.periodPair (conj δ) N :=
    ⟨fun _ hx ↦ C.mul_mem_of_quadInt (conj_mem_quadInt hδ) hx, by simp [← hN, mul_comm]⟩
  -- On one curve the `i`-th factor, as a series in `z_i`, is `θ ^ N` times an integral series.
  choose u hu h_factor using fun i : I ↦ C.exists_rescale_twistedTranslate_eq_theta_pow_mul (p := p)
    h_isogeny hδ_ne (hy i)
  refine ⟨∏ i : I, (u i).subst (linearSeries (μ i)),
    prod_mem fun i _ ↦ subst_mem_multiSeriesRing μ (hu i) i, ?_⟩
  rw [CMLattice.thetaProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h_smul : linearSeries (ιₚ (conj δ) • μ i) = ιₚ (conj δ) • linearSeries (μ i) := by
    simp [linearSeries, Finset.smul_sum, mul_smul]
  rw [h_smul, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _), h_factor,
    PowerSeries.subst_mul (hasSubst_linearSeries _),
    PowerSeries.subst_pow (hasSubst_linearSeries _)]

namespace Parameters
open Space Fintype QuadField CMLattice

section RationalTranslates
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

lemma ne_zero_of_prime_coprime {k : ℕ} (hk : p.Coprime k) : k ≠ 0 := by
  rintro rfl
  simp [(Fact.out : p.Prime).ne_one] at hk

omit [Fact p.Prime] in
/-- Let `ν` be prime to `p` and `ν y` lie in the standard lattice `Ô E ^ n`, where `E = P.E s`. For
every integer `δ` of `K` the vector `y` lies in `integralAfter δ` of the places above `p`, that is,
the coordinates of `δ y` are integral at these places. -/
lemma mem_integralAfter_of_nsmul_mem {δ : 𝓞 P.K} {ν : ℕ} (hν : p.Coprime ν) {y : n → 𝔸f (P.E s)}
    (hy : ν • y ∈ stdLattice (P.E s) n) :
    y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by
  intro c u hu
  have h_unit : Valued.v (ν : LocField u) = 1 := by
    simpa using v_algebraMap_eq_one (u.isPrime.notMem_of_isCoprime_of_mem hν.cast hu)
  have h_int : ν • y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal :=
    integralAfter.stdLattice_le hy
  simpa [mul_left_comm, h_unit] using h_int c u hu

/-- If the `w i` lie in the lattice `𝔞₀` (their finite images are integral) and `ν` is prime to
`p`, the finite images of the vectors `w i / ν` of `Eⁿ` are integral at all places above `p`. -/
lemma finiteImage_resolutionVectors_mem [DecidableEq n] {I : Type} {w : I → P.E s}
    (hw : ∀ i : I, finiteImage w i ∈ Ô (P.E s)) {ν : ℕ} (hν : p.Coprime ν) (j : I × n) :
    finiteImage (resolutionVectors w ν j) ∈
      integralAfter (1 : 𝓞 P.K) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by
  refine mem_integralAfter_of_nsmul_mem hν fun c ↦ ?_
  have h_mul : ν • resolutionVectors w ν j = Pi.single j.2 (w j.1) := by
    simp [resolutionVectors, ← Pi.single_smul', mul_div_cancel₀, ne_zero_of_prime_coprime hν]
  rw [← map_nsmul, h_mul]
  by_cases hc : c = j.2
  · simpa [finiteImage, hc] using hw j.1
  · simp [finiteImage, hc]

variable [Fintype n]

/-- A finite adelic vector that is integral at the places above `p` becomes integral everywhere
when it is multiplied by a suitable number prime to `p`. -/
lemma exists_coprime_mul_mem_of_mem_integralAfter {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 P.K) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ m : ℕ, p.Coprime m ∧ ∀ c : n, m * x c ∈ Ô (P.E s) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m₀, hm₀, h_clear⟩ := exists_forall_mul_mem_Ô x
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m : ℕ, ¬p ∣ m ∧ m₀ = p ^ e * m :=
    WfDvdMonoid.max_power_factor hm₀ hp
  refine ⟨m, hp.coprime_iff_not_dvd.2 hm, fun c ↦ mem_Ô.2 fun u ↦ ?_⟩
  by_cases hu : ↑p ∈ u.asIdeal
  · simpa using nsmul_mem hx m c u hu
  · have h_unit : Valued.v (p : LocField u) = 1 := by simpa using v_algebraMap_eq_one hu
    simpa [h_unit] using mem_Ô.1 (h_clear c) u

/-- Let `V` be a standard space over `E = P.E s` (its signs `ε` are `+1` and its point is the
identity), and let `F` lie in the finite part of its Weil model `𝒮 V`, the span of the translates of
the vacuum by finite adelic vectors. Here `V.ϱ (finVec x)` is the Heisenberg translation by the
adelic vector with finite part `α x` and real part zero. If `δ x` is integral above `p`, it acts on
`F` as the translation by a rational vector `γ` with `δ γ` in `𝔞₀ⁿ ⊗ ℤ_(p)`: for a number `m` prime
to `p`, the vector `m δ γ` lies in the lattice `𝔞₀ⁿ` (its finite image is integral). -/
lemma exists_rho_finiteImage_eq_and_coprime_mul_mem [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {F : 𝒮 V} (hF : F ∈ V.finitePart) {δ : 𝓞 P.K}
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ (γ : n → P.E s) (m : ℕ),
      V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧
      p.Coprime m ∧
      ∀ c : n, finiteImage id (m * (algebraMap P.K (P.E s) δ * γ c)) ∈ Ô (P.E s) := by
  -- Approximate `x` by a rational `γ` with `finiteImage γ - x` in the standard lattice, chosen so
  -- that the translate of `F` is unchanged.
  obtain ⟨γ, hγ, h_translate⟩ := exists_finiteImage_approx hF x
  have h_int : finiteImage γ ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal := by
    simpa only [sub_add_cancel] using add_mem (integralAfter.stdLattice_le hγ) hx
  have h_scaled : finiteImage (fun c ↦ algebraMap P.K (P.E s) δ * γ c) ∈
      integralAfter (1 : 𝓞 P.K) fun u ↦ ↑p ∈ u.asIdeal := fun c u hu ↦ by
    simpa [finiteImage, mul_left_comm, mul_assoc] using h_int c u hu
  obtain ⟨m, hm, h_clear⟩ := exists_coprime_mul_mem_of_mem_integralAfter h_scaled
  exact ⟨γ, m, h_translate, hm, fun c ↦ by simpa [finiteImage, mul_left_comm] using h_clear c⟩

end RationalTranslates

/-- There is a tight frame in the CM field `P.E s`, with all multiplicities one, whose length is
the square of a number `b` prime to `p`. It repeats `b` times each vector of a tight frame of
length `b`: that of the powers of `ζ` if `p` does not divide `q₁`, and otherwise that of a length
prime to `q₁`. -/
lemma exists_coprime_isTightFrame_sq (P : Parameters) (s p : ℕ) [Fact p.Prime] :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → P.E s), IsTightFrame w 1 (b * b) := by
  suffices h_frame : ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → P.E s), IsTightFrame v 1 b by
    obtain ⟨b, hb, I, _, v, hv⟩ := h_frame
    exact ⟨b, hb, Σ _ : I, Fin (b * 1), inferInstance, fun x ↦ v x.1,
      (hv.mul_left b).repeat_vectors⟩
  by_cases hp : p ∣ P.q₁ s
  · obtain ⟨len, I, _, v, hv, -, h_coprime, -⟩ := P.exists_isTightFrame_coprime s
    exact ⟨len, (h_coprime.coprime_dvd_right hp).symm, I, inferInstance, v, hv⟩
  · exact ⟨P.q₁ s, (Fact.out : p.Prime).coprime_iff_not_dvd.2 hp, Fin (P.q₁ s), inferInstance,
      fun i ↦ P.ζ s ^ i.val, isTightFrame_pow isPrimitiveRoot_zeta⟩

/-- Let `w` and `m δ γ` have finite images in `Ô (P.E s)`, where `δ` is an integer of the imaginary
quadratic field `P.K`. If `m * b` divides `k`, then multiplying by `k δ` sends the point
`-(cmPeriod / b) ∑ Φ τ γ * conj (Φ τ w)`, summed over the infinite places `τ`, into the lattice
`P.cmCurve.Λ`, which is `cmPeriod 𝓞_K`. -/
lemma mul_neg_sum_mul_conj_mem_cmCurve_lattice {P : Parameters} {s : ℕ} {δ : 𝓞 P.K} {m b k : ℕ}
    {γ w : P.E s} (hγ : finiteImage id (m * (algebraMap P.K (P.E s) δ * γ)) ∈ Ô (P.E s))
    (hw : finiteImage id w ∈ Ô (P.E s)) (hb : b ≠ 0) (h_dvd : m * b ∣ k) :
    (k * δ : ℂ) * -(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ γ * conj (Φ τ w)) ∈
      P.cmCurve.Λ := by
  obtain ⟨l, rfl⟩ := h_dvd
  -- The lattice `𝔞₀` is self-dual over `𝓞_K`, so `t = w† (m δ γ)` is an integer of `K`.
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (m * (algebraMap P.K (P.E s) δ * γ)) * conj (Φ τ w)
  have ht : t * P.cmPeriod ∈ P.cmCurve.Λ :=
    P.cmCurve.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hγ hw) cmPeriod_mem_cmCurve_lattice
  have h_eq : ((m * b * l : ℕ) * δ : ℂ) *
      -(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ γ * conj (Φ τ w)) =
        -(l • (t * P.cmPeriod)) := by
    simp [t, ← Finset.mul_sum, mul_assoc, field]
  simpa only [h_eq] using neg_mem (nsmul_mem ht l)

section VacuumExpansion
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ}

/-- A vector of `𝒮 V` is evaluated as its theta function, here at `finVec (x i)`. If
`∑ c i * V.vacElem (finVec (x i)) = M ≠ 0`, then `intVacuum V` is the sum of the `(M⁻¹ * intVacuum V
(finVec (x i))) • c i • V.vacElem`. -/
lemma intVacuum_eq_sum_smul_vacElem {V : Space (E P s) n ε} {Y : Type} [Fintype Y]
    {c : Y → ℂ} {x : Y → n → 𝔸f (P.E s)} {M : ℂ} (hM : M ≠ 0)
    (h_sum : ∑ i : Y, c i * V.vacElem (finVec (x i)) = M) :
    intVacuum V = ∑ i : Y, (M⁻¹ * intVacuum V (finVec (x i))) • c i • V.vacElem := by
  have h_term (i : Y) : (M⁻¹ * intVacuum V (finVec (x i))) • c i • V.vacElem =
      (M⁻¹ * (c i * V.vacElem (finVec (x i)))) • intVacuum V := by
    simp only [intVacuum, Space.smul_apply]
    module
  simp only [h_term, ← Finset.sum_smul, ← Finset.mul_sum, h_sum, inv_mul_cancel₀ hM, one_smul]

variable {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

omit [V.IsStd] in
/-- Let `V` be a hermitian space over `E = P.E s` with signs `ε`, and `F` a vector of its Weil model
`𝒮 V`. The operator `V.finHeisenbergOp x` takes the translate of `F` by `y` to a multiple of the
translate of `F` by `x + y`, and the scalar lies in the valuation ring `embValRing` of the embedding
`ιₚ` of `ℂ` in `ℂ_p`. -/
lemma exists_finHeisenbergOp_rho_eq_smul (x y : n → 𝔸f (P.E s)) (F : 𝒮 V) :
    ∃ c : embValRing, V.finHeisenbergOp x (V.ϱ (finVec y) F) = c • V.ϱ (finVec (x + y)) F := by
  let z : 𝔸f (P.E s) :=
    stdLattice.traceOneAdele * stdLattice.half * star x ⬝ᵥ x + stdLattice.half * star y ⬝ᵥ x
  refine ⟨⟨stdLattice.selfDualAddChar (P.E s) z, (norm_map_selfDualAddChar ιₚ z).le⟩, ?_⟩
  rw [finHeisenbergOp, stdLattice.semichar, _root_.smul_apply, rho_finVec_rho_finVec,
    smul_smul,
    ← AddChar.map_add_eq_mul, Subring.smul_def]

variable (V p) in
/-- An expansion of the integral vacuum of a standard space `V` (of rank `n`, with signs `ε` at the
infinite places) along a tight frame in `E = P.E s`. The frame `w` has length `b²` with `b` prime
to `p`. The integral vacuum is a combination, with `ιₚ`-integral coefficients `a j`, of the
translates of a vector `F` of the Weil model `𝒮 V` by the points `y j`. The vector `F` lies in the
finite part `V.finitePart`, spanned by the images of the vacuum under finite Heisenberg operators,
and the theta functions of its rational translates are products of translates of `θ` along the
frame. -/
structure IsVacuumExpansion (b : ℕ) {I : Type} [Fintype I] (w : I → P.E s) (F : 𝒮 V)
    {J : Type} [Fintype J] (y : J → n → 𝔸f (P.E s)) (a : J → embValRing) : Prop where
  /-- The number `b` is prime to `p`. -/
  coprime : p.Coprime b
  /-- The vectors `w i`, each taken once, are a tight frame of length `b²`. -/
  isTightFrame : IsTightFrame w 1 (b * b)
  /-- The vector `F` lies in the finite part of `𝒮 V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The vectors `b y j` are integral. -/
  nsmul_mem_stdLattice (j : J) : b • y j ∈ stdLattice (P.E s) n
  /-- The integral vacuum is the sum of the translates of `F` by `y j` with coefficients `a j`. -/
  intVacuum_eq_sum : intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F
  /-- For rational `γ` and complex `c`, the Taylor series of the theta function of the translate of
  `F` by `γ`, taken at `c (areaScale / cmPeriod) z` with `areaScale = √(2π / √d)` and `cmPeriod`
  the period `Ω₀` of `K = ℚ(√-d)`, is a product of twisted translates of the function `θ` of the
  curve `ℂ / Ω₀ 𝓞_K` along the forms `c u† z`, over the vectors `u` of
  `resolutionVectors w b`. -/
  jetSeries_eq_prod (γ : n → P.E s) (c : ℂ) :
    V.jetSeries (c * (P.areaScale / P.cmPeriod)) (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1
        (-(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))))
        P.cmCurve.θ)).subst (linearSeries (c • dagger (resolutionVectors w b i)))

open scoped Pointwise in
/-- Let `V` be a standard space, `b` a number prime to `p`, and `F` a vector of its Weil model on
which the theta functional `V.θ` takes the value `1`. Suppose that `entireTheta F`, the theta
function of `F` in Fock's coordinates divided by the Gaussian, is entire and fixed by the signed
translations by the lattice `b 𝔞₀ⁿ`. Then `intVacuum V` is `∑ a j • V.ϱ (finVec (y j)) F`, with
coefficients `a j` in `embValRing` (integral under `ιₚ`) and points `y j` with `b y j` in the
standard lattice `Ô E ^ n`. -/
lemma exists_intVacuum_eq_sum_of_isThetaFunction {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V}
    (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
      intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F := by
  have hbb_ne : b * b ≠ 0 := mul_self_ne_zero.2 (ne_zero_of_prime_coprime hb)
  -- Fourier inversion gives points `pt i` in `b⁻¹ 𝔞₀ⁿ`, periods `period j` and coefficients
  -- `coeff i`: each `coeff i • vacuum` is the sum over the periods of translates of `F` by `-pt i`,
  -- and `∑ coeff i • (translate of the vacuum by pt i)` is `M • F`, with `M` a power of `b * b`.
  obtain ⟨Y, Γ, _, _, pt, period, coeff, hpt, hperiod, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients (δ := (b : P.E s)) (by simp) hbb_ne (by simp)
      (by rwa [star_natCast])
  set M : ℂ := (b * b : ℕ) ^ card (InfinitePlace (P.E s) × n) with hM
  -- Apply the theta functional `V.θ` to `h_inversion`, then insert `h_average` in the vacuum.
  have h_values : ∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))) = M := by
    simpa only [map_sum, map_smul, theta_rho, hF_value, smul_eq_mul, mul_one]
      using congrArg V.θ h_inversion
  -- The values of the integral vacuum are integral and `M` is a power of `b`, prime to `p`.
  have h_coeff (i : Y) : ‖ιₚ (M⁻¹ * intVacuum V (finVec (finiteImage (pt i))))‖ ≤ 1 := by
    simpa [hM, hb.norm_natCast_eq_one] using norm_intVacuum_le_one
  let a (i : Y) : embValRing := ⟨M⁻¹ * intVacuum V (finVec (finiteImage (pt i))), h_coeff i⟩
  have h_vacuum : intVacuum V = ∑ i : Y, a i •
      ∑ j : Γ, V.finHeisenbergOp (finiteImage (period j))
        (V.ϱ (finVec (finiteImage (-pt i))) F) := by
    rw [intVacuum_eq_sum_smul_vacElem (pow_ne_zero _ (Nat.cast_ne_zero.2 hbb_ne)) h_values]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (h_average i)
  -- Each term of the inner sum is an integral multiple `r x` of a translate of `F`.
  choose r hr using fun x : Y × Γ ↦
    exists_finHeisenbergOp_rho_eq_smul (finiteImage (period x.2)) (finiteImage (-pt x.1)) F
  refine ⟨Y × Γ, inferInstance, fun x ↦ finiteImage (period x.2 - pt x.1), fun x ↦ a x.1 * r x,
    fun x ↦ ?_, ?_⟩
  · rw [← map_nsmul, ← mem_idealLattice, smul_sub, ← Nat.cast_smul_eq_nsmul (P.E s) b (pt x.1)]
    exact sub_mem (nsmul_mem (hperiod x.2) b) (hpt x.1)
  · simp only [h_vacuum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, sub_eq_add_neg, map_add]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hr (i, j)]

end VacuumExpansion

open scoped Pointwise in
/-- The integral vacuum `intVacuum V` of a standard space `V` has an expansion along a tight frame,
`IsVacuumExpansion p V b w F y a`. There are vectors `w i` in `𝔞₀` whose matrix
`(∑ τ(w i) conj σ(w i))` is `b²` times the identity, with `b` prime to `p`. There is a vector `F` in
the finite part of `𝒮 V`, and there are points `y j` with `b y j` integral. The integral vacuum is a
combination, with coefficients `a j` in `embValRing`, of the translates of `F` by the `y j`. -/
lemma exists_isVacuumExpansion {P : Parameters} {s : ℕ} {n : Type} (p : ℕ) [Fact p.Prime]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [V.IsStd] [PadicPlace p] :
    ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V)
      (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      IsVacuumExpansion p V b w F y a := by
  obtain ⟨b, hb, I, _, w, hw⟩ : ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (w : I → P.E s), IsTightFrame w 1 (b * b) :=
    exists_coprime_isTightFrame_sq P s p
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / (b * b : ℕ) * (b * b : ℕ) * √P.d / 2 := by
    simp [area_eq_of_eq_scaledIdeal latticeModule_cmCurve, hb_ne]
  have hb_norm : (b : 𝓞 P.K) * conj ((b : 𝓞 P.K) : ℂ) = (b * b : ℕ) := by simp
  -- All factors of `F` are `θ`, the monomial with exponents `(1, 0, 0)`.
  obtain ⟨F, hF, hF_theta⟩ : ∃ F : 𝒮 V,
      IsResolutionProduct V P.cmCurve (P.cmPeriod / conj ((b : 𝓞 P.K) : ℂ)) w 1
        (fun _ : I × n ↦ P.cmCurve.monomialSection (1, 0, 0)) F ∧
      IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F) := by
    obtain ⟨F, hF, -, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V b
      (mul_ne_zero hb_ne hb_ne) hb_norm hw (fun _ ↦ (1, 0, 0)) (by simp)
      cmPeriod_mem_cmCurve_lattice h_area
    exact ⟨F, hF, by simpa using h_periods⟩
  have hF_value : V.θ F = 1 := by
    simpa [monomialSection, resolutionShift] using hF.theta_translate 0
  obtain ⟨J, _, y, a, hy, h_vacuum⟩ :
      ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
        (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
        intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F :=
    exists_intVacuum_eq_sum_of_isThetaFunction hb hF_value hF_theta
  refine ⟨b, I, inferInstance, w, F, J, inferInstance, y, a,
    { coprime := hb, isTightFrame := hw, mem_finitePart := hF.mem_finitePart,
      nsmul_mem_stdLattice := hy, intVacuum_eq_sum := h_vacuum,
      jetSeries_eq_prod := fun γ c ↦ ?_ }⟩
  -- `F` is a product along the frame; it remains to match the linear forms and the shifts.
  refine (hF.jetSeries_translate γ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  have h_form : resolutionFormCoeff (P.cmPeriod / conj ((b : 𝓞 P.K) : ℂ) / P.areaScale *
      (c * (P.areaScale / P.cmPeriod))) w i = c • dagger (resolutionVectors w b i) := by
    ext x
    by_cases hx : x.2 = i.2 <;> simp [resolutionFormCoeff, dagger_resolutionVectors, hx, field]
  rw [h_form]
  simp [monomialSection, resolutionShift]

variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

variable (V) in
/-- Let `V` be a space of rank `n` over `E = P.E s` with signs `ε`, and `μ` a family of linear
forms. These are the vectors `g` of its Weil model `𝒮 V` such that the Taylor series of the theta
function of `g` at `c z`, read in `ℂ_p`, is `Θ` times an integral series in the parameters of the
curve `P.cmCurve`, which is `ℂ / cmPeriod 𝓞_K`, at the forms `μ` (an element of
`multiSeriesRing μ`). -/
def thetaMultiples {J : Type} [Fintype J] (μ : J → InfinitePlace (P.E s) × n → ℂ_[p]) (c : ℂ)
    (Θ : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p]) : Submodule embValRing (𝒮 V) where
  carrier := {g : 𝒮 V | ∃ H ∈ P.cmCurve.multiSeriesRing μ, (V.jetSeries c g).map ιₚ = Θ * H}
  zero_mem' := ⟨0, zero_mem (P.cmCurve.multiSeriesRing μ), by simp⟩
  add_mem' := by
    rintro g g' ⟨H, hH, hg⟩ ⟨H', hH', hg'⟩
    exact ⟨H + H', add_mem hH hH', by rw [map_add, map_add, hg, hg', mul_add]⟩
  smul_mem' := by
    rintro a g ⟨H, hH, hg⟩
    refine ⟨ιₚ a • H, P.cmCurve.smul_mem_multiSeriesRing a.2 hH, ?_⟩
    rw [mul_smul_comm, ← hg]
    change MvPowerSeries.map ιₚ (V.jetSeries c ((a : ℂ) • g)) =
      ιₚ a • MvPowerSeries.map ιₚ (V.jetSeries c g)
    simp [MvPowerSeries.smul_eq_C_mul]

/-- For `k ≠ 0` the form `c̄ (w i / b)† z`, read in `ℂ_p`, is `k c̄` times the form
`(w i / (b k))† z`. -/
lemma map_linearSeries_smul_dagger_resolutionVectors {I : Type} (w : I → P.E s) (b : ℕ) {k : ℕ}
    (hk : k ≠ 0) (c : ℂ) (i : I × n) :
    (linearSeries (conj c • dagger (resolutionVectors w b i))).map ιₚ =
      linearSeries (ιₚ (conj (k * c)) • daggerForms (resolutionVectors w (b * k)) i) := by
  have h_coeff (z : InfinitePlace (P.E s) × n) :
    ιₚ ((conj c • dagger (resolutionVectors w b i)) z) =
      (ιₚ (conj (k * c)) • daggerForms (resolutionVectors w (b * k)) i) z := by
    by_cases hz : z.2 = i.2 <;> simp [daggerForms, dagger_resolutionVectors, hz, field]
  simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
    MvPowerSeries.map_X, h_coeff]

omit [V.IsStd] in
/-- Let `δ ≠ 0` have norm `N`. Suppose the theta function of `g` at `c z` is a product of the
translates `twistedTranslate 1 (t i)` of `θ` along the forms `δ̄ u† z`. Here `u` runs over the
vectors `resolutionVectors w b i`, which for `i = (i', c')` have `w i' / b` in coordinate `c'` and
`0` elsewhere. If `k ≠ 0` and `k δ` takes the `t i` to periods, then `g` lies in `thetaMultiples`:
this product, read in `ℂ_p`, is `θ_u ^ N` times an integral series. Here `θ_u` is the product of the
`θ(u† z) ^ k²` over `u` in `resolutionVectors w (b k)`. -/
lemma mem_thetaMultiples_of_jetSeries_eq_prod {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {I : Type} [Fintype I] {w : I → P.E s} {b k : ℕ} (hk : k ≠ 0)
    {t : I × n → ℂ} (ht : ∀ i : I × n, (k * δ : ℂ) * t i ∈ P.cmCurve.Λ) {c : ℂ} {g : 𝒮 V}
    (hg : V.jetSeries c g =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (conj (δ : ℂ) • dagger (resolutionVectors w b i)))) :
    g ∈ thetaMultiples V (daggerForms (resolutionVectors w (b * k))) c
      (P.cmCurve.thetaProd (daggerForms (resolutionVectors w (b * k))) (fun _ : I × n ↦ k * k) ^
        N) := by
  set μ : I × n → InfinitePlace (P.E s) × n → ℂ_[p] := daggerForms (resolutionVectors w (b * k))
  have h_norm : (k * δ : ℂ) * conj (k * δ : ℂ) = (k * k * N : ℕ) := by
    simp [← hN, mul_mul_mul_comm]
  obtain ⟨H, hH, h_prod⟩ : ∃ H ∈ P.cmCurve.multiSeriesRing μ,
      ∏ i : I × n, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (ιₚ (conj (k * δ : ℂ)) • μ i)) =
        P.cmCurve.thetaProd μ (fun _ ↦ k * k * N) * H :=
    P.cmCurve.exists_prod_twistedTranslate_eq_thetaProd_mul μ ⟨k * δ, by simp⟩ (by simp [hk, hδ_ne])
      h_norm ht
  have h_power : P.cmCurve.thetaProd μ (fun _ ↦ k * k) ^ N =
      P.cmCurve.thetaProd μ fun _ ↦ k * k * N := by simp [thetaProd, ← Finset.prod_pow, pow_mul]
  refine ⟨H, hH, ?_⟩
  rw [hg, h_power, ← h_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.map_subst (hasSubst_linearSeries _),
    map_linearSeries_smul_dagger_resolutionVectors w b hk]

/-- Let `f` be standard data of level `δ ≠ 0` on a standard space `V`, that is, an integral
combination of images of the integral vacuum under the finite Heisenberg operators of points that
`δ` makes integral above `p`, and let `N = δ δ̄`. There are vectors `u j` with multiplicities `m j`
forming a resolution of the identity (`IsResolution u m`), with each `finiteImage (u j)` integral at
the places above `p`. For these, the Taylor series of the theta function of `f` at
`δ̄ (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is `(∏ θ(u_j† z) ^ m j) ^ N` times an
integral series in the parameters of the curve at the forms `u_j† z`. -/
lemma exists_jetSeries_map_eq_thetaProd_pow_mul {δ : 𝓞 P.K} {N : ℕ} (hδ_ne : δ ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 P.K) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
        (V.jetSeries (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) f).map ιₚ =
          P.cmCurve.thetaProd (daggerForms u) m ^ N * H := by
  obtain ⟨b, I, _, w, F, J, _, y, a, h_exp⟩ :
      ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V) (J : Type) (_ : Fintype J)
        (y : J → n → 𝔸f (P.E s)) (a : J → embValRing), IsVacuumExpansion p V b w F y a :=
    exists_isVacuumExpansion p V
  have hb : p.Coprime b := h_exp.coprime
  have hw_int : ∀ i : I, finiteImage w i ∈ Ô (P.E s) := h_exp.isTightFrame.finiteImage_mem
  -- `M k` consists of the vectors for which the claim holds with the resolution `w / (b k)`.
  let μ (k : ℕ) : I × n → InfinitePlace (P.E s) × n → ℂ_[p] :=
    daggerForms (resolutionVectors w (b * k))
  let M (k : ℕ) : Submodule embValRing (𝒮 V) := thetaMultiples V (μ k)
    (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) (P.cmCurve.thetaProd (μ k) (fun _ ↦ k * k) ^ N)
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  -- A translate of `F` by a point `x` with `δ x` integral above `p` is the translate by a rational
  -- `γ` with `m δ γ` in the lattice, so its series is a product of translates of `θ` by points
  -- that `m b δ` takes to periods. It lies in `M k` for the nonzero multiples `k` of `m b`.
  have h_translate (x : n → 𝔸f (P.E s)) (hx : x ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal) :
      ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → V.ϱ (finVec x) F ∈ M k := by
    obtain ⟨γ, m, h_eq, hm, hγ⟩ : ∃ (γ : n → P.E s) (m : ℕ),
        V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧ p.Coprime m ∧
        ∀ c : n, finiteImage id (m * (algebraMap P.K (P.E s) δ * γ c)) ∈ Ô (P.E s) :=
      exists_rho_finiteImage_eq_and_coprime_mul_mem h_exp.mem_finitePart hx
    refine ⟨m * b, hm.mul_right hb, fun k hk h_dvd ↦ ?_⟩
    rw [← h_eq]
    exact mem_thetaMultiples_of_jetSeries_eq_prod hδ_ne hN hk
      (fun i ↦ mul_neg_sum_mul_conj_mem_cmCurve_lattice (hγ i.2) (hw_int i.1) hb_ne h_dvd)
      (h_exp.jetSeries_eq_prod γ (conj δ))
  obtain ⟨m, hm, hf_mem⟩ : ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → f ∈ M k := by
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      -- A generator is a combination of the translates of `F` by the `x + y j`, and the `y j` are
      -- integral above `p`. Take the product over `j` of the numbers given by `h_translate`.
      choose m hm h_mem using fun j : J ↦ h_translate (x + y j)
        (add_mem hx (mem_integralAfter_of_nsmul_mem hb (h_exp.nsmul_mem_stdLattice j)))
      refine ⟨∏ j : J, m j, .prod_right fun j _ ↦ hm j, fun k hk h_dvd ↦ ?_⟩
      rw [h_exp.intVacuum_eq_sum, map_sum]
      refine sum_mem fun j _ ↦ ?_
      obtain ⟨c, hc⟩ : ∃ c : embValRing,
          V.finHeisenbergOp x (V.ϱ (finVec (y j)) F) = c • V.ϱ (finVec (x + y j)) F :=
        exists_finHeisenbergOp_rho_eq_smul x (y j) F
      rw [(V.finHeisenbergOp x).map_smul_of_tower, hc]
      exact (M k).smul_mem (a j) <| (M k).smul_mem c <|
        h_mem j k hk ((Finset.dvd_prod_of_mem m (Finset.mem_univ j)).trans h_dvd)
    | zero => exact ⟨1, by simp, fun k _ _ ↦ zero_mem (M k)⟩
    | add g g' _ _ hg hg' =>
      rcases hg, hg' with ⟨⟨m, hm, hg⟩, ⟨m', hm', hg'⟩⟩
      exact ⟨m * m', hm.mul_right hm', fun k hk h_dvd ↦ add_mem
        (hg k hk (dvd_of_mul_right_dvd h_dvd)) (hg' k hk (dvd_of_mul_left_dvd h_dvd))⟩
    | smul c g _ hg =>
      exact hg.imp fun m ⟨hm, hg⟩ ↦ ⟨hm, fun k hk h_dvd ↦ (M k).smul_mem c (hg k hk h_dvd)⟩
  have hm_ne : m ≠ 0 := ne_zero_of_prime_coprime hm
  -- Membership of `f` in `M m` is the asserted factorization for the resolution `w / (b m)`.
  exact ⟨I × n, inferInstance, resolutionVectors w (b * m), fun _ ↦ m * m,
    h_exp.isTightFrame.isResolution hb_ne hm_ne,
    finiteImage_resolutionVectors_mem hw_int (hb.mul_right hm), hf_mem m hm_ne dvd_rfl⟩

end Parameters

end New

end GrhPort0

-- New.Derivatives.Vacuum.Divisibility
section GrhPort1

/-!
# Integrality and divisibility of the derivatives of standard data

This file bounds the valuations of the derivatives of the Taylor series of standard data along
homogeneous integral polynomials.

* Standard data of level `δ` at `p` (`standardData`): the span over the `p`-integral complex numbers
  (`embValRing`) of the translates of the integral vacuum by the points `x` for which `δ * x` is
  integral above `p`.
* `V.jetSeries a f`: the Taylor series at `0` of the theta function of `f`, with the variables
  scaled by `a`; the scale `P.jetScale s` is `periodFactor * areaScale / cmPeriod`.
* `jet R Q F`: the derivative `Q(∂) F` at `0`.
* The normal form (`HasNormalForm`): after scaling the variables by `ϖ`, an integral series times
  the exponential of a multiple of the coupling series of the pairs of partner places.
* `ιₚ`: the embedding of `ℂ` into `ℂ_[p]` that comes with `PadicPlace p`.

## Main definitions and results

* `New.Parameters.norm_jet_jetSeries_le_pow`: a lower bound for the valuations of the derivatives of
  the Taylor series of standard data along homogeneous integral polynomials.
* `New.Parameters.exists_hasNormalForm_jetSeries`: at a non-split prime the Taylor series of
  standard data of level one has the normal form.
* `New.Parameters.norm_jet_minorProd_jetSeries_le`: so its derivatives along products of minors have
  the predicted divisibility up to a loss of `card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ
  N) 1))`, where `N = card n'`.
* `New.Parameters.norm_schurJet_jetSeries_le_of_charges`: the bound with removed columns and charges
  for the derivatives along the entries of the Schur matrices.
-/

/-!
## Integrality of the derivatives of standard data at all primes

The theta function of standard data of level `δ`, taken at `conj δ * (areaScale / cmPeriod) * z`, is
a power of the product of copies of `θ` along a resolution of the identity times an integral series
in copies of the parameter.
-/

section JetIntegrality

open NumberField ComplexConjugate

namespace New.Parameters

/-- **Integrality of the derivatives.** Let `E = P.E s` be the cyclotomic extension at level `s` of
`K = P.K = ℚ(√-d)`, and `V` a hermitian space over `E` with all signs `+1` and the identity matrix
as adelic point (`IsStd`). Standard data of level `δ ≠ 0` at `p` (`standardData`) are the
combinations, with coefficients in the ring `embValRing` of complex numbers that are integral in
`ℂ_[p]`, of the translates of the integral vacuum in `𝒮 V` by the adelic points `x` such that
`δ * x` is integral above `p`. Let `f` be such data and let `F` be the Taylor series at `0` of the
theta function of `f` at `conj δ * d * jetScale * z`. For a polynomial `Q` with coefficients in
`embValRing`, in variables indexed by (infinite place of `E`, coordinate), the derivative `Q(∂) F`
at `0` (`jet`) has norm at most one in `ℂ_[p]`. -/
lemma norm_jet_jetSeries_le_one {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ)
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype)
      (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f))‖ ≤ 1 := by
  -- The theta function at `conj δ * (areaScale / cmPeriod) * z` is a power of the product of copies
  -- of `θ` along a resolution `u` times an integral series `H` in the parameters. Scaling `z` by
  -- `a = d * periodFactor` turns the forms `u† z` into `d` times integral forms `ν`. The exponent
  -- is `N = δ δ̄`, the degree of multiplication by `δ` on the curve.
  obtain ⟨N, -, h_area_mul⟩ := exists_isIsogeny_of_mul_mem_lattice
    (P.cmCurve.mul_mem_of_quadInt (a := δ) ⟨δ, rfl⟩)
  have hN : δ * conj (δ : ℂ) = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos _).ne') h_area_mul
  obtain ⟨J, _, u, m, -, hu, H, hH, h_series⟩ := exists_jetSeries_map_eq_thetaProd_pow_mul hδ hN hf
  let a : ℂ := P.d * P.periodFactor s
  let ν : J → InfinitePlace (P.E s) × n → ℂ_[p] := ιₚ (P.periodFactor s) • daggerForms u
  let H' : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p] := H.rescale fun _ ↦ ιₚ a
  have hν (j : J) (x : InfinitePlace (P.E s) × n) : ‖ν j x‖ ≤ 1 :=
    norm_periodFactor_mul_daggerForms_le_one (hu j) x
  have h_forms : ιₚ a • daggerForms u = (P.d : ℂ_[p]) • ν := by rw [map_mul, map_natCast, mul_smul]
  have hH' : H' ∈ P.cmCurve.multiSeriesRing ((P.d : ℂ_[p]) • ν) := by
    simpa only [h_forms] using P.cmCurve.rescale_mem_multiSeriesRing (ιₚ a) hH
  have h_scale : star (δ : ℂ) * P.d * P.jetScale s =
      a * (conj (δ : ℂ) * (P.areaScale / P.cmPeriod)) := by
    simp only [a, jetScale, starRingEnd_apply]
    ring
  have h_scaled : (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ =
      P.cmCurve.thetaProd ((P.d : ℂ_[p]) • ν) m ^ N * H' :=
    calc _ = (P.cmCurve.thetaProd (daggerForms u) m ^ N * H).rescale fun _ ↦ ιₚ a := by
          rw [h_scale, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
      _ = _ := by rw [map_mul, map_pow, CMLattice.rescale_thetaProd, h_forms]
  rw [map_jet, h_scaled, MvPolynomial.map_map]
  exact P.cmCurve.norm_jet_thetaProd_pow_mul_le_one hν m N hH' (fun x : embValRing ↦ x.property) Q

/-- **Integrality at all primes.** Let `V` be a standard hermitian space over `E = P.E s`, and let
`f` be standard data of level `δ ≠ 0` at `p` on it (`standardData V δ`): a `p`-integral combination
of the translates of the integral vacuum by the points that `δ` makes integral above `p`. Let
`jetScale = periodFactor * √(2π / √d) / Ω₀`, where `P.K = ℚ(√-d)`, `Ω₀ 𝓞_K` is the lattice of its CM
curve and `periodFactor` is a normalising constant attached to `E`. Let `Q` be a homogeneous
polynomial of degree `l` with `p`-integral coefficients (in `embValRing`). Then the derivative
`Q(∂)` at `0` (`jet`) of the Taylor series (`jetSeries`) of the theta function of `f` at
`c * jetScale * z` has valuation in `ℂ_[p]` at least `l` times that of `c / (conj δ * d)`. -/
theorem norm_jet_jetSeries_le_pow {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : 𝓞 P.K} (hδ : δ ≠ 0) {f : 𝒮 V} (hf : f ∈ standardData V δ) (c : ℂ)
    {Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing} {l : ℕ} (hQ : Q.IsHomogeneous l) :
    ‖ιₚ (jet ℂ (Q.map embValRing.subtype) (V.jetSeries (c * P.jetScale s) f))‖ ≤
      ‖ιₚ (c / (star (δ : ℂ) * P.d))‖ ^ l := by
  -- Scaling the variables by `c / (conj δ * d)` multiplies the derivative by the `l`-th power.
  have h_ne : star (δ : ℂ) * P.d ≠ 0 := mul_ne_zero (star_ne_zero.2 (mod_cast hδ)) (NeZero.ne _)
  have h_scale : c * P.jetScale s =
      c / (star (δ : ℂ) * P.d) * (star (δ : ℂ) * P.d * P.jetScale s) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h_ne]
  rw [h_scale, V.jetSeries_mul_eq_rescale, jet_rescale (hQ.map _), map_mul, map_pow, norm_mul,
    norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_jet_jetSeries_le_one hδ hf Q)

end New.Parameters

end JetIntegrality

/-!
## The normal form and the divisibility of standard data

At a non-split prime, which is automatically prime to `q₁`, the Taylor series of standard data of
level one is a product of copies of `θ` along a resolution of the identity that is integral above
the prime, times an integral series, so it has the normal form. Scaling by an integral number keeps
the normal form, and the count of the divisibility of series in normal form applies to it.
-/

section StandardDataNormalForm

open NumberField ComplexConjugate Finset Fintype

namespace New.Parameters
variable {P : Parameters} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

/-- Let `α = P.α s` be the finite idele of `E = P.E s` that makes the integral adeles self-dual in
the construction of the Weil representation; the product of `α` and the integer `P.q₁ s` is integral
at every place. Let `p` be a prime that does not divide `P.q₁ s`, and `y` a vector over `E`. If all
coordinates of the adelic vector `finiteImage y = α⁻¹ y` are integral at the places above `p`, then
so are all coordinates of `y`. -/
lemma isIntegralAbove_of_finiteImage_mem (hp_not_dvd : ¬p ∣ P.q₁ s) {y : n → P.E s}
    (hy : finiteImage y ∈ integralAfter (1 : 𝓞 P.K) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (i : n) : IsIntegralAbove p (y i) := by
  intro w hw
  have h_unit : Valued.v (P.q₁ s : LocField w) = 1 := by
    simpa using v_algebraMap_eq_one (w.2.notMem_of_isCoprime_of_mem
      ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hp_not_dvd).cast hw)
  have hα : Valued.v ((P.α s).1 w) ≤ 1 := by
    have h_int : Valued.v ((P.q₁ s : LocField w) * (P.α s).1 w) ≤ 1 := mem_Ô.1 q₁_mul_alpha_mem w
    rwa [map_mul, h_unit, one_mul] at h_int
  have h_global : algebraMap (P.E s) (𝔸f (P.E s)) (y i) = (P.α s).1 * finiteImage y i := by
    simp [finiteImage, WeilData.α]
  calc w.valuation (P.E s) (y i) = Valued.v ((P.α s).1 w) * Valued.v (finiteImage y i w) := by
        simpa using congrArg (fun x : 𝔸f (P.E s) ↦ Valued.v (x w)) h_global
    _ ≤ 1 := mul_le_one' hα (by simpa using hy i w hw)

/-- **Normal form at a non-split prime.** Let `V` be a standard hermitian space over the cyclotomic
extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic point is the identity
matrix), and let `p` be non-split: the character `chiK` of `ℚ(√-d)` is not `1` at `p`. Let `f` be
standard data of level one, a `p`-integral combination of the translates of the integral vacuum by
points integral above `p`, and let `c` be `p`-integral. With
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant), let `F` be the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, in the variables `z_(τ,i)` (place, coordinate). Then `F` has the normal form
(`HasNormalForm`) `F(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑_e ∑_j l e j * Γ_e ^ p ^ j)`: the series `W`
has coefficients in the valuation ring `valRingCp p` of `ℂ_[p]`, as are all `l e j`. Here `e` runs
over `partnerExponents P.d p` (`e` odd, or any `e` if `p = d`), the coupling `Γ_e` is the sum of all
`z_(τ,i) ^ p ^ e * z_(τ',i)` with `τ' = P.partner s p e τ` the place `τ` moved by the class of
`-p ^ e`, and `ϖ` has valuation `varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and
`1 / (2 p - 2)` if `p = d`. -/
theorem exists_hasNormalForm_jetSeries [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : chiK P.d p ≠ 1) {f : 𝒮 V}
    (hf : f ∈ standardData V 1) {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
        ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by
  -- A resolution writes the series as a theta product times an integral series; such series have
  -- the normal form, and scaling by a `p`-integral number keeps it.
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (P.chiK_eq_one_of_dvd Fact.out h_dvd)
  obtain ⟨ϖ, l, hϖ, -, h_normalForm_thetaProd⟩ := P.exists_hasNormalForm s hp_nonsplit
  obtain ⟨J, _, u, m, h_resolution, hu, H, hH, h_theta⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul (N := 1) one_ne_zero (by simp) hf
  have h_integral (j : J) : ∀ i : n, IsIntegralAbove p (u j i) :=
    isIntegralAbove_of_finiteImage_mem hp_not_dvd (hu j)
  have h_series : (V.jetSeries (P.areaScale / P.cmPeriod) f).map ιₚ =
      P.cmCurve.thetaProd (daggerForms u) m * H := by simpa using h_theta
  have h_scale : ‖ιₚ (c * P.periodFactor s)‖ ≤ 1 := by
    rwa [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
  have h_factor : c * P.jetScale s = c * P.periodFactor s * (P.areaScale / P.cmPeriod) := by
    rw [jetScale, mul_assoc, mul_div_assoc]
  rw [h_factor, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
  exact ⟨ϖ, _, hϖ,
    (h_normalForm_thetaProd u m h_resolution h_integral H hH).rescale ⟨_, h_scale⟩⟩

variable [Fintype n] [DecidableEq n] [PadicPlace p] {n' : Type} [Fintype n'] [DecidableEq n']
  {κ : P.Φ s → ℕ → ℕ}

/-- **Divisibility at non-split primes.** Let `f` be standard data of level one on the space of
`n' × n` matrices (`hom` of the spaces `stdSpace`, whose forms are sums of norms of coordinates).
Let `c` be `p`-integral and `F` the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, where `jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period,
`periodFactor` a normalising constant); its variable `(τ, b, a)` is the entry `(b, a)` of the matrix
`z_τ`. Let `κ τ h` be the number of columns of height `h` of a diagram at the place `τ`, let `i'` be
standard fillings of these diagrams by elements of `n'` (`WeylIndex`) and `y τ` integral matrices
with rows indexed by `n`. For a column of height `h < N = card n'`, take the minor of `z_τ y_τ` on
the rows that `i'` puts into the column and on the first `h` columns of `y_τ`; `minorProd i' y` is
the product of these minors. The derivative of `F` along it has valuation at least `D` less
`f₀ * N ^ 3 * (1 + log_p max (B, 1))`, where `f₀` is the number of infinite places and
`B = boxes κ N` the number of boxes in columns of height below `N`. Here `D = predictedDivisibility`
is `v ∑_e ∑_τ ((a_τ / p ^ e - a_τ' - a'_τ')⁺ + (l_τ / p ^ e - l_τ')⁺ - a'_τ / p ^ e)`: among the
heights below `N`, `a_τ` counts the columns of height one at `τ`, `a'_τ` the others and `l_τ` their
boxes; `τ'` is the place `-p ^ e τ`, `v = piPrimeValuation P.d p`, and `e` runs over the odd numbers
(all `e ≥ 1` if `p = d`). If `p = d`, half of `∑_τ (min (a_τ, a_τ' + a'_τ') + a'_τ + min (l_τ,
l_τ'))`, with `e = 0`, is subtracted from it. -/
theorem norm_jet_minorProd_jetSeries_le
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ} (hp_nonsplit : chiK P.d p ≠ 1)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p]))
        ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
          (c * P.jetScale s) f).map ιₚ)‖ ≤
      p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ) := by
  obtain ⟨ϖ, l, hϖ, h_form⟩ := exists_hasNormalForm_jetSeries hp_nonsplit hf hc
  exact P.norm_jet_minorProd_le_of_hasNormalForm s hp_nonsplit hϖ h_form i' y

/-- **Divisibility of Schur entries at a non-split prime `p`.** Let `f` be standard data of level
one on the space `Hom(stdSpace n, stdSpace n')` of `n' × n` matrices, and `c` a `p`-integral number.
Let `F` be the Taylor series of the theta function of `f` at `c * jetScale * z`, where
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant); its variable `(τ, b, a)` is the entry `(b, a)` of the matrix `z_τ`. The Schur matrix of
the diagrams `κ` is the matrix of the map of Weyl modules of shape `κ` that the family `z` induces,
in the bases of chosen standard fillings; `schurJet κ F i' i` is the derivative at `0` of `F` along
the polynomial at its entry `(i', i)`. Let `κ` fit the ranks.

Remove the columns of height one at the places of `erasedPlaces`, and give charges
`p ^ chargeExp τ h b` (place, height, row) such that, for each `e` in `partnerExponents P.d p` with
partner `τ' = -p ^ e τ` of `τ`, each row `b` and each height `h`: if `τ ∈ erasedPlaces`, or `h = 1`
and `τ' ∈ erasedPlaces`, then `chargeExp τ 1 b` or `chargeExp τ' h b` is nonzero
(`IsChargeExponent`). Let `N = card n'` and `B` the number of boxes of `κ` in columns of height
below `N`. Then the sum `fillingCharge chargeExp i'` of the exponents over the boxes of the filling
`i'`, plus the valuation of the derivative, is at least the predicted divisibility of the remaining
diagrams, plus the gain `gammaPrime P.d p` for each removed box among these `B`, less
`f₀ * N ^ 3 * (1 + log_p max (B, 1))`, where `f₀` is the number of infinite places. -/
theorem norm_schurJet_jetSeries_le_of_charges
    {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : ℂ}
    (hp_nonsplit : chiK P.d p ≠ 1) (hκ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) (hc : ‖ιₚ c‖ ≤ 1)
    (erasedPlaces : Finset (P.Φ s)) (chargeExp : P.Φ s → ℕ → n' → ℕ)
    (h_charge : ∀ e ∈ partnerExponents P.d p,
      IsChargeExponent (P.partner s p e) erasedPlaces chargeExp)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
        (c * P.jetScale s) f) i' i)‖ ≤
      p ^ (fillingCharge chargeExp i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ erasedPlaces) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ erasedPlaces) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by
  -- Bound the Schur entry by a derivative along a product of minors, then use the normal form.
  obtain ⟨ϖ, l, hϖ, h_form⟩ := exists_hasNormalForm_jetSeries hp_nonsplit hf hc
  set F : MvPowerSeries (P.Φ s × n' × n) ℂ :=
    ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries (c * P.jetScale s) f
  obtain ⟨y, h_le_minorProd⟩ :=
    exists_norm_schurJet_le_norm_jet_minorProd hκ (F.map ιₚ) i' i
  rw [show ιₚ (schurJet κ F i' i) = schurJet κ (F.map ιₚ) i' i by
    simp [schurJet, map_jet, map_schur hκ]]
  exact h_le_minorProd.trans (P.norm_jet_minorProd_le_of_charges s hp_nonsplit hϖ h_form
    erasedPlaces chargeExp (fun e he τ h b _ _ ↦ h_charge e he τ h b) i' y)

end New.Parameters

end StandardDataNormalForm

end GrhPort1

-- New.UpperBound.Kernels.ThetaLiftGauge
section GrhPort2

/-!
# p-adic gauge bounds for one theta lift and data from functions modulo an ideal

This file derives `p`-adic bounds for one theta lift between the definite spaces with index types
`n` and `n'` from bounds on jets. A function `Ψ` on `n' × n` matrices modulo a modulus `𝔪`, put at
the places dividing `𝔪` with the integral vacuum elsewhere, gives a datum. If the values of `Ψ` are
integral away from `q`, an integer multiple of this datum is a standard datum at the primes not
dividing `q`.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.Parameters.omega_mem_raises_of_schurJet_le`: a standard datum translated by `(1, x * d * y)`,
  with `d` diagonal at the places above `p` that define the gauge and `x`, `y` integral above `p`,
  raises gauges by at most `max B 0` for any bound `B` on the weighted entries of the jet matrices.
* `New.Parameters.mem_raises_of_standardData`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
* `New.Parameters.smul_vacuumDatum_mem_standardData`: if `q * N` lies in `𝔪` and the values of `Ψ`
  are integral away from `q`, an explicit integer multiple of the datum is a standard datum at every
  prime `l` prime to `q`.
* `New.Parameters.isVacuumCombination_vacuumDatum`: the datum is a combination of translates of the
  scaled vacuum by finite adelic vectors, with coefficients of controlled size.

Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`; its jet
  matrix is `schurJet κ (jetSeries _ c f)`, with derivatives scaled by `c`.
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.
* `New.Seesaw.IsAdmissibleCombination`: a finite linear combination with conditions on the support,
  the denominators and the size of the conjugates of its coefficients.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Kernels.JetConjugatesAndBounds` for related work.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

section OneLift

open New G Matrix Function Kernel Fintype NeZero Parameters IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

section Raises

variable {c : ℝ} {K : Subgroup (Gf (P.E s) n)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {S : Type*} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

/-- The `p`-adic gauge `New.weylGauge` is ultrametric in the vector. -/
lemma New.weylGauge_add_le_max (g : Gf (P.E s) n) (ξ η : WeylIndex n κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by
  have h_add : ιₚ ∘ (ξ + η) = ιₚ ∘ ξ + ιₚ ∘ η := funext fun i ↦ map_add ιₚ (ξ i) (η i)
  simpa only [weylGauge, h_add, mulVec_add] using norm_add_le_max _ _

/-- The data `Φ` whose kernel multiplies the `p`-adic gauge by at most `c`: for all `g`, `h` and
`ξ`, the gauge at `h * d'` of `jetMap (ω (g, h) Φ) ξ` is at most `max c 0` times the gauge at
`g * d` of `ξ`. The factor is `max c 0` so that `0` is a member for every real `c`; sums stay inside
because the gauge is ultrametric. -/
def New.Kernel.raises (d : Gf (E P s) n) (d' : Gf (E P s) n') (c : ℝ) : AddSubmonoid S where
  carrier :=
    {Φ : S | ∀ (g : Gf (P.E s) n) (h : Gf (P.E s) n') (ξ : WeylIndex n κ → ℂ),
      weylGauge κ ea (h * d') (k.jetMap (k.ω (g, h) Φ) ξ) ≤ max c 0 * weylGauge κ e (g * d) ξ}
  add_mem' hΦ hΨ g h ξ := by
    simp only [map_add, LinearMap.add_apply]
    exact (weylGauge_add_le_max _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))
  zero_mem' := by simp [weylGauge, mul_nonneg]

/-- Let `k` be a theta kernel with data in `S`: the pairs of finite adelic points of rank `n`, `n'`
over the CM field `P.E s` act on `S` by `k.ω`, and `k.jetMap` sends a datum to a linear map from
vectors of weight `(κ, e)` in rank `n` to vectors of weight `(κ, ea)` in rank `n'`. Thus
`Φ ∈ k.raises d d' B` says that for all points `g`, `h` and vectors `ξ` the gauge at `h * d'` of
`jetMap (ω (g, h) Φ) ξ` is at most `max B 0` times the gauge at `g * d` of `ξ`. If this holds and
`‖ιₚ z‖ * B ≤ B'` for a complex number `z`, then it holds for `z • Φ` with `B'` in place of `B`. -/
lemma New.Kernel.smul_mem_raises {B : ℝ} {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B' : ℝ} {Φ : S} {d : Gf (P.E s) n} {d' : Gf (P.E s) n'} {z : ℂ}
    (hΦ : Φ ∈ k.raises (p := p) d d' B) (hz : ‖(ιₚ z : ℂ_[p])‖ * B ≤ B') :
    z • Φ ∈ k.raises (p := p) d d' B' := by
  intro g g' ξ
  have h_nonneg : 0 ≤ weylGauge κ e (g * d) ξ := by simp [weylGauge]
  -- The kernel is linear in `Φ`, and `z` scales the gauge by `‖ιₚ z‖`.
  calc
    _ = ‖ιₚ z‖ * weylGauge κ ea (g' * d') (k.jetMap (k.ω (g, g') Φ) ξ) := by simp [weylGauge_smul]
    _ ≤ ‖ιₚ z‖ * (max B 0 * weylGauge κ e (g * d) ξ) := by grw [hΦ g g' ξ]
    _ = max (‖ιₚ z‖ * B) 0 * weylGauge κ e (g * d) ξ := by simp [← mul_assoc, mul_max_of_nonneg]
    _ ≤ _ := by grw [hz]

/-- Translating the datum by `(g₀, h₀)` amounts to translating the two base points: the translate
`k.ω (g₀, h₀) Φ` is in `k.raises (g₀ * d) (h₀ * d') B` exactly when `Φ` is in `k.raises d d' B`. -/
lemma New.Kernel.omega_mem_raises_iff {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B : ℝ} {Φ : S} {d g₀ : Gf (P.E s) n} {d' h₀ : Gf (P.E s) n'} :
    k.ω (g₀, h₀) Φ ∈ k.raises (p := p) (g₀ * d) (h₀ * d') B ↔ Φ ∈ k.raises (p := p) d d' B := by
  -- `ω(g, h) ω(g₀, h₀) = ω(g g₀, h h₀)`, and `(g, h) ↦ (g g₀, h h₀)` is a bijection.
  refine ⟨fun hΦ g h ξ ↦ ?_, fun hΦ g h ξ ↦ ?_⟩
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one]
      using hΦ (g * g₀⁻¹) (h * h₀⁻¹) ξ
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc] using hΦ (g * g₀) (h * h₀) ξ

end Raises

/-- The weight of the row `i` for diagonal matrices `u τ` over `ℂ_[p]` and exponents `e τ`: the
product over the places `τ` of `‖det (diagonal (u τ))‖ ^ e τ` and of the `‖u τ b‖` over the boxes of
the filling `i τ`, where `b` is the index in the box. -/
noncomputable def New.diagonalWeight {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) : ℝ :=
  ∏ τ : NumberField.InfinitePlace (P.E s),
    (∏ b : n, ‖u τ b‖) ^ e τ *
      ∏ h : Fin (card n), ∏ j : Fin (κ τ h), ∏ t : Fin h, ‖u τ ((i τ).val h j t)‖

lemma New.diagonalWeight_nonneg {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ)
    (u : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) (i : WeylIndex n κ) :
    0 ≤ diagonalWeight e u i := by
  unfold diagonalWeight
  positivity

lemma New.diagonalWeight_one {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace (P.E s) → ℤ) (i : WeylIndex n κ) :
    diagonalWeight e (1 : NumberField.InfinitePlace (P.E s) → n → ℂ_[p]) i = 1 := by
  simp [diagonalWeight]

namespace New.Parameters

/-- Let `a`, `b` be automorphic characters of the CM field `E = P.E s` with exponents `ea`, `eb` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones (`AutChar.HasWeight`). The standard
data for `δ` on the space of maps between the standard definite hermitian spaces `stdSpace E n`,
`stdSpace E n'` are the combinations, with coefficients `z` such that `‖ιₚ z‖ ≤ 1`, of the
translates of the integral vacuum (`intVacuum`) by the vectors that `δ` makes integral above `p`.
The Weil action `New.pairWeil` of a pair `(g, h)` of finite adelic points integral above `p`
preserves these data. Here `(1, g)` is the adelic point with trivial infinite part and finite part
`g`. -/
lemma pairWeil_mem_standardData {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : NumberField.RingOfIntegers P.K}
    {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ')
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) {g : Gf (P.E s) n}
    {h : Gf (P.E s) n'} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace (E P s) n) (stdSpace (E P s) n') a b ((1, g), 1, h) f ∈
      standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ := by
  -- `pairWeil` is `ω` at a point that is finite (`onHom_fin`) and integral above `p`, times values
  -- of the characters `a` and `b`, which are `p`-adic units.
  have h_char :
      ‖ιₚ (pairChar a b (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) 1))‖ ≤ 1 := by
    simp [ha.norm_apply_detFin_eq_one hh, hb.norm_apply_detFin_eq_one hg]
  have h_int : (onHom (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ))).2 ∈
      integralAbove (n' × n) p := by
    simp_all [localLevel]
  change (⟨pairChar a b ((1, g), 1, h), h_char⟩ : embValRing) •
    ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).ω (onHom ((1, g), 1, h)) f ∈ _
  refine Submodule.smul_mem _ _ ?_
  rw [onHom_fin g h]
  exact omega_mem_standardData h_int hf

/-- Let `E = P.E s` (a CM field) and `Gf` its finite adelic unitary group. Take the theta kernel
(`thetaKernel`) of scale `c` and level `K`, for the standard definite spaces of ranks `n`, `n'` over
`E`. Its characters `a`, `b` have exponents `ea`, `eb`, and its weight `(κ, e)` has `κ τ h` columns
of height `h` at `τ` and lifts from rank `n` to `n'` (`IsLiftWeight`). Let `Ψ`, in the span
`finitePart` of vacuum translates, be standard for `δ`: a `p`-integral combination of translates of
the integral vacuum by points that `δ` makes integral above `p`. Let `x`, `y` in `Gf` be integral
above `p`. Suppose that, for each infinite place `τ`, the embedding `z ↦ ιₚ (Φ_τ (conj z))` of `E`
(`weightEmbedding`), extended to finite adeles (`adeleExtension`) and applied entrywise, sends `d`
to the diagonal matrix `u τ`, and that for every standard `f` and entry `(i', i)` of its jet matrix,
`‖ιₚ entry‖` times `diagonalWeight ea u i'` is at most `B`.

Then the translate `ω (1, x * d * y) Ψ` lies in `raises 1 1 B`: for all finite points `g`, `h`,
applying it after translation by `(g, h)` to a vector `ξ` gives a vector of gauge at `h` at most
`max B 0` times the gauge of `ξ` at `g`. -/
lemma omega_mem_raises_of_schurJet_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      diagonalWeight ea u i' *
        ‖ιₚ
          (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f) i' i)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by
  -- Gauges do not change under rational points acting on both the point and the vector, nor under
  -- points integral above `p` on the right. This moves the two gauges to `d⁻¹` and `1`, where the
  -- claim is an entrywise bound.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  let k : Kernel n n' κ e ea K V.finitePart := thetaKernel hκ c ha hb K
  intro g g' ξ
  -- Weak approximation: `g₀ = γ * g`, `g₁ = ε * (g' * x * d)` and `d * g₁ * d⁻¹` are integral
  -- above `p` for suitable rational `γ`, `ε`.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  obtain ⟨ε, hε, hεd⟩ := exists_mul_mem_integralAbove p (g' * x * d) d
  set g₀ : Gf (P.E s) n := (stdSpace (P.E s) n).embFin γ * g with hg₀
  set g₁ : Gf (P.E s) n' := (stdSpace (P.E s) n').embFin ε * (g' * x * d) with hg₁
  set Ψ' : V.finitePart := k.ω (g₀, g₁ * y) Ψ with hΨ'
  have h_std : Ψ'.val ∈ standardData V δ := pairWeil_mem_standardData ha hb hΨ hγ (mul_mem hε hy)
  set η : WeylIndex n κ → ℂ := (stdSpace (P.E s) n).weightRep κ e γ ξ
  -- At `weightEmbedding ιₚ τ` the point `d` acts by a diagonal matrix, so the operator from the
  -- gauge at `1` to the gauge at `d⁻¹` is the jet matrix with its rows scaled by the weights.
  let A : Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ_[p] :=
    (∏ τ : NumberField.InfinitePlace (P.E s), (∏ b : n', u τ b) ^ ea τ) •
      (diagonal (fun i' : WeylIndex n' κ ↦ ∏ τ, ∏ h, ∏ j, ∏ t, u τ ((i' τ).val h j t)) *
        (schurJet κ (V.jetSeries c Ψ'.val)).map ιₚ)
  have hA (i' : WeylIndex n' κ) (i : WeylIndex n κ) : ‖A i' i‖ ≤ max B 0 :=
    le_max_of_le_left <| by
      simpa [A, diagonalWeight, Finset.prod_mul_distrib, mul_assoc]
        using h_bound Ψ'.val h_std i' i
  calc weylGauge κ ea (g' * 1) (k.jetMap (k.ω (g, g') (k.ω (1, x * d * y) Ψ)) ξ)
    _ = weylGauge κ ea ((stdSpace (P.E s) n').embFin ε * g') (k.jetMap Ψ' η) := by
      rw [← weylGauge_embFin (γ := ε), ← k.equivariant γ ε]
      simp [hΨ', hg₀, hg₁, k.omega_omega, mul_assoc, η]
    _ = weylGauge κ ea d⁻¹ (k.jetMap Ψ' η) := by
      rw [← weylGauge_mul_of_mem_integralAbove (hk := div_mem hx hεd)]
      simp [hg₁, ← mul_assoc, div_eq_mul_inv]
    _ = ‖A *ᵥ ιₚ ∘ η‖ := by
      simp [A, V, k, thetaKernel, ιₚ.map_mulVec, weylGauge, comp_def, weylRep, hu, Units.smul_def,
        schur_diagonal_eq_prod]
    _ ≤ max B 0 * ‖ιₚ ∘ η‖ := norm_mulVec_le_of_nonneg (le_max_right B 0) hA _
    _ = max B 0 * weylGauge κ e 1 η := by simp [weylGauge, weylRep]
    _ = max B 0 * weylGauge κ e (g * 1) ξ := by
      rw [← weylGauge_embFin (g := g * 1) (γ := γ), ← weylGauge_mul_of_mem_integralAbove (hk := hγ),
        one_mul, mul_one]

/-- Take the theta kernel (`New.thetaKernel`) of scale `c`, at any level `K`, of the standard
definite spaces of ranks `n`, `n'` over the CM field `E = P.E s`, with characters `a`, `b` of
exponents `ea`, `eb`, and weight `(κ, e)` lifting from rank `n` to rank `n'` (`IsLiftWeight`). Let
`Ψ` be a standard datum for `δ`, and let `x`, `y` be finite points integral above `p`. Suppose that,
for each infinite place `τ`, the embedding `z ↦ ιₚ (Φ_τ (conj z))` of `E` (`weightEmbedding`) sends
`d` to the diagonal matrix `u τ`, and that for every standard `f`, every filling `i'` and all
`p`-integral `w τ col l`, the jet of the Taylor series `jetSeries c f` along the polynomial
`minorProd i' w` has norm at most `B` after multiplication by `diagonalWeight ea u i'`. This
polynomial is the product, over the places and the columns of height `h < card n'` of `κ`, of the
minors of the matrices `Z τ * w τ` on the rows listed in that column of `i'` and the columns
`l < h`. The weight is the product over `τ` of `‖det (u τ)‖ ^ ea τ` and of the `‖u τ b‖` over the
entries `b` of the filling.

Then the translate of `Ψ` by `(1, x * d * y)` multiplies the `p`-adic gauge `New.weylGauge` by at
most `max B 0`. -/
lemma omega_mem_raises_of_jet_minorProd_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (w : P.Φ s → n → ℕ → valRingCp p),
      diagonalWeight ea u i' *
        ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (col : n) (l : ℕ) ↦ (w τ col l : ℂ_[p]))
          ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f).map ιₚ)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by
  -- An entry of the jet matrix is bounded by the jet along a product of minors with the same rows.
  refine omega_mem_raises_of_schurJet_le hΨ hx hy hu fun f hf i' i ↦ ?_
  set F : MvPowerSeries (P.Φ s × n' × n) ℂ :=
    ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f
  obtain ⟨w, hw⟩ : ∃ w : P.Φ s → n → ℕ → valRingCp p, ‖schurJet κ (F.map ιₚ) i' i‖ ≤
      ‖jet ℂ_[p] (minorProd i' fun τ col l ↦ (w τ col l : ℂ_[p])) (F.map ιₚ)‖ :=
    exists_norm_schurJet_le_norm_jet_minorProd hκ.1 (F.map ιₚ) i' i
  rw [map_schurJet hκ]
  exact (mul_le_mul_of_nonneg_left hw (diagonalWeight_nonneg ea u i')).trans (h_bound f hf i' w)

/-- Take the theta kernel (`New.thetaKernel`) of scale `c * P.jetScale s`, at any level `K`, of the
standard definite spaces of ranks `n`, `n'` over the CM field `P.E s`, with characters `a`, `b` of
exponents `ea`, `eb` and weight `(κ, e)` (`IsLiftWeight`). Here `P.jetScale s` is the scale at
which Taylor series of theta functions are taken and `P.d` is the prime with `P.K = ℚ(√(-P.d))`.
For an integer `δ ≠ 0` of `P.K`, a standard datum `Φ` for `δ` is a combination, with coefficients
integral under `ιₚ`, of translates of the integral vacuum by the vectors that `δ` makes integral
above `p`. Such a `Φ` lies in `raises 1 1` of `(‖ιₚ c‖ / ‖ιₚ (star δ * P.d)‖) ^ L`, where
`L = boxes κ (card n')` counts the boxes in columns of height below `card n'`: for all finite points
`g`, `h`, its kernel translated by `(g, h)` multiplies the `p`-adic gauge (`New.weylGauge`) from
`g` to `h` by at most this factor. -/
lemma mem_raises_of_standardData {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0)
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) :
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
        ((‖ιₚ c‖ / ‖ιₚ (star (δ : ℂ) * P.d)‖) ^ boxes κ (card n')) := by
  -- Apply `omega_mem_raises_of_schurJet_le` with `x = d = y = 1`; the entrywise bound is
  -- `norm_jet_jetSeries_le_pow`.
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le hΦ (one_mem _) (one_mem _) (u := 1) (by simp)
    fun f hf i' i ↦ ?_
  -- The entries of the Schur matrix are homogeneous polynomials with integral coefficients.
  let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
    schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
  have h_map : Q.map embValRing.subtype =
      schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
    simp [Q, map_schur hκ.1]
  have hQ : Q.IsHomogeneous (boxes κ (card n')) :=
    .of_map embValRing.subtype_injective (by simpa only [h_map] using isHomogeneous_schur hκ.1 i' i)
  have h_entry (F : MvPowerSeries (P.Φ s × n' × n) ℂ) :
      schurJet κ F i' i = jet ℂ (Q.map embValRing.subtype) F := by simp [h_map, schurJet]
  rw [h_entry, diagonalWeight_one, one_mul]
  simpa only [map_div₀, norm_div] using norm_jet_jetSeries_le_pow hδ hf c hQ

/-- One lift at a prime `p` that is not split in `P.K = ℚ(√(-P.d))`. Take the theta kernel
(`New.thetaKernel`) of weight `(κ, e)` and scale `c * P.jetScale s`, with `c` integral at `p`, at
any level `K`. A standard datum `Φ` for `δ = 1` multiplies the `p`-adic gauge by at most
`p ^ (-(D - f * N ^ 3 * (1 + log_p (max L 1))))`, in the sense of `New.Kernel.raises`. Here
`f = card (P.Φ s)` is the number of infinite places, `N = card n'` and `L` is the number of boxes of
`κ` in columns of height below `N`.

The term `D` is `New.predictedDivisibility`. -/
lemma mem_raises_predictedDivisibility {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp : chiK P.d p ≠ 1) (hc : ‖ιₚ c‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ)) := by
  -- Apply `omega_mem_raises_of_jet_minorProd_le` with `x = d = y = 1`: jets along products of
  -- minors have the predicted divisibility.
  intro N
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_jet_minorProd_le hΦ (one_mem _) (one_mem _) (d := 1) (u := 1) (by simp)
    fun f hf i' w ↦ ?_
  simpa [N, diagonalWeight_one] using norm_jet_minorProd_jetSeries_le hp hf hc i' w

/-- Take the theta kernel (`New.thetaKernel`) of weight `(κ, e)`, with `κ` giving the column numbers
of the diagrams, and of scale `c * P.jetScale s`, where `P.jetScale s` is the scale of Taylor series
of theta functions and `‖ιₚ c‖ ≤ 1` for the chosen embedding `ιₚ : ℂ →+* ℂ_[p]`. Let `f` be a datum
such that `d • f` is standard for the natural number `N ≠ 0`. If `d * (N * P.d) ^ L` divides `M`,
where `L` is the number of boxes of `κ` in columns of height below `card n'`, then `M • f` does not
increase the `p`-adic gauge `New.weylGauge` (`New.Kernel.raises` with bound `1`). -/
lemma smul_mem_raises_of_dvd {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e} {N d M : ℕ} [NeZero N]
    (f : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N)
    (hc : ‖ιₚ c‖ ≤ 1) (hM_dvd : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises (p := p) 1 1 1 := by
  -- Write `M = d * (N * P.d) ^ boxes * q`. The datum `d • f` is standard for `N`, so it raises
  -- gauges by at most `(‖ιₚ c‖ / ‖ιₚ (N * P.d)‖) ^ boxes`; `(N * P.d) ^ boxes` cancels the divisor.
  obtain ⟨q, rfl⟩ := hM_dvd
  rw [mul_rotate, Nat.cast_mul, mul_smul]
  refine smul_mem_raises _ (mem_raises_of_standardData NeZero.out hf) ?_
  -- After `‖ιₚ c‖ ≤ 1`, what remains is `‖ιₚ q‖ ≤ 1` for a natural number `q`.
  grw [hc]
  simpa [mul_pow, field, NeZero.ne] using norm_natCast_le_one ℂ_[p] q

end New.Parameters

end OneLift

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/

namespace New.Parameters

open NumberField Fintype Ideal Seesaw Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- The absolute norm of the ideal of `𝓞 (P.E s)` generated by a natural number `k` is
`k ^ (2 * numInfPlaces)`, where `numInfPlaces` is the number of infinite places of the CM field
`P.E s`. -/
lemma absNorm_span_natCast_eq_pow_numInfPlaces (k : ℕ) :
    absNorm (span {(k : 𝓞 (P.E s))}) = k ^ (2 * Core.numInfPlaces (P.E s)) := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace]

/-- If a positive integer `k` lies in the ideal of the modulus `𝔪`, then the residue ring
`𝔪.ResidueRing` has at most `k ^ (2 * Core.numInfPlaces (P.E s))` elements. Here
`Core.numInfPlaces (P.E s)` is the number of infinite places of the CM field `P.E s`. -/
lemma _root_.New.Modulus.card_residueRing_le {k : ℕ} (hk_mem : (k : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hk : 0 < k) : Nat.card 𝔪.ResidueRing ≤ k ^ (2 * Core.numInfPlaces (P.E s)) := by
  -- The left side is the norm of `𝔪.ideal`, which divides the norm of the ideal `(k)`.
  have h_dvd : absNorm 𝔪.ideal ∣ absNorm (span {(k : 𝓞 (E P s))}) :=
    map_dvd absNorm (dvd_span_singleton.2 hk_mem)
  rw [absNorm_span_natCast_eq_pow_numInfPlaces] at h_dvd
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp [absNorm_apply, Submodule.cardQuot_apply]
  rw [Nat.card_eq_fintype_card, h_card]
  exact Nat.le_of_dvd (by positivity) h_dvd

/-- Let `V` be a hermitian space over the CM field `E = P.E s` with basis indexed by `n` and signs
`ε`, let `𝔪` be a modulus, that is, an ideal of `𝓞_E` prime to its conjugate, and let `N q ∈ 𝔪`.
Let `Ψ` be a function on `(𝓞_E/𝔪)ⁿ` with values in `integralAway q`, that is, integral in every
embedding into `ℂ_[l]` for `l` prime to `q`. Its lift `𝔪.liftFn Ψ` to finite adelic vectors reduces
the components at the places dividing `𝔪` modulo `𝔪` and is `0` where they are not integral. The
operator `V.schrodingerOp 𝔪.places` is the combination of Heisenberg operators at those places
which puts this function there; it is applied to the integral vacuum
`intVacuum V = vacuumScale ^ card n • V.vacElem`. Then, for a prime `l` not dividing `q`,
`N^(2f|n|)` times this datum is a standard datum for `N` at the chosen place above `l`: a
combination, with coefficients integral at that place, of translates of the integral vacuum by
vectors `y` with `N y` integral above `l`. Here `f` is the number of infinite places of `E`. -/
lemma smul_schrodingerOp_mem_standardData {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (E P s) n ε) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hNq : ((N * q : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hΨ : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hlq : ¬l ∣ q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card n) : ℕ) : ℂ) •
        V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V) ∈ standardData (p := l) V N := by
  have hl : l.Coprime q := (Fact.out : l.Prime).coprime_iff_not_dvd.2 hlq
  -- The vectors `y` for which `N y` is integral at the places that do not divide `q`.
  let A : Set (n → 𝔸f (P.E s)) := translations n q (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) N))
  -- Fourier inversion modulo `𝔪`: the datum combines translates of `intVacuum V` by vectors of `A`,
  -- with denominator the norm of `N` to the power `|n|`. No bound on the size is stated.
  have h_comb : IsAdmissibleCombination (fun y : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp y (intVacuum V))
    A q
      (absNorm (span {(N : 𝓞 (P.E s))}) ^ card n) False 0
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simpa using hNq) hΨ nofun (by simp [intVacuum])
  -- A place above `l` does not divide `q`, so these translates are standard data for `N`.
  have h_translate : ∀ y ∈ A, V.finHeisenbergOp y (intVacuum V) ∈ standardData (p := l) V N := by
    refine fun y hy ↦ Submodule.subset_span ⟨y, ?_, rfl⟩
    simpa [integralAfter] using
      fun (i : n) (w : FinPlace (P.E s)) (hw : (l : 𝓞 (P.E s)) ∈ w.asIdeal) ↦
        hy i w (IsPrime.notMem_of_isCoprime_of_mem hl.cast hw)
  rw [pow_mul, ← absNorm_span_natCast_eq_pow_numInfPlaces]
  exact h_comb.smul_mem hl h_translate

/-- The vacuum datum of `Ψ`, scaled by `P.vacuumScale s ^ |n' × n|`, is the operator `schrodingerOp`
of the space of `n' × n` matrices, for the lift of `Ψ` at the places of `𝔪`, applied to
`intVacuum`. -/
lemma vacuumScale_pow_smul_vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val =
      ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).schrodingerOp 𝔪.places
        (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) := by
  simp [intVacuum, comp_def, vacuumDatum]

/-- Let `q N ∈ 𝔪`, let the values of `Ψ` on matrices modulo `𝔪` be integral away from `q`
(`integralAway`), and let `l` be a prime not dividing `q`. The vacuum datum of `Ψ`, scaled to be
integral and multiplied by `N^(2f|n'||n|)`, is then a standard datum for `N` at the chosen place
above `l`: an integral combination there of translates of the integral vacuum by vectors `y` with
`N y` integral above `l`. Here `f` is the number of infinite places of `P.E s`. -/
lemma smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hqN : ((q * N : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix n' n 𝔪.ResidueRing, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) : ℕ) : ℂ) •
        P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val ∈
      standardData (p := l) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N := by
  rw [vacuumScale_pow_smul_vacuumDatum]
  exact smul_schrodingerOp_mem_standardData _ (by rwa [mul_comm]) (fun x ↦ hΨ (vecToMatrix x))
    ((Fact.out : l.Prime).coprime_iff_not_dvd.1 hl)

/-- Let `𝔪` be a modulus of the CM field `E = P.E s` and `Ψ` a complex function on the `n' × n`
matrices modulo `𝔪`, with `∑ x, ‖σ (Ψ x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. The vacuum datum of
`Ψ` (`vacuumDatum`) is the datum on the maps between the standard spaces that is `Ψ` at the places
dividing `𝔪` and the vacuum elsewhere. Multiply it by `P.vacuumScale s ^ card (n' × n)`, the factor
that turns the vacuum into the integral vacuum `intVacuum`. The result is a finite combination
`∑ y, r y • (translate of intVacuum by y)` over finite adelic vectors `y` with `∑ y, ‖σ (r y)‖ ≤ B`
for all `σ`. -/
lemma isAdmissibleCombination_vacuumDatum_of_sum_le {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ x : n' × n → 𝔪.ResidueRing, ‖σ (Ψ (vecToMatrix x))‖ ≤ B) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) B
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  -- Fourier inversion modulo `𝔪` (`isAdmissibleCombination_schrodingerOp`) with `q = 0`: no prime
  -- is coprime to `0`, so integrality asks for nothing.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have h_int (x : n' × n → 𝔪.ResidueRing) : Ψ (vecToMatrix x) ∈ integralAway 0 :=
    fun l ⟨hl_prime⟩ hl_coprime ↦
      absurd (l.coprime_zero_right.1 hl_coprime) hl_prime.ne_one
  -- The integral vacuum is the vacuum at the places of `𝔪`.
  have h_proj : V.projOn 𝔪.places (intVacuum V) = intVacuum V := by simp [intVacuum]
  rw [vacuumScale_pow_smul_vacuumDatum]
  have h_comb : IsAdmissibleCombination (V.finHeisenbergOp · (intVacuum V))
      (translations (n' × n) 0 (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) 0))) 0
      (absNorm (span {(0 : 𝓞 (P.E s))}) ^ card (n' × n)) True B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simp) h_int (fun _ ↦ hB) h_proj
  -- Enlarge the translations to `univ`: each translate is a combination of itself of size `1`.
  exact h_comb.bind (d' := 1) (B' := 1) (fun y _ ↦ .single y (Set.mem_univ y)) (dvd_zero _)
    fun _ ↦ by simp

/-- Let `𝔪` be a modulus of the CM field `P.E s` and `Ψ` a complex function on the `n' × n` matrices
modulo `𝔪` with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Its vacuum datum,
scaled by `P.vacuumScale s ^ card (n' × n)`, is a combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`). For each `σ` the conjugates of the
coefficients have total absolute value at most `M` times the number of matrices modulo `𝔪`. -/
lemma isAdmissibleCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ ?_
  grw [hM]
  simp

/-- Let `Ψ` be a complex function on the `n' × n` matrices modulo the modulus `𝔪` of the CM field
`P.E s`, with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Then its vacuum datum,
scaled to be integral, is a finite combination of translates of the integral vacuum, and for every
`σ` the absolute values of the conjugates of its coefficients have sum at most `M` times the number
of matrices modulo `𝔪`. -/
lemma isVacuumCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
      (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) :=
  P.isVacuumCombination_of_isAdmissibleCombination (isAdmissibleCombination_vacuumDatum M hM)

/-- For a modulus `𝔪` of the CM field `P.E s`, let the datum be the indicator of one matrix `y₀`
modulo `𝔪` at the places dividing `𝔪` and the vacuum elsewhere (`vacuumDatum`), scaled by
`P.vacuumScale s ^ card (n' × n)`. It is a finite combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`) whose coefficients `r` have `∑ ‖σ r‖ ≤ 1`
for every automorphism `σ` of `ℂ`. -/
lemma isAdmissibleCombination_vacuumDatum_indicator (y₀ : Matrix n' n 𝔪.ResidueRing) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) 1
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 (Pi.single y₀ 1)).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ le_of_eq ?_
  -- Only the vector of the entries of `y₀` contributes to the sum.
  have h_other (x : n' × n → 𝔪.ResidueRing) (hx : x ≠ matrixToVec y₀) : vecToMatrix x ≠ y₀ := by
    rintro rfl
    exact hx (matrixToVec_vecToMatrix x).symm
  rw [sum_eq_single (matrixToVec y₀) fun x hx ↦ by simp [h_other x hx]]
  simp [vecToMatrix_matrixToVec]

end New.Parameters

end GrhPort2

-- New.UpperBound.Kernels.DefiniteKernelSize
section GrhPort3

/-!
# Rational equivariance, integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. Moving these points by rational elements acts through the two-sided substitutions
`New.Rows.twoSidedSubst`. Here `p` is a number whose prime divisors in `E` are the places at which
integrality is asked. The file builds the normalising constant `New.Rows.modKernelScale` and bounds
the conjugates of a polynomial `Q` homogeneous of degree `d` on polydiscs.

## Main definitions and results

* `New.Rows.modKernelStdSpace_embFin_mul`: moving the points by rational elements substitutes the
  variables of `Q` (`New.Rows.twoSidedSubst`) and multiplies by determinants.
* `New.Rows.IsModKernelScale`, `New.Rows.exists_ne_zero_isModKernelScale`: after one
  normalising constant, kernels with `p`-integral input are `p`-integral and, under bounds on the
  sizes of the input, their conjugates are bounded.

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
* `New.Rows.twoSidedSubst`: the substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the
  entries of `N × L` matrices `x_τ`.
-/

noncomputable section

namespace New.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- Let `a`, `b` be automorphic characters of `U(1)` (`AutChar`) with exponents `e`, `e'` at the
infinite places and residue characters `ψ`, `ψ'`. Translating the finite adelic points `g`, `h` by
the finite parts (`embFin`) of rational points `γ`, `γ'` substitutes
`x_τ ↦ (Φ τ γ'⁻¹)ᵀ x_τ (Φ τ γ)ᵀ` in `Q` (`twoSidedSubst`) and multiplies the kernel by
`∏ τ, Φ τ (det γ') ^ (-e τ) * Φ τ (det γ) ^ e' τ`. Here `(1, g)` has trivial real part, and `Φ τ` is
the complex embedding of `E` that the CM type chooses at the place `τ`. -/
lemma modKernelStdSpace_embFin_mul {a b : AutChar E} {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ)
    (hb : b.HasWeight e' ψ') (𝔪 : Modulus E) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × N × L) ℂ) (γ : U (stdSpace E L).J)
    (γ' : U (stdSpace E N).J) (g : Gf E L) (h : Gf E N) :
    modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q
        (1, (stdSpace E L).embFin γ * g) ((stdSpace E N).embFin γ' * h) =
      (∏ τ : InfinitePlace E,
          Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) *
        modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ
          (twoSidedSubst (fun τ : InfinitePlace E ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (γ : Matrix L L E).map (Φ τ)) Q) (1, g) h := by
  -- The kernel is invariant under the rational points `γ⁻¹`, `γ'⁻¹`. They cancel the finite
  -- translations and leave the real point `(x, y)`, which lies in the maximal compact
  -- subgroups (the spaces are definite) and acts on the Fock vector by substitution and a scalar.
  let S : Space E L 1 := stdSpace E L
  let T : Space E N 1 := stdSpace E N
  let x : GInf E (1 : L → ℤˣ) := (S.ratEmbed γ⁻¹).1
  let y : GInf E (1 : N → ℤˣ) := (T.ratEmbed γ'⁻¹).1
  have hx : S.ratEmbed γ⁻¹ * (1, S.embFin γ * g) = (x, g) := by ext1 <;> simp [x, embFin]
  have hy : T.ratEmbed γ'⁻¹ * (1, T.embFin γ' * h) = (y, h) := by ext1 <;> simp [y, embFin]
  have h_inv (f : 𝒮 (S.hom T)) : pairTheta S T a b f ((x, g), y, h) =
      pairTheta S T a b f ((1, S.embFin γ * g), 1, T.embFin γ' * h) := by
    rw [← hx, ← hy]
    exact (pairThetaKer S T a b).rat_mul ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩ ..
  -- All signs are `1`: every matrix is block diagonal, and the principal minors are `det` or `1`.
  -- At the place `τ` the points `x`, `y` and `x⁻¹` are the images of `γ⁻¹`, `γ'⁻¹` and `γ`.
  have hx_inv (τ : InfinitePlace E) : (↑(x τ)⁻¹ : GL L ℂ) = (Φ τ).mapMatrix (γ : Matrix L L E) := by
    simp [← stdSpace_ratEmbed_apply γ τ, x, S]
  have h_real : realPairWeil e e' (x, y) (Fock.polyVector (realSigns E (homSigns 1 1)) Q) =
      (∏ τ, Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) •
        Fock.polyVector _ (twoSidedSubst (fun τ ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
          (fun τ ↦ (γ : Matrix L L E).map (Φ τ)) Q) := by
    rw [realPairWeil_polyVector e e' (x := x) (y := y) (by simp) (by simp)]
    simp only [hx_inv, x, y, S, T, stdSpace_ratEmbed_apply]
    simp [← map_det, ← mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  rw [modKernelStdSpace, modKernel, ← h_inv, pairTheta, modDatum, pairWeil_integrated_all, h_real]
  simp [modKernel, pairTheta, modDatum, pairWeil_integrated_fin, S, T]

omit [WeilData E]
/-- If the finite adelic points `g`, `g'` have integral invertible components at all primes above
`p`, so does their block sum `diag(g, g')`. -/
lemma blockSumOne_mem_integralAbove {p : ℕ} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ integralAbove L p) (hg' : g' ∈ integralAbove N p) :
    U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  rw [mem_localLevel] at hg hg' ⊢
  simpa [mem_intGL, Gf.atPlace, U.sum, ← map_inv, and_and_and_comm] using
    fun w hw ↦ And.intro (hg w hw) (hg' w hw)

/-- The embedding of rational points into finite adelic points commutes with block sums. -/
lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by
  refine Subtype.ext ((stdSpace_embFin _).trans ?_)
  ext (i | i) (j | j) <;> simp [U.sum]

/-- Let `γ`, `γ'` be rational unitary points, embedded in the finite adelic groups by `stdEmbFin`,
and let `g`, `g'` be finite adelic points. If `γ g` and `γ' g'` have integral invertible components
at all primes above `p`, so does the product of the block sums `diag(γ, γ')` and `diag(g, g')`. -/
lemma blockSumOne_mul_mem_integralAbove {p : ℕ} {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J}
    {g : Gf E L} {g' : Gf E N} (hg : stdEmbFin γ * g ∈ integralAbove L p)
    (hg' : stdEmbFin γ' * g' ∈ integralAbove N p) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  simpa [stdEmbFin_blockSumOne, ← map_mul] using blockSumOne_mem_integralAbove hg hg'

/-- The constant that normalises the theta kernels of the standard definite spaces `I_L`, `I_N`
over the field `D.E = P.E s` of the data `D`, where `s = D.towerExp` is its exponent in the tower
over `K = ℚ(√-P.d)`, for polynomials homogeneous of degree `d`. It is built from the principal
level `D.M` (a product of two primes), the number `P.vacuumScale s` that makes the values of the
vacuum of rank one (`Space.vacElem`) integral, and the scale `P.jetScale s` of the Taylor series. -/
noncomputable def modKernelScale (L N : Type) [Fintype L] [Fintype N] {P : Parameters} (D : Data P)
    (d : ℕ) : ℂ :=
  (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) *
    P.vacuumScale D.towerExp ^ card (N × L) * (D.M ^ 2 * P.d * P.jetScale D.towerExp) ^ d

variable (L N) in
omit [DecidableEq L] [DecidableEq N] in
lemma modKernelScale_ne_zero {P : Parameters} (D : Data P) (d : ℕ) :
    modKernelScale L N D d ≠ 0 := by
  simp [modKernelScale, NeZero.ne]
/-- Let `Q` be homogeneous of degree `d`. Take `s` times the datum (`vacuumDatum`) that is `Ψ` at
the places dividing `𝔪` and elsewhere the vacuum, and translate it (`pairWeil`) by the adelic points
`(1, g)`, `(1, h)` with trivial real parts and finite parts `g`, `h`. The pairing `Q(∂) F (0)`
(`jet`) of `Q` with the Taylor series `F` of its theta function at scale `t` is `s * t ^ d` times
the theta kernel `modKernelStdSpace`. -/
lemma jet_jetSeries_pairWeil_vacuumDatum {P : Parameters} {D : Data P} {d : ℕ} {a b : AutChar D.E}
    {𝔪 : Modulus D.E} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ} (hQ : Q.IsHomogeneous d) (g : Gf D.E L)
    (h : Gf D.E N) (s t : ℂ) :
    jet ℂ Q (((stdSpace D.E L).hom (stdSpace D.E N)).jetSeries t
        (pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
          (s • (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val))) =
      s * t ^ d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  -- The kernel is the theta series of the translated datum integrated against `Q`, since finite
  -- points commute with `integrated`.
  have h_kernel : modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      V.θ (V.integrated (Fock.polyVector _ Q) (ω (vacuumDatum _ _ 𝔪 Ψ).val)) := by
    rw [← pairWeil_integrated_fin, modKernelStdSpace, modKernel, pairTheta]
    rfl
  simp [ω, V, h_kernel, jet_jetSeries_of_isHomogeneous _ hQ, mul_assoc, mul_left_comm s]

/-- Let the automorphic characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite
places and residue characters `ψ`, `ψ'`, let `𝔪` contain `q * D.M ^ 2`, let the values of `Ψ` be
integral at all primes coprime to `q`, and let `Q` be homogeneous of degree `d`. Let `p` be a prime
coprime to `q`; the instance `PadicPlace p` chooses an embedding `ιₚ : ℂ → ℂ_p`, with valuation ring
`embValRing ⊆ ℂ`. If the finite adelic points `g`, `h` are integral above `p` and `Q` has
coefficients in `embValRing`, then the kernel times `modKernelScale L N D d` has `p`-adic norm at
most `1`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le_one {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by
  -- Once its denominator `δ ^ denomExp` is cleared, the datum is standard at `p`, and the action
  -- of `g`, `h` keeps it so. The normalised kernel is a jet of its Taylor series.
  obtain ⟨Q₀, hQ₀ : Q₀.map embValRing.subtype = Q⟩ := hQ_int
  let δ : ℕ := D.M ^ 2
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f : 𝒮 V := ((δ ^ denomExp : ℕ) : ℂ) • P.vacuumScale D.towerExp ^ card (N × L) •
    (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  have h_std : f ∈ standardData V δ := smul_vacuumDatum_mem_standardData hq hΨ hp
  -- Since `f` is standard of level `δ`, the scale of its series is `star δ * P.d * jetScale`.
  have jet_eq : jet ℂ Q (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale D.towerExp) (ω f)) =
      modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by
    simp only [f, ω, V, smul_smul, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScale, δ, denomExp]
  rw [← jet_eq, ← hQ₀]
  exact norm_jet_jetSeries_le_one (by simp [δ, ne]) (pairWeil_mem_standardData ha hb h_std hg hh) _

/-- Growth of a homogeneous polynomial `Q` of degree `d` under an automorphism `σ` of `ℂ`: a bound
`B` for `‖σ (Q z)‖` on the polydisc `‖σ (z i)‖ ≤ ρ` gives the bound `B * t ^ d` on the polydisc
`‖σ (z i)‖ ≤ t * ρ`. -/
lemma norm_map_eval_le_of_isHomogeneous {ι : Type*} {Q : MvPolynomial ι ℂ} {d : ℕ}
    (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {ρ B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B) {t : ℝ} (ht : 0 < t)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖σ (z i)‖ ≤ t * ρ) :
    ‖σ (Q.eval z)‖ ≤ B * t ^ d := by
  -- Scale `z` by `u = σ⁻¹ (t⁻¹)`: this divides `σ z` by `t` and `σ (Q z)` by `t ^ d`.
  let u : ℂ := σ.symm (t : ℂ)⁻¹
  have h_eval : Q.eval (fun i ↦ u * z i) = u ^ d * Q.eval z := by
    simpa [aeval_bind₁, aeval_eq_eval, -coe_aeval_eq_eval] using
      congrArg (aeval z) (isHomogeneous_iff_aeval_smul_X.1 hQ u (by simp [u, ht.ne']))
  have h_scaled : ‖σ (Q.eval fun i ↦ u * z i)‖ ≤ B :=
    hB _ fun i ↦ by simpa [u, abs_of_pos ht, inv_mul_le_iff₀ ht] using hz i
  rw [h_eval] at h_scaled
  simpa [u, abs_of_pos ht, inv_mul_le_iff₀ (pow_pos ht d), mul_comm B] using h_scaled

/-- Let `M = D.M` be the principal level of the data `D` and `d ≤ M`. For every automorphism `σ` of
`ℂ`, the number `‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω` times `2 * d + 2` is at most `(M ^ 4) ^ 2`. Here `P.d`
is the prime with `K = ℚ(√-P.d)`, and `Ω = P.bigOmega D.towerExp` is
`exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant of the field `D.E` (`γ` is Euler's
constant). -/
lemma norm_map_sq_div_bigOmega_mul_le {P : Parameters} {D : Data P} {d : ℕ} (hd : d ≤ D.M)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2) ≤ (D.M ^ 4) ^ 2 := by
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  -- `σ` fixes the natural numbers, and the claim follows from the sizes of the logarithms.
  grw [show ‖σ (D.M ^ 2 * P.d)‖ = D.M ^ 2 * P.d by simp, hd]
  exact D.le_of_hasLogBound

/-- The parameters `P` fix a prime `P.d` and `K = ℚ(√-P.d)`; the data `D` fix a field `D.E`, the
step `D.towerExp` of a cyclotomic tower over `K`, and a level `M = D.M`, a product of two primes.
Let `σ` be an automorphism of `ℂ`, and `Q` homogeneous of degree `d ≤ M` with `‖σ (Q z)‖ ≤ B`
whenever all `‖σ (z i)‖ ≤ M ^ 4`. Put `T = ‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω`, where
`Ω = P.bigOmega D.towerExp` is `exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant
of `D.E` (`γ` is Euler's constant). Then `HasConjugateGrowth σ Q T d 0 B` holds: for all `z` and
real `R` with `∑ ‖σ (z i)‖ ^ 2 ≤ T * (2 * d + 2) * R`, we have `‖σ (Q z)‖ ≤ B * exp (0 + d * R)`. -/
lemma hasConjugateGrowth_of_isHomogeneous {P : Parameters} {D : Data P} {d : ℕ} {ι : Type*}
    [Fintype ι] {Q : MvPolynomial ι ℂ} (hd : d ≤ D.M) (hQ : Q.IsHomogeneous d) (σ : ℂ ≃+* ℂ) {B : ℝ}
    (hB : ∀ z : ι → ℂ, (∀ i : ι, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B) :
    HasConjugateGrowth σ Q (‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp) d 0 B := by
  -- The hypothesis on `z` puts `σ z` in the polydisc of radius `exp R * M ^ 4`.
  intro z R hz
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  have coord_le (i : ι) : ‖σ (z i)‖ ^ 2 ≤ (exp R * D.M ^ 4) ^ 2 := calc
    _ ≤ ∑ j, ‖σ (z j)‖ ^ 2 := single_le_sum (f := fun j ↦ ‖σ (z j)‖ ^ 2) (by simp) (mem_univ i)
    _ ≤ R * (‖σ (D.M ^ 2 * P.d)‖ ^ 2 / P.bigOmega D.towerExp * (2 * d + 2)) := by rwa [mul_comm R]
    _ ≤ (exp R * D.M ^ 4) ^ 2 := by
      rw [mul_pow]
      gcongr
      · nlinarith [add_one_le_exp R]
      · exact norm_map_sq_div_bigOmega_mul_le hd σ
  rw [zero_add, exp_nat_mul]
  exact norm_map_eval_le_of_isHomogeneous hQ σ hB (exp_pos R)
    fun i ↦ le_of_sq_le_sq (coord_le i) (by positivity)

/-- The constants in the bound for the conjugates of the theta kernel are at most `exp D.x₁`. The
data `D` for the parameters `P` fix a cut-off `D.x₁` (a large integer), a rank `D.r` (a power of
`3`), a level `D.M` and a CM field `D.E = P.E s` with `s = D.towerExp`, generated over
`K = ℚ(√-P.d)` by a root of unity of order `P.q₁ s`; `P.Φ s` is the set of its infinite places, and
`P.constantBound` bounds the constants that depend on `P` only. Let `L`, `N` have at most
`D.gap = 2 * D.r ^ 8` elements, let `d ≤ D.M`, and let the ideal `𝔪` of `𝓞 D.E` contain `D.M ^ 2`.
The three factors are the cleared denominator, the number of matrices over
`𝔪.ResidueRing = 𝓞 D.E / 𝔪`, and the exponential in `Parameters.jetSizeBound`. -/
lemma M_pow_mul_card_mul_exp_le {P : Parameters} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp D.x₁ := by
  let k : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_card : (card (N × L → 𝔪.ResidueRing) : ℝ) ≤ (D.M ^ 2) ^ k := by
    rw [card_fun, card_eq_nat_card (α := 𝔪.ResidueRing), pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (𝔪.card_residueRing_le h𝔪 one_le) _
  have h_pow : ((D.M : ℝ) ^ 2) ^ k = exp (k * (2 * log D.M)) := by
    simp [exp_nat_mul, two_mul, sq, exp_add, exp_log, NeZero.pos]
  -- Insert the three size bounds; the rest is a comparison of logarithmic sizes.
  have h_log : k * (2 * log D.M) + k * (2 * log D.M) + e ≤ D.x₁ := by
    simp only [k, e, card_prod]
    norm_cast
    grw [le_abs_self P.constantBound, hd, hL, hN]
    exact D.le_of_hasLogBound
  grw [h_card, h_pow, ← exp_add, ← exp_add, h_log]

/-- Let `L`, `N` have at most `D.gap = 2 * D.r ^ 8` elements and let `d ≤ D.M`. Let the automorphic
characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite places and residue
characters `ψ`, `ψ'` (`HasWeight`), and let `𝔪` contain `D.M ^ 2`. Let all conjugates of the values
of `Ψ` have norm at most the integer `A`, and let `Q` be homogeneous of degree `d` with
`‖σ (Q z)‖ ≤ B` whenever all `‖σ (z i)‖ ≤ D.M ^ 4`. Then the `σ`-conjugate of
`modKernelScale L N D d` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      exp D.x₁ * A * B := by
  -- The normalised kernel is `(D.M ^ 2) ^ denomExp` times the jet along `Q` of the Taylor series
  -- of `ω f₀`, where `f₀` is a combination of translates of the vacuum with small coefficients. The
  -- conjugates of the jet are bounded by `norm_jet_le_of_isVacuumCombination`, and `exp D.x₁`
  -- absorbs the constants.
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f₀ : 𝒮 V := P.vacuumScale D.towerExp ^ card (N × L) • (vacuumDatum _ _ 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  let J : ℂ := jet ℂ Q (V.jetSeries (D.M ^ 2 * P.d * P.jetScale D.towerExp) (ω f₀))
  have jet_eq : modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      (D.M ^ 2) ^ denomExp * J := by
    simp only [J, V, ω, f₀, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScale, denomExp, mul_assoc]
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  -- The coefficients of `f₀` have total size at most `card (N × L → 𝔪.ResidueRing) * A`; the free
  -- exponent is taken to be `0`, and `ha`, `hb` enter as instance arguments.
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_jet : ‖σ J‖ ≤ card (N × L → 𝔪.ResidueRing) * A * exp e * B := by
    simpa only [jetSizeBound, add_zero] using P.norm_jet_le_of_isVacuumCombination
      (isVacuumCombination_vacuumDatum A hA) g h hB₀ le_rfl
      (hasConjugateGrowth_of_isHomogeneous hd hQ σ hB)
  calc _ = (D.M ^ 2) ^ denomExp * ‖σ J‖ := by simp [jet_eq]
    _ ≤ (D.M ^ 2) ^ denomExp * (card (N × L → 𝔪.ResidueRing) * A * exp e * B) := by gcongr
    _ = (D.M ^ 2) ^ denomExp * card (N × L → 𝔪.ResidueRing) * exp e * A * B := by ring
    _ ≤ exp D.x₁ * A * B := by grw [M_pow_mul_card_mul_exp_le hL hN hd h𝔪]

variable (L N) in
/-- The constant `c` is a scale for the theta kernels `modKernelStdSpace` of the standard definite
spaces `I_L`, `I_N` over the field `D.E` of the data `D`, for polynomials `Q` homogeneous of degree
`d` and characters `a`, `b` with exponents `ea`, `eb` at the infinite places and tame parts `ψ`,
`ψ'` (`HasWeight`): `c` times the kernel is integral at `p` when the input is, and its conjugates
are bounded when `L`, `N`, `d` and the input are. Here the principal level `D.M` is a product of
two primes, `D.gap = 2 * D.r ^ 8` with `D.r` the rank of the target (a power of `3`), and `D.x₁`
is the second cut-off of `D`, a large integer. -/
structure IsModKernelScale {P : Parameters} (D : Data P) (d : ℕ) (c : ℂ) : Prop where
  /-- Let `𝔪` contain `q * D.M ^ 2` and let the values of `Ψ` be integral at the primes coprime
  to `q`. If `p` is such a prime and `g`, `h` and the coefficients of `Q` are integral at `p`, then
  `c` times the kernel has `p`-adic norm at most `1`. -/
  norm_le_one {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1
  /-- Let `L`, `N` have at most `D.gap` elements, let `d ≤ D.M` and let `𝔪` contain
  `D.M ^ 2`. If `A` bounds all conjugates of the values of `Ψ`, and `B` bounds `σ ∘ Q` on the
  polydisc `‖σ (z i)‖ ≤ D.M ^ 4`, then the `σ`-conjugate of `c` times the kernel has norm at
  most `exp D.x₁ * A * B`. -/
  norm_map_le {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {B : ℝ} (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (c * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ exp D.x₁ * A * B

/-- Integrality and size of the theta kernels `modKernelStdSpace` of the standard definite spaces
`I_L`, `I_N` over the field `D.E` of the data `D`, built from a function `Ψ` on matrices modulo `𝔪`
and a polynomial `Q` homogeneous of degree `d`. There is a constant `c ≠ 0`, depending only on `L`,
`N`, `D` and `d`, with the two properties of `IsModKernelScale`. If `𝔪` contains `q * D.M ^ 2`, the
values of `Ψ` are integral away from `q`, and the points `g`, `h` and the coefficients of `Q` are
integral at a prime `p` coprime to `q`, then `c` times the kernel is integral at `p`. If `L`, `N`
have at most `D.gap` elements, `d ≤ D.M`, `𝔪` contains `D.M ^ 2`, `A` bounds the conjugates of the
values of `Ψ` and `B` bounds `σ ∘ Q` on the polydisc `‖σ (z i)‖ ≤ D.M ^ 4`, then the `σ`-conjugate
of `c` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma exists_ne_zero_isModKernelScale (L N : Type) [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq N] {P : Parameters} (D : Data P) (d : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ IsModKernelScale L N D d c :=
  ⟨modKernelScale L N D d, modKernelScale_ne_zero L N D d,
    norm_modKernelScale_mul_modKernelStdSpace_le_one, norm_modKernelScale_mul_modKernelStdSpace_le⟩

end New.Rows

end

end GrhPort3

-- New.UpperBound.Size.ClassCount
section GrhPort4

/-!
# Explicit bound for the number of classes in the genus

This file gives a crude explicit bound `New.Space.card_stdClasses_le` for the number of classes
`New.StdClasses (New.stdLevel E n)` in the genus of the standard lattice. A class is determined
by the Gram matrix `G` of a short basis of its lattice and a rational approximation `X` of the
change of basis. Both `G` and `G X` have integral entries of bounded size, and such matrices are
counted.

## Main definitions and results

* `New.Space.card_stdClasses_le`: an explicit bound for the number of classes
  `New.StdClasses (New.stdLevel E n)`, for a CM field `E` with `f` infinite places and a natural
  number `N ≠ 0` in the different of `E`.
* `New.Space.stdClasses_eq_of_gram_eq`: two classes `g`, `g'` in `Γ \ G_f / K₀` are equal if
  there are `Y`, `Y'` in `GL n E` with the same Gram matrix such that `A' A⁻¹` has entries in
  `Ô E`, where `A = g.out⁻¹ Y` and `A' = g'.out⁻¹ Y'`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.stdLevel`: the subgroup `K₀ = G_f ∩ GL_n(Ô)`, the stabiliser of the standard lattice `Ô^n`.

## Relation to the literature

See `New.UpperBound.Size.Estimates` for related work.
-/

noncomputable section

section ClassCountBound

open NumberField Matrix Fintype DoubleCoset Units

/-- If the entries of `M` and `M'` have absolute values at most `a` and `b` under a complex
embedding `φ`, then those of `M M'` have absolute value at most `#n · a b`. -/
lemma New.Space.norm_map_mul_apply_le {E n : Type} [Field E] [Fintype n] (φ : E →+* ℂ)
    {M M' : Matrix n n E} {a b : ℝ}
    (hM : ∀ i j : n, ‖φ (M i j)‖ ≤ a) (hM' : ∀ i j : n, ‖φ (M' i j)‖ ≤ b) (i j : n) :
    ‖φ ((M * M') i j)‖ ≤ card n * (a * b) := calc
  ‖φ ((M * M') i j)‖ ≤ ∑ k, ‖φ (M i k)‖ * ‖φ (M' k j)‖ := by
    simpa [Matrix.mul_apply] using norm_sum_le _ fun k ↦ φ (M i k) * φ (M' k j)
  _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ ↦
    mul_le_mul (hM i k) (hM' k j) (norm_nonneg _) ((norm_nonneg _).trans (hM i k))
  _ = card n * (a * b) := by simp

/-- Let `c = shortBasisConst E n N = 6 N (f #n)²`, with `f` the number of infinite places of `E`.
If at the infinite place `w` (with embedding `Φ w`) the entries of `Y` have size at most `c` and
those of `X` at most `(2 f)² N`, then the entries of `Yᴴ Y` and `Yᴴ Y X` have size at most `c³`. -/
lemma New.Space.norm_gram_apply_le_cube {E n : Type} [Field E] [CMType E] [Fintype n] {N : ℕ}
    [NeZero N] {Y X : Matrix n n E} {w : InfinitePlace E}
    (hY : ∀ i j : n, ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N)
    (hX : ∀ i j : n, ‖Φ w (X i j)‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N) (i j : n) :
    ‖Φ w ((Yᴴ * Y) i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
      ‖Φ w ((Yᴴ * Y * X) i j)‖ ≤ shortBasisConst E n N ^ 3 := by
  set c : ℕ := shortBasisConst E n N with hc
  have h_gram (i j : n) : ‖Φ w ((Yᴴ * Y) i j)‖ ≤ card n * (c * c) :=
    norm_map_mul_apply_le (Φ w) (fun i j ↦ by simpa using hY j i) hY i j
  have h_card : card n ≤ c := calc
    card n ≤ (Core.numInfPlaces E * card n) ^ 2 :=
      (Nat.le_mul_of_pos_left _ NeZero.one_le).trans (Nat.le_self_pow two_ne_zero _)
    _ ≤ c := Nat.le_mul_of_pos_left _ (by simp [NeZero.pos])
  constructor
  · calc ‖Φ w ((Yᴴ * Y) i j)‖
      _ ≤ c * (c * c) := (h_gram i j).trans (by gcongr)
      _ = c ^ 3 := by ring
  · calc ‖Φ w ((Yᴴ * Y * X) i j)‖
      _ ≤ card n * (card n * (c * c) * ((2 * Core.numInfPlaces E) ^ 2 * N)) :=
        norm_map_mul_apply_le (Φ w) h_gram hX i j
      -- Here `card n ^ 2 * (2 f) ^ 2 * N = 4 N (f * card n) ^ 2`, which is at most `c`.
      _ = (4 * N * (Core.numInfPlaces E * card n) ^ 2 : ℕ) * (c * c) := by
        push_cast
        ring
      _ ≤ c * (c * c) := by
        rw [hc, shortBasisConst]
        gcongr
        norm_num
      _ = c ^ 3 := by ring

/-- Let `g` be a finite adelic unitary matrix and `Y`, `Z` matrices over `E` such that `g Y` and
`g Z` have entries in the integral finite adeles `Ô E`. Then the entries of `Yᴴ Z` are algebraic
integers. -/
lemma New.Space.isIntegral_conjTranspose_mul_apply {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] (g : Gf E n) {Y Z : Matrix n n E}
    (hY : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Y.map (algebraMap E (𝔸f E))))
    (hZ : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Z.map (algebraMap E (𝔸f E)))) (i j : n) :
    IsIntegral ℤ ((Yᴴ * Z) i j) := by
  -- As `g` is unitary for the form `1`, we have `Yᴴ Z = (g Y)ᴴ (g Z)`.
  have h_int : IsIntMatrix (Ô E) ((Y.map (algebraMap E (𝔸f E)))ᴴ * (1 : Matrix n n (𝔸f E)) *
      Z.map (algebraMap E (𝔸f E))) := by
    rw [← U.gram_invariant g]
    exact (hY.conjTranspose.mul .one).mul hZ
  rw [← algebraMap_mem_Ô]
  simpa [Matrix.mul_apply] using h_int i j

/-- Let `g`, `g'` be double cosets in `StdClasses K₀ = Γ \ G_f / K₀`, with representatives `g.out`,
`g'.out`, and let `Y`, `Y'` in `GL n E` have the same Gram matrix. Put `A = g.out⁻¹ Y` and
`A' = g'.out⁻¹ Y'`. If `A' A⁻¹` has entries in `Ô`, then `g' = g`. -/
lemma New.Space.stdClasses_eq_of_gram_eq {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {g g' : StdClasses (stdLevel E n)} {Y Y' : GL n E} {A A' : GL n (𝔸f E)}
    (hA : A = (g.out⁻¹ : Gf E n) * Y.map (algebraMap E (𝔸f E)))
    (hA' : A' = (g'.out⁻¹ : Gf E n) * Y'.map (algebraMap E (𝔸f E)))
    (h_gram : (Y' : Matrix n n E)ᴴ * Y' = (Y : Matrix n n E)ᴴ * Y)
    (h_int : IsIntMatrix (Ô E) (A' * A⁻¹).val) : g' = g := by
  -- `γ = Y Y'⁻¹` is a rational isometry, since the Gram matrices agree.
  have h_isom : Y * Y'⁻¹ ∈ U (stdSpace E n).J :=
    gram_mul_of_gram_eq rfl (gram_inv_of_gram_eq (by simpa using h_gram))
  let γ : Gf E n := (stdSpace E n).embFin ⟨Y * Y'⁻¹, h_isom⟩
  have hγ_mem : γ ∈ (stdSpace E n).Γf := ⟨_, rfl⟩
  -- We have `g.out = γ g'.out k` with `k = A' A⁻¹`.
  let k : Gf E n := (γ * g'.out)⁻¹ * g.out
  have hk_eq : (k : GL n (𝔸f E)) = A' * A⁻¹ := by simp [k, γ, hA, hA', mul_assoc]
  have hk_mem : k ∈ stdLevel E n := by rwa [mem_stdLevel, hk_eq]
  exact Quotient.out_equiv_out.1 (rel_iff.2 ⟨γ, hγ_mem, k, hk_mem, by simp [k, mul_assoc]⟩)

/-- Let `E` be a CM field with `f` infinite places, `N ≠ 0` a natural number in the different of
`E`, and `r = #n`. Then the set `StdClasses K₀` of double cosets `Γ \ G_f / K₀` has at most
`(1 + 2 c³) ^ (4 f r²)` elements, where `c = shortBasisConst E n N = 6 N (f r)²`. -/
lemma New.Space.card_stdClasses_le {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n] :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by
  -- To a class `g` attach a short basis `Y` of its lattice, the Gram matrix `G = Yᴴ Y` and a
  -- bounded rational matrix `X ≡ (g⁻¹ Y)⁻¹` modulo `Ô`. The pair `(G, G X)` has integral entries
  -- with conjugates of size at most `c ^ 3`, and it determines the class.
  let ι : E →+* 𝔸f E := algebraMap E (𝔸f E)
  have h_basis (g : StdClasses (stdLevel E n)) : ∃ Y : GL n E,
      IsIntMatrix (Ô E) (((g.out⁻¹ : Gf E n) : Matrix n n (𝔸f E)) * Y.val.map ι) ∧
        ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N :=
    exists_short_basis_stdSpace hN_different g.out
  choose Y hY_int hY_le using h_basis
  have h_near (y : 𝔸f E) : ∃ a : E, y - ι a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N := by
    simpa using exists_principal_near_of_mem_differentIdeal NeZero.out hN_different 0 y
  choose approx h_approx_int h_approx_le using h_near
  let A (g : StdClasses (stdLevel E n)) : GL n (𝔸f E) := (g.out⁻¹ : Gf E n) * (Y g).map ι
  let G (g : StdClasses (stdLevel E n)) : GL n E := star (Y g) * Y g
  let X (g : StdClasses (stdLevel E n)) : Matrix n n E := (A g)⁻¹.val.map approx
  -- Both `A g'` and `(A g)⁻¹ - X g` are integral.
  have hA_diff_int (g g' : StdClasses (stdLevel E n)) :
      IsIntMatrix (Ô E) ((A g' * (A g)⁻¹).val - (A g').val * (X g).map ι) := by
    rw [val_mul, ← mul_sub]
    exact (hY_int g').mul fun i j ↦ h_approx_int _
  have hAX (g : StdClasses (stdLevel E n)) : IsIntMatrix (Ô E) ((A g).val * (X g).map ι) := by
    simpa using IsIntMatrix.one.sub (hA_diff_int g g)
  have hYX (g : StdClasses (stdLevel E n)) : IsIntMatrix (Ô E)
      (((g.out⁻¹ : Gf E n) : Matrix n n (𝔸f E)) * (Y g * X g).map ι) := by
    simpa [Matrix.map_mul, ← mul_assoc, A] using hAX g
  -- The invariant of the class `g`: the entries of `G` (for `false`) and of `G X` (for `true`).
  let invariant (g : StdClasses (stdLevel E n)) : Bool × n × n → E :=
    fun (k, i, j) ↦ (bif k then G g * X g else G g : Matrix n n E) i j
  have h_invariant_int (g : StdClasses (stdLevel E n)) (k : Bool) (i j : n) :
      IsIntegral ℤ (invariant g (k, i, j)) := by
    cases k
    · exact isIntegral_conjTranspose_mul_apply _ (hY_int g) (hY_int g) i j
    · simpa [invariant, G, mul_assoc, star_eq_conjTranspose] using
        isIntegral_conjTranspose_mul_apply _ (hY_int g) (hYX g) i j
  have h_invariant_le (g : StdClasses (stdLevel E n)) (k : Bool) (i j : n) (w : InfinitePlace E) :
      ‖Φ w (invariant g (k, i, j))‖ ≤ shortBasisConst E n N ^ 3 := by
    obtain ⟨hG_le, hGX_le⟩ : ‖Φ w (G g i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
        ‖Φ w ((G g * X g) i j)‖ ≤ shortBasisConst E n N ^ 3 :=
      norm_gram_apply_le_cube (hY_le g (Φ w)) (fun i j ↦ h_approx_le _ w) i j
    cases k
    exacts [hG_le, hGX_le]
  have h_invariant_inj : Function.Injective invariant := by
    intro g' g h_eq
    have hG : (G g').val = G g := Matrix.ext fun i j ↦ congrFun h_eq (false, i, j)
    have hGX : G g' * X g' = G g * X g := Matrix.ext fun i j ↦ congrFun h_eq (true, i, j)
    have hX : X g' = X g := (G g).mul_right_inj.1 (by rw [← hGX, hG])
    -- `A g' (A g)⁻¹` is the sum of the integral `A g' (A g)⁻¹ - A g' X g` and `A g' X g'`.
    have h_int : IsIntMatrix (Ô E) (A g' * (A g)⁻¹).val := by
      simpa only [hX, sub_add_cancel] using (hA_diff_int g g').add (hAX g')
    exact stdClasses_eq_of_gram_eq rfl rfl hG h_int
  -- Count the integral vectors with `2 (card n)²` entries whose conjugates are at most `c ^ 3`.
  have h_card : (Set.univ : Set (StdClasses (stdLevel E n))).encard ≤
      ENNReal.ofReal ((1 + 2 * shortBasisConst E n N ^ 3) ^
        (card (Bool × n × n) * Core.numInfPlaces E * 2)) :=
    Filling.encard_le_of_isIntegral_norm_le invariant (by positivity)
      (fun g _ ⟨k, i, j⟩ ↦ ⟨h_invariant_int g k i j, h_invariant_le g k i j⟩)
      h_invariant_inj.injOn
  rw [← Set.ncard_univ, show 4 * Core.numInfPlaces E * card n ^ 2 =
    card (Bool × n × n) * Core.numInfPlaces E * 2 by simp [sq, mul_comm, mul_left_comm]]
  exact ENat.toNat_le_of_le_natCast (mod_cast h_card)

end ClassCountBound

end

end GrhPort4

-- New.UpperBound.Size.Estimates
section GrhPort5

/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.localPrimeSum_eq_tsum`, `New.Data.primeSum_eq_sum_localPrimeSum`: the local sum at `p`
  as a sum over the powers of `p`, and the von Mangoldt sum `New.Data.primeSum` grouped prime by
  prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `New.Data.errorUnit`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, which contains `P.K = ℚ(√-d)` and has `D.f` infinite places.
* `New.Data.loss`: `f a (log b)² / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

section SizeEstimates

namespace New.Data

open Nat ArithmeticFunction Finset Real NumberField Space NeZero Subgroup

variable {P : Parameters} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

/-- The set of primes `p < x₁` with Legendre symbol `(p / d) ≠ 1`, that is the primes below `x₁`
that do not split in `K = ℚ(√-d)`. -/
abbrev smallNonsplitPrimes : Finset ℕ := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

/-- The admissible data `D : Data P` give a CM field `E = D.E`, a modulus `q₁`, the group `D.Φ` of
infinite places of `E`, identified with `(ℤ/q₁)ˣ`, and a weight `κ = D.weight` on `D.Φ`. For an
integer `ν`, `D.placeOfInt ν` is the place of the class of `ν` if `ν` is prime to `q₁`, and the
identity place otherwise; `ν σ` stands for the product `D.placeOfInt ν * σ` of places. Let `χ_K` be
the Legendre symbol modulo the prime `d = P.d`, attached to `K = ℚ(√-d)`. For a prime `p`, a real
`y` and a place `σ`, the local term `s_p(y, σ) = D.localPrimeSum p y σ` equals `∑_{e ≥ 1} (1 - χ_K(p
^ e)) / 2 · (y / p ^ e - κ(-p ^ e σ))₊`. -/
lemma localPrimeSum_eq_tsum {p : ℕ} (hp : p.Prime) (y : ℝ) (σ : D.Φ) :
    D.localPrimeSum p y σ = ∑' e : ℕ, (1 - chiK P.d (p ^ (e + 1))) / 2 *
      (y / p ^ (e + 1) - D.weight (D.placeOfInt (-p ^ (e + 1)) * σ))⁺ := by
  have : Fact p.Prime := ⟨hp⟩
  -- The term `e = 0` vanishes, so the sum can be shifted by one.
  have h_shift (g : ℕ → ℝ) (hg : g 0 = 0) : ∑' e, g e = ∑' e, g (e + 1) :=
    (succ_injective.tsum_eq fun e he ↦ by cases e <;> simp_all).symm
  rw [localPrimeSum, ← tsum_mul_left, h_shift _ (by simp [mem_positivePartnerExponents])]
  refine tsum_congr fun e ↦ ?_
  rw [map_pow, Int.cast_pow, one_sub_chiK_pow_div_two]
  split_ifs <;> simp

/-- For `y ≤ a` and `x₁ ≤ t` we have `(y / t - κ(τ))₊ = 0`, since the weight `κ(τ)` of every
infinite place `τ` is at least `a / x₁`. -/
lemma posPart_div_sub_weight_eq_zero {y t : ℝ} (hy : y ≤ D.a) (ht : D.x₁ ≤ t) (τ : D.Φ) :
    (y / t - D.weight τ)⁺ = 0 := by
  have ht_pos : 0 < t := (exp_pos _).trans_le ht
  refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
  calc y / t ≤ D.a / t := by gcongr
    _ ≤ D.a / D.x₁ := by gcongr
    _ ≤ D.weight τ := (D.weight_mem_Icc τ).1

/-- For a natural number `p ≥ x₁` and `y ≤ a` the local term `D.localPrimeSum p y σ` vanishes,
since every weight is at least `a / x₁`. -/
lemma localPrimeSum_eq_zero {p : ℕ} (hp : D.x₁ ≤ p) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSum p y σ = 0 := by
  simp +contextual [localPrimeSum, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    D.posPart_div_sub_weight_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne'))]

/-- The gain `D.gain p`, which is `m` times a sum of local terms `s_p`, is zero if `p` splits in
`K`, that is `χ_K(p) = 1`, or if `p ≥ x₁`. -/
lemma gain_eq_zero {p : ℕ} (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) : D.gain p = 0 := by
  have h_local_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : D.localPrimeSum p y σ = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSum, positivePartnerExponents_of_split h_split]
    · exact D.localPrimeSum_eq_zero h_large hy σ
  simp [gain, localPrimeSumTotal, h_local_zero le_rfl,
    fun σ : D.Φ ↦ h_local_zero (y := D.weight σ) D.le_of_hasLogBound σ]

/-- The prime sum `D.primeSum y σ = ∑_{1 ≤ ν ≤ a} Λ(ν) (1 - χ_K(ν)) (y / ν - κ(-ν σ))₊`, grouped by
primes. The admissible data `D` give an integer `a`, a real number `x₁` and a weight `κ ≥ a / x₁` on
the group `D.Φ` of infinite places of the field `D.E`, identified with `(ℤ/q₁)ˣ`. Here `-ν σ` is
`D.placeOfInt (-ν) * σ`, where `D.placeOfInt (-ν)` is the place of the class of `-ν` if `ν` is prime
to `q₁` and the identity place otherwise, and `χ_K` is the Legendre symbol modulo the prime
`d = P.d`. For `y ≤ a` the terms with `ν ≥ x₁` vanish, and for `U ≥ x₁` the sum is that of
`2 s_p(y, σ) log p` over the primes `p < U`. -/
lemma primeSum_eq_sum_localPrimeSum {U : ℕ} (hU : ⌈D.x₁⌉₊ ≤ U) {y : ℝ} (σ : D.Φ) (hy : y ≤ D.a) :
    D.primeSum y σ = ∑ p ∈ range U with p.Prime, 2 * D.localPrimeSum p y σ * Real.log p := by
  -- The summand `G` is supported on prime powers below `x₁`; group it by the prime.
  let G (ν : ℕ) : ℝ := Λ ν * (1 - chiK P.d ν) * (y / ν - D.weight (D.placeOfInt (-ν) * σ))⁺
  have h_large (ν : ℕ) (hν : ⌈D.x₁⌉₊ ≤ ν) : G ν = 0 := by
    simp only [G, D.posPart_div_sub_weight_eq_zero hy (ceil_le.1 hν), mul_zero]
  have h_summable : Summable G :=
    summable_of_ne_finset_zero (s := range ⌈D.x₁⌉₊) fun ν hν ↦ h_large ν (by simpa using hν)
  -- `G` vanishes outside `Icc 1 a`, as `Λ 0 = 0` and `⌈x₁⌉₊ ≤ a`.
  have h_outside (ν : ℕ) (hν : ν ∉ Finset.Icc 1 D.a) : G ν = 0 := by
    obtain rfl | h_pos := ν.eq_zero_or_pos
    exacts [by simp [G], h_large ν (by grind [(D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a)])]
  have h_support : Function.support G ⊆ {ν | IsPrimePow ν} := by simp +contextual [G, vonMangoldt]
  -- The powers of `p` contribute `2 s_p(y, σ) log p`, as `Λ (p ^ e) = log p`.
  have h_prime (p : ℕ) (hp : p.Prime) :
      2 * D.localPrimeSum p y σ * Real.log p = ∑' e : ℕ, G (p ^ (e + 1)) := by
    rw [D.localPrimeSum_eq_tsum hp, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun e ↦ ?_
    simp only [G, vonMangoldt_apply_pow e.succ_ne_zero, vonMangoldt_apply_prime hp, cast_pow]
    ring
  calc
    D.primeSum y σ = ∑ ν ∈ .Icc 1 D.a, G ν := by
      simp [primeSum, lambdaKResidueClass, G, Unique.eq_default]
    _ = ∑' ν, G ν := (tsum_eq_sum h_outside).symm
    _ = ∑' (p : Primes) (e : ℕ), G (p ^ (e + 1)) :=
      tsum_eq_tsum_primes_of_support_subset_prime_powers h_summable h_support
    _ = ∑ p ∈ range U with p.Prime, ∑' e, G (p ^ (e + 1)) := by
      rw [← sum_subtype_eq_sum_filter]
      refine tsum_eq_sum fun p hp ↦ (tsum_congr fun e ↦ h_large _ ?_).trans tsum_zero
      exact (hU.trans (not_lt.1 fun h ↦ hp (mem_subtype.2 (mem_range.2 h)))).trans
        (Nat.le_self_pow e.succ_ne_zero _)
    _ = ∑ p ∈ range U with p.Prime, 2 * D.localPrimeSum p y σ * Real.log p :=
      sum_congr rfl fun p hp ↦ (h_prime p (mem_filter.1 hp).2).symm

/-- The number `D.localPrimeSumTotal p`, the sum over the infinite places `τ` of the local terms
`D.localPrimeSum p (D.weight τ) τ`, is nonnegative. -/
lemma localPrimeSumTotal_nonneg (p : ℕ) : 0 ≤ D.localPrimeSumTotal p := by
  refine sum_nonneg fun σ _ ↦ mul_nonneg (piPrimeValuation_pos P.d p).le (tsum_nonneg fun e ↦ ?_)
  positivity

/-- The admissible data `D` give an integer `a` and a weight `κ = D.weight` on the group `D.Φ` of
infinite places of the field `D.E`, identified with `(ℤ/q₁)ˣ`. Let `χ_K` be the Legendre symbol
modulo the prime `d = P.d`, and for a place `τ` put `g_τ(ν) = (1 - χ_K(ν)) (κ(τ) / ν - κ(-ν τ))₊`.
For a prime `p` the number `F(p) = D.localPrimeSumTotal p` is `∑_τ ∑_{e ≥ 1} g_τ(p ^ e) / 2`, and
`D.primeSum κ(τ) τ` is `∑_{1 ≤ ν ≤ a} Λ(ν) g_τ(ν)`. For every finite set `T` of primes,
`∑_{p ∈ T} 2 F(p) log p ≤ ∑_τ D.primeSum κ(τ) τ`. -/
lemma sum_localPrimeSumTotal_mul_log_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, 2 • (D.localPrimeSumTotal p * Real.log p) ≤ ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  -- Enlarge `T` to all primes below a bound `U ≥ x₁`, where equality holds.
  obtain ⟨U, hU⟩ : ∃ U : ℕ, T.sup id ⊔ ⌈D.x₁⌉₊ < U := exists_gt _
  have h_subset : T ⊆ {p ∈ range U | p.Prime} := fun p hp ↦ by
    simpa [hT p hp] using (le_sup (f := id) hp).trans_lt (le_sup_left.trans_lt hU)
  have h_prime_sum (τ : D.Φ) : D.primeSum (D.weight τ) τ =
      ∑ p ∈ range U with p.Prime, 2 * D.localPrimeSum p (D.weight τ) τ * Real.log p :=
    D.primeSum_eq_sum_localPrimeSum (le_sup_right.trans hU.le) τ D.le_of_hasLogBound
  calc ∑ p ∈ T, 2 • (D.localPrimeSumTotal p * Real.log p)
      ≤ ∑ p ∈ range U with p.Prime, 2 • (D.localPrimeSumTotal p * Real.log p) :=
        sum_le_sum_of_subset_of_nonneg h_subset fun p _ _ ↦
          nsmul_nonneg (mul_nonneg (D.localPrimeSumTotal_nonneg p) (Real.log_natCast_nonneg p)) 2
    _ = ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
        simp only [h_prime_sum, localPrimeSumTotal, sum_mul, smul_sum, nsmul_eq_mul, Nat.cast_ofNat,
          mul_assoc]
        exact sum_comm

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-- The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of
columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, and `0` for the others. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  if i = 0 then D.columnCount τ 1 else if i < D.k then D.weight τ else 0

/-- The number of boxes by which row `i` of a lift diagram may exceed its main length:
`b + offWeight + halfGap ^ 2` for the first row (`i = 0`) and `halfGap ^ 2` for the others. Here
`b = D.natB`, `offWeight = ⌊a / ⌊x₁⌋⌋` and `halfGap = D.r ^ 8` is half the gap `D.gap`. -/
def rowSlack (i : ℕ) : ℕ :=
  (if i = 0 then D.natB + D.offWeight else 0) + D.halfGap ^ 2

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.rowSlack i`. -/
lemma diagramWeight_le_rowMainLength_add_rowSlack {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.rowSlack i := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_weight_le_natB : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, rowSlack]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

/-- The integer `D.piMBar` of `K ⊆ ℂ` has norm `M = D.M`, so the image of its conjugate under any
automorphism `σ` of `ℂ` has squared absolute value `M`. -/
lemma norm_map_star_piMBar_sq (σ : ℂ ≃+* ℂ) : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M := by
  let ι : P.K →+* ℂ := σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)
  have hι (z : P.K) : ι z = σ (star z.val) := rfl
  have h_norm : (D.piMBar : P.K) * star (D.piMBar : P.K) = D.M := by
    simpa [M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star
  have h_conj : ‖ι (star (D.piMBar : P.K))‖ = ‖ι D.piMBar‖ := by simp
  calc ‖σ (star (D.piMBar : P.K).val)‖ ^ 2
    _ = ‖ι D.piMBar‖ * ‖ι (star (D.piMBar : P.K))‖ := by rw [h_conj, hι, sq]
    _ = D.M := by rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

/-- Let `M = D.M = p₀ p₁` be the product of the two level primes of the data, let `E = D.E` and let
`Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`, with `γ` Euler's constant and
`rd_E` the root discriminant of `E`. For `l ≤ r + e` the jet size
`D.jetSize l = log l! + l log (M / Ω)`, which measures a derivative of order `l`, is at most
`D.jetSize r + e (log (r + e + 1) + log (M / Ω))`. -/
lemma jetSize_le_add {l r e : ℕ} (hl : l ≤ r + e) :
    D.jetSize l ≤
      D.jetSize r + (Real.log (↑(r + e) + 1) + Real.log (D.M / P.bigOmega D.towerExp)) * e := by
  -- `(r + e)!` is `r!` times `e` factors, each at most `r + e + 1`.
  have h_fact : l ! ≤ r ! * (r + e + 1) ^ e := calc
    l ! ≤ (r + e)! := factorial_le hl
    _ = r ! * (r + 1).ascFactorial e := (factorial_mul_ascFactorial r e).symm
    _ ≤ _ := by grw [ascFactorial_le_pow_add, (r + e).le_succ]
  have h_log_fact : Real.log l ! ≤ Real.log r ! + e * Real.log (↑(r + e) + 1) := by
    simpa (disch := positivity) [log_mul] using log_le_log (by positivity) (cast_le.2 h_fact)
  have h_linear : l * Real.log (D.M / P.bigOmega D.towerExp) ≤
      (r + e) * Real.log (D.M / P.bigOmega D.towerExp) :=
    mul_le_mul_of_nonneg_right (mod_cast hl) (log_nonneg D.le_of_hasLogBound)
  rw [jetSize, jetSize]
  linarith

/-! ### Class counts -/

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  -- The number of classes is at most the class number of the maximal level `K₀ = stdLevel` times
  -- the index of `K ∩ K₀` in `K₀`; both are bounded explicitly.
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel D.E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  have h_index : K.relIndex (stdLevel D.E n) ≤ G ^ (2 * f * r ^ 2) := calc
    _ ≤ (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) :=
      relIndex_le_of_le_left hK h_index_ne
    _ ≤ Ideal.absNorm (Ideal.span {(G : 𝓞 D.E)}) ^ Fintype.card n ^ 2 :=
      relIndex_principalLevel_le NeZero.out
    _ = G ^ (2 * f * Fintype.card n ^ 2) := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
        ← pow_mul]
    _ ≤ G ^ (2 * f * r ^ 2) := by
      gcongr
      exact NeZero.one_le
  -- Apply `Space.card_stdClasses_le` to the number `q₁ * d`, which lies in the different of `E`.
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  have h_class : Nat.card (StdClasses (stdLevel D.E n)) ≤ c ^ (4 * f * r ^ 2) := by
    refine (card_stdClasses_le P.conductor_mem_differentIdeal).trans ?_
    simp only [shortBasisConst, c, f, r]
    gcongr
    simp
  have h_log_c : 4 * f * (r : ℝ) ^ 2 * Real.log c ≤ D.x ^ 29 := by
    simpa only [r, c, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ ↑(Nat.card (StdClasses (stdLevel D.E n)) * K.relIndex (stdLevel D.E n)) := by
      -- Every class for `K` is a class for the maximal level times a coset of `K ∩ K₀` in `K₀`.
      grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel D.E n) K),
        card_prod, ← index, ← relIndex]
    _ ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := mod_cast mul_le_mul' h_class h_index
    _ = exp ((4 * f * r ^ 2 : ℕ) * Real.log c + (2 * f * r ^ 2 : ℕ) * Real.log G) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log (cast_pos.2 (NeZero.pos G))]
    _ ≤ exp (D.x ^ 29 * (1 + .log G)) := by
      push_cast
      grw [h_log_c, h_exponent, mul_add, mul_one]

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  -- `K` contains the principal level of `M * N`, which is `piM * piN` times its conjugate.
  have h_dvd : D.piM * D.piN ∣ ↑(D.M * D.N) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ exp (D.x ^ 29 * (1 + .log ↑(D.M * D.N))) := D.card_stdClasses_le_exp_mul_log _
      (by lia) ((principalLevel_le_of_dvd h_dvd).trans hK)
    _ ≤ exp (D.x ^ 30) := by simpa using D.le_of_hasLogBound

/-! ### The sum of the allowed losses -/

/-- The allowed loss at `p`: it is `2 · D.loss p` for a non-split prime `p < x₁`, else `2 m f b` if
`p` is the level `N`, and `0` otherwise. -/
def allowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  unfold allowedLoss loss
  positivity

/-- If `p ≥ 2` satisfies `D.IsPlusMinusOneModLifts p`, that is `p ≡ ±1` modulo the number `m = D.m`
of lifts, then `p = m c ± 1` for some `c` with `1 ≤ c ≤ p` and `m ≤ 2 p / c`. -/
lemma exists_mul_sub_one_eq_or_mul_add_one_eq {p : ℕ} (hp : 2 ≤ p)
    (hp_mod : D.IsPlusMinusOneModLifts p) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ p ∧ D.m ≤ 2 * p / c ∧ (D.m * c - 1 = p ∨ D.m * c + 1 = p) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, D.m * c = p + 1 ∨ D.m * c + 1 = p := by
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hp_mod <;> exact ⟨c, by omega⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h_two : 2 * c ≤ D.m * c := Nat.mul_le_mul_right c
    (le_trans (by norm_num) D.ten_thousand_le_m)
  exact ⟨c, hc_pos, by omega, (Nat.le_div_iff_mul_le hc_pos).2 (by omega), by omega⟩

/-- The admissible data `D` give a real number `x₁`, integers `x`, `b`, `a = x b`, `m`, a prime `N`
and a field `D.E` with `f` infinite places that contains `K = ℚ(√-d)`, for the prime `d = P.d`. For
every finite set `U` of natural numbers, the sum over `p ∈ U` of the allowed loss at `p` times
`log p` is at most `D.errorUnit = f a (log b)³`. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.errorUnit := by
  classical
  -- Each term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N`, `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
  let J : Finset (ℕ × ℕ) := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  -- `served (c, r)` is the `r`-th of the four numbers served by `c`.
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!
  have h_logX₁_nonneg : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_single {p c r : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ ⌊D.x₁⌋₊) (hr : r < 4)
      (h_served : served (c, r) = p) : T / c ≤ ∑ u ∈ J with served u = p, T / u.1 :=
    single_le_sum (f := fun u : ℕ × ℕ ↦ T / u.1) (a := (c, r)) (fun u _ ↦ by positivity)
      (by simp [J, hc_pos, hc_le, hr, h_served])
  have h_term (p : ℕ) : D.allowedLoss p * .log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    rw [allowedLoss]
    split_ifs with hp hN
    · -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
      obtain ⟨hp_lt, hp_prime, -⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [lt_ceil] using hp
      obtain ⟨c, r, hc_pos, hc_le, hr, h_served, h_factor⟩ : ∃ c r : ℕ, 1 ≤ c ∧ c ≤ p ∧ r < 4 ∧
          served (c, r) = p ∧ (if D.IsPlusMinusOneModLifts p then D.m else 1) ≤ 2 * p / c := by
        split_ifs with hp_mod
        · obtain ⟨c, hc_pos, hc_le, h_factor, h_eq | h_eq⟩ :=
            D.exists_mul_sub_one_eq_or_mul_add_one_eq hp_prime.two_le hp_mod
          exacts [⟨c, 1, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩,
            ⟨c, 3, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩]
        · exact ⟨p, 2, hp_prime.pos, le_rfl, by norm_num, rfl, by simp [hp_prime.pos]⟩
      have hp_pos : (0 : ℝ) < p := cast_pos.2 hp_prime.pos
      have h_log_p : Real.log p ≤ D.logX₁ := by grw [hp_lt, log_exp]
      calc 2 * D.loss p * Real.log p
        _ ≤ 2 * (D.f * D.logB ^ 2 * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [loss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [T, field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          exact D.le_of_hasLogBound (by
            have h1 : (1000000000000 : ℝ) * P.constantBound ≤ Real.log D.logB := D.scale_1'
            have h2 : (0 : ℝ) < Real.log D.logX₁ := D.log_logX₁_pos
            have h3 : (64 : ℝ) ≤ P.constantBound := (D.constantBound_bounds).1
            simp only [ite_true, Bool.false_eq_true, ite_false]
            linarith only [h1, h2, h3])
        _ ≤ _ := h_single (r := 0) le_rfl (le_floor (by simpa)) (by norm_num) hN.symm
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc ∑ p ∈ U, D.allowedLoss p * .log p
    _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_le_sum fun p _ ↦ h_term p,
      sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ ≤ D.errorUnit := D.le_of_hasLogBound

end New.Data

end SizeEstimates

end

end GrhPort5

-- New.OneLift.ComparisonOperator.FirstFactors
section GrhPort6

/-!
# The first factors: P_V along W_j and W^add, integrality and size

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for
the standard definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1
plus signs. This file writes P_V as a sum of products of a polynomial in X and a coordinate of
ζ(z), where X are the variables in the positive basis vectors of W_j and z those in W^add. Each
value of Υ is a double class sum of products of three theta kernels of definite spaces, and this
file bounds these kernels. By `New.Data.exists_isIntegralAndSmall_leftSideSeries`, for one constant
`c″ ≠ 0` the first factors φ″, the complex conjugates of c″Υ, are integral away from the norm of Q
and, if Q is empty, all their images under automorphisms of ℂ are small
(`New.Data.IsIntegralAndSmall`).

## Main definitions and results

* `New.Data.renameRowsCols_stackedDetProd_eq_sum`: P_V as a sum of products of a polynomial in X and
  a coordinate of ζ(z).
* `New.Data.exists_isIntegralAndSmall_leftSideSeries`: for 1 ≤ j ≤ m there is one c ≠ 0, independent
  of i, ϑ and h, such that every first factor y = conj (c · Υ) is integral and small in the sense of
  `New.Data.IsIntegralAndSmall`.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.
* `New.Data.stackedDetProdCoords`: the coordinates of the polynomial map ζ.
* `New.Data.leftSideSeries`: the series Υ, built from theta kernels of definite spaces.

## Relation to the literature

The first factors enter the comparison of twisted theta forms on U(W_j) with twist-free ones,
`New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` in
`New.OneLift.ComparisonOperator.ThreeExchanges`: for every twist, an explicit theta form times a
number is a twist-free function, and the squared modulus of the number is a constant independent of
the twist divided by a product of squared Hecke L-values and powers of norms of places. This file
proves that the first factors are integral off the conductor and small when untwisted. The rank one
case (the lift is a scalar of square modulus an L-value), twisting on a square block and integral
theta data are known in the literature. Related work: T. Yang, Theta liftings and Hecke L-functions,
1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner,
The Rallis inner product formula and p-adic L-functions, 2005.
-/

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

section LineLeftSide

open Matrix MvPolynomial New Rows Finset

/-- The determinant product `New.Rows.stackedDetProd` of the matrices `New.Data.constantRows` for
the short basis `D.shortRows i` at the class chosen by `i` has its columns renamed. `f` renames the
positive indices of W_j, the space of the `j`-th lift with indices `D.RowIndex`. `g` renames the
indices `AddedIndex j` of W^add. The result equals the sum over `l` of the products of two factors:
the letter polynomial (`New.letterPoly`) of the `l`-th unit vector in the letters of sign `1`,
renamed by `f`, and the `l`-th coordinate `New.Data.stackedDetProdCoords`, renamed by `g`. -/
lemma New.Data.renameRowsCols_stackedDetProd_eq_sum {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (i : D.RowChoice) {n : Type*} (f : D.RowIndex → n) (g : AddedIndex j → n) :
    renameRowsCols id (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g)
        (stackedDetProd (posEquiv j) (constantRows j i (D.shortRows i))) =
      ∑ l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus,
        renameRowsCols id f (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
            (untwistedDescentPair j).colsPlus (Pi.single l 1)) *
          renameRowsCols id g (stackedDetProdCoords j i (D.shortRows i) l) := by
  -- The renaming factors through `inFirstCols`: the first columns go to the letters of sign `1` on
  -- `D.RowIndex`, placed by `f`, and the coefficients to the variables on `AddedIndex j`, placed by
  -- `g`.
  have rename_eq : renameRowsCols (id : FirstFactorIndex j → FirstFactorIndex j)
        (f ∘ D.rowIndexOfNumber ∘ Fin.val ⊕ᵥ g) =
      (aevalTower (renameRowsCols id g) fun x : ((_ : D.Φ) × FirstFactorIndex j) × ℕ ↦
          renameRowsCols id f (fockLetters (D.signsW j) (untwistedDescentPair j).numbering 1
            (.X x))).comp
        (inFirstCols (Φ := D.Φ) (p := D.posRank j)) := by
    ext1 ⟨τ, a, s | s⟩
    · -- exactly one index has sign `1` and number `s`, namely `D.rowIndexOfNumber s`
      simp [inFirstCols, fockLetters, descentPair]
      rw [sum_eq_single] <;> grind [rowIndexOfNumber, D.basisNumber.eq_symm_apply, signsW]
    · simp [inFirstCols]
  -- `toPoly_stackedDetProdCoords` expands `inFirstCols (stackedDetProd …)` in the basis
  -- `nablaBasis` with coordinates `stackedDetProdCoords`; both sides become the same double sum, up
  -- to the order of summation.
  rw [rename_eq]
  simp [← toPoly_stackedDetProdCoords, toPoly, letterPoly, dotProduct, mulVec, nablaBasis,
    tableauPoly, minor, smul_eq_C_mul, AlgHom.map_det, Matrix.map, Fintype.linearCombination_apply,
    sum_mul, mul_right_comm _ (rename _ _)]
  exact sum_comm

end LineLeftSide

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- With `M = D.M`, the integer `ϑ.normQ * M ^ c` lies in the ideal of the modulus
`D.twistModulus ϑ c`: the `c`-th power of the product of the chosen places (the places
`D.chosenPlace` of the data) times the product of the places in `ϑ.Q`. -/
lemma normQ_mul_M_pow_mem_modulus {c : ℕ} :
    ↑(ϑ.normQ * D.M ^ c) ∈ (D.twistModulus ϑ c).ideal := by
  -- `D.M` lies in the product `(D.piM)` of the chosen places, and each norm `w.q` in `w`.
  have hM_mem : ↑D.M ∈ ∏ i, (D.chosenPlace i).1 := by
    rw [← span_piM D, mem_span_singleton]
    exact Dvd.intro _ D.piM_mul_star
  rw [TameChar.normQ, ← ϑ.Q.prod_coe_sort FinPlace.q, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  exact mul_mem_mul_rev (pow_mem_pow hM_mem c) (prod_mem_prod fun w _ ↦ absNorm_mem w.1.1)

/-- Replacing the matrix Y by Y·Bᵀ multiplies the matrices `constantRows` on the right by the
transpose of the block diagonal matrix (1, 1, τB, τA) at each τ, whatever A is. -/
lemma constantRows_mul_transpose_eq_mul_fromBlocks (j : D.LiftIndex) (i : D.RowChoice)
    (Y B : Matrix D.FlatIndex D.FlatIndex D.E) (A : Matrix D.CarrierIndex D.CarrierIndex D.E) :
    constantRows j i (Y * Bᵀ) = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((fromBlocks 1 0 0 (fromBlocks B 0 0 A)).map (Φ τ)))ᵀ := by
  ext τ k x z
  -- Write the entry of the product on the right as a sum.
  refine .trans ?_ Matrix.mul_apply.symm
  obtain k | k := k
  · -- A row that is a standard basis vector, in a block where the matrix is the identity.
    obtain z | z | z | z := z
    all_goals
      simp [constantRows, inclMatrix, Matrix.one_apply]
      split <;> simp [Matrix.one_apply, eq_comm]
  · -- A row of τ(Y), supported on the block of B.
    obtain z | z | z | z := z <;> simp [constantRows, Matrix.mul_apply]

/-- Let `q` be the bound on the number of determinants, `n ≤ (10 m + 1) q` a degree with `n ≤ D.M`
and `0 < H ≤ (n ^ n) ^ 3` a denominator. Then the constant `chosenGroupOrder ^ 2`, the two class
numbers, three kernel bounds `exp x₁`, the order of GL_{3m} over the residue ring and the bound on
`H` times the coordinates give at most exp(f m b log² b) after squaring. Here f = `D.f` is the
number of infinite places, b = `D.b` and `D.natB` the weight at the b-places, log b = `D.logB`,
`D.offWeight` the weight at the other places, `D.gap` = 2 r⁸ the gap, x₁ = `D.x₁` the second cut-off
and `D.chosenGroupOrder` a common multiple of the orders of the stabilisers. -/
lemma firstFactorSize_sq_le_exp {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    ‖φ (D.chosenGroupOrder ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
          (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
            (rexp D.x₁ * rexp D.x₁ *
              (rexp D.x₁ * Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
                √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))))) ^ 2 ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- With M = `D.M` and R the residue ring of `D.untwistedModulus 2`: both class numbers are at
  -- most exp(x³⁰), H ≤ n³ⁿ ≤ M³ⁿ, |GL(R)| ≤ |R|^{(3m)²}, and |R| ≤ (M²)^{2e} with
  -- e = `Core.numInfPlaces D.E`. The logarithm of the product is then the left side of `h_scale`,
  -- and with n ≤ (10 m + 1) q the scale inequalities of the data put it below f m b log² b.
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (D.x ^ 30 + (D.x ^ 30 + (D.x₁ + D.x₁ +
          (D.x₁ + 2 * (2 * Core.numInfPlaces D.E * (2 * D.m + D.m) ^ 2) * log D.M +
            (n * 3 * 2 * log D.M / 2 + 9 * ((12 * D.m + 1) * q) * log D.M / 2))))) ≤
      D.f * D.m * D.b * D.logB ^ 2 := by
    grw [hn, hq]
    exact D.le_of_hasLogBound (h_exp := by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      simp only [_root_.max_def]
      push_cast
      simp (disch := first | rfl | decide |
          (by_contra h_nc; linarith only [h_nc, D.scale_1', D.mul_log_logB_le_logX, D.scale_3',
            D.scale_4', D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
            D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
            (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
            (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2])) only
        [ite_eq_left, ite_eq_right]
      linarith only [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
        D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
        D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
        (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
        (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2])
  have h_carrier : card D.CarrierIndex ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  grw [D.card_stdClasses_le_exp principalLevel_le_stdLevel h_carrier,
    D.card_stdClasses_le_exp principalLevel_le_stdLevel h_fin]
  grw [H_le, hn_le_M, card_eq_nat_card, card_GL_le,
    Modulus.card_residueRing_le (levelModulus_ideal_le normQ_mul_M_pow_mem_modulus),
    ← le_exp_of_log_le]
  -- The goals left are the inequality of logarithms, which is `h_scale`, and positivity conditions.
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul,
    toAutChar_one_and_toTwist_one_and_Q_one]
  exact h_scale

/-- Equivariance under rational points. Let Γ and γ' be rational unitary points of the definite
spaces W^add and V″, and let the constant rows built from Y' be those built from Y multiplied by
diag(1, Γ)ᵀ at each place. Then γ'⁻¹, acting on vectors of weight μ⁺, carries the complex conjugate
of the vector l ↦ c 𝖪[H·ζ_l](Γ g, γ' h) for Y' to that of l ↦ c 𝖪[H·ζ_l](g, h) for Y. Here 𝖪 is the
theta kernel `modKernelBilin` of (W^add, V″) for the datum Ψ modulo 𝔪, with both characters
`firstFactorChar ϑ j`, and ζ = `stackedDetProdCoords`. -/
lemma modKernelBilin_stackedDetProdCoords_equivariant (j : D.LiftIndex) (i : D.RowChoice)
    {Y Y' : Matrix D.FlatIndex D.FlatIndex D.E} {𝔪 : Modulus D.E}
    (Ψ : Matrix (FirstFactorIndex j) (AddedIndex j) 𝔪.ResidueRing → ℂ)
    (Γ : U (stdSpace D.E (AddedIndex j)).J) (γ' : U (stdSpace D.E (FirstFactorIndex j)).J)
    (g : Gf D.E (AddedIndex j)) (h : Gf D.E (FirstFactorIndex j)) (c : ℂ) (H : ℤ)
    (h_rows : constantRows j i Y' = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)))ᵀ) :
    (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
          (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪
            (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
          (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ ∘
            (H • stackedDetProdCoords j i Y'))) =
      star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
        (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ ∘
          (H • stackedDetProdCoords j i Y)) := by
  -- The substitution by `γ'⁻¹` and `Γ` carries the coordinates for `Y'`, mixed by the Schur matrix
  -- of `γ'⁻¹`, to those for `Y` up to determinants, and these cancel against the change of the
  -- characters.
  have h_char : (firstFactorChar ϑ j).HasWeight
    (fun τ : D.Φ ↦ firstFactorCharExp j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) := inferInstance
  -- `A`, `B` and `B'` are the images of `γ'⁻¹`, `Γ` and diag(1, Γ) at the infinite places.
  let A (τ : D.Φ) : Matrix (FirstFactorIndex j) (FirstFactorIndex j) ℂ :=
    (↑γ'⁻¹ : Matrix (FirstFactorIndex j) (FirstFactorIndex j) D.E).map (Φ τ)
  let B (τ : D.Φ) : Matrix (AddedIndex j) (AddedIndex j) ℂ :=
    (Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)
  let B' (τ : D.Φ) :
      Matrix (Fin (D.posRank j) ⊕ AddedIndex j) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
    fromBlocks 1 0 0 (B τ)
  have h_subst : twoSidedSubst A B' (stackedDetProd (posEquiv j) (constantRows j i Y')) =
      (∏ τ : D.Φ, ((A τ).det * (B' τ).det) ^ card (DetIndex j τ)) •
        stackedDetProd (posEquiv j) (constantRows j i Y) := by
    rw [h_rows]
    exact twoSidedSubst_stackedDetProd (posEquiv j) (constantRows j i Y) A B'
  -- The kernel of the mixed coordinates for `Y'` at the translated points is the kernel of the
  -- coordinates for `Y` at `(g, h)`.
  let θ' : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
      (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ
  let θ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ
  have h_kernel (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus) :
      θ' (∑ k, schur (untwistedDescentPair j).colsPlus A l k • stackedDetProdCoords j i Y' k) =
        θ (stackedDetProdCoords j i Y l) := by
    refine (modKernelStdSpace_embFin_mul h_char h_char 𝔪 Ψ _ Γ γ' g h).trans ?_
    rw [twoSidedSubst_firstColsCoord A B h_subst]
    -- the powers of the determinants cancel
    simp [θ, A, B, B', ← modKernelBilin_apply, ← map_det, mul_pow,
      ← card_detIndex_add_firstFactorCharExp,
      add_assoc, -card_sum, ← mapMatrix_apply, prod_mul_distrib]
    field [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
  -- On complex conjugates `γ'⁻¹` acts by the Schur matrix of `A`.
  have h_rep (v : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star v) =
        star (schur (untwistedDescentPair j).colsPlus A *ᵥ v) := by
    have h_conj (τ : D.Φ) : ((starRingEnd ℂ).comp (Φ τ)).comp (starRingEnd D.E) = Φ τ :=
      RingHom.ext fun x ↦ by simp [starRingEnd_apply (R := D.E)]
    have hA : A = fun τ : D.Φ ↦
        (GeneralLinearGroup.map (Φ τ) (↑γ'⁻¹ : GL (FirstFactorIndex j) D.E)).val := rfl
    have h_star : conj ∘ star v = v := star_star v
    refine star_injective ((map_weightRep conj γ'⁻¹ (star v)).trans ?_)
    simp [weylRep, h_conj, hA, h_star]
  have h_coords : schur (untwistedDescentPair j).colsPlus A *ᵥ θ' ∘ stackedDetProdCoords j i Y' =
      θ ∘ stackedDetProdCoords j i Y := by
    ext l
    simpa [mulVec, dotProduct] using h_kernel l
  have h_smul (θ₀ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ)
      (Y₀ : Matrix D.FlatIndex D.FlatIndex D.E) :
      θ₀ ∘ (H • stackedDetProdCoords j i Y₀) = H • θ₀ ∘ stackedDetProdCoords j i Y₀ := by
    ext l
    simp only [Function.comp_apply, Pi.smul_apply, map_zsmul]
  rw [h_rep, h_smul, h_smul, mulVec_smul, mulVec_smul, h_coords]

/-- Let `i` be a class with its short basis, whose vectors are the rows of `D.shortRows i`, and let
`γ` be a rational unitary point that moves the representative of the class into the points integral
above `p`. Then the entries of `D.shortRows i * γᵀ` are `p`-integral under every embedding `σ`. -/
lemma norm_shortRows_mul_transpose_le_one (i : D.RowChoice) {p : ℕ} [Fact p.Prime]
    (σ : D.E →+* ℂ_[p]) {γ : U (stdSpace D.E D.FlatIndex).J}
    (hγ : (stdSpace D.E D.FlatIndex).embFin γ * i.classRep ∈ integralAbove D.FlatIndex p)
    (x z : D.FlatIndex) :
    ‖σ ((D.shortRows i * (γ : Matrix D.FlatIndex D.FlatIndex D.E)ᵀ) x z)‖ ≤ 1 := by
  -- With Y = `D.shortRows i`, the matrix γ Yᵀ = (γ g)(g⁻¹ Yᵀ) is a product of integral matrices.
  -- Here g is the representative of the class, and `Z` is g⁻¹ Yᵀ.
  let Z : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E) :=
    ((i.classRep⁻¹ : Gf D.E D.FlatIndex) : Matrix D.FlatIndex D.FlatIndex (𝔸f D.E)) *
      (D.shortRows i)ᵀ.map (algebraMap D.E (𝔸f D.E))
  have hZ_int : IsIntMatrix (Ô D.E) Z :=
    (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.classRep).choose_spec.left
  have hZ_map : IsIntMatrix NormedField.valuation.integer (Z.map (adeleExtension σ)) :=
    fun a b ↦ norm_adeleExtension_le_one σ (hZ_int a b)
  have h_prod : IsIntMatrix NormedField.valuation.integer
      (((γ : Matrix D.FlatIndex D.FlatIndex D.E) * (D.shortRows i)ᵀ).map σ) := by
    simpa [Z, ← Matrix.map_mul, mul_assoc, Function.comp_def] using
      (adeleExtension_mem_intGL σ hγ).isIntMatrix.mul hZ_map
  have h_entry :
      ‖σ (((γ : Matrix D.FlatIndex D.FlatIndex D.E) * (D.shortRows i)ᵀ) z x)‖ ≤ 1 := h_prod z x
  simpa [Matrix.mul_apply, mul_comm] using h_entry

/-- Let v(Y, g, h) be the vector l ↦ conj (c 𝖪[H·ζ_l](g, h)). Here ζ = `stackedDetProdCoords j i Y`,
and 𝖪 is the theta kernel of the standard definite spaces W^add on `AddedIndex j` and V″ on
`FirstFactorIndex j`, with both characters `firstFactorChar ϑ j` for the tame character `ϑ` and a
datum `Ψ` on matrices modulo the modulus `𝔪`. Suppose that v(Y, g', h') has `p`-integral coordinates
under `ιₚ : ℂ → ℂ_[p]` whenever the finite adelic points `g'`, `h'` have integral components at the
primes above `p` (`integralAbove`) and the entries of `Y`, embedded in ℂ by `Φ τ`, are `p`-integral
under `ιₚ ∘ conj`. Let g be the block diagonal point (`U.blockSumOne`) with blocks `1`, the
representative in U(W♭) of the class of `i`, and `w` in U(E^{3m}). Then v(`D.shortRows i`, g, h) has
gauge at most one at every `h` (`weylGauge`): all coordinates of h⁻¹ · ιₚ(v) have norm at most
one. -/
lemma weylGauge_modKernelBilin_stackedDetProdCoords_le_one (j : D.LiftIndex) (i : D.RowChoice)
    {𝔪 : Modulus D.E} (Ψ : Matrix (FirstFactorIndex j) (AddedIndex j) 𝔪.ResidueRing → ℂ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (c : ℂ) (H : ℤ)
    (h_int : ∀ g' ∈ integralAbove (AddedIndex j) p, ∀ h' ∈ integralAbove (FirstFactorIndex j) p,
      ∀ Y : Matrix D.FlatIndex D.FlatIndex D.E,
        (∀ (τ : D.Φ) (x z : D.FlatIndex), ‖ιₚ (conj (Φ τ (Y x z)))‖ ≤ 1) →
        ∀ l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus,
          ‖ιₚ (conj (c * modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j)
            (firstFactorChar ϑ j) 𝔪 Ψ (H • stackedDetProdCoords j i Y l) (1, g') h'))‖ ≤ 1)
    (w : Gf D.E D.CarrierIndex) (h : Gf D.E (FirstFactorIndex j)) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h
      (star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
        (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪
          (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
        Ψ ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤ 1 := by
  -- Weak approximation: rational points move the two blocks and h into the integral points.
  obtain ⟨γ₁, hγ₁, -⟩ := exists_mul_mem_integralAbove p i.classRep 1 (stdSpace D.E D.FlatIndex)
  obtain ⟨γ₂, hγ₂, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace D.E D.CarrierIndex)
  obtain ⟨γ', hγ', -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace D.E (FirstFactorIndex j))
  -- Move `g` by the block matrix Γ; the short basis becomes Y'.
  let g : Gf D.E (AddedIndex j) := U.blockSumOne (1, U.blockSumOne (i.classRep, w))
  let Γ : U (stdSpace D.E (AddedIndex j)).J := U.blockSumOne (1, U.blockSumOne (γ₁, γ₂))
  let Y' : Matrix D.FlatIndex D.FlatIndex D.E :=
    D.shortRows i * (γ₁ : Matrix D.FlatIndex D.FlatIndex D.E)ᵀ
  have hΓ : (stdSpace D.E (AddedIndex j)).embFin Γ * g ∈ integralAbove (AddedIndex j) p :=
    blockSumOne_mul_mem_integralAbove (γ := 1) (by simp) (blockSumOne_mul_mem_integralAbove hγ₁ hγ₂)
  have h_rows : constantRows j i Y' = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i (D.shortRows i) τ k *
        (fromBlocks 1 0 0 ((Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)))ᵀ :=
    constantRows_mul_transpose_eq_mul_fromBlocks ..
  have hY' (τ : D.Φ) (x z : D.FlatIndex) : ‖ιₚ (conj (Φ τ (Y' x z)))‖ ≤ 1 :=
    norm_shortRows_mul_transpose_le_one i ((ιₚ.comp conj).comp (Φ τ)) hγ₁ x z
  -- By equivariance the gauge at h is the gauge of the vector for Y' at the integral point γ' h,
  -- where gauge ≤ 1 means that all coordinates are integral.
  rw [← modKernelBilin_stackedDetProdCoords_equivariant j i Ψ Γ γ' g h c H h_rows,
    ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ hγ']
  exact h_int _ hΓ _ hγ' Y' hY'

/-- Let `ϑ` be a tame character with set of places Q, let ϖ be the product of the chosen places, and
let `u`, `x` be matrices modulo ϖ² and ϖ²Q. The datum `addedDatum ϑ j u x` is `0` or a sum, over
GL_{3m}(O_E/ϖ²), of values of the additive character attached to `u`. For each `n` it has norm at
most one under all ring maps `ℂ → ℂ_[l]` with `l` a prime coprime to `n`
(`New.Seesaw.integralAway`). -/
lemma addedDatum_mem_integralAway {ϑ : D.TameChar} (j : D.LiftIndex)
    (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) (n : ℕ) :
    addedDatum ϑ j u x ∈ Seesaw.integralAway n := by
  -- The values of an additive character of a finite group are roots of unity.
  have h_char (y : Matrix (FirstFactorIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing) :
      traceChar u y ∈ Seesaw.integralAway n := fun l _ _ ι ↦
    ((ι.compAddChar _).norm_apply _).le
  rw [addedDatum]
  split
  · exact sum_mem fun g _ ↦ h_char _
  · exact zero_mem _

/-- Every conjugate of a value of `New.Data.addedDatum`, for a matrix `u` modulo ϖ², has absolute
value at most the order of GL over the residue ring of `D.untwistedModulus 2` (the modulus ϖ², ϖ
the product of the chosen places), the number of terms in the sum defining it. -/
lemma norm_map_addedDatum_le (j : D.LiftIndex)
    (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
      (σ : ℂ ≃+* ℂ)
    (x : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) :
    ‖σ (addedDatum ϑ j u x)‖ ≤ card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) := by
  -- The value is 0 or a sum, over this group, of values of an additive character.
  rw [addedDatum]
  split
  · simpa using! norm_sum_le_of_le univ fun _ _ ↦ ((σ.toRingHom.compAddChar _).norm_apply _).le
  · simp

/-- The ranks of the five spaces in the three kernels are at most the gap `Δ = D.gap`. -/
lemma card_le_gap (j : D.LiftIndex) :
    card (Fin D.m) ≤ D.gap ∧
    card D.CarrierIndex ≤ D.gap ∧
    card (Fin j) ≤ D.gap ∧
    card (FirstFactorIndex j) ≤ D.gap ∧
    card (AddedIndex j) ≤ D.gap := by
  have h_gap : 40 * D.k ≤ D.gap := mod_cast (D.le_of_hasLogBound : (40 * D.k : ℝ) ≤ D.gap)
  grind [card_sum, card_rowIndex, Fintype.card_fin]

/-- Let ζ = `stackedDetProdCoords j i (D.shortRows i)` be the vector of coordinates of the product
of determinants, polynomials in variables indexed by an infinite place in `D.Φ`, a row in
`FirstFactorIndex j` and a column in `AddedIndex j`. Evaluate `H • ζ` at a point `z` whose
`σ`-conjugates are at most `M ^ 4`, where `M = D.M`, and apply `σ`. If `q` bounds the total number
of determinants, the root of the squared norm (`New.weylNormSq`) of the result is at most
`√(H ^ 2 (M ^ 9) ^ ((12 m + 1) q))`, with `m = D.m`. -/
lemma sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice) {q : ℕ}
    (hq : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q) (H : ℤ) (σ : ℂ ≃+* ℂ)
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    (hz : ∀ x : D.Φ × FirstFactorIndex j × AddedIndex j, ‖σ (z x)‖ ≤ D.M ^ 4) :
    √(weylNormSq (σ ∘ eval z ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤
      √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)) := by
  -- The rows `D.shortRows i` form a short basis, so their entries are small too.
  have hY_small (ψ : D.E →+* ℂ) (x y : D.FlatIndex) :
      ‖ψ (D.shortRows i x y)‖ ≤ Space.shortBasisConst D.E D.FlatIndex (P.q₁ D.towerExp * P.d) :=
    (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.1.out).choose_spec.2 ψ y x
  have hY_le (τ : D.Φ) (x y : D.FlatIndex) : ‖σ (Φ τ (D.shortRows i x y))‖ ≤ D.M ^ 4 :=
    (hY_small (.comp σ (Φ τ)) x y).trans (by simpa using D.le_of_hasLogBound)
  have h_coords : weylNormSq ((σ : ℂ →+* ℂ) ∘ eval z ∘ stackedDetProdCoords j i (D.shortRows i)) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ)) :=
    weylNormSq_comp_eval_stackedDetProdCoords_le j i (D.shortRows i) hY_le hz
  have h_smul : eval z ∘ (H • stackedDetProdCoords j i (D.shortRows i)) =
      (H : ℂ) • eval z ∘ stackedDetProdCoords j i (D.shortRows i) := by simp [funext_iff]
  -- The scalar `H` multiplies the squared norm by `H ^ 2`, and `M ^ 9 ≥ 1` lets `q` replace the
  -- number of determinants.
  grw (transparency := default) [h_smul, weylNormSq_comp_smul, h_coords, hq]
  · simp
  · exact D.le_of_hasLogBound

/-- Duality for a vector `v` of homogeneous polynomials of degree `n`. Its coordinates are indexed
by the basis `WeylIndex N κ` of the Weyl module of GL_N whose diagram at each `τ : T` has `κ τ h`
columns of height `h`. The norm of a coordinate vector is the square root of `weylNormSq`, its
squared norm for the positive definite Hermitian form of the Gram matrix. Let `σ` be a ring
automorphism of ℂ. Suppose that the `σ`-conjugates of the values of `v` on a set `S` have norm at
most `B`. Suppose also that a linear form `θ` has `‖σ (θ Q)‖ ≤ C` for every homogeneous `Q` of
degree `n` with `‖σ (Q z)‖ ≤ B` on `S`. Then the `σ`-conjugate of `θ ∘ v` has norm at most `C`. -/
lemma sqrt_weylNormSq_comp_le_of_eval_le {T N ι : Type} [Fintype T] [DecidableEq T] [Fintype N]
    [DecidableEq N] {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ) (θ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    {v : WeylIndex N κ → MvPolynomial ι ℂ} {n : ℕ} {S : Set (ι → ℂ)} {B C : ℝ}
    (hv_hom : ∀ l : WeylIndex N κ, (v l).IsHomogeneous n)
    (hv_le : ∀ z ∈ S, √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    (hθ : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous n → (∀ z ∈ S, ‖σ (Q.eval z)‖ ≤ B) →
      ‖σ (θ Q)‖ ≤ C) :
    √(weylNormSq (σ ∘ θ ∘ v)) ≤ C := by
  -- Test against a functional f of norm at most one, and apply `hθ` to Q = ∑ f l • v l.
  refine sqrt_weylNormSq_le_of_dual σ fun f hf ↦ ?_
  have hQ_hom : (∑ l, f l • v l).IsHomogeneous n :=
    (homogeneousSubmodule ι ℂ n).sum_mem fun l _ ↦ Submodule.smul_mem _ (f l) (hv_hom l)
  have hQ_le (z : ι → ℂ) (hz : z ∈ S) : ‖σ ((∑ l, f l • v l).eval z)‖ ≤ B := by
    simpa [dotProduct] using (hf (eval z ∘ v)).trans (hv_le z hz)
  simpa [dotProduct] using hθ _ hQ_hom hQ_le

/-- Let `p` be a prime with an embedding `ιₚ : ℂ → ℂ_[p]` (`PadicPlace p`). A vector `y` of weight
μ⁺ = `(untwistedDescentPair j).colsPlus` is `p`-integral at `h` if `weylGauge μ⁺ 0 h y ≤ 1`: all
coordinates of h⁻¹ · ιₚ(y) have norm at most one. Let every `f w v` be `p`-integral at `h`. Then so
is their double class sum over U(E^{3m}) and U(E^m) (`stdClassSum`, the sum of the values at class
representatives divided by the orders of the stabilisers), multiplied by the square of
`D.chosenGroupOrder`, which is a common multiple of these orders. -/
lemma weylGauge_stdClassSum_stdClassSum_le_one {j : D.LiftIndex} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (h : Gf D.E (FirstFactorIndex j))
    {f : Gf D.E D.CarrierIndex → Gf D.E (Fin D.m) →
      WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hf : ∀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)),
      weylGauge (untwistedDescentPair j).colsPlus 0 h (f w v) ≤ 1) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h
      ((D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
          stdClassSum (stdLevel D.E (Fin D.m)) (f w)) ≤ 1 := by
  -- Each of the two class sums takes one factor `D.chosenGroupOrder`, a multiple of the orders of
  -- all the stabilisers.
  let A : ℕ := D.chosenGroupOrder
  have h_carrier : card D.CarrierIndex ≤ 2 * D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ 2 * D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_inner (w : Gf D.E D.CarrierIndex) :
      weylGauge (untwistedDescentPair j).colsPlus 0 h
        ((A : ℂ) • stdClassSum (stdLevel D.E (Fin D.m)) (f w)) ≤ 1 := by
    simpa [A] using weylGauge_classSum_le_one h (card_classAut_dvd_chosenGroupOrder h_fin le_rfl)
      (c := 1) (f := f w) fun v ↦ by simpa using hf w v
  simpa [A, sq] using
    weylGauge_classSum_le_one h (card_classAut_dvd_chosenGroupOrder h_carrier le_rfl) h_inner

/-- Let `q` = |D.Φ| (natB + offWeight + Δ + m Δ) be the bound on the number of determinants, with
the weights `D.natB`, `D.offWeight` and the gap Δ = `D.gap`. Let `n ≤ (10 m + 1) q`, `n ≤ M` for
M = `D.M`, and `0 < H ≤ (n ^ n) ^ 3`. Let every vector `F w v` have `φ`-conjugate of norm at most
exp(3 x₁) |GL_{3m}(O_E/ϖ²)| √(H² M^{9 (12 m + 1) q}), where x₁ = `D.x₁` is a size parameter of the
data and ϖ² = `D.untwistedModulus 2` is the square of the product of the chosen places. Then the
double class sum of `F`, multiplied by the square of `D.chosenGroupOrder` (a common multiple of the
orders of the stabilisers), has `φ`-conjugate of squared norm at most exp(f m b log² b), for the
number f = `D.f` of infinite places, the weight b = `D.b` and log b = `D.logB`. -/
lemma weylNormSq_stdClassSum_stdClassSum_le {j : D.LiftIndex} {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ)
    {F : Gf D.E D.CarrierIndex → Gf D.E (Fin D.m) →
      WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hF : ∀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)),
      √(weylNormSq (φ ∘ F w v)) ≤ rexp D.x₁ * rexp D.x₁ *
        (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
          √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))) :
    weylNormSq (φ ∘ ((D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
          stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- Each class sum multiplies the bound by its class number; the rest is numerical.
  have h_sum : √(weylNormSq (φ ∘ stdClassSum (stdLevel D.E D.CarrierIndex)
        fun w : Gf D.E D.CarrierIndex ↦ stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
        (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
        (rexp D.x₁ * rexp D.x₁ *
          (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
            √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))))) :=
    sqrt_weylNormSq_classSum_le φ fun w ↦ sqrt_weylNormSq_classSum_le φ (hF w)
  grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 h_sum).2]
  exact firstFactorSize_sq_le_exp hq hn hn_le_M H_pos H_le φ

/-- The vector `y` of weight `(untwistedDescentPair j).colsPlus` is integral at `h` away from the
norm `ϑ.normQ` of Q (the product of the norms of the places in `ϑ.Q`), and has small conjugates if
`ϑ.Q` is empty: the bound is exp(f m b log² b), for the number f = `D.f` of infinite places, the
weight b = `D.b` and log b = `D.logB`. -/
structure IsIntegralAndSmall (ϑ : D.TameChar) (j : D.LiftIndex) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) : Prop where
  /-- `y` is `p`-integral at `h` for every prime `p` that does not divide `ϑ.normQ`. -/
  weylGauge_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h y ≤ 1
  /-- If `ϑ.Q` is empty, all conjugates of `y` have squared norm at most exp(f m b log² b). -/
  weylNormSq_le (hQ : ϑ.Q = ∅) (φ : ℂ ≃+* ℂ) :
    weylNormSq (φ ∘ y) ≤ Real.exp (D.f * D.m * D.b * D.logB ^ 2)

/-- Let `ϑ` be a tame character and χ′ = χ^j ϑ, where χ = `D.chiM` is the fixed character of U(1)(𝔸)
of weight `0` and tame part `D.chiMLocal`. Take the theta kernel of the standard definite spaces
(E^m, E^{3m}) with characters χ′ and `1`, unit modulus, datum `1` and polynomial `1`, and a constant
`c` that normalises such kernels. For every prime `p` with an embedding `ιₚ : ℂ → ℂ_[p]`, the image
of `c` times the kernel has norm at most one at all finite adelic points `v`, `w`. -/
lemma norm_mul_modKernelStdSpace_twistedChiMPow_le_one {ϑ : D.TameChar} {j : D.LiftIndex} {c : ℂ}
    (hc : IsModKernelScale (Fin D.m) D.CarrierIndex D 0 c) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v) w)‖ ≤ 1 := by
  -- Move v and w into the integral points; the kernel does not change, as the polynomial is 1 and
  -- both characters have weight 0.
  obtain ⟨γv, hγv, -⟩ := exists_mul_mem_integralAbove p v 1 (stdSpace D.E (Fin D.m))
  obtain ⟨γw, hγw, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace D.E D.CarrierIndex)
  have h_char := twistedChiMPow_hasWeight ϑ j
  have h_inv : modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E)
      1 1 (1, (stdSpace D.E (Fin D.m)).embFin γv * v)
        ((stdSpace D.E D.CarrierIndex).embFin γw * w) =
      modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
        (1, v) w := by
    simp [modKernelStdSpace_embFin_mul h_char .one]
  rw [← h_inv]
  exact hc.norm_le_one (q := 1) h_char .one Submodule.mem_top (by simp) (isHomogeneous_one _ _)
    p.coprime_one_right hγv hγw (one_mem _)

/-- Take the theta kernel `modKernelStdSpace` of (E^j, V″), with V″ the standard definite space on
the index set `FirstFactorIndex j`, for the characters `1` and `b`, a datum `Ψ` modulo `𝔪` and the
polynomial `1`. Let `c` be a constant that normalises such kernels. Let `b` have weight `e` at the
infinite places `D.Φ` and tame part `ψ`, a character of the residue field `ResField w` at each
finite place `w`. Let `𝔪` contain `q * D.M ^ 2`, with `D.M` the integer `M` of the data. Let the
values of `Ψ` have norm at most one under all ring maps `ℂ → ℂ_[l]` with `l` a prime coprime to `q`.
Let `p` be a prime coprime to `q`, and let `h` lie in `Gf D.E (FirstFactorIndex j)`, the finite
adelic unitary group of V″. Then the image under `ιₚ : ℂ → ℂ_[p]` of `c` times the kernel at `1` and
`h` has norm at most one. -/
lemma norm_mul_modKernelStdSpace_one_le_one {j : D.LiftIndex} {c : ℂ}
    (hc : IsModKernelScale (Fin j) (FirstFactorIndex j) D 0 c) {b : AutChar D.E} {e : D.Φ → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (hb : b.HasWeight e ψ) {q : ℕ}
    {𝔪 : Modulus D.E} (h𝔪 : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    {Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) (h : Gf D.E (FirstFactorIndex j)) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 (1, 1) h)‖ ≤ 1 := by
  -- Move h into the integral points; the kernel does not change, as the polynomial and the first
  -- character are 1.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace D.E (FirstFactorIndex j))
  have h_inv : modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 1
      ((stdSpace D.E (FirstFactorIndex j)).embFin γ * h) =
      modKernelStdSpace (stdSpace D.E (Fin j)) 1 b 𝔪 Ψ 1 1 h := by
    simpa [Prod.mk_one_one] using modKernelStdSpace_embFin_mul .one hb 𝔪 Ψ 1 1 γ 1 h
  simpa [h_inv, Prod.mk_one_one] using
    hc.norm_le_one .one hb h𝔪 hΨ (isHomogeneous_one _ _) hp (one_mem _) hγ (one_mem _)

/-- Expansion of the conjugate of a multiple of the series Υ = `leftSideSeries ϑ j (u, i) h`, for a
tame character `ϑ`, a matrix `u` modulo ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen
places) and a class with rows `i`. Let g = `D.chosenGroupOrder`, a common multiple of the orders of
the stabilisers. There is `c` of modulus one, depending only on `j`, such that the conjugate of g²
c₂ H c₀ conj(c₁) c Υ is g² times a double class sum over U(E^{3m}) and U(E^m) of conjugates of
products of three theta kernels of definite spaces: `k₀` of (E^m, E^{3m}), the conjugate of `k₁` of
(E^j, V″), and c₂ times the kernel of (W^add, V″) at the polynomial vector
`H • stackedDetProdCoords j i (D.shortRows i)`, formed with a short basis of the class. V″ and W^add
are the spaces on `FirstFactorIndex j` and `AddedIndex j`, and the last two kernels have modulus
ϖ²Q. Here `Ψ x` is the conjugate, at `normNegOne • x` (a chosen element of norm −1, reduced), of the
indicator of the matrix of the inclusion E^j → V″ (`inclMatrix`), and `b'` is the inverse of the
character `firstFactorChar ϑ j` times the power rank V″ of `upsilonU1` (υ on the norm-one ideles).
The scalars `c₀`, `c₁`, `c₂` and the integer `H` are arbitrary. -/
lemma exists_star_leftSideSeries_eq_classSum (j : D.LiftIndex) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (c₀ c₁ c₂ : ℂ) (H : ℤ)
      (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
      (i : D.RowChoice) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      let Ψ : Matrix (FirstFactorIndex j) (Fin j) (D.twistModulus ϑ 2).ResidueRing → ℂ := fun x ↦
        (conj ∘ Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1)
          ((D.twistModulus ϑ 2).normNegOne • x)
      let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
        (FirstFactorIndex j)
      let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
        c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
          (1, v) w
      let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' (D.twistModulus ϑ 2) Ψ 1
        (1, 1) h
      star ((D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c : ℂ) •
          leftSideSeries ϑ j (u, i) h) =
        (D.chosenGroupOrder ^ 2 : ℂ) •
          stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
            stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
              star ((k₀ v w * conj k₁) • c₂ •
                modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
                  (firstFactorChar ϑ j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
                  (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
                  (addedDatum ϑ j u) ∘
                (H • stackedDetProdCoords j i (D.shortRows i))) := by
  -- The first factor of Υ, a kernel of ((E^j)⁻, V″), is a multiple of conj k₁. The other factor is
  -- a double class sum once `carrierCoeff` is expanded. Then conjugate term by term.
  obtain ⟨c, hc, h_neg⟩ :=
    exists_conj_modKernel_eq_mul_modKernel_neg (stdSpace D.E (Fin j))
      (stdSpace D.E (FirstFactorIndex j))
  refine ⟨c, hc, fun c₀ c₁ c₂ H u i ϑ h ↦ ?_⟩
  intro Ψ b' k₀ k₁
  ext l
  have h_char : b'⁻¹ * WeilData.upsilonU1 ^ card (FirstFactorIndex j) = firstFactorChar ϑ j := by
    rw [← Nat.card_eq_fintype_card, mul_inv, inv_inv, inv_mul_cancel_right]
  have h_first : conj k₁ = conj c₁ * c *
      modKernelStdSpace (stdSpace D.E (Fin j)).neg (WeilData.upsilonU1 ^ j.val)
        (firstFactorChar ϑ j) (D.twistModulus ϑ 2)
        (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (inl ∘ inr ∘ inl)) 1) 1 1 h := by
    rw [map_mul, h_neg, h_char, mul_assoc]
    simp [Ψ, Prod.mk_one_one]
  -- `θ w` is the kernel of (W^add, V″) at the coordinate `l` of ζ.
  let θ (w : Gf D.E D.CarrierIndex) : ℂ :=
    modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2) (addedDatum ϑ j u) (stackedDetProdCoords j i (D.shortRows i) l)
      (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) h
  have h_series : c₂ * H * c₀ * conj c₁ * c * leftSideSeries ϑ j (u, i) h l =
      stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
        stdClassSum (stdLevel D.E (Fin D.m)) fun v : Gf D.E (Fin D.m) ↦
          k₀ v w * conj k₁ * (c₂ * (H * θ w)) := by
    simp only [leftSideSeries, carrierCoeff, classSum_mul, mul_classSum, h_first, k₀, θ]
    ac_rfl
  -- Class sums of vectors are computed coordinate by coordinate.
  have h_coord {n : Type} [Fintype n] [DecidableEq n]
      (F : Gf D.E n → WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      stdClassSum (stdLevel D.E n) F l = stdClassSum (stdLevel D.E n) fun g : Gf D.E n ↦ F g l :=
    map_classSum (Pi.evalAddMonoidHom (fun _ ↦ ℂ) l) F
  have h_scalar : D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c *
      leftSideSeries ϑ j (u, i) h l =
        D.chosenGroupOrder ^ 2 * (c₂ * H * c₀ * conj c₁ * c * leftSideSeries ϑ j (u, i) h l) := by
    ring
  rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, h_scalar, h_series]
  simp [h_coord, map_classSum, θ, ← Int.cast_smul_eq_zsmul ℂ H]

/-- For 1 ≤ j ≤ m there is one c ≠ 0, independent of i, ϑ and h, such that every vector y = conj
(c · Υ) is integral and small in the sense of `New.Data.IsIntegralAndSmall`: for every prime p that
does not divide `ϑ.normQ`, the product of the norms of the places in `ϑ.Q`, the coordinates of
h⁻¹ · ιₚ(y) are `p`-integral (`New.weylGauge` ≤ 1), and if `ϑ.Q = ∅`, every conjugate φ ∘ y,
φ ∈ Aut(ℂ), has squared norm at most exp(f m b log² b), with the number f = `D.f` of infinite
places, m = `D.m`, the weight b = `D.b` and log b = `D.logB`. -/
lemma exists_isIntegralAndSmall_leftSideSeries (j : D.LiftIndex) :
    ∃ c ≠ (0 : ℂ), ∀ (i : ChoiceIndex j) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      IsIntegralAndSmall ϑ j h (star (c • leftSideSeries ϑ j i h)) := by
  -- Write the vector y as a double class sum of terms conj(k₀ · conj k₁ · k₂), three kernels of
  -- definite pairs, each made integral by a constant from `exists_ne_zero_isModKernelScale`;
  -- the last is evaluated on H·`stackedDetProdCoords`. Integrality: move the classes into the
  -- p-integral points and multiply the three bounds. Size: bound each term by duality, count the
  -- classes, via `weylNormSq_stdClassSum_stdClassSum_le`. `q` bounds the total number of
  -- determinants, over the infinite places.
  let q : ℕ := card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  -- The degree n ≤ (10 m + 1) q and the denominator 0 < H ≤ n³ⁿ of ζ: by `h_denom`, each
  -- `H • stackedDetProdCoords j i Y l` is homogeneous of degree n, with coefficients in every
  -- subring of ℂ that contains the conjugates of the entries of `Y`.
  obtain ⟨n, hn, H, H_pos, H_le, h_denom⟩ :=
    exists_isHomogeneousOverEntries_smul_stackedDetProdCoords j
  grw [h_detCount] at hn
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  -- The constants of the three kernels: by `K₀`, `K₁`, `K₂`, cᵢ times the kernel is integral at
  -- p-integral points and has bounded conjugates.
  obtain ⟨c₀, hc₀, K₀⟩ := exists_ne_zero_isModKernelScale (Fin D.m) D.CarrierIndex D 0
  obtain ⟨c₁, hc₁, K₁⟩ := exists_ne_zero_isModKernelScale (Fin j) (FirstFactorIndex j) D 0
  obtain ⟨c₂, hc₂, K₂⟩ := exists_ne_zero_isModKernelScale (AddedIndex j) (FirstFactorIndex j) D
    n
  obtain ⟨c, hc, h_expand⟩ := exists_star_leftSideSeries_eq_classSum j
  let scale : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c
  refine ⟨scale, ?_, ?_⟩
  · simp [scale, H_pos.ne', ne, ← norm_pos_iff, hc, hc₀, hc₁, hc₂]
  intro ⟨u, i⟩ ϑ h
  -- The characters and the data of the kernels; the data are integral away from `ϑ.normQ`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
    (FirstFactorIndex j)
  have hb : (firstFactorChar ϑ j).HasWeight (firstFactorCharExp j + -D.liftWeight j ·)
    (D.liftTamePart ϑ j) :=
    inferInstance
  have hb' : b'.HasWeight _ (D.liftTamePart ϑ j)⁻¹ := hb.inv.mul_upsilonU1_pow _
  let Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix 𝔪.ResidueRing (inl ∘ inr ∘ inl)) 1) (𝔪.normNegOne • x)
  have hΨ (x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing) :
    Ψ x ∈ Seesaw.integralAway ϑ.normQ := by
    simp [Ψ, apply_ite, Pi.single_apply]
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal := normQ_mul_M_pow_mem_modulus
  -- The kernels: `k₀`, `k₁` with their constants, and `θ w` as a linear map on polynomials.
  let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
    c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v)
      w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' 𝔪 Ψ 1 (1, 1) h
  let θ (w : Gf D.E D.CarrierIndex) : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ]
    ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
      (addedDatum ϑ j u)
  have hy : star (scale • leftSideSeries ϑ j (u, i) h) =
      (D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w ↦
          stdClassSum (stdLevel D.E (Fin D.m)) fun v ↦
          star ((k₀ v w * conj k₁) • c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i))) :=
    h_expand c₀ c₁ c₂ H u i ϑ h
  rw [hy]
  refine ⟨fun p _ _ hp ↦ ?_, fun hQ_empty φ ↦ ?_⟩
  · -- Integrality of each term of the double class sum.
    refine weylGauge_stdClassSum_stdClassSum_le_one h fun w v ↦ ?_
    -- The vector is a complex conjugate, so its factors are read at the place ι = `ιₚ ∘ conj`.
    let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
    have int₀ : ‖ι (k₀ v w)‖ ≤ 1 :=
      let _ : PadicPlace p := ⟨ι⟩
      norm_mul_modKernelStdSpace_twistedChiMPow_le_one K₀ v w
    have int₁ : ‖ιₚ k₁‖ ≤ 1 := norm_mul_modKernelStdSpace_one_le_one K₁ hb' h𝔪 hΨ hp h
    have gauge₂ : weylGauge (untwistedDescentPair j).colsPlus 0 h
        (star (c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤ 1 := by
      refine weylGauge_modKernelBilin_stackedDetProdCoords_le_one j i _ c₂ H
        (fun g' hg' h' hh' Y hY l ↦ ?_) w h
      let _ : PadicPlace p := ⟨ι⟩
      exact K₂.norm_le_one hb hb h𝔪 (addedDatum_mem_integralAway j u · ϑ.normQ)
        (isHomogeneous_iff_aeval_smul_X.2 (h_denom i Y l).aeval_smul_X) hp hg' hh'
        ((h_denom i Y l).mem_range _ hY)
    rw [star_smul, weylGauge_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans gauge₂
    simpa [ι] using (mul_le_of_le_one_left (norm_nonneg _) int₀).trans int₁
  · -- Size. With σ = φ ∘ conj, bound the σ-conjugates of the three kernels.
    let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    have h_level : ϑ.normQ = 1 := by simp [hQ_empty]
    rw [h_level, one_mul] at h𝔪
    obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
    have size₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ‖σ (k₀ v w)‖ ≤ rexp D.x₁ := by
      simpa [k₀] using K₀.norm_map_le hm h_carrier (Nat.zero_le _) (twistedChiMPow_hasWeight ϑ j)
        .one
        (𝔪 := unitModulus D.E) (Ψ := 1) (A := 1) (B := 1) Submodule.mem_top (by simp)
        (isHomogeneous_one _ _) σ (by simp) v w
    have size₁ : ‖σ (conj k₁)‖ ≤ rexp D.x₁ := by
      simpa [k₁] using K₁.norm_map_le hj h_first (Nat.zero_le _) .one hb' h𝔪 (Ψ := Ψ) (A := 1)
        (B := 1) (by simp [Ψ, apply_ite, ite_apply, Pi.single_apply]) (isHomogeneous_one _ _)
        (starRingAut.trans σ) (by simp) 1 h
    -- N bounds the datum `addedDatum`, and B the vector H·`stackedDetProdCoords` at small points.
    let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
    let B : ℝ := √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))
    -- By duality it is enough to bound the kernel at every Q that is small at the small points.
    refine weylNormSq_stdClassSum_stdClassSum_le rfl hn hn_le_M H_pos H_le φ fun w v ↦
      sqrt_weylNormSq_comp_le_of_eval_le σ ((k₀ v w * conj k₁) • c₂ • θ w)
        (S := {z | ∀ x, ‖σ (z x)‖ ≤ D.M ^ 4})
        (fun l ↦ isHomogeneous_iff_aeval_smul_X.2 (h_denom i (D.shortRows i) l).aeval_smul_X)
        (fun z hz ↦ sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le j i h_detCount H σ hz)
        fun Q hQ_hom hQ_le ↦ ?_
    have size₂ : ‖σ (c₂ * θ w Q)‖ ≤ rexp D.x₁ * N * B :=
      K₂.norm_map_le h_added h_first hn_le_M hb hb h𝔪 (norm_map_addedDatum_le j u) hQ_hom σ hQ_le
        _ h
    simpa [mul_assoc] using norm_mul_le_of_le (norm_mul_le_of_le (size₀ v w) size₁) size₂

end New.Data

end

end GrhPort6

-- New.OneLift.ComparisonOperator.ThreeExchanges
section GrhPort7

/-!
# Three exchanges: the carrier, the third exchange and its left side as a theta series

The exchange identity (`New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`) is applied three
times, until only a number is left of the twist. The first two exchanges evaluate a class sum of
twisted square kernels on the space S of signature (2m, m) as a multiple of the carrier φ° =
`New.Rows.carrierForm`, the theta lift of the constant function 1 from the definite group U(0, m) to
U(S). The third exchange equates a multiple of a double class sum of kernels with 𝖥_i =
`New.Data.choiceFn j i`, the function on U(W_j) given by the integral of the carrier against a theta
kernel. The modulus of the product of the three constants is given by the product Γ_j of Hecke
values at three pairs (ν, z) of a character and an integer.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exchangePair`: three pairs for each `1 ≤ j ≤ m`, indexed by `none` and the two signs.
* `New.Data.heckeValueProd`: the product `Γ_j` of the values `Exchange.lValueProd` at the inverses
  of the characters of these pairs, twisted by a tame character or its inverse. It is not divided by
  its value at the trivial twist.
* `New.Rows.exists_mul_stdClassSum_eq_carrierForm`, from the first two exchanges: for even `m` and a
  character c of weight 0 that is tame for (𝔪, χ), the carrier is a constant γ of known size times a
  class sum of `New.Rows.carrierCoeff` times a theta kernel twisted by χ∘det.
* `New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`: for even `m`, if there is a tame
  character of weight 0, the carrier lies in `New.Rows.rapidOfLevel` for every level. So it has full
  level and is rapidly decreasing. It is also holomorphic.
* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Data

open WeilData

variable {P : Parameters} (D : Data P)

/-- The point `z_±` of the pair of sign `s`: it is `m` for `s = 1` and `m / 2` for `s = -1`. -/
def signPoint (s : ℤˣ) : ℕ := if s = 1 then D.m else D.m / 2

/-- The number `z_* = 7 (m / 2) + k / 2`, the point of the pair of the third exchange. Here
`k = r + 1 - m` is the rank of the source. -/
def mainPairPoint : ℕ := 7 * (D.m / 2) + D.k / 2

/-- The rank `k` of the source satisfies `k + 6 ≤ t`, for `t = 5 r`. -/
lemma k_add_six_le_t : D.k + 6 ≤ D.t :=
  (Nat.add_le_add_right D.k_le_r 6).trans D.r_add_six_le_t

lemma signPoint_mem_Icc (s : ℤˣ) : D.signPoint s ∈ Set.Icc 1 D.t := by
  grind [signPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

/-- The point `z_* = D.mainPairPoint`, the point of the pair of the third exchange, lies in the
closed interval from `1` to `t = 5 r`. -/
lemma mainPairPoint_mem_Icc : D.mainPairPoint ∈ Set.Icc 1 D.t := by
  grind [mainPairPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

/-- The weight `w j v = D.liftWeight j v` of the character of the `j`-th lift at an infinite
place `v` is at least `k + t + 1`, with `k` the rank of the source and `t = 5 r`. This holds for
every natural number `j`. -/
lemma k_add_t_add_one_le_liftWeight (j : ℕ) (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by
  grind [D.liftWeight_eq, D.k_add_t_add_one_le_halfGap]

variable {D} (j : D.LiftIndex)

/-- For a lift index `j`, that is `1 ≤ j ≤ m`, the weight `D.liftWeight j v` of the character of
the `j`-th lift at an infinite place `v` is at most `4 b`, where `b = D.b` is the real number
`exp D.logB` of the data. -/
lemma liftWeight_le_four_mul_b (v : D.Φ) : D.liftWeight j v ≤ 4 * D.b := by
  have hb_pos : 0 < D.b := Real.exp_pos D.logB
  linarith [D.liftWeight_le_two_mul_b (j := j) (by grind) v]

/-- For a lift index `j`, let `n = j + (t - 11 m - 1) / 2`; this is the exponent of the splitting
character `υ` in the character `ν_j = μ_j⁰ υ ^ n` of `exchangePair`. At every infinite place `v`,
the weight `D.liftWeight j v` of the `j`-th lift is at least `n + D.mainPairPoint`. -/
lemma exponent_add_mainPairPoint_le_liftWeight (v : D.Φ) :
    j + (D.t - 11 * D.m - 1) / 2 + D.mainPairPoint ≤ D.liftWeight j v := by
  obtain ⟨j, -, hj_le⟩ := j
  have hm_le : 100 * D.m ≤ D.k := D.hundred_mul_m_le_k
  have h_w : D.k + D.t + 1 ≤ D.liftWeight j v := D.k_add_t_add_one_le_liftWeight j v
  grind [mainPairPoint]

lemma chiMLocal_zpow_eq_one_of_not_isChosen (n : ℤ) (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) :
    (D.chiMLocal ^ n) w = 1 := by
  rw [Pi.pow_apply, D.chiMLocal_eq_one_of_not_isChosen hw, one_zpow]

/-- The pairs of the three exchanges, indexed by `Option ℤˣ`: the sign `-1` belongs to the first,
the sign `1` to the second and `none` to the third exchange. Here `j` is a lift index
(`1 ≤ j ≤ m`), `w j v = D.liftWeight j v` is the weight and `μ_j⁰ = D.untwistedLiftChar j` the
untwisted part of the character of the `j`-th lift, `υ = upsilonU1`, `t = 5 r`, and `ω` is the tame
part of `χ`. For `none`: `ν_j = μ_j⁰ υ ^ n` with `n = j + (t - 11 m - 1) / 2`, of weight
`-(w j v - n)` at `v` and tame part `ω ^ j`, at the point `z_* = D.mainPairPoint`.
For a sign `s = ±1`: `ν_± = υ ^ (-z_±) χ ^ (± j)`, of weight `-z_±` at every place and tame part
`ω ^ (± j)`, at the point `z_± = D.signPoint s`. -/
noncomputable def exchangePair : Option ℤˣ → D.CriticalPair
  | none =>
    let n : ℕ := j + (D.t - 11 * D.m - 1) / 2
    have h_le (v : D.Φ) : n + D.mainPairPoint ≤ D.liftWeight j v :=
      exponent_add_mainPairPoint_le_liftWeight j v
    { character := D.untwistedLiftChar j * upsilonU1 ^ n
      negWeight v := D.liftWeight j v - n
      tamePart := D.chiMLocal ^ (j : ℤ)
      z := D.mainPairPoint
      -- `n ≤ w j v`, so the subtraction in `negWeight` is not truncated
      hasWeight := ((D.untwistedLiftChar_hasWeight j).mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
        have hn_le : n ≤ D.liftWeight j v := le_self_add.trans (h_le v)
        omega
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen j
      z_mem := D.mainPairPoint_mem_Icc
      le_negWeight v := Nat.le_sub_of_add_le' (h_le v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (liftWeight_le_four_mul_b j v) }
  | some s =>
    { character := (upsilonU1 ^ D.signPoint s)⁻¹ * D.chiM ^ ((s : ℤ) * j)
      negWeight _ := D.signPoint s
      tamePart := D.chiMLocal ^ ((s : ℤ) * j)
      z := D.signPoint s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (D.signPoint s)).inv.mul (D.chiM_hasWeight.zpow (s * j))
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen ((s : ℤ) * j)
      z_mem := D.signPoint_mem_Icc s
      le_negWeight _ := le_rfl
      negWeight_le v := by
                have h_le : D.signPoint s ≤ D.liftWeight j v := by
                  grind [D.signPoint_mem_Icc s, D.k_add_t_add_one_le_liftWeight j v]
                exact (Nat.mono_cast h_le).trans (liftWeight_le_four_mul_b j v) }

/-- The product of the Hecke values for the three pairs `(ν, z)` of `exchangePair j`,
twisted by `ϑ`. A twist consists of a character `ϑ.toAutChar` of U(1)(𝔸) with a tame part that is
non-trivial at every place of its finite set of places `ϑ.Q`. The factor of a pair is the real
number `Exchange.lValueProd` for the set of the chosen places and the places of `ϑ.Q`, the
character `(ν χ')⁻¹` and the integer `z`. Here `χ'` is `ϑ.toAutChar` for the pair `none` and
`ϑ.toAutChar ^ s` for the pair of sign `s`. -/
noncomputable def heckeValueProd (ϑ : D.Twist) : ℂ :=
  ∏ i : Option ℤˣ, (Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
    ((exchangePair j i).character * ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (exchangePair j i).z : ℝ)

end New.Data

namespace New.Rows

/-!
## Equal-rank theta class sums and the twisted carrier identity

The first two exchanges, for characters that are tame for a modulus 𝔪 (`New.Exchange.IsTameFor`).
Here m is positive. The two exchange lemmas also assume that m is even; the lemma on conjugating a
constant class sum does not.

Notation: θ_{a,b}[Ψ,P] is the theta kernel with characters a, b, a function Ψ on matrices mod 𝔪 and
a polynomial P. I_m is the standard definite space, `New.stdClassSum` is the class sum on it, and
`stdLevel` is the integral level. υ is the splitting character restricted to U(1).
-/

section Carrier

open Matrix MeasureTheory WeilData Exchange Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- The first exchange. Let `E` be a CM field, `m = 2e > 0`, and fix exponents `k τ` at the infinite
places `τ`. There is a constant `C` such that each character `α` of `U(1)(𝔸)` of weight `-k` that is
tame for `(𝔪, χ)` has a `γ` with (a) `‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ υ ^ e) e`, and (b) `γ
Σ_h θ_{α,α}[χ ∘ det, ∏_τ det (y_τ) ^ k τ](g, h) = 1` for all `g` in `G E 1`, the adelic unitary
group of the standard definite space `I_m = stdSpace E (Fin m)`. The kernel `θ = modKernelStdSpace`
is the theta kernel of `I_m` with itself, `y_τ` is the `m × m` matrix of variables at `τ`, and
`Σ_h = stdClassSum` is the sum, with weights `1 / #Aut`, over the double cosets of the rational
points and `stdLevel`, the stabilizer of the standard lattice. -/
lemma exists_mul_stdClassSum_modKernelStdSpace_eq_one {m : ℕ} [NeZero m] (hm_even : Even m)
    (k : InfinitePlace E → ℕ) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ → ∃ γ : ℂ,
        -- (a)
        ‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧
        -- (b)
        ∀ g : G E 1, γ * stdClassSum (stdLevel E (Fin m))
          (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
            (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
            (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) g) = 1 := by
  -- `exists_mul_stdClassSum_eq_integral_modKernel` equates a multiple of the class sum of the
  -- kernel of `(W, I_m)` with an integral of the kernel of `(V', W)`. For `W = I_m` and `V' = 0`
  -- the data `χ ∘ det` and `1` are matched functions, and the integral is `1`.
  obtain ⟨C, h_match⟩ :=
    exists_mul_stdClassSum_eq_integral_modKernel (stdSpace E (Fin m)) (.sumEmpty Empty Empty)
      (stdSpace E Empty)
      (.emptySum Empty (Fin m)) (.emptySum Empty (Fin m)) (.sumEmpty (Fin m) Empty) rfl (d := m / 2)
      (by grind [Fintype.card_fin, Fintype.card_empty])
      (by grind [Fintype.card_fin, Fintype.card_empty, NeZero]) fun τ : InfinitePlace E ↦ Fin (k τ)
  refine ⟨C, fun {𝔪 α χ} h_tame ↦ ?_⟩
  obtain ⟨γ, h_norm, h_sum⟩ := h_match (by simpa using h_tame)
  refine ⟨γ, by simpa using h_norm, fun g ↦ ?_⟩
  convert! h_sum 0 (areMatched_det_one _ χ) α g
  -- With no rows to add, the polynomial `stackedDet` is the product of powers of determinants.
  · simp [stackedDet, ← det_reindex_self (.emptySum Empty (Fin m)), det_apply, variableMinor,
      stackedDetProd]
  -- Up to the factor `α (det x)⁻¹` the kernel with the zero space has the standard characters.
  · rw [← integral_modKernel_matchedPoly_of_isEmpty (stdSpace E (Fin m)) (.sumEmpty Empty Empty)
      (stdSpace E Empty) (.sumEmpty (Fin m) Empty) (𝔪 := 𝔪) (ι := fun τ ↦ Fin (k τ)) α 0 g]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simpa using (modKernel_twist _ _ 1 1 𝔪 1 α 1 _ x g).symm

/-- Let `E` be a CM field, `m > 0`, `I_m` the standard definite space of rank `m` and
`I_m⁻ = (stdSpace E (Fin m)).neg` the same space with its form negated. There is a number `n` of
norm 1 such that the following holds for every modulus `𝔪`, character `c` of `U(1)(𝔸)`, character
`χ` of the residue ring of `𝔪` and number `γ`. If `γ` times the class sum on `I_m`, at the integral
level `stdLevel`, of the theta kernel of `(I_m, I_m)` with characters `c⁻¹, c⁻¹` and function
`χ⁻¹ ∘ det` is the constant 1, then so is the conjugate of `γ` times `n / χ(η) ^ m` times the class
sum of the kernel of `(I_m⁻, I_m)` with characters `c υ ^ m, c υ ^ m` and function `χ ∘ det`. Here
`υ = upsilonU1` is the splitting character of `WeilData E` on the norm-one ideles, and
`η = 𝔪.normNegOne` is the unit mod 𝔪 that is the reduction of a chosen element of norm -1. -/
lemma exists_stdClassSum_modKernelStdSpace_neg_eq_one {m : ℕ} [NeZero m] :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ (𝔪 : Modulus E) (c : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ) (γ : ℂ),
      (∀ g : G E (1 : Fin m → ℤˣ), γ * stdClassSum (stdLevel E (Fin m))
        (modKernelStdSpace (stdSpace E (Fin m)) c⁻¹ c⁻¹ 𝔪
          (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ⁻¹ z.det) 1 g) = 1) →
      ∀ y : G E (-1 : Fin m → ℤˣ), star γ * stdClassSum (stdLevel E (Fin m))
        (fun h : Gf E (Fin m) ↦ n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
            (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ z.det) 1 y h) = 1 := by
  obtain ⟨n, hn, h_conj⟩ := exists_conj_modKernel_eq_mul_modKernel_neg (stdSpace E (Fin m))
    (stdSpace E (Fin m))
  refine ⟨n, hn, fun 𝔪 c χ γ h_sum y ↦ ?_⟩
  -- Conjugation scales `χ ∘ det` by `(χ η ^ m)⁻¹`, and kernels are linear in the function.
  have h_star : star γ * stdClassSum (stdLevel E (Fin m)) (fun h ↦
      n * modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
        (fun z ↦ (χ 𝔪.normNegOne ^ m)⁻¹ * χ z.det) 1 y h) = 1 := by
    simpa [map_classSum, h_conj, Units.smul_def, ← χ.star_apply'] using
      star_inj.2 (h_sum (G.neg.symm y))
  simpa [← smul_eq_mul, ← smul_def, ← modKernelBilin_apply, ← smul_assoc] using h_star

/-- Let `E` be a CM field and `m = 2e > 0`. There is a constant `C` such that each character `c` of
`U(1)(𝔸)` of weight 0 that is tame for `(𝔪, χ)` has a `γ` with (a) `‖γ‖ ^ 2 = C / (lValueProd (c⁻¹ υ
^ m, m) * lValueProd (c υ ^ e, e))`, and (b) `γ Σ_h carrierCoeff m c h · θ_{υ^m,c}[χ ∘ det, 1](x,
h) = φ°(x)` for all `x` in `G E (1 ⊕ᵥ -1)`, the adelic unitary group of the space `S` of signature
`(2m, m)`. The sum is the class sum on the finite adelic group `Gf` of the standard definite space
of rank `3m`, at the level `stdLevel`, and θ is the theta kernel of `S` and that space. -/
lemma exists_mul_stdClassSum_eq_carrierForm {m : ℕ} [NeZero m] (hm_even : Even m) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 c 0 χ → ∃ γ : ℂ,
        -- (a) the size of the constant
        ‖γ‖ ^ 2 = C / (lValueProd 𝔪.places (c⁻¹ * upsilonU1 ^ m) m *
          lValueProd 𝔪.places (c * upsilonU1 ^ (m / 2)) (m / 2)) ∧
        -- (b) the carrier as a class sum
        ∀ x : G E (1 ⊕ᵥ -1), γ * stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m c h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) c 𝔪
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) 𝔪.ResidueRing ↦ χ y.det)
              1 x h) = carrierForm E m x := by
  -- Two exchanges are chained by `mul_stdClassSum_eq_integral_mul_modKernel`. The first is
  -- `exists_mul_stdClassSum_modKernelStdSpace_eq_one` for `c⁻¹`, conjugated so that it lives on
  -- `I_m⁻`; the second is `exists_mul_stdClassSum_eq_integral_modKernel` with `W = I_m ⊕ S`,
  -- `V' = I_m⁻` and `V = I_{3m}`. The kernel on `W` then splits into the summand of `carrierCoeff`
  -- and the kernel on `S`. Below, `J` is `I_m` and `H` is `S`.
  let J : Space E (Fin m) 1 := stdSpace E (Fin m)
  let H := signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)
  obtain ⟨C₁, h_full⟩ := exists_mul_stdClassSum_modKernelStdSpace_eq_one (m := m) E hm_even 0
  obtain ⟨C₂, h_match⟩ :=
    exists_mul_stdClassSum_eq_integral_modKernel (J.sum H) (.emptySum Empty _) J.neg 1
      (.trans (.emptySum ..) (.sumComm ..))
      (.sumAssoc ..) (by aesop) (d := m) (by simp +arith)
      (by grind [Fintype.card_sum, Fintype.card_fin, NeZero]) fun _ : InfinitePlace E ↦ Empty
  obtain ⟨n, hn_norm, h_conj⟩ := exists_stdClassSum_modKernelStdSpace_neg_eq_one E (m := m)
  refine ⟨C₁ * C₂, fun {𝔪 c χ} h_tame ↦ ?_⟩
  obtain ⟨γ₁, h_norm₁, h_sum₁⟩ := h_full h_tame.inv
  obtain ⟨γ₂, h_norm₂, h_sum₂⟩ := h_match (α := c * upsilonU1 ^ m) (χ := χ)
    (by simpa using h_tame.mul (hasWeight_upsilonU1_pow m))
  have h_eta_norm : ‖χ 𝔪.normNegOne‖ = 1 :=
    (χ.isOfFinOrder 𝔪.normNegOne.isUnit.isOfFinOrder).norm_eq_one
  refine ⟨γ₂ * star γ₁ * n / χ 𝔪.normNegOne ^ m, ?_, fun x ↦ ?_⟩
  · rw [inv_inv] at h_norm₁
    -- the character of the second exchange is `(c υ ^ m)⁻¹ υ ^ (2m) = c⁻¹ υ ^ m`
    rw [Fintype.card_fin, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left] at h_norm₂
    -- `n` and `χ η` have norm 1, so the square norms of `γ₁` and `γ₂` multiply.
    simp [mul_pow, hn_norm, h_eta_norm, h_norm₁, h_norm₂, field]
  -- The conjugate of the first exchange: the class sum on `I_m` of kernels of `(I_m⁻, I_m)` is
  -- constant on `U(I_m⁻)`.
  have h_neg := h_conj 𝔪 c χ γ₁ (by simpa using h_sum₁)
  -- The kernel on `I_m ⊕ H` is a product of two kernels.
  have h_seesaw (b : AutChar E) (g : G E (1 : Fin m → ℤˣ)) (h : G E 1) :
      modKernel (J.sum H) (stdSpace E _) (c * b) 1 𝔪 (χ ·.toCols₂.det) 1 (.sum (g, x)) h =
        modKernel J (stdSpace E _) c 1 𝔪 1 1 g h *
          modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) b 1 𝔪 (χ ·.det) 1 x h := by
    simpa using modKernel_sum_left J (stdSpace E _) c 1 𝔪 H b 1 (χ ·.det) 1 1 g x h
  -- The second exchange, with the datum `Ψ' = 1`, is summed over the classes of `I_m` by `h_neg`:
  -- a multiple of a double class sum of kernels of `(W, I_{3m})` is the integral of the kernel of
  -- `(I_m⁻, H)` with datum 1.
  have h_move := mul_stdClassSum_eq_integral_mul_modKernel J.neg H (β' := 1) h_tame.1
    (P := ∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) (g := x) h_neg
    (Ψ' := 1) (fun _ _ ↦ rfl) fun Φ Ψ h_partner h ↦ by
      simpa [det_apply, two_mul, ← tsub_tsub, variableMinor, stackedDetProd, matchedPoly,
        pairedDetProd] using! h_sum₂ 0 h_partner 1 (.sum ((1, h), x))
  simp_rw [mul_classSum, classSum_comm (G := Gf E (Fin m))] at h_move
  -- Split the kernel on `W`; the result is the claim times `c (det x)` on both sides.
  have h_split :
      stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m)) (fun h ↦
        stdClassSum (stdLevel E (Fin m)) fun g ↦ γ₂ * star γ₁ * (n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          (modKernelStdSpace J c 1 𝔪 1 1 (1, g) h *
            modKernelStdSpace H (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x h))) =
        ∫ y : G E (-1), modKernel J.neg H (c * upsilonU1 ^ m) 1 𝔪 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x ∂J.neg.quotMeasure := by
    simpa [h_seesaw] using h_move
  simpa [modKernel, mul_left_comm _ _⁻¹, mul_assoc, ← mul_classSum, field, carrierCoeff,
    pairTheta, pairWeil, modDatum, Modulus.liftFn_one, Modulus.isConjDisjoint_places,
    schrodingerOp_boxIndicator, carrierForm, lift, integral_const_mul] using h_split

end Carrier

/-! ## The carrier as a nonzero holomorphic rapidly decreasing form -/

section CarrierProperties

open Exchange Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

/-- Let `E` be a CM field and `m` a nonzero even natural number, and let `E` have a character `c` of
`U(1)(𝔸)` of weight 0 that is tame for some `(𝔪, χ)`: its tame part is non-trivial exactly at the
places of `𝔪 ≠ 1` and induces `χ`. The carrier `carrierForm E m` is the theta lift of the constant 1
from `U(0, m)` to `U(S)`, with `S = signedSpace E (1 ⊕ᵥ -1)` of signature `(2m, m)`. (a) For every
integer `N` of `E` the carrier lies in `rapidOfLevel S N`: it is continuous, invariant under the
rational points of `U(S)` on the left and under the principal congruence subgroup `K(N)` on the
right, and rapidly decreasing. (b) There is an order `o`, an injective integer numbering of the
basis of `S` with the positive vectors before the negative ones (`IsPosFirstOrder`), for which the
carrier is holomorphic (`IsAdelicHol`): each left translate, restricted to the real group, extends
analytically to the products `h b` with `b` invertible and `o`-triangular. -/
lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
    {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :
    -- (a)
    (∀ N : RingOfIntegers E, carrierForm E m ∈ rapidOfLevel (signedSpace E (1 ⊕ᵥ -1)) N) ∧
    -- (b)
    ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧
      IsAdelicHol o (fun _ : InfinitePlace E ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by
  -- By `exists_mul_stdClassSum_eq_carrierForm`, the carrier is a finite combination of theta
  -- kernels `θ h` with polynomial 1; level, rapid decay and holomorphy are read off from these
  -- kernels.
  let V : Space E (Fin (2 * m) ⊕ Fin m) (1 ⊕ᵥ -1) := signedSpace E (1 ⊕ᵥ -1)
  let θ (h : Gf E (Fin (2 * m) ⊕ Fin m)) (x : G E (1 ⊕ᵥ -1)) : ℂ :=
    modKernelStdSpace V (WeilData.upsilonU1 ^ m) c 𝔪 (fun y ↦ χ y.det) 1 x h
  obtain ⟨ι, _, coef, h, h_comb⟩ : ∃ (ι : Type) (_ : Fintype ι) (coef : ι → ℂ) (h : ι → Gf E _),
      (fun x ↦ ∑ i, coef i * θ (h i) x) = carrierForm E m := by
    obtain ⟨C, h_carrier⟩ := exists_mul_stdClassSum_eq_carrierForm (m := m) E hm_even
    obtain ⟨γ, -, h_class_sum⟩ := h_carrier h_tame
    simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, mul_sum, ← mul_assoc,
      ← funext_iff] at h_class_sum
    -- the class sum is now a finite sum: read off the index type, the coefficients and the points
    exact ⟨_, _, _, _, h_class_sum⟩
  -- `hψ` is the weight instance that `isAdelicHol_pairTheta` needs.
  have ⟨h𝔪, ψ, hψ, _⟩ := h_tame
  have h_mem (N : RingOfIntegers E) (g : Gf E (Fin (2 * m) ⊕ Fin m)) : θ g ∈ rapidOfLevel V N := by
    -- Level one: on `stdLevel` the factor `c (det k)⁻¹` cancels against `χ (det k)`.
    have h_level : HasLevel (θ g) (⟨stdLevel E _, isOpen_stdLevel⟩ : OpenSubgroup _) := by
      simp [θ, V, ↓Subtype.forall', modKernel_mul_stdLevel_left, h_tame.apply_det, Pi.smul_def,
        mul_comm, χ.apply_eq_zero_iff]
    -- Rapid decay: `χ (det y) ≠ 0` makes `y` invertible.
    have h_rapid : V.IsRapid (θ g) := isRapid_modKernel _ _ _ _ h𝔪
      (fun y hy ↦ ⟨y⁻¹, y.nonsing_inv_mul (χ.apply_ne_zero_iff.1 hy)⟩) _ _
    -- A theta kernel is continuous and invariant under the rational points.
    have h_aut : V.IsAutomorphic (θ g) :=
      ⟨by fun_prop [modKernel], (pairThetaKer ..).theta_rat_mul, _, h_level⟩
    exact ⟨⟨h_aut, h_rapid⟩, fun ⟨k, hk⟩ ↦ funext (h_level k hk.1)⟩
  let o : Fin (2 * m) ⊕ Fin m → ℤ := (fun i ↦ -1 - (i : ℤ)) ⊕ᵥ fun i ↦ (i : ℤ)
  have h_first : IsPosFirstOrder (1 ⊕ᵥ -1) o := by
    simp [o, IsPosFirstOrder, Injective]
    -- the positive indices get negative values, the negative ones values at least 0
    lia
  -- The polynomial 1 is a product of zeroth powers of minors, so its Fock vector is holomorphic.
  have h_vacuum : Fock.polyVector _ 1 ∈ holomorphicData (E := E) (1 ⊕ᵥ -1)
      (1 : Fin (2 * m) ⊕ Fin m → ℤˣ) o (fun _ ↦ 0 ⊕ᵥ 3 * m) (fun _ ↦ m) 0 := by
    simpa +arith using
      (prod_variableMinor_mem_holomorphicData h_first (Embedding.inl (β := Fin m)) 0 _).2
  rw [← h_comb]
  refine ⟨fun N ↦ ?_, o, h_first, fun g ↦ .sum _ fun i ↦ isAdelicHol_pairTheta h_vacuum g⟩
  have h_one_mul (i : ι) : 1 * θ (h i) ∈ rapidOfLevel V N := by simpa using h_mem N (h i)
  simpa using mul_sum_mem_rapidOfLevel (c := coef) h_one_mul

omit [WeilData E] in
/-- Let `E` be a CM field and `m > 0`. In the Fock space `PairFock` of the pair
`(U(0, m), U(2m, m))`, let `v` be the vector of the polynomial `∏_τ det (y⁻_τ) ^ (2m)`, where `τ`
runs over the infinite places and `y⁻_τ` is the `m × m` block of variables in the negative rows of
`U(2m, m)`. Then `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for every `u` in `GInf E (-1)`, the product over `τ` of
copies of the compact group `U(0, m)`.
Here `Ω = realPairWeil 0 0` is the real Weil representation of the pair with both weights `0`, and
`⟨·, ·⟩ = Fock.fockInner` is the sesquilinear form of the Fock space. -/
lemma fockInner_realPairWeil_variableMinor_pow_eq_self {m : ℕ} [NeZero m]
    (u : GInf E (-1 : Fin m → ℤˣ)) :
    let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
      Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
    Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v := by
  intro v
  let negMinorPoly : MvPolynomial (InfinitePlace E × (Fin (2 * m) ⊕ Fin m) × Fin m) ℂ :=
    ∏ τ, variableMinor τ inr id ^ (2 * m)
  -- every variable of a minor in the rows `inr` has sign 1
  have h_supp : negMinorPoly ∈
      MvPolynomial.supported ℂ {p | realSigns E (homSigns (-1) (1 ⊕ᵥ -1)) p = 1} := by
    refine prod_mem fun τ _ ↦ pow_mem ?_ (2 * m)
    rw [variableMinor, det_apply']
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun k _ ↦ ?_)
    simp [pairSign]
  -- each `g` scales `negMinorPoly` by the `2m`-th powers of its determinants
  have h_scale (g : GInf E (-1 : Fin m → ℤˣ)) :
      linSubst (Fock.complexLinearPart (pairHomInf (s' := 1 ⊕ᵥ -1) (g⁻¹, 1))) negMinorPoly =
        (∏ τ, principalMinor (g τ) (fun k ↦ (-1 : Fin m → ℤˣ) k = -1) ^ (2 * m)) •
          negMinorPoly := by
    simp [negMinorPoly, linSubst_variableMinor (κ := -1) (elim_inr _ _) injective_id, smul_pow,
      prod_smul]
  let μ : ℂ := holMinorsPi (-1) (fun _ _ ↦ 3 * m) u
  have h_coeff : polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly u 1 =
      polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly 1 1 * μ * starRingEnd ℂ μ := by
    have h_three : (2 * m + m : ℤ) = 3 * m := by ring
    simpa [h_three] using polyMatrixCoeff_eq_holMinorsPi_mul_conj (-1) (1 ⊕ᵥ -1) negMinorPoly h_supp
      (ν := 0) (c := fun _ ↦ 2 * m) 0 0 (by simpa using h_scale) u
  -- `μ` is a product of powers of determinants of unitary matrices
  have h_unit : μ * starRingEnd ℂ μ = 1 := by
    simp [μ, holMinorsPi, holMinors, ← prod_mul_distrib, ← mul_zpow, Complex.mul_conj',
      GeneralLinearGroup.det_ne_zero]
  simpa [v, negMinorPoly, polyMatrixCoeff, mul_assoc, h_unit, Prod.mk_one_one] using h_coeff

/-- Let `E` be a CM field. For every positive `m`, even or odd, the carrier `φ° = carrierForm E m`
is not zero. It is the theta lift of the constant 1 from the definite group U(0, m) to U(S), S of
signature (2m, m). -/
lemma carrierForm_ne_zero {m : ℕ} [NeZero m] : carrierForm E m ≠ 0 := by
  -- If the lift vanished, `realConv_eq_zero_of_lift_eq_zero` would give `∫ ⟨v, Ω(u, 1) v⟩ du = 0`
  -- over the compact real group. But `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for all `u`, so the integrand is a
  -- nonzero constant.
  let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
    Fock.polyVector _ (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
  have hv_ne : v ≠ 0 := by simp [v, prod_eq_zero_iff, inr_injective, injective_id]
  have h_fockInner_const (u : GInf E (-1)) :
      Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v :=
    fockInner_realPairWeil_variableMinor_pow_eq_self u
  have : CompactSpace (USign (-1 : Fin m → ℤˣ)) := by
    rw [show USign (-1 : Fin m → ℤˣ) = U 1 by simp [U]]
    infer_instance
  intro h_lift_zero
  -- The modulus is trivial, so the finite part of the datum is the vacuum, which is sharp.
  have h_sharp := isSharp_vacuumDatum_of_mul_eq_one (𝔪 := unitModulus E)
    (S := (stdSpace E (Fin m)).neg) (F := 1)
    (signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)) 1 (by simp) 0 (by subsingleton) (by simp)
    (by simp)
  have h_conv : realConv (fun u ↦ Fock.fockInner v (realPairWeil 0 0 (u, 1) v)) (fun _ ↦ 1) = 0 :=
    realConv_eq_zero_of_lift_eq_zero h_sharp v (by simp)
      (by simp [IsAutomorphic.mem_rapidFunctions, isAutomorphic_const]) (by simp [NeZero.pos])
      h_lift_zero 0 (by simp [h_fockInner_const])
  -- The integrand is the constant `⟨v, v⟩`, which is not zero.
  simpa [realConv, h_fockInner_const, eq_zero_of_modelInner_self.mt hv_ne,
    measureReal_univ_ne_zero] using congrFun h_conv 1

end CarrierProperties

end New.Rows

namespace New.Data

/-!
## The third exchange

The exchange identity for the spaces `W = E^{3m} ⊕ W'`, `V″` and `S`, summed over the classes of
`E^{3m}`, equates a double class sum of kernels with the function `𝖥_i = choiceFn j i`, up to a
number whose modulus depends on the twist only through Hecke values and norms. Here `V″` is the
standard definite space on `FirstFactorIndex j`. The characters are `χ' = twistedChiMPow ϑ j`,
`ν″ = firstFactorChar ϑ j` and `ν♭ υ ^ m = carrierChar j`, where `ν♭ = ν″ / χ'` does not depend on
the twist.

The datum of the left side becomes a product at a smaller level. This is stated for rows `w` modulo
`ϖ²` of which the rows of `Λ` are combinations. For the rows of `Λ` stacked above `ϖ • 1`, the
level `rowFixingLevel` is `J_Λ` and `columnDatum` is the datum `Ψ_Λ` on `W_j`.
-/

section LineIdentity

open Function Fintype Matrix Rows WeilData Sum Additive
variable {P : Parameters} {D : Data P}

open NumberField (InfinitePlace)

/-- The quotient `(carrierChar j)⁻¹ / χ'` times `υ ^ (3m + mainPairPoint)`, with `χ'` the character
`twistedChiMPow ϑ j`, is `ϑ⁻¹` divided by `μ_j⁰ υ ^ n`, the character of `exchangePair j none`. Here
`μ_j⁰ = D.untwistedLiftChar j` and `n = j + (t - 11 m - 1) / 2`. -/
private lemma carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    (carrierChar j)⁻¹ / twistedChiMPow ϑ.toTameChar j * upsilonU1 ^
      (2 * D.m + D.m + D.mainPairPoint) =
      ϑ.toAutChar⁻¹ / (D.untwistedLiftChar j * upsilonU1 ^ (j.val + (D.t - 11 * D.m - 1) / 2)) := by
  apply_fun ofMul
  simp [twistedChiMPow, carrierChar, untwistedLiftChar]
  -- compare the exponents of each character
  match_scalars <;> grind [mainPairPoint]

/-- The character `χ'⁻¹ υ ^ m`, with `χ' = twistedChiMPow ϑ j`, is `ϑ⁻¹` divided by
`υ ^ (-m) χ ^ j`, the character of `exchangePair j (some 1)`. -/
private lemma twistedChiMPow_inv_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    (twistedChiMPow ϑ.toTameChar j)⁻¹ * upsilonU1 ^ D.m =
      ϑ.toAutChar⁻¹ / ((upsilonU1 ^ D.m)⁻¹ * D.chiM ^ j.val) := by
  rw [twistedChiMPow, div_eq_mul_inv ϑ.toAutChar⁻¹, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
    mul_assoc]

/-- The character `χ' υ ^ (m / 2)`, with `χ' = twistedChiMPow ϑ j`, is `ϑ` divided by
`υ ^ (-m / 2) χ ^ (-j)`, the character of `exchangePair j (some (-1))`. -/
private lemma twistedChiMPow_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    twistedChiMPow ϑ.toTameChar j * upsilonU1 ^ (D.m / 2) =
      ϑ.toAutChar / ((upsilonU1 ^ (D.m / 2))⁻¹ / D.chiM ^ j.val) := by
  rw [twistedChiMPow, div_eq_mul_inv ϑ.toAutChar, inv_div, div_inv_eq_mul, mul_left_comm, mul_assoc]

variable (ϑ : D.Twist) (j : D.LiftIndex)

/-- The space `W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭` of the third exchange, where `W♭` is the standard
definite space on the `6m + 1` indices `D.FlatIndex`. Its basis is indexed by `FirstFactorIndex j`,
like that of the definite space `V″`, and `padSigns j` gives the signs on the first three
summands. -/
abbrev enlargedSpace : Space D.E (FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  ((D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum
    (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum (stdSpace D.E D.FlatIndex)

/-- The point `(g, 1, 1, h♭)` of `U(W')`, with `h♭` the class of the index `i`. -/
abbrev enlargedPoint (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) :
    New.G D.E (n := FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  .sum (.sum (g, 1), (1, i.rowChoice.classRep))

/-- The list of the positive, then the negative basis vectors of `W = E^{3m} ⊕ W'`. -/
def signOrder : (Fin (D.posRank j) ⊕ AddedIndex j) ⊕ Fin D.m ≃ D.CarrierIndex ⊕ FirstFactorIndex
  j :=
  .ofBijective
    (regroupEquiv j ∘ Sum.map (D.rowIndexOfNumber ∘ Fin.val) inr ⊕ᵥ inr ∘ inl ∘ negIndex j) <| by
    -- an injection between sets of equal size; `↓` counts the indices before they are unfolded
    simp [↓card_rowIndex, ↓bijective_iff_injective_and_card, Injective, rowIndexOfNumber, negIndex,
      regroupEquiv]
    -- different basis numbers give different vectors
    grind [Equiv.injective]

/-- The left side lists the signs of `W = E^{3m} ⊕ W'` with `W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭`:
sign `1` on the `3m` indices `D.CarrierIndex` of `E^{3m}`, the signs `padSigns j` on the first three
summands of `W'`, and sign `1` on the definite space `W♭` of rank `6m + 1`. The bijection
`signOrder j` lists the basis of `W` in two blocks, and `blockSigns` is `1` on the first block and
`-1` on the second, which has `m` vectors. So the first block holds the positive and the second the
negative basis vectors. -/
lemma signs_eq_blockSigns_signOrder :
    (1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1) = blockSigns (signOrder j) := by
  rw [blockSigns, Equiv.eq_comp_symm]
  ext1 ((a | l) | b)
  · -- the first `D.posRank j` basis vectors of `W_j` have sign `1`
    simp [signOrder, signsW, rowIndexOfNumber, regroupEquiv]
    grind
  · rcases l with _ | _ | _ <;> simp [signOrder, regroupEquiv]
  · -- the negative vectors are those of `(E^j)⁻` and the later basis vectors of `W_j`
    simp [signOrder, signsW, rowIndexOfNumber, negIndex, apply_dite (padSigns j)]
    grind

/-- The invariant trace character `ψ^inv_Λ`: the sum over `γ` in `GL_{3m}` modulo `ϖ²` of the
additive character `traceChar Λ` at `x γ`, for `x` reduced modulo `ϖ²`. -/
def invariantTraceChar (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
  (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  ∑ γ : GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing,
    traceChar Λ (x.map (forgetTwist ϑ.toTameChar) * γ.val)

/-- The invariant trace character `ψ^inv_Λ = invariantTraceChar ϑ j Λ` is invariant under right
multiplication of its argument `x` by an invertible matrix `γ` over the residue ring of
`D.twistModulus ϑ 2`. -/
lemma invariantTraceChar_mul
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing)
    (γ : GL D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
    invariantTraceChar ϑ j Λ (x * γ.val) = invariantTraceChar ϑ j Λ x :=
  Finset.sum_equiv (.mulLeft (γ.map (forgetTwist ϑ.toTameChar))) (by simp)
    (by simp [Matrix.mul_assoc])

/-- The character of the residue ring modulo `D.twistModulus ϑ 2 = ϖ² Q`, with `ϖ` the product of
the chosen places and `Q` the product of the places of `ϑ`, that comes from the tame part of
`twistedChiMPow ϑ j`, the product `χ' = χ^j ϑ` of the fixed character `D.chiM` and the twist. -/
abbrev twistedChiMod : MulChar (D.twistModulus ϑ 2).ResidueRing ℂ :=
  (D.twistModulus ϑ 2).charOfTamePart (D.liftTamePart ϑ j)

/-- The theta kernel of `(W, V″)` in the third exchange: `W = E^{3m} ⊕ W'`, and `V″` is the standard
definite space on `FirstFactorIndex j`. The characters are `twistedChiMPow ϑ j * carrierChar j` and
`ν″ = firstFactorChar ϑ j`, the character of the `j`-th lift times a power of υ; here
`carrierChar j` is `ν″ υ ^ m / twistedChiMPow ϑ j`, which is free of the twist. The datum is `Ψ`,
and the polynomial is `stackedDetProd` of the constant rows `constantRows` of `i`, read through the
bijection `posEquiv j` between its column indices and the positive part of the basis. It is taken at
the point `(h', g, 1, 1, h♭)` of `U(W)` and the point `h` of `U(V″)`. -/
def thirdExchangeKernel (i : ChoiceIndex j) (g : New.G D.E (D.signsW j))
    (Ψ : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing → ℂ)
    (h' : Gf D.E D.CarrierIndex) (h : Gf D.E (FirstFactorIndex j)) : ℂ :=
  modKernelStdSpace ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j))
    (twistedChiMPow ϑ j * carrierChar j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2) Ψ
    (renameRowsCols id (signOrder j ∘ inl)
      (stackedDetProd (posEquiv j) (constantRows j i.rowChoice (D.shortRows i.rowChoice))))
    (.sum ((1, h'), enlargedPoint j i g)) h

/-- The left side of the third exchange: the class sum over `U(V″)` of the kernel with the datum
`(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, summed over the classes `h'` of `E^{3m}` against the
coefficients `carrierCoeff` at `h'`. -/
def thirdExchangeLeftSide (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) : ℂ :=
  stdClassSum (stdLevel D.E D.CarrierIndex) fun h' ↦ carrierCoeff D.m (twistedChiMPow ϑ j) h' *
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g (fun x ↦
      twistedChiMod ϑ j x.toCols₂.det *
        invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h')

/-- The identity `ν″ υ ^ m = χ' (ν♭ υ ^ m)` of characters, with `ν″ = firstFactorChar ϑ j`,
`χ' = twistedChiMPow ϑ j` and `ν♭ υ ^ m = carrierChar j`, a character that does not depend on
`ϑ`. -/
lemma firstFactorChar_mul_upsilonU1_pow :
    firstFactorChar ϑ j * upsilonU1 ^ D.m = twistedChiMPow ϑ j * carrierChar j := by
  apply_fun ofMul
  simp [firstFactorChar, liftChar, twistedChiMPow, carrierChar, untwistedLiftChar]
  -- compare the exponents of each character
  match_scalars <;> grind

/-- Let `D` be admissible data, `ϑ` a twist and `j` a lift index, `1 ≤ j ≤ m`. Let
`χ' = twistedChiMPow ϑ j = χ^j ϑ`. The character `carrierChar j` does not depend on `ϑ` and has
trivial tame part. The product of the two is tame for `D.twistModulus ϑ 2 = ϖ² Q`, with `ϖ` the
product of the chosen places and `Q` that of the places of `ϑ`: its tame part is non-trivial exactly
at the places of `ϖ² Q ≠ 1` and induces `twistedChiMod ϑ j`, the character of the residue ring given
by the tame part of `χ'`. Its weight at an infinite place `τ` is `m` minus the size of
`DetIndex j τ`, the index set of the determinants at `τ` in the polynomial of the third exchange. -/
lemma isTameFor_twistedChiMPow_mul_carrierChar :
    Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j * carrierChar j)
      (fun τ : InfinitePlace D.E ↦ card (Fin D.m) - card (DetIndex j τ)) (twistedChiMod ϑ j) := by
  have h_weight : (fun τ : InfinitePlace D.E ↦ (card (Fin D.m) : ℤ) - card (DetIndex j τ)) =
      0 + fun τ : InfinitePlace D.E ↦ ↑(D.m + firstFactorCharExp j) - (D.liftWeight j τ : ℤ) := by
    simp [← card_detIndex_add_firstFactorCharExp j]
  rw [h_weight]
  exact (isTameFor_twistedChiMPow (c := 2) j ϑ).mul (carrierChar_hasWeight j)

/-- Let `D` be admissible data, `j` a lift index (`1 ≤ j ≤ m`) and `W = E^{3m} ⊕ W'`, where
`W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭`: the space `W_j = D.spaceW j`, its padding, and the definite
space `W♭` on the `6m + 1` indices `D.FlatIndex`. The variables at an infinite place `τ` form a
matrix with rows the basis of `W`, listed by sign through `signOrder j`, and `2m` positive and `m`
negative columns. For complex matrices `η_{τ k}` with `2m` rows, `matchedPoly` is the product of a
power of the determinant of the negative block and of the `det (η_{τ k} y_τ)`, with `y_τ` the
positive block. The choice `i` consists of a class of `U(W♭)` and lists `i.rows τ k` of `2m` row
indices, `k < D.reducedHalfGap`. The matrices `constantRows` have as rows either basis vectors of
`W_j` and the padding, or the rows `i.rows τ k` of `D.shortRows i`, an invertible matrix over `E`
with small rows in the lattice of the class, read at `τ` by the embedding `Φ τ`. For them
`matchedPoly` involves only the rows of `W'`: it is `paddedMinorProd j`, a product of minors in the
rows of `W_j` and the padding, times the determinants `pairedDetProd` in the rows of `W♭`. The maps
`renameRowsCols` place each factor in its block of rows. -/
lemma matchedPoly_constantRows (i : D.RowChoice) :
    matchedPoly (.refl (Fin (2 * D.m) ⊕ Fin D.m)) (signOrder j) (constantRows j i (D.shortRows i)) =
      renameRowsCols inr id (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id
        (pairedDetProd
          (fun (τ : InfinitePlace D.E) (r : D.FlatIndex) (c : Fin (2 * D.m)) ↦ .X ⟨τ, r, inl c⟩)
          fun (τ : InfinitePlace D.E) (k : Fin D.reducedHalfGap) ↦
            ((D.shortRows i).map (Φ τ)).submatrix (i.rows τ k) id)) := by
  simp [signOrder, matchedPoly, pairedDetProd, variableMinor, ← mul_assoc, paddedMinorProd,
    prod_sigma,
    AlgHom.map_det, Matrix.map, ← Finset.prod_mul_distrib, negIndex, constantRows, regroupEquiv]
  -- What is left: the exponent of the negative minor, the positive minors of `paddedMinorProd`, and
  -- the determinants on `W♭`. The last two agree entry by entry.
  congr! 4
  · omega
  · rw [← Fin.prod_const]
    congr!
    aesop (add simp [Matrix.mul_apply, inclMatrix, posRowIndex, Matrix.one_apply])
  · simp [← ext_iff, Matrix.mul_apply]

-- Keeps definitional checks from unfolding `Finset.prod`.
seal Finset.prod in
/-- Let `D` be admissible data over the CM field `D.E`, `ϑ` a twist, `j` a lift index, `g` a point
of the adelic group `New.G D.E (D.signsW j)` of `W_j = D.spaceW j`, and `i : ChoiceIndex j` a
choice: a matrix `Λ = i.matrix` modulo `ϖ²` (`ϖ` the product of the chosen places), a class `h♭` of
the definite group `U(W♭)` and lists of rows. The left side integrates, over the unitary group of
the space `S = signedSpace` of signature `(2m, m)` modulo its rational points (`quotMeasure`), the
carrier `carrierForm`, the theta lift of 1 from `U(0, m)`, times the theta kernel `modKernel` of
`S` and `enlargedSpace j = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭` at `enlargedPoint j i g = (g, 1, 1, h♭)`.
Its characters are `υ ^ m`, with `υ = upsilonU1` the splitting character on the norm-one ideles,
and `carrierChar j`, which does not depend on `ϑ`. Its polynomial is the product of minors
`paddedMinorProd j` on the first three summands times the determinants on `W♭` formed with the rows
of `i`. Its finite datum, on matrices modulo `D.twistModulus ϑ 2 = ϖ² Q` (`Q` the product of the
places of `ϑ`), is `ψ^inv_Λ = invariantTraceChar ϑ j Λ`, the sum of the translates of the additive
character `ψ_Λ = traceChar Λ` under `GL_{3m}(𝒪/ϖ²)`. The function `choiceFn j i` is the same
integral with the datum `ψ_Λ` modulo `ϖ²`, and the left side is `#GL_{3m}(𝒪/ϖ²)` times it: the
carrier has full level, so every translate gives the same integral. -/
lemma integral_carrierForm_mul_eq_card_mul_choiceFn (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) :
    ∫ x : New.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
      modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (enlargedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
        (D.twistModulus ϑ 2) (invariantTraceChar ϑ j i.matrix)
        (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id (pairedDetProd
          (fun (τ : InfinitePlace D.E) (r : D.FlatIndex) (c : Fin (2 * D.m)) ↦ .X ⟨τ, r, inl c⟩)
          fun (τ : InfinitePlace D.E) (k : Fin D.reducedHalfGap) ↦
            ((D.shortRows i.rowChoice).map (Φ τ)).submatrix (i.rowChoice.rows τ k) id))
        x (enlargedPoint j i g) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure =
      card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) * choiceFn j i g := by
  obtain ⟨h_rapid, h_level⟩ :=
    (carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even
      (isTameFor_twistedChiMPow (c := 2) j ϑ)).1 1
  have h_full : HasLevel (carrierForm D.E D.m) (stdLevel D.E D.CarrierIndex) := fun k hk ↦ congrFun
    (h_level ⟨k, ((unitModulus D.E).mem_principalLevel_iff (by simp) ⟨k, hk⟩).2 (by subsingleton)⟩)
  exact integral_mul_modKernel_sum_translates _ (enlargedSpace j) (carrierChar_hasWeight j) h_rapid
    h_full (𝔪' := D.twistModulus ϑ 2) levelModulus_ideal_le (traceChar i.matrix) _ _

/-- The third exchange. There are a constant `C` and numbers `c ϑ`, one for each twist `ϑ`, with two
properties. First, `‖c ϑ‖ ^ 2` is `C` divided by `heckeValueProd j ϑ`, the product over the three
pairs `(ν, z)` of `exchangePair j` of the squared `L`-values at `1, …, z` of `(ν ϑ ^ (± 1))⁻¹`,
without the factors at the chosen places and `ϑ.Q`, and of powers of the norms of these places.
Second, for every choice `i : ChoiceIndex j` and every point `g` of the adelic unitary group of
`W_j = D.spaceW j`, the product of `c ϑ` and `thirdExchangeLeftSide ϑ j i g` is `choiceFn j i g`,
the integral of the carrier `carrierForm` against a theta kernel. -/
lemma exists_mul_thirdExchangeLeftSide_eq_choiceFn : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide ϑ j i g = choiceFn j i g := by
  -- Apply `exists_mul_stdClassSum_eq_integral_modKernel` to `W = E^{3m} ⊕ W'`, `V″` and the space
  -- of signature `(2m, m)`, and sum it over the classes of `E^{3m}`;
  -- `exists_mul_stdClassSum_eq_carrierForm` turns the square kernel of the latter space into the
  -- carrier. The datum `ψ^inv_Λ` costs the constant `N`.
  have card_V : card (FirstFactorIndex j) = card D.CarrierIndex + 2 * D.mainPairPoint := by
    simp [↓card_rowIndex] -- `↓` counts the indices before they are unfolded
    grind [mainPairPoint]
  have h_large : 2 * card (Fin D.m) + 2 ≤ card (D.CarrierIndex ⊕ FirstFactorIndex j) := by
    grind [card_sum, card_fin]
  choose C₃ c₃ hc₃_norm h_third using
    exists_mul_stdClassSum_eq_integral_modKernel
      ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j)) (.refl _)
      (signedSpace D.E (1 ⊕ᵥ -1)) 1 (posEquiv j) (signOrder j) (signs_eq_blockSigns_signOrder j)
      card_V h_large (DetIndex j)
  choose C₁₂ c₁₂ hc₁₂_norm h_carrier using exists_mul_stdClassSum_eq_carrierForm D.E D.m_even
  have h_tame (ϑ : D.Twist) : Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j) 0
    (twistedChiMod ϑ j) :=
    isTameFor_twistedChiMPow (c := 2) j ϑ
  have h_tame₃ (ϑ : D.Twist) := isTameFor_twistedChiMPow_mul_carrierChar ϑ j
  let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
  refine ⟨C₃ * (C₁₂ / N ^ 2),
    fun ϑ ↦ c₃ (h_tame₃ ϑ) * (c₁₂ (h_tame ϑ) / N), fun ϑ ↦ ⟨?_, fun i g ↦ ?_⟩⟩
  · -- the three products of Hecke values are the three factors of `heckeValueProd`
    simp [← Complex.ofReal_pow, mul_pow, div_pow, heckeValueProd, places_twistModulus,
      exchangePair,
      hc₃_norm, hc₁₂_norm, signPoint, ← division_def, div_right_comm _ (_ * _), div_mul_div_comm]
    -- what is left are the characters of the three pairs
    rw [carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow, twistedChiMPow_inv_mul_upsilonU1_pow,
      twistedChiMPow_mul_upsilonU1_pow]
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    suffices h_mul : c₃ (h_tame₃ ϑ) * c₁₂ (h_tame ϑ) * thirdExchangeLeftSide ϑ j i g =
        N * choiceFn j i g by
      simp only [← mul_div_assoc, div_mul_eq_mul_div, h_mul, mul_div_cancel_left₀ _ hN]
    rw [← integral_carrierForm_mul_eq_card_mul_choiceFn ϑ]
    refine mul_stdClassSum_eq_integral_mul_modKernel _ (enlargedSpace j) (h_tame ϑ).1
      (h_carrier (h_tame ϑ))
      (invariantTraceChar_mul ϑ j i.matrix) (K := thirdExchangeKernel ϑ j i g) fun Φ Ψ hΦΨ h' ↦ ?_
    rw [← matchedPoly_constantRows, eq_div_of_mul_eq'' (firstFactorChar_mul_upsilonU1_pow ϑ j)]
    exact h_third (h_tame₃ ϑ) (constantRows j i.rowChoice (D.shortRows i.rowChoice)) hΦΨ _ _

/-- The product datum `Ψ^×` at `x = (x' x″)`, with `x″` square: the datum `columnDatum` of the rows
`w` on the columns of `x″` at `W_j`, times `ψ^inv_Λ (x')` if the other columns of `x″` are those of
`1` (`FixesColsOff`), and `0` otherwise. -/
def productDatum {a : Type} [Fintype a]
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl)
      (x.toCols₂.submatrix id (inl ∘ inl)) *
    if FixesColsOff (r := D.RowIndex) (.trans .inl .inl) x.toCols₂ then
      invariantTraceChar ϑ j Λ x.toCols₁ else 0

-- Keeps definitional checks from unfolding `Finset.univ`.
seal Finset.univ in
/-- Let `D` be admissible data, `ϑ` a twist, `j` a lift index, `W_j = D.spaceW j`, and `V″` the
standard definite space on `FirstFactorIndex j`, which contains the indices of `W_j` through
`.trans .inl .inl`. Let `w` be a finite family of rows modulo `ϖ²` (`ϖ` the product of the chosen
places) indexed by `FirstFactorIndex j`, and `i` a choice: a matrix `Λ = i.matrix` modulo `ϖ²`, a
class `h♭` and lists of rows. On the left, `thirdExchangeKernel` is the theta kernel of
`(W, V″)`, `W = E^{3m} ⊕ enlargedSpace j`, at `((h', g, 1, 1, h♭), h)`. Its datum `productDatum` at
`(x' x″)` is `columnDatum` of `w`, a function of the columns of `x″` at `W_j`, times
`invariantTraceChar ϑ j Λ x'` if the other columns of `x″` are those of `1`, and `0` otherwise.
It is summed over the classes `h'` of the finite adelic group `Gf` of `E^{3m}`, at the integral
level `stdLevel`, against `carrierCoeff`, a class sum of theta kernels of `(E^m, E^{3m})`. The
result is one theta kernel of `(W_j, V″)` at `(g, h)`. Its characters are `charW` of the descent
pair `D.descentPair ϑ j` (the data of the `j`-th lift) and `firstFactorChar ϑ j` (the character of
that lift times a power of the splitting character), its datum is `columnDatum` of `w`, and its
polynomial is `letterPoly` of the vector `leftSideSeries ϑ j i h` of the Weyl module with column
counts `colsPlus`. The coordinates of this vector are formed from the kernels at `h` of the summands
of `W` other than `W_j`. -/
lemma stdClassSum_thirdExchangeKernel_productDatum {a : Type} [Fintype a]
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing) (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) (h : Gf D.E (FirstFactorIndex j)) :
    stdClassSum (stdLevel D.E D.CarrierIndex) (fun h' : Gf D.E D.CarrierIndex ↦ carrierCoeff D.m
      (twistedChiMPow ϑ j) h' * thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h' h) =
    modKernelStdSpace (D.spaceW j) (D.descentPair ϑ j).charW (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2)
      (columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl))
      (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
        (untwistedDescentPair j).colsPlus
        (leftSideSeries ϑ j i h)) g h := by
  -- Expand `leftSideSeries` in coordinates. Each term on the right is then one kernel on the index
  -- set of `W_j ⊕ (E^j)⁻ ⊕ W^add`, with `W^add` the definite space on `AddedIndex j`, and
  -- `regroupEquiv j` relabels the left side to match.
  rw [pi_eq_sum_univ' (leftSideSeries ϑ j i h), modKernelStdSpace, ← modKernelBilin_apply]
  simp [thirdExchangeKernel, ← firstFactorChar_mul_upsilonU1_pow, leftSideSeries, modKernelStdSpace,
    mul_classSum,
    ← classSum_sum, mul_left_comm (modKernel ..), mul_assoc, -mul_ite, ← Finset.mul_sum,
    mul_comm (modKernel (.sum ..) ..), ← modKernel_sum_left, Pi.single_apply]
  congr! with h'
  have h_sign : ((1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1)) ∘ regroupEquiv j =
      D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1) := by
    ext1 (_ | _ | _ | _ | _) <;> rfl
  -- `erw` is needed: the kernels are stated on index types that agree only after unfolding
  erw [← modKernel_reindex (regroupEquiv ..).symm h_sign (.refl _) rfl,
    ← map_sum ((modKernelBilin ..) _), modKernelBilin_apply]
  -- compare the two kernels argument by argument
  congr! 1
  · -- the first spaces
    ext1
    simp [GeneralLinearGroup.ext_iff, Space.reindex, Space.sum, regroupEquiv, Matrix.one_apply]
  · -- the first characters: `W_j` has `m - j` negative signs, and `υ ^ m = υ ^ (m - j) * υ ^ j`
    grind [pow_sub_mul_pow, negCount_signsW, descentPair]
  · -- the finite data
    unfold productDatum
    congr! 2
    simp [addedDatum, invariantTraceChar, ← ite_and, regroupEquiv]
    congr
    simp [← ext_iff, Matrix.mul_apply, inclMatrix, forall_and, -sum_sum_type, Matrix.one_apply]
    tauto
  · -- the polynomials: the stacked determinants are the sum over the coordinates of
    -- `paddedMinorProd`
    simpa [signOrder, Prod.map_comp_map, ← comp_assoc] using!
      renameRowsCols_stackedDetProd_eq_sum j _ inl (inr ∘ inr)
  · -- the points, entry by entry
    apply G.ext_adeleMatrix
    simp [← ext_iff, Prod.ext_iff, funext_iff, New.U.sum, regroupEquiv, Matrix.one_apply]
    aesop (add simp regroupEquiv)

-- Keeps definitional checks from unfolding `Finset.prod`.
seal Finset.prod in
/-- Let `D` be admissible data, `ϑ` a twist, `j` a lift index, `W_j = D.spaceW j`, and `V″` the
standard definite space on `FirstFactorIndex j`, which contains the indices of `W_j`. Let `i` be a
choice with matrix `Λ = i.matrix` modulo `ϖ²` (`ϖ` the product of the chosen places), and `w` rows
modulo `ϖ²` of which those of `Λ` are combinations: `u * w = Λ`. Both sides are class sums
`stdClassSum` over `U(V″)` of `thirdExchangeKernel`, the theta kernel of
`(E^{3m} ⊕ enlargedSpace j, V″)` at a point formed from `h'`, `g` and `i`. On the left the level is
the integral level `stdLevel` and the datum is `(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, where
`χ' = twistedChiMod ϑ j` is a character of the residue ring and `ψ^inv_Λ = invariantTraceChar ϑ j Λ`
is the sum of the translates of the additive character `traceChar Λ` under `GL_{3m}(𝒪/ϖ²)`. On the
right the level is `rowFixingLevel`, cut out by the matrices that are `1` in the columns outside
`W_j` and fix `w`, and the datum `productDatum` is `columnDatum` of `w` on the columns of `x″` at
`W_j` times `ψ^inv_Λ (x')` if the other columns of `x″` are those of `1`, and `0` otherwise. -/
lemma stdClassSum_thirdExchangeKernel_eq_productDatum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) (h' : Gf D.E D.CarrierIndex) :
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g
      (fun x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
        (D.twistModulus ϑ 2).ResidueRing ↦
        twistedChiMod ϑ j x.toCols₂.det *
          invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h') =
    stdClassSum (rowFixingLevel (D.levelPlaces ϑ) w (r := D.RowIndex) (.trans .inl .inl))
      (thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h') := by
  -- `ψ^inv_Λ` is invariant under the matrices that fix the rows `w`, hence those of `Λ`.
  have h_inv (A : GL (FirstFactorIndex j) (D.twistModulus ϑ 2).ResidueRing)
      (hA : A ∈ rowStabilizer (forgetTwist ϑ.toTameChar) w (r := D.RowIndex) (.trans .inl .inl))
      (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
      invariantTraceChar ϑ j i.matrix (A.val * x) = invariantTraceChar ϑ j i.matrix x := by
    simp [invariantTraceChar, traceChar, Matrix.mul_assoc, trace_mul_comm (A.val.map _), ← hw, hA.2]
  refine (stdClassSum_rowStabilizer_eq (isTameFor_twistedChiMPow_mul_carrierChar ϑ j) ?_
    (forgetTwist ϑ.toTameChar) w _ h_inv).symm
  rw [signs_eq_blockSigns_signOrder]
  -- the real group of `V″` fixes the polynomial of the kernel
  simpa using! realPairWeil_stackedDetProd (signOrder j) _ rfl (constantRows j i.rowChoice _) 1

/-- If `u * w` is the matrix `Λ` of `i`, the left side of the third exchange is the theta
series `kernelClassSum` on `U(W_j)`: the class sum, at the level cut out by the rows `w`, of kernels
with the vectors `leftSideSeries ϑ j i h`. -/
lemma thirdExchangeLeftSide_eq_kernelClassSum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) :
    thirdExchangeLeftSide ϑ j i g = kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) w
      (.trans .inl .inl)
      (leftSideSeries ϑ j i) g := by
  simp_rw [thirdExchangeLeftSide, stdClassSum_thirdExchangeKernel_eq_productDatum ϑ j hw,
    mul_classSum,
    classSum_comm (G := Gf D.E D.CarrierIndex), stdClassSum_thirdExchangeKernel_productDatum]
  rfl

end LineIdentity

/-!
## Level and holomorphy of 𝖥_i

Conventions: `New.Data.spaceW j` is the space W_j, `New.Data.orderW j` its order with positive
vectors first, `New.Data.conjHolomorphicWeight j` the weight of the parameter −`New.Data.paramW`,
and `New.Data.kernelWeight j` the weight of the complementary theta kernel.
-/

section NaturalFormHolomorphic

open Matrix Rows Function
open NumberField (InfinitePlace)
variable {P : Parameters} {D : Data P} {j : D.LiftIndex}

/-- A good form `F` on `W_j`, as a function on `U(W_j)`, lies in `New.Rows.rapidOfLevel` for every
level `a` divisible by `New.Data.piM`: it is automorphic of level `a` and rapidly decreasing. -/
lemma goodForms_mem_rapidOfLevel (F : D.goodForms (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : New.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by
  obtain ⟨⟨⟨f, hf_form⟩, hf_principal⟩, -⟩ := F
  have h_level : HasLevel f D.chosenLevel := Space.mem_levelSpace_formRep_iff.1 hf_principal
  exact ⟨hf_form.mem_rapidFunctions D.isCuspKernel_typeKernel_paramW,
    fun k ↦ funext (h_level k (D.principalLevel_le_chosenLevel ha k.prop))⟩

/-- Let `D` be admissible data, `j` a lift index, `W_j = D.spaceW j` with signs `D.signsW j`, and
`V″` the standard definite space on `FirstFactorIndex j`. The data of the `j`-th lift at the trivial
twist, `untwistedDescentPair j`, number the basis of `W_j` (`numbering`) and give at each infinite
place `τ` a partition `μ⁺` with `colsPlus τ h` columns of height `h`. Let `ξ` be a vector of the
Weyl module of weight `μ⁺`, in the coordinates `WeylIndexFamily`. The polynomial `letterPoly … ξ` is
that of `ξ` with the variable `(τ, i, h)` replaced by the sum of the variables `(τ, i, a)` over the
basis vectors `a` of `W_j` of sign `+1` and number `h`. Its vector `v = Fock.polyVector` in the Fock
space of `(W_j, V″)`, whose coordinates have the product signs `realSigns (homSigns …)`, lies in
`holomorphicData`: every matrix coefficient `x ↦ ℓ (Ω (x, 1) v)` on the real group of `W_j` is
holomorphic for the order `orderW j` of the basis, of weight `u - u°`. Here
`u = conjHolomorphicWeight j` is the weight of the conjugates of good forms, `u° = kernelWeight j`
that of the complementary theta kernel, and `Ω = realPairWeil γ e` is the real Weil representation
of the pair with the weights `γ τ = negCount (D.signsW j)`, the number of negative signs of `W_j`,
and `e τ = firstFactorCharExp j - D.liftWeight j τ`, the weight of `firstFactorChar` at `τ`. -/
lemma polyVector_letterPoly_mem_holomorphicData (ξ : WeylIndexFamily
    (fun _ : InfinitePlace D.E ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
    Fock.polyVector (realSigns D.E (homSigns (D.signsW j) (1 : FirstFactorIndex j → ℤˣ)))
        (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
          (untwistedDescentPair j).colsPlus ξ) ∈
      holomorphicData (D.signsW j) 1 (orderW j) (conjHolomorphicWeight j - kernelWeight j)
        (fun _ : InfinitePlace D.E ↦ Exchange.negCount (D.signsW j))
        fun τ : InfinitePlace D.E ↦ firstFactorCharExp j + -D.liftWeight j τ := by
  -- The definite group acts on these polynomials by a linear substitution, so their Fock vectors
  -- are holomorphic as soon as that of the highest vector is.
  have h_fit : (D.descentPair TameChar.one j).FitsParams D.paramW :=
    D.fitsParams_descentPair TameChar.one j
  have h_inj : Injective (D.paramW 1) := (h_fit.paramsCorrespond 1).hasGap_left.injective
  simp only [Pi.sub_def, conjHolomorphicWeight_eq_add_kernelWeight, add_sub_cancel_right]
  refine mem_holomorphicData_of_highestVector (e' := 0) (Fock.polyVector _ ∘ₗ letterPoly _ _ _ _)
    (by simp [Injective, Fin.val_inj]) (fun y η ↦ ?_)
    (letterPoly_highestVector_mem_holomorphicData isPosFirstOrder_orderW (paramW_lt_of_orderW_lt 1)
      h_inj
      (h_fit.numbering_eq 1) _ h_fit.colsPlus_eq_zero).2
  -- `erw` sees through the composite linear map
  erw [realPairWeil_fockLetters, star_mulVec]
  simp [letterPoly, weylRep, ← mulVec_transpose, comp_def, conjTranspose_transpose]

/-- The function `𝖥_i = choiceFn j i` on `U(W_j)` is a multiple of the theta series
`kernelClassSum` for the trivial twist, at the level cut out by the rows of `Λ = i.matrix`. -/
lemma exists_choiceFn_eq_mul_kernelClassSum (i : ChoiceIndex j) :
    ∃ c : ℂ, choiceFn j i = fun g : New.G D.E (D.signsW j) ↦
      c * kernelClassSum (D.descentPair (1 : D.Twist) j) (firstFactorChar (1 : D.Twist) j) i.matrix
        (.trans .inl .inl) (leftSideSeries (1 : D.Twist) j i) g := by
  obtain ⟨C, c, h_third⟩ := exists_mul_thirdExchangeLeftSide_eq_choiceFn j
  refine ⟨c 1, funext fun g ↦ ?_⟩
  rw [← (h_third 1).2 i g, thirdExchangeLeftSide_eq_kernelClassSum 1 j i.matrix.one_mul]

/-- For a good form `F` on `W_j`, the product of `F` with the function `choiceFn j i` on `U(W_j)`
is automorphic of level `D.piM ^ 2` and rapidly decreasing. -/
lemma mul_choiceFn_mem_rapidOfLevel (F : D.goodForms (D.spaceW j)) (i : ChoiceIndex j) :
    (F : New.G D.E (D.signsW j) → ℂ) * choiceFn j i ∈ rapidOfLevel (D.spaceW j) (D.piM ^ 2) := by
  -- `𝖥_i` is a finite combination of kernels of `(W_j, V″)` with data modulo `ϖ²`.
  obtain ⟨c, h_series⟩ := exists_choiceFn_eq_mul_kernelClassSum i
  simp only [h_series, kernelClassSum, classSum, finsum_eq_sum_of_fintype,
    Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  refine mul_sum_mem_rapidOfLevel fun _ ↦ mul_modKernel_mem_rapidOfLevel
    D.ideal_untwistedModulus_eq_span (fun v hv ↦ ?_)
    (goodForms_mem_rapidOfLevel F (dvd_pow_self D.piM two_ne_zero)) _ _ _
  -- The tame part of the character of the kernels is trivial off the modulus.
  exact (D.descentPair (1 : D.Twist) j).tame_eq_one v (places_levelModulus.ge.mt hv)

/-- The function `choiceFn j i` on `U(W_j)` is holomorphic for the order `orderW j`, of weight
`u″ = u - u°`. Here `u = conjHolomorphicWeight j` and `u° = kernelWeight j`. -/
lemma isAdelicHol_choiceFn (i : ChoiceIndex j) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j - kernelWeight j) (choiceFn j i) := by
  -- `𝖥_i` is a finite combination of kernels of `(W_j, V″)` with polynomials in the positive
  -- letters, and each of these kernels is holomorphic.
  obtain ⟨c, h_series⟩ := exists_choiceFn_eq_mul_kernelClassSum i
  simp only [h_series, kernelClassSum, classSum, finsum_eq_sum_of_fintype,
    Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta (polyVector_letterPoly_mem_holomorphicData _) g

end NaturalFormHolomorphic

end New.Data

end

end GrhPort7

-- New.Derivatives.Sharpness.NearPairs
section GrhPort8

/-!
# Near pairs of `b`-places and the losses in the sharpness bound

This file studies places at a prime `p` that does not split in `K = ℚ(√-d)`, their partners, and the
`b`-places among them. A near pair is a `b`-place whose partner at an exponent `e < l₀ / 2` in `I_p`
is a `b`-place; `I_p` is the set of odd numbers, or of all `e ≥ 1` if `p = d`. For non-split `p ≤ k`
the `b`-places are sparse along the powers `(-p) ^ j` with `j < l₀`. For `p = d` there are no near
pairs. Writing `v` for the `p`-adic valuation, the file then bounds the losses in the sharpness
bound: for `p ≤ k` the terms of the sums `R_τ = D.partnerMinSum p τ` not coming from a near pair are
covered by `v(B)` for a product `B` of consecutive integers.

Notions from other files:
* `New.Data P`: the data over the parameters `P = (q₀, d)`, with the size parameters `b`, `x`, `x₁`,
  `k`, the exponent `s` and the group `D.Φ` of infinite places of the field `E`.
* `l₀ = New.l₀ D.towerExp`: the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`.
* `D.bPlaces`, `D.weight`: the set of `b`-places and the weight `κ` of a place, equal to `b` at the
  `b`-places and to `a / x₁` elsewhere, where `a = x b`.
* `D.placeOfInt ν`: the place named by the integer `ν`; the partner of `τ` at the exponent `e` is
  `P.partner D.towerExp p e τ = D.placeOfInt (-p ^ e) * τ`.
* `P.placeClass`: the class of a place modulo a divisor of `q₁ = towerDeg s * q₀`.
* `chiK d`: the character `χ_K = (· / d)`; `p` does not split in `K` if `χ_K(p) ≠ 1`.
* `positivePartnerExponents d p`, `piPrimeValuation d p`, `gammaPrime d p`: the set `I_p`, which is
  empty if `p` splits, and the numbers `v(π_p)` and `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.

## Main definitions and results

* `New.Data.summable_posPart_sub_weight`: the series in the predicted valuation `S_p` converges.
* `New.Data.notMem_bPlaces_of_two_partners`: sparseness of the `b`-places along the powers of `-p`.
* `New.Data.IsNearPair.exponent_unique`, `New.Data.IsNearPair.eq_and_eq_of_partner_eq`,
  `New.Data.IsNearPair.end_ne_start`: for non-split `p ≤ k` no place occurs twice among the starts
  and ends of near pairs; two pairs that share a place contradict sparseness.
* `New.Data.lossProduct`: a product `B` of `n♯ = ⌈6 b / k⌉` consecutive integers, the last ones up
  to `l` if `n♯ ≤ l`, with `v(n♯!) ≤ v(B)` and `v(l!) ≤ v((l - n♯)₊!) + v(B)`.
* `New.Data.mul_sum_weight_sub_localPrimeSumTotal`: `γ_p |κ| - S_p = v(π_p) ∑ R_τ`, where `|κ|` is
  the sum of the weights.
* `New.Data.partnerMinSum_le`, `New.Data.error_le_padicValNat_lossProduct`: for `p ≤ k` the terms of
  `R_τ` other than that of a near pair are covered by `v(B)`.

## Relation to the literature

Legendre's formula for `v(n!)` is classical.
-/

open Finset Real Nat New.Parameters

namespace New.Data

variable {P : Parameters}

/-! ## Partners of places at a non-split prime

For `p = d` a place and its partner lie in different classes modulo `q₀`. For a non-split `p ≤ k`
the `b`-places are sparse along the powers of `-p`.
-/

/-- If the place `-p ^ e σ` has the same class modulo `q₀` as the place `σ`, then `p` is not the
prime `d` with `K = ℚ(√-d)`. The infinite places of `E` form the group `(ℤ/q₁)ˣ`. -/
lemma ne_d_of_placeClass_eq (D : Data P) {p e : ℕ} {σ : D.Φ}
    (h_class :
      P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (D.placeOfInt (-p ^ e) * σ) =
        P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ) :
    p ≠ P.d := by
  -- For `p = d` the hypothesis says `-d ^ e = 1` modulo `q₀`, which `d_pow_ne_neg_one` excludes.
  rintro rfl
  have h_coprime_d_q₀ : IsCoprime (P.d : ℤ) P.q₀ :=
    (P.coprime_q₁_d 0).coprime_mul_right.symm.cast
  have h_eq_one : ((-(P.d : ℤ) ^ e : ℤ) : ZMod P.q₀) = 1 := by
    simpa [Units.ext_iff, placeClass_placeOfInt h_coprime_d_q₀.pow_left.neg_left] using h_class
  exact d_pow_ne_neg_one e (by simpa [neg_eq_iff_eq_neg] using h_eq_one)

/-- The series of `(y / p ^ e - κ(-p ^ e σ))⁺` over `e ∈ I_p = positivePartnerExponents P.d p` (the
odd numbers if `p` is inert, all `e ≥ 1` if `p = d`, none if `p` splits) converges; `κ = D.weight`
is the weight of a place. -/
lemma summable_posPart_sub_weight (D : Data P) (p : ℕ) [Fact p.Prime] (y : ℝ) (σ : D.Φ) :
    Summable fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
      (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0 := by
  -- Compare with the series of the norms of `y / p ^ e` over the same `e`.
  refine (hasSum_div_pow_positivePartnerExponents P.d p y).summable.norm.of_norm_bounded
    fun e ↦ ?_
  -- The bound at each `e` is `(y / p ^ e - κ)⁺ ≤ |y / p ^ e|`, as `κ ≥ 0`.
  split_ifs
  · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_def]
    exact sup_le ((sub_le_self _ (cast_nonneg _)).trans (le_norm_self _)) (norm_nonneg _)
  · simp

/-- Sparseness along the powers of `-p`: for a prime `p ≤ k = D.k` that does not split in
`K = ℚ(√-d)`, that is `χ_K(p) = chiK P.d p ≠ 1`, and `0 < i < j < l₀`, the places `σ`, `(-p) ^ i σ`,
`(-p) ^ j σ`, distinct or not, are not all `b`-places. -/
lemma notMem_bPlaces_of_two_partners (D : Data P) {p : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1)
    (hk : p ≤ D.k) (σ : D.Φ) (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j < l₀ D.towerExp)
    (hσ : σ ∈ D.bPlaces) (hσi : D.placeOfInt (-p) ^ i * σ ∈ D.bPlaces)
    (hσj : D.placeOfInt (-p) ^ j * σ ∈ D.bPlaces) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h_not_dvd : ¬p ∣ P.q₁ 0 := fun h ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h)
  have h_coprime : IsCoprime (-p : ℤ) P.q₀ := (isCoprime_q₀_of_not_dvd h_not_dvd).neg_left
  -- The two ratios are `(-p) ^ i = ± p ^ i` and `(-p) ^ j = ± p ^ j`.
  -- Sparseness is stated modulo `ordCompl[p] q₁`, the part of `q₁` prime to `p`.
  have h_ratio (n : ℕ) :
      (P.placeClass (Nat.ordCompl_dvd (P.q₁ D.towerExp) p) (D.placeOfInt (-p) ^ n * σ / σ)).val =
        (((-1) ^ n : ℤˣ) : ℤ) * (p : ZMod (ordCompl[p] (P.q₁ D.towerExp))) ^ n := by
    simp [placeClass_placeOfInt h_coprime, neg_pow (Nat.cast p)]
  exact D.sparse p hp (hk.trans (Nat.le_mul_of_pos_right _ D.t_odd.pos)) i j hi hij hj
    ⟨σ, hσ, _, hσi, _, hσj, (-1) ^ i, (-1) ^ j, h_ratio i, h_ratio j⟩

/-! ## Near pairs -/

/-- `(τ, e)` is a near pair with start `τ` and end `-p ^ e τ`: the exponent `e` lies in `I_p` (odd
if `p` is inert, positive if `p = d`), `e < l₀ / 2`, and both places are `b`-places. -/
structure IsNearPair (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) : Prop where
  /-- The exponent lies in `I_p`. -/
  exponent_mem : e ∈ positivePartnerExponents P.d p
  /-- The exponent is less than `l₀ / 2`. -/
  two_mul_lt : 2 * e < l₀ D.towerExp
  /-- The start is a `b`-place. -/
  start_mem : τ ∈ D.bPlaces
  /-- The end is a `b`-place. -/
  end_mem : P.partner D.towerExp p e τ ∈ D.bPlaces


/-- For `p = d` there are no near pairs, as all `b`-places have the same class modulo `q₀`. -/
lemma IsNearPair.ne_d {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : p ≠ P.d :=
  D.ne_d_of_placeClass_eq
    ((D.placeClass_of_mem_bPlaces _ h.end_mem).trans
      (D.placeClass_of_mem_bPlaces _ h.start_mem).symm)

/-- Near pairs occur only at inert primes, and their exponents are odd, as there are none for
`p = d`. -/
lemma IsNearPair.inert_and_odd {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    chiK P.d p = -1 ∧ Odd e := by
  obtain ⟨-, h_mem⟩ := mem_positivePartnerExponents.1 h.exponent_mem
  exact (mem_partnerExponents.1 h_mem).resolve_left h.ne_d

lemma IsNearPair.inert {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    chiK P.d p = -1 := h.inert_and_odd.1

lemma IsNearPair.odd {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : Odd e :=
  h.inert_and_odd.2

lemma IsNearPair.pos {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) : 0 < e :=
  h.odd.pos

/-- The end `-p ^ e τ` of a near pair `(τ, e)` is `(-p) ^ e τ`, as `e` is odd. -/
lemma IsNearPair.partner_eq {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    P.partner D.towerExp p e τ = D.placeOfInt (-p) ^ e * τ := by
  rw [partner, ← h.odd.neg_pow, placeOfInt_pow]

/-- The end of a near pair, written as `(-p) ^ e τ`, is a `b`-place. -/
lemma IsNearPair.pow_mul_mem {D : Data P} {p : ℕ} {τ : D.Φ} {e : ℕ} (h : D.IsNearPair p τ e) :
    D.placeOfInt (-p) ^ e * τ ∈ D.bPlaces := by
  simpa only [h.partner_eq] using h.end_mem

/-- For a prime `p ≤ D.k` that does not split in `K = ℚ(√-d)`, that is `χ_K(p) ≠ 1`, near pairs
`(τ, e)`, `(τ, e')` with the same start have the same exponent. -/
lemma IsNearPair.exponent_unique {D : Data P} {p : ℕ} {τ : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ e') : e = e' := by
  by_contra hne
  wlog hlt : e < e' generalizing e e' with h_symm
  · exact h_symm h' h (Ne.symm hne) (by lia)
  -- For `e < e'` the `b`-places `τ`, `-p ^ e τ`, `-p ^ e' τ` are a triple that sparseness excludes.
  exact D.notMem_bPlaces_of_two_partners hp h_nonsplit hk τ e e' h.pos hlt
    (by linarith [h'.two_mul_lt]) h.start_mem h.pow_mul_mem h'.pow_mul_mem

/-- For a prime `p ≤ k = D.k` that does not split in `K = ℚ(√-d)`, two near pairs `(τ, e)`,
`(τ', e')` with the same end are equal. -/
lemma IsNearPair.eq_and_eq_of_partner_eq {D : Data P} {p : ℕ} {τ τ' : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ' e')
    (h_end : P.partner D.towerExp p e τ = P.partner D.towerExp p e' τ') : τ = τ' ∧ e = e' := by
  suffices he : e = e' by
    subst he
    exact ⟨mul_left_cancel h_end, rfl⟩
  by_contra hne
  wlog hlt : e < e' generalizing τ τ' e e' with h_symm
  · exact h_symm h' h h_end.symm (Ne.symm hne) (by lia)
  -- For `e < e'` the places `τ'`, `τ = p ^ (e' - e) τ'`, `-p ^ e' τ'` are `b`-places.
  obtain rfl : τ = D.placeOfInt (-p) ^ (e' - e) * τ' := by
    apply mul_left_cancel (a := D.placeOfInt (-p) ^ e)
    rw [← h.partner_eq, h_end, h'.partner_eq, ← mul_assoc, pow_mul_pow_sub _ hlt.le]
  exact D.notMem_bPlaces_of_two_partners hp h_nonsplit hk τ' (e' - e) e' (Nat.sub_pos_of_lt hlt)
    (Nat.sub_lt h'.pos h.pos) (by linarith [h'.two_mul_lt]) h'.start_mem h.start_mem h'.pow_mul_mem

/-- For a prime `p ≤ D.k` that does not split in `K = ℚ(√-d)`, that is `χ_K(p) ≠ 1`, the end
`-p ^ e τ` of a near pair `(τ, e)` is not the start `τ'` of a near pair `(τ', e')`. -/
lemma IsNearPair.end_ne_start {D : Data P} {p : ℕ} {τ τ' : D.Φ} {e e' : ℕ} (hp : p.Prime)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) (h : D.IsNearPair p τ e)
    (h' : D.IsNearPair p τ' e') : P.partner D.towerExp p e τ ≠ τ' := by
  -- Otherwise `τ`, `-p ^ e τ`, `p ^ (e + e') τ` are `b`-places; note that `e, e'` are odd.
  rintro rfl
  have h_end : D.placeOfInt (-p) ^ (e' + e) * τ ∈ D.bPlaces := by
    simpa only [pow_add, mul_assoc, h.partner_eq] using h'.pow_mul_mem
  exact D.notMem_bPlaces_of_two_partners hp h_nonsplit hk τ e (e' + e) h.pos
    (lt_add_of_pos_left e h'.pos) (by linarith [h.two_mul_lt, h'.two_mul_lt]) h.start_mem
      h.pow_mul_mem h_end

end New.Data

/-! ## The losses allowed in the sharpness bound -/

namespace New

/-- The `p`-adic valuation is monotone for divisibility of nonzero natural numbers. -/
lemma padicValNat_mono_of_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by
  simp only [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hb).1 ((pow_multiplicity_dvd p a).trans hab)

/-- One step of Legendre's formula: for the `p`-adic valuation `v = padicValNat p`,
`v(n!) = ⌊n / p⌋ + v(⌊n / p⌋!)`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n ! = n / p + padicValNat p (n / p)! := by
  simp only [Nat.padicValNat_def]
  rw [← multiplicity_mul_div_factorial, multiplicity_factorial_mul, add_comm]

/-- For a prime `p`, the first term of Legendre's formula gives `n / p - 1 ≤ v(n!)`, with
`v = padicValNat p` and `n / p` taken as real division. -/
lemma div_sub_one_le_padicValNat_factorial {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n / p - 1 : ℝ) ≤ padicValNat p n ! := by
  grw [sub_one_lt_floor (n / p : ℝ), floor_div_eq_div, padicValNat_factorial_eq_div_add n,
    ← Nat.le_add_right]

namespace Data

variable {P : Parameters}

/-- The number `n♯ = ⌈6 b / k⌉` of factors given up at each place, for the numbers `b` and `k` of
the data `D`. -/
noncomputable def lossFactorCount (D : Data P) : ℕ := ⌈6 * D.b / D.k⌉₊

/-- The product `B = (l⁻ + 1) ⋯ (l⁻ + n♯)` of the `n♯` integers after `l⁻ = (l - n♯)₊`, where
`n♯ = D.lossFactorCount`. -/
noncomputable def lossProduct (D : Data P) (l : ℕ) : ℕ :=
  (l - D.lossFactorCount + 1).ascFactorial D.lossFactorCount

lemma lossProduct_ne_zero (D : Data P) (l : ℕ) : D.lossProduct l ≠ 0 := (ascFactorial_pos _ _).ne'

/-- `v(n♯!) ≤ v(B)` for the `p`-adic valuation `v = padicValNat p`, as the product
`B = D.lossProduct l` of `n♯ = D.lossFactorCount` consecutive integers is a multiple of `n♯!`. -/
lemma padicValNat_factorial_lossFactorCount_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p D.lossFactorCount ! ≤ padicValNat p (D.lossProduct l) :=
  padicValNat_mono_of_dvd (factorial_dvd_ascFactorial _ _) (D.lossProduct_ne_zero l)

/-- `v(l!) ≤ v(l⁻!) + v(B)` with `v = padicValNat p`, for `l⁻ = (l - n♯)₊`, `n♯ = D.lossFactorCount`
and the product `B = D.lossProduct l` of the `n♯` integers after `l⁻`, as `l!` divides
`(l⁻ + n♯)! = l⁻! B`. -/
lemma padicValNat_factorial_le_add_lossProduct (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p l ! ≤
      padicValNat p (l - D.lossFactorCount)! + padicValNat p (D.lossProduct l) := by
  have hmul : padicValNat p ((l - D.lossFactorCount)! * D.lossProduct l) =
      padicValNat p (l - D.lossFactorCount)! + padicValNat p (D.lossProduct l) := by
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul (factorial_ne_zero _) (D.lossProduct_ne_zero l)
  rw [← hmul, lossProduct, factorial_mul_ascFactorial]
  exact padicValNat_mono_of_dvd (factorial_dvd_factorial le_tsub_add) (factorial_ne_zero _)

/-- `x ^ 42 ≤ n♯ = ⌈6 b / k⌉` for the numbers `x`, `b` and `k` of the data `D`, as `b` is far larger
than `x` and `k`. -/
lemma x_pow_le_lossFactorCount (D : Data P) : D.x ^ 42 ≤ D.lossFactorCount :=
  (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))

/-- Legendre's formula up to `O(log b)`: for `n ≤ 2 b` and `p ≥ 3`, the `p`-adic valuation
`v(n!) = padicValNat p n!` lies between `n / (p - 1) - (log b + 2)` and `n / (p - 1)`; here `b` is
the size parameter of the data `D` and `D.logB = log b`. -/
lemma padicValNat_factorial_mem_Icc_of_le (D : Data P) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {n : ℕ}
    (hn : n ≤ 2 * D.b) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc (n / (p - 1) - (D.logB + 2)) (n / (p - 1) : ℝ) := by
  -- The number of digits of `n` in base `p ≥ e` is at most `⌈log b⌉ + 1`.
  have h_logB : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_digits : n < p ^ (⌈D.logB⌉₊ + 1) := by
    rify
    calc (n : ℝ) ≤ 2 * exp D.logB := hn -- by the definition of `b`
      _ < exp 1 * exp D.logB := mul_lt_mul_of_pos_right exp_one_gt_two (exp_pos _)
      _ ≤ exp 1 ^ (⌈D.logB⌉₊ + 1) := by grw [_root_.pow_succ', exp_one_pow, ← le_ceil]
      _ ≤ p ^ (⌈D.logB⌉₊ + 1) := by grw [exp_one_lt_three.le, ← hp3, cast_ofNat]
  refine Set.Icc_subset_Icc_left ?_ (padicValNat_factorial_mem_Icc h_digits)
  push_cast
  linarith [ceil_lt_add_one h_logB]

/-- For `p ≥ 3` and `n₁ + n₂ + n₃ ≤ 2 b`, the multinomial coefficient
`(n₁ + n₂ + n₃)! / (n₁! n₂! n₃!)` has valuation at most `3 (log b + 2)`.

This is a consequence of Legendre's formula for the `p`-adic valuation of factorials, applied
through two-sided bounds on `v(n!)` for `n ≤ 2 b`. -/
lemma padicValNat_factorial_add_add_le (D : Data P) {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {n₁ n₂ n₃ : ℕ} (hn : (n₁ + n₂ + n₃ : ℕ) ≤ 2 * D.b) :
    (padicValNat p (n₁ + n₂ + n₃)! : ℝ) ≤
      padicValNat p n₁ ! + padicValNat p n₂ ! + padicValNat p n₃ ! + 3 * (D.logB + 2) := by
  -- In Legendre's formula the main terms `n / (p - 1)` cancel.
  have h_lower {n : ℕ} (h_le : n ≤ n₁ + n₂ + n₃) :
      (n / (p - 1) - (D.logB + 2) : ℝ) ≤ padicValNat p n ! :=
    (D.padicValNat_factorial_mem_Icc_of_le hp3 ((cast_le.2 h_le).trans hn)).1
  have h_upper : (padicValNat p (n₁ + n₂ + n₃)! : ℝ) ≤ (n₁ + n₂ + n₃ : ℕ) / (p - 1) :=
    (D.padicValNat_factorial_mem_Icc_of_le hp3 hn).2
  rw [cast_add, cast_add, add_div, add_div] at h_upper
  linarith [h_lower (n := n₁) (by lia), h_lower (n := n₂) (by lia), h_lower (n := n₃) (by lia)]

/-- `n♯ / p - 1 ≤ v(n♯!) ≤ v(B)` for the `p`-adic valuation `v = padicValNat p`,
`n♯ = D.lossFactorCount` and the product `B = D.lossProduct l` of `n♯` consecutive integers. -/
lemma lossFactorCount_div_sub_one_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    (D.lossFactorCount / p - 1 : ℝ) ≤ padicValNat p (D.lossProduct l) := by
  grw [div_sub_one_le_padicValNat_factorial, D.padicValNat_factorial_lossFactorCount_le l]

/-- The term `min (κ(τ) / p ^ e) (κ(-p ^ e τ))` for `e ∈ I_p = positivePartnerExponents P.d p`, and
`0` for the other `e`; `κ` is the weight of a place. -/
noncomputable def partnerMinTerm (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    min (D.weight τ / p ^ e : ℝ) (D.weight (P.partner D.towerExp p e τ)) else 0

/-- The sum `R_τ` of `min (κ(τ) / p ^ e) (κ(-p ^ e τ))` over `e ∈ I_p` (the odd numbers if `p` is
inert, all `e ≥ 1` if `p = d`); `κ` is the weight of a place. -/
noncomputable def partnerMinSum (D : Data P) (p : ℕ) (τ : D.Φ) : ℝ :=
  ∑' e : ℕ, D.partnerMinTerm p τ e

lemma partnerMinTerm_nonneg (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) :
    0 ≤ D.partnerMinTerm p τ e := by
  unfold partnerMinTerm
  positivity

/-- Each term `D.partnerMinTerm p τ e` is at most `κ(τ) / p ^ e`, where `κ(τ) = D.weight τ` is the
weight of `τ`. -/
lemma partnerMinTerm_le_div (D : Data P) (p : ℕ) (τ : D.Φ) (e : ℕ) :
    D.partnerMinTerm p τ e ≤ D.weight τ / p ^ e := by
  unfold partnerMinTerm
  split_ifs
  · exact min_le_left _ _
  · positivity

lemma partnerMinSum_nonneg (D : Data P) {p : ℕ} (τ : D.Φ) : 0 ≤ D.partnerMinSum p τ :=
  tsum_nonneg (D.partnerMinTerm_nonneg p τ)

/-- The identity `γ_p |κ| - S_p = v(π_p) ∑ R_τ`, the last sum over the infinite places `τ` of `E`.
The weights are `κ = D.weight`, with sum `|κ|`. Then `S_p = D.localPrimeSumTotal p`, the predicted
valuation, is the sum over `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))⁺` over `e ∈ I_p`, and
`R_τ = D.partnerMinSum p τ` is the sum of `min (κ(τ) / p ^ e) (κ(-p ^ e τ))` over the same `e`. -/
lemma mul_sum_weight_sub_localPrimeSumTotal (D : Data P) (p : ℕ) [Fact p.Prime] :
    gammaPrime P.d p * ∑ τ : D.Φ, (D.weight τ : ℝ) - D.localPrimeSumTotal p =
      piPrimeValuation P.d p * ∑ τ : D.Φ, D.partnerMinSum p τ := by
  -- At each place use `γ_p = v(π_p) ∑ p ^ (-e)`, the sum over `e ∈ I_p`, and
  -- `y - (y - z)₊ = min y z`.
  rw [localPrimeSumTotal, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  have h_geom := hasSum_div_pow_positivePartnerExponents P.d p (D.weight τ : ℝ)
  have h_sub_posPart (y z : ℝ) : y - (y - z)⁺ = min y z := by grind [posPart_def]
  have h_min : D.partnerMinSum p τ = D.weight τ * gammaPrime P.d p / piPrimeValuation P.d p -
      ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
        (D.weight τ / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ) : ℝ)⁺ else 0 := by
    rw [← h_geom.tsum_eq, ← h_geom.summable.tsum_sub (D.summable_posPart_sub_weight p _ τ)]
    exact tsum_congr fun e ↦ by simp [partnerMinTerm, partner, ite_sub_ite, h_sub_posPart]
  rw [h_min, localPrimeSum]
  field [(piPrimeValuation_pos P.d p).ne']

/-- Off the `b`-places the weight of a place is `a / x₁`. -/
lemma weight_of_notMem (D : Data P) {τ : D.Φ} (hτ : τ ∉ D.bPlaces) :
    (D.weight τ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right hτ]

/-- A `b`-place has weight `a / x = b`, as `a = x b`. -/
lemma weight_of_mem (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : (D.weight τ : ℝ) = D.b := by
  rw [cast_weight, ite_eq_left hτ, cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX : D.x ≠ 0)]

lemma b_le_weight (D : Data P) {τ : D.Φ} (hτ : τ ∈ D.bPlaces) : D.b ≤ D.weight τ :=
  (D.weight_of_mem hτ).ge

/-- For any `n` and `e`, the term of `R_τ` with exponent `e + n` is at most `b / (p ^ n 2 ^ e)`, the
general term of a geometric series with sum `2 b / p ^ n`. The term at an exponent `i` is
`D.partnerMinTerm p τ i`. -/
lemma partnerMinTerm_add_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] (τ : D.Φ) (n e : ℕ) :
    D.partnerMinTerm p τ (e + n) ≤ 2 * D.b / p ^ n / 2 / 2 ^ e := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  calc D.partnerMinTerm p τ (e + n) ≤ D.weight τ / p ^ (e + n) := D.partnerMinTerm_le_div p τ _
    _ ≤ D.b / (2 ^ e * p ^ n) := by
        grw [D.weight_le_b τ, pow_add, ← pow_le_pow_left₀ zero_le_two hp2 e]
    _ = 2 * D.b / p ^ n / 2 / 2 ^ e := by field

/-- The series of the terms `D.partnerMinTerm p τ e` over `e` converges, by comparison with a
geometric series. -/
lemma summable_partnerMinTerm (D : Data P) {p : ℕ} [Fact p.Prime] (τ : D.Φ) :
    Summable (D.partnerMinTerm p τ) :=
  (summable_geometric_two' _).of_nonneg_of_le (D.partnerMinTerm_nonneg p τ)
    (D.partnerMinTerm_add_le τ 0)

/-- Let `n ≥ l₀ / 2`, where `l₀ = l₀ D.towerExp` is the least power of `3` above `27 D.towerExp`.
Then the terms `D.partnerMinTerm p τ e`, `e ≥ n`, add up to at most `2 b / (k p)`. -/
lemma tsum_partnerMinTerm_add_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] (τ : D.Φ) {n : ℕ}
    (hn : l₀ D.towerExp ≤ 2 * n) :
    ∑' e : ℕ, D.partnerMinTerm p τ (e + n) ≤ 2 * D.b / (D.k * p) := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have h_towerExp_lt : D.towerExp < n := by linarith [mul_lt_l₀ D.towerExp]
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := exists_eq_succ_of_ne_zero h_towerExp_lt.ne_bot
  have hk_le : (D.k : ℝ) ≤ p ^ n' :=
    calc (D.k : ℝ) ≤ 2 ^ D.towerExp := D.le_of_hasLogBound
      _ ≤ 2 ^ n' := pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ h_towerExp_lt)
      _ ≤ p ^ n' := pow_le_pow_left₀ zero_le_two hp2 n'
  calc ∑' e : ℕ, D.partnerMinTerm p τ (e + (n' + 1)) ≤ 2 * D.b / p ^ (n' + 1) :=
        hasSum_le (D.partnerMinTerm_add_le τ _)
          ((summable_nat_add_iff _).2 (D.summable_partnerMinTerm τ)).hasSum
          (hasSum_geometric_two' _)
    _ ≤ 2 * D.b / (D.k * p) := by grw [_root_.pow_succ, ← hk_le]

/-- If `e < l₀ / 2` and `(τ, e)` is not a near pair, then the term `D.partnerMinTerm p τ e` is at
most `a / x₁`. This term is `min (κ(τ) / p ^ e) (κ(-p ^ e τ))` if `e` lies in the set `I_p` and `0`
otherwise. -/
lemma partnerMinTerm_le_of_not_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime] {τ : D.Φ} {e : ℕ}
    (he : 2 * e < l₀ D.towerExp) (h_not_near : ¬D.IsNearPair p τ e) :
    D.partnerMinTerm p τ e ≤ D.a / D.x₁ := by
  by_cases h_start : τ ∈ D.bPlaces
  · unfold partnerMinTerm
    split_ifs with h_exponent
    · have h_end : P.partner D.towerExp p e τ ∉ D.bPlaces := fun h_mem ↦
        h_not_near ⟨h_exponent, he, h_start, h_mem⟩
      exact min_le_of_right_le (D.weight_of_notMem h_end).le
    · positivity
  · calc D.partnerMinTerm p τ e ≤ D.weight τ / p ^ e := D.partnerMinTerm_le_div p τ e
      _ ≤ D.weight τ := div_le_self (cast_nonneg _) (one_le_pow₀ (mod_cast hp.out.one_le))
      _ = D.a / D.x₁ := D.weight_of_notMem h_start

/-- Let `c ≥ 0`, and suppose that a near pair `(τ, e)` can occur only for `e = e₀`, and that
`κ(τ) / p ^ e₀ ≤ c + 1` if it occurs. Then `R_τ ≤ c + 1 + l₀ a / x₁ + 2 b / (k p)`: the term of the
near pair is at most `c + 1`, each other term with `e < l₀ / 2` at most `a / x₁`, and the rest add
up to at most `2 b / (k p)`. -/
lemma partnerMinSum_le (D : Data P) {p : ℕ} [Fact p.Prime] {τ : D.Φ} {e₀ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h_near : ∀ e : ℕ, D.IsNearPair p τ e → e = e₀ ∧ (D.weight τ : ℝ) / p ^ e ≤ c + 1) :
    D.partnerMinSum p τ ≤ c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) := by
  -- Cut the series at `n = ⌈l₀ / 2⌉`.
  obtain ⟨n, hn_lower, hn_upper⟩ : ∃ n : ℕ, l₀ D.towerExp ≤ 2 * n ∧ 2 * n ≤ l₀ D.towerExp + 1 :=
    ⟨(l₀ D.towerExp + 1) / 2, by lia, by lia⟩
  have h_term_le (e : ℕ) (he : e ∈ range n) :
      D.partnerMinTerm p τ e ≤ (if e = e₀ then c + 1 else 0) + D.a / D.x₁ := by
    by_cases h_pair : D.IsNearPair p τ e
    · obtain ⟨rfl, h_term⟩ := h_near e h_pair
      rw [ite_eq_left rfl]
      exact le_add_of_le_of_nonneg ((D.partnerMinTerm_le_div p τ e).trans h_term) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (D.partnerMinTerm_le_of_not_isNearPair (by grind) h_pair)
  have h_single : ∑ e ∈ range n, (if e = e₀ then c + 1 else 0) ≤ c + 1 := by
    simp [sum_ite_eq', apply_ite (· ≤ c + 1), add_nonneg hc zero_le_one]
  calc D.partnerMinSum p τ = ∑ e ∈ range n, D.partnerMinTerm p τ e + ∑' e : ℕ,
         D.partnerMinTerm p τ (e + n) :=
        ((D.summable_partnerMinTerm τ).sum_add_tsum_nat_add n).symm
    _ ≤ ∑ e ∈ range n, ((if e = e₀ then c + 1 else 0) + D.a / D.x₁) + 2 * D.b / (D.k * p) :=
        add_le_add (sum_le_sum h_term_le) (D.tsum_partnerMinTerm_add_le τ hn_lower)
    _ ≤ c + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) := by
        grw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, h_single,
          show n ≤ l₀ D.towerExp by lia]

/-- For a prime `p ≤ k` and any `l`, the errors at one place add up to at most
`3 b / (k p) ≤ n♯ / p - 1 ≤ v(B)`. There are three errors: `3 (log b + 2) + x ^ 42 + 1`, which is at
most the weight `a / x₁` off the `b`-places; `l₀` times that weight; and `2 b / (k p)`. -/
lemma error_le_padicValNat_lossProduct (D : Data P) {p : ℕ} [hp : Fact p.Prime] (hk : p ≤ D.k)
    (l : ℕ) :
    3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) ≤
      padicValNat p (D.lossProduct l) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have h_small : 3 * (D.logB + 2) + D.x ^ 42 + 1 ≤ D.a / D.x₁ := D.le_of_hasLogBound
  have h_one : (1 : ℝ) ≤ (l₀ D.towerExp + 1) * (D.a / D.x₁) :=
    one_le_mul_of_one_le_of_one_le (by simp) D.le_of_hasLogBound
  have h_gap : (l₀ D.towerExp + 1) * (D.a / D.x₁) ≤ D.b / (D.k * p) :=
    calc (l₀ D.towerExp + 1) * (D.a / D.x₁) ≤ (81 * D.towerExp + 1) * (D.a / D.x₁) := by
          grw [l₀_le_mul D.towerExp_ne_zero, cast_mul, cast_ofNat]
      _ ≤ D.b / (D.k * D.k) := D.le_of_hasLogBound
      _ ≤ D.b / (D.k * p) := by grw [hk]
  have h_length : 6 * (D.b / (D.k * p)) ≤ D.lossFactorCount / p := by
    grw [lossFactorCount, ← le_ceil, ← mul_div_assoc, div_div]
  calc 3 * (D.logB + 2) + D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)
      ≤ 3 * (D.b / (D.k * p)) := by linarith [h_small, h_gap, mul_div_assoc 2 D.b (D.k * p)]
    _ ≤ D.lossFactorCount / p - 1 := by linarith [h_one, h_gap, h_length]
    _ ≤ padicValNat p (D.lossProduct l) := D.lossFactorCount_div_sub_one_le l

end Data

end New

end GrhPort8

-- New.UpperBound.Divisibility.JetExponent
section GrhPort9

/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `e ∈ I_p` (`e` odd, or
`p = d`) such that `τ` and `(-p ^ e) τ` are `a`-places outside `ev`. In `lowColumns` and `lowBoxes`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.Data.divisibilityBound`: the divisibility bound at `p` of stage `j`, for a set `S` of places.
* `New.Data.le_divisibilityBound`: the lower bound for the divisibility bound by the gain at `p`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
-/

noncomputable section

namespace New.Data

section DivisibilityBound

open Finset Real Nat

variable {P : Parameters} {D : Data P}

/-- The number of columns at τ of height below n_{j+1} and different from 1: the sum of
`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowColumns (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  if h = 1 then 0 else D.columnCount τ h

/-- The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of
h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowBoxes (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  h * if h = 1 then 0 else D.columnCount τ h

/-- The divisibility bound at `p` of stage `j`, for a set `ev` of places. Remove the columns of
height one at the places of `ev` from the diagrams `D.columnCount`, read at heights below
`n = D.n (j + 1)`. The bound is the predicted divisibility of what remains, plus the full gain
`γ_p = gammaPrime P.d p` for each removed box, less `f n ^ 3 (1 + log_p (max B 1))`. Here `B` is the
number of boxes before the removal. -/
noncomputable def divisibilityBound (p j : ℕ) (ev : Finset D.Φ) : ℝ :=
  predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount ev)
    (D.n (j + 1)) +
    gammaPrime P.d p * (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount ev)
      (D.n (j + 1))) -
    D.f * D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ))

/-- The length of the long row at `τ` (the `a` columns of height one at an `a`-place) after removing
the long rows at the places of `ev`. -/
noncomputable def longRow (ev : Finset D.Φ) (τ : D.Φ) : ℝ := if τ ∈ D.aPlaces \ ev then D.a else 0

/-- The term of the place `τ` and the exponent `e` in the predicted divisibility of stage `j`, after
removing the long rows at the places of `ev` and without the factor `v(π_p)`. It is zero unless
`e ∈ I_p = positivePartnerExponents P.d p`, and `P.partner D.towerExp p e τ` is the place
`(-p ^ e) τ`. -/
noncomputable def partnerTerm (p j : ℕ) (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : ℝ :=
  if e ∈ positivePartnerExponents P.d p then
    (longRow ev τ / p ^ e - longRow ev (P.partner D.towerExp p e τ) -
        D.lowColumns j (P.partner D.towerExp p e τ))⁺ +
      (D.lowBoxes j τ / p ^ e - D.lowBoxes j (P.partner D.towerExp p e τ) : ℝ)⁺ - D.lowColumns j τ /
        p ^ e
  else 0

variable {p : ℕ} [q : Fact p.Prime]

/-- The terms `partnerTerm p j S τ e = (L τ / p ^ e - L τ' - c τ')₊ + (l τ / p ^ e - l τ')₊ - c
τ / p ^ e`, where `τ' = (-p ^ e) τ`, `L = longRow S`, `c = lowColumns j` and `l = lowBoxes j` (zero
unless `e ∈ positivePartnerExponents P.d p`), are summable over `e`. -/
lemma summable_partnerTerm (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    Summable (partnerTerm p j S τ) := by
  -- Each term is bounded in absolute value by a constant times `1 / p ^ e`.
  refine (hasSum_div_pow_positivePartnerExponents P.d p
    (longRow S τ + D.lowBoxes j τ + D.lowColumns j τ)).summable.of_norm_bounded fun e ↦ ?_
  have h_abs {a a' b b' c : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
      (hc : 0 ≤ c) : |(a - a')⁺ + (b - b')⁺ - c| ≤ a + b + c := by grind [posPart_def]
  rw [partnerTerm, sub_sub, add_div, add_div, norm_eq_abs]
  split_ifs
  · unfold longRow
    apply h_abs <;> positivity
  · simp

/-- After removing the long rows at the places of `S`, the number of columns of height one at `τ`
below `n_{j+1}` is `longRow S τ`. -/
lemma heightOneColumns_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ) = longRow S τ := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  by_cases τ ∈ S <;> simp [heightOneColumns, eraseHeightOne, longRow, columnCount, *]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
low columns: `lowColumnCount` at height bound `D.n (j + 1)` equals `D.lowColumns j τ`. -/
lemma lowColumnCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowColumnCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowColumns j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
boxes in the low columns: `lowBoxCount` at height bound `D.n (j + 1)` equals `D.lowBoxes j τ`. -/
lemma lowBoxCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowBoxCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowBoxes j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

variable (D) in
/-- The loss `D.loss p` is at least `f * logB ^ 2 * (a / p)`: for `p ≡ ±1` modulo `m` it carries
the additional factor `m ≥ 1`. -/
lemma le_loss (p : ℕ) : D.f * D.logB ^ 2 * (D.a / p) ≤ D.loss p := by
  unfold loss
  bound [D.ten_thousand_le_m]

variable (D) in
/-- For odd `e` and an `a`-place `τ`, the place `D.placeOfInt (-p ^ e) * τ` is an `a`-place if and
only if `D.o₀ p` divides `e`. -/
lemma placeOfInt_mul_mem_aPlaces_iff {p e : ℕ} (he : Odd e) (τ : D.Φ) (hτ : τ ∈ D.aPlaces) :
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces ↔ D.o₀ p ∣ e := by
  simp_all [← he.neg_pow, ← Parameters.placeOfInt_pow, o₀, aPlaces, orderOf_dvd_iff_pow_eq_one]

/-- If `(τ, e)` is a collision at `p` outside `S`, that is, `τ` and `placeOfInt (-p ^ e) * τ` are
`a`-places outside `S` and `e ∈ I_p` (it is odd, or `p = d`), then `p ≠ d`, and `e` is odd and
divisible by the order `o₀ p` of `-p` modulo `q₀`. -/
lemma IsCollision.ne_and_odd_and_dvd {p : ℕ} {S : Finset D.Φ} {τ : D.Φ} {e : ℕ}
    (h : D.IsCollision p S τ e) : p ≠ P.d ∧ Odd e ∧ D.o₀ p ∣ e := by
  grind [IsCollision, mem_positivePartnerExponents, mem_partnerExponents, aPlaces,
    ne_d_of_placeClass_eq, placeOfInt_mul_mem_aPlaces_iff]

/-- Let `p` be a prime and `S` a set of infinite places of `E` (`D.Φ` is the type of these places,
`f` their number). If every collision has `e ≥ o`, then `collisionSum p S`, the sum of `a / p ^ e`
over the collisions, is at most `2 f a / p ^ o`; here `a = D.a` is the length of a long row. -/
lemma collisionSum_le {S : Finset D.Φ} {o : ℕ}
    (h_le : ∀ {τ : D.Φ} {e : ℕ}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  classical
  -- At each of the `f` places the series starts at `e = o`, and as `p ≥ 2` its terms are at most
  -- those of the geometric series with first term `a / p ^ o` and ratio `1 / 2`.
  have h_place (τ : D.Φ) :
      ∑' e : ℕ, ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0 ≤ D.a / p ^ o * 2 := by
    set t : ℕ → ℝ := fun e ↦ ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0
    have h_support : Function.support t ⊆ Set.range (o + ·) :=
      fun e he ↦ le.dest (by grind)
    have h_bound (e : ℕ) : ‖t (o + e)‖ ≤ D.a / p ^ o * 2 / 2 / 2 ^ e :=
      calc ‖t (o + e)‖ ≤ (D.a / p ^ o / p ^ e : ℝ) := by
            unfold t
            split <;> simp [pow_add, ← div_div]; positivity
        _ ≤ D.a / p ^ o / 2 ^ e := by gcongr; exact mod_cast q.1.two_le
        _ = _ := by ring
    grw [← (add_right_injective o).tsum_eq h_support, le_norm_self (tsum _)]
    exact tsum_of_norm_bounded (hasSum_geometric_two' _) h_bound
  grw [collisionSum, h_place]
  simp [field]

/-- Let the prime `p` be below the cut-off `x₁`, non-split in `K = ℚ(√-d)` and not exceptional. Then
`m * collisionSum p ∅ ≤ loss p`, where `loss p` is `m f a (log b)² / p` if `p ≡ ±1` modulo `m` and
`f a (log b)² / p` otherwise. Here `m` is the number of lifts, `f` the number of infinite places of
`E`, and `a = x b` is the product of the scales `x` and `b` of the data. -/
lemma mul_collisionSum_le_loss (hp : D.IsSmallNonsplit p)
    (h_not_exceptional : ¬D.IsExceptional p) :
    D.m * D.collisionSum p ∅ ≤ D.loss p := by
  grw [loss, ← (D.le_of_hasLogBound : 2 ≤ D.logB ^ 2)]
  split
  · -- If `p ≡ ±1` modulo `m`, the loss has the factor `m`, and it is enough that exponents are
    -- positive.
    grw [collisionSum_le (o := 1) (by grind [IsCollision, mem_positivePartnerExponents])]
    grind
  · -- Otherwise a collision has `e` an odd multiple of `o₀`. So either there is none, or `o₀` is
    -- odd and exceeds `ceilLogLifts p`, as `p` is not exceptional; and `m ≤ p ^ ceilLogLifts p`.
    have h_far {τ : D.Φ} {e : ℕ} (hc : D.IsCollision p ∅ τ e) : D.ceilLogLifts p + 1 ≤ e := by
      obtain ⟨h_ne, h_odd, h_dvd⟩ := hc.ne_and_odd_and_dvd
      grind [IsExceptional, chiK_cases, Odd.of_dvd_nat, Nat.le_of_dvd h_odd.pos h_dvd]
    grw [collisionSum_le h_far, le_pow_clog q.1.one_lt D.m, ← ceilLogLifts]
    have hp_ne : p ≠ 0 := q.1.ne_zero
    simp [pow_succ, field]

/-- The least height `k` of a low column is below `n_{j+1}`. -/
lemma k_mem_range_n_succ (j : ℕ) : D.k ∈ range (D.n (j + 1)) := by simp [n]

variable {j : ℕ}

/-- The number `lowBoxes j σ` of boxes in the low columns at `σ` is at least `k w`, where
`w = D.weight σ` and `k` is the least height of a low column: the columns of height `k` alone have
that many boxes. -/
lemma mul_weight_le_lowBoxes (j : ℕ) (σ : D.Φ) : D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ := by
  have h_single : D.k * (if D.k = 1 then 0 else D.columnCount σ D.k) ≤ D.lowBoxes j σ :=
    single_le_sum (f := fun h : ℕ ↦ h * if h = 1 then 0 else D.columnCount σ h) (by simp)
      (k_mem_range_n_succ j)
  grw [← h_single, weight_le_liftWeight_sub _ 1]
  rify
  gcongr
  norm_cast
  grind [columnCount]

/-- Let `j < m`, with `m = D.m` the number of lifts, and `σ : D.Φ` an infinite place of `E`. The
number `D.lowColumns j σ` of columns at `σ` of height below `n_{j+1}` and other than `1` is at most
`D.weight σ + x ^ 60`, where `x` is the scale `D.x`: there are about `D.weight σ` of height `k` and
at most `D.gap` of every other height. -/
lemma lowColumns_le (hj : j < D.m) (σ : D.Φ) :
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 := by
  -- The size of the rank, as an instance for `D.le_of_hasLogBound`, which compares orders of
  -- magnitude.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowColumns j σ : ℝ) ≤ D.liftWeight 1 σ + D.n (j + 1) * D.gap := by
        grw [lowColumns, columnCount_le]
        simp [k_mem_range_n_succ j, sum_add_distrib]
    _ ≤ D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < D.m`, the number `D.lowBoxes j σ` of boxes in the columns at `σ` of height below
`n_{j+1}` and different from `1` is at most `D.k * D.weight σ + D.x ^ 60`. -/
lemma lowBoxes_le (hj : j < D.m) (σ : D.Φ) :
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := by
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowBoxes j σ : ℝ) ≤
        D.k * D.liftWeight 1 σ + (D.n (j + 1) * (D.n (j + 1) - 1) / 2 : ℕ) * D.gap := by
        grw [lowBoxes, columnCount_le]
        simp [k_mem_range_n_succ j, mul_add, sum_add_distrib, ← sum_mul, sum_range_id]
    _ ≤ D.k * D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, Nat.div_le_self, sub_le, mul_add,
          add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < m` and an infinite place `σ` of weight `w = D.weight σ` (that is `a / x` at a `b`-place
and `a / x₁` at any other): the number of boxes in the low columns lies between `k w` and
`k w + x ^ 60`, and the number of low columns is at most `w + x ^ 60`. -/
lemma lowColumns_lowBoxes_bounds (hj : j < D.m) (σ : D.Φ) :
    D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ ∧
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 ∧
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 :=
  ⟨mul_weight_le_lowBoxes j σ, lowColumns_le hj σ, lowBoxes_le hj σ⟩

/-- For `j < D.m`, the number `boxes D.columnCount (D.n (j + 1))` of boxes in the columns of height
below `D.n (j + 1)` equals `D.a` times the number of a-places `D.aPlaces`, plus the sum over `σ` of
`D.lowBoxes j σ`, the boxes in columns at `σ` of height below `D.n (j + 1)` other than `1`. -/
lemma boxes_eq_aPlaces_add_low (_hj : j < D.m) :
    (boxes D.columnCount (D.n (j + 1)) : ℝ) = #D.aPlaces * D.a + ∑ σ : D.Φ,
      (D.lowBoxes j σ : ℝ) := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  have h_split (σ : D.Φ) (h : ℕ) : h * D.columnCount σ h =
      (if h = 1 then if σ ∈ D.aPlaces then D.a else 0 else 0) + h * if h = 1 then 0 else
        D.columnCount σ h := by
    split_ifs <;> simp_all [columnCount]
  simp_rw [boxes, h_split, sum_add_distrib]
  simp [lowBoxes, h_one, Finset.univ_inter]

/-- For `j < m` the boxes removed with the columns of height one at the places of `S` are the `a`
boxes at each a-place in `S`. -/
lemma boxes_sub_boxes_eraseHeightOne (hj : j < D.m) (S : Finset D.Φ) :
    (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount S) (D.n (j + 1)) : ℝ)
      =
      #(D.aPlaces ∩ S) * D.a := by
  have h_card : (#D.aPlaces : ℝ) = #(D.aPlaces \ S) + #(D.aPlaces ∩ S) :=
    mod_cast (card_sdiff_add_card_inter D.aPlaces S).symm
  simp [-Nat.cast_sum, boxes_eq_aPlaces_add_low hj, boxes_eq_sum, heightOneColumns_eraseHeightOne,
    lowBoxCount_eraseHeightOne, sum_add_distrib, longRow, h_card, add_mul, sum_ite_mem, -mem_sdiff,
    Finset.univ_inter]

/-- Let `p` be a prime and `j < m`, the number of lifts. The diagram at an infinite place `τ` of `E`
has `D.columnCount τ h` columns of height `h`. Let `B` be the number of boxes of these diagrams, at
all places, in the columns of height below the rank `n_{j+1} = D.n (j + 1)`. Then
`1 + log_p (max B 1)` is at most `(log b) ^ 2`, where `b` is the largest scale of the data and
`log b = D.logB`. -/
lemma one_add_logb_boxes_le (hj : j < D.m) :
    1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) ≤ D.logB ^ 2 := by
  have h_low (σ : D.Φ) : (D.lowBoxes j σ : ℝ) ≤ D.M :=
    (lowBoxes_le hj σ).trans D.le_of_hasLogBound
  have h_boxes : ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) ≤ D.f * D.a + D.f * D.M +
    1 := by
    grw [max_le_add_of_nonneg (Nat.zero_le _) zero_le_one, cast_add_one,
      boxes_eq_aPlaces_add_low hj,
      h_low, card_le_univ]
    simp [f, Core.numInfPlaces]
  have h_log : 1 / 2 ≤ Real.log p := by
    grw [← q.out.two_le]
    linarith [Real.log_two_gt_d9]
  calc _ ≤ 1 + Real.log (D.f * D.a + D.f * D.M + 1) / (1 / 2) := by
        grw [logb, ← h_log, h_boxes]
    _ ≤ D.logB ^ 2 := D.le_of_hasLogBound

/-- Let `j < m`, let the prime `p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, let
`e ∈ positivePartnerExponents P.d p`, let `S` be a set of infinite places of `E`, and let
`τ' = D.placeOfInt (-p ^ e) * τ` be the product of `τ` with the place of the class of `-p ^ e`
modulo `q₁`. With `a = x b` the product of the scales `x` and `b`, the weight `w = D.weight` is
`a / x` at the b-places and `a / x₁` elsewhere. Let `L = longRow S` be `a` at the a-places outside
`S` and `0` elsewhere, and let `c = lowColumns j` count the columns of height below `n_{j+1}` other
than `1`. For an a-place `τ` the number `(a / p ^ e - w τ')₊` is at most
`(L τ / p ^ e - L τ' - c τ')₊ + x ^ 60`, plus `a / p ^ e` if `τ ∈ S` or if `(τ, e)` is a collision.
For `τ ∈ S` and `e = 1` the bound still holds with `a / x₁` added on the left. -/
lemma posPart_sub_weight_le_posPart_longRow (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) {e : ℕ} (he : e ∈ positivePartnerExponents P.d p)
    [Decidable (D.IsCollision p S τ e)] :
    (if τ ∈ D.aPlaces then (D.a / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ) : ℝ)⁺ else 0) +
        (if e = 1 ∧ τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      (longRow S τ / p ^ e - longRow S (D.placeOfInt (-p ^ e) * τ) -
          D.lowColumns j (D.placeOfInt (-p ^ e) * τ))⁺ +
        (if τ ∈ D.aPlaces ∩ S then (D.a / p ^ e : ℝ) else 0) +
        (if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + D.x ^ 60 := by
  set τ' : D.Φ := D.placeOfInt (-p ^ e) * τ with hτ'
  have hp_pos : (0 : ℝ) < p := mod_cast q.out.pos
  have h_quot : (0 : ℝ) ≤ D.a / p ^ e := by positivity
  have h_err : 0 ≤ D.x ^ 60 := by positivity
  have h_weight : (D.a / D.x₁ : ℝ) ≤ D.weight τ' := (D.weight_mem_Icc τ').1
  by_cases h_aPlace : τ ∈ D.aPlaces
  swap
  · simp only [h_aPlace, mem_inter, false_and, and_false, ite_false, add_zero]
    positivity
  have h_nonneg : (0 : ℝ) ≤ D.weight τ' := Nat.cast_nonneg _
  simp only [IsCollision, ← hτ', mem_inter, mem_sdiff, h_aPlace, he, posPart_def, longRow]
  by_cases h_removed : τ ∈ S
  · -- A removed row: only the surplus at `e = 1` is to be absorbed.
    have h_surplus (h_one : e = 1) : (D.a / D.x₁ : ℝ) ≤ D.a / p ^ e := by
      simpa [h_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg D.a) hp_pos hp.1.le
    grind
  · -- A row that stays: `τ'` is an a-place outside `S` (a collision), or its long row is empty.
    grind [lowColumns_le hj τ']

/-- For `j < m` and `z > 0`, the second term of the gain, `k (w(τ) / z - w(τ'))₊` with `w` the
weight and `k` the least height of a column other than `1`, exceeds the same expression in the boxes
of the low columns by at most `x ^ 60`. -/
lemma mul_posPart_weight_le (hj : j < D.m) (τ τ' : D.Φ) {z : ℝ} (hz : 0 < z) :
    D.k * (D.weight τ / z - D.weight τ')⁺ ≤ (D.lowBoxes j τ / z - D.lowBoxes j τ')⁺ + D.x ^ 60 := by
  have h_lower : D.k * (D.weight τ / z) ≤ D.lowBoxes j τ / z := by
    grw [← mul_div_assoc, mul_weight_le_lowBoxes j τ]
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub]
  grind [lowBoxes_le hj τ', show 0 ≤ D.x ^ 60 by positivity]

/-- Let `j < m`, the number of lifts, let `S` be a set of places, and let
`-τ = P.partner D.towerExp P.d 0 τ` be the product of `τ` with the place named by `-1`. Let
`L = longRow S` be `a = D.a` at the a-places outside `S` and `0` elsewhere, let `c = lowColumns j`
count the columns of height below `n_{j+1}` other than `1`, and let `l = lowBoxes j` count the boxes
in these columns. Then `min (L τ) (L (-τ) + c (-τ)) + c τ + min (l τ) (l (-τ))` is at most
`3 a / (d m)`, because `τ` and `-τ` are neither both a-places nor both b-places (class `-1`). -/
lemma min_longRow_add_lowColumns_add_min_lowBoxes_le (hj : j < D.m) (S : Finset D.Φ) (τ : D.Φ) :
    min (longRow S τ) (longRow S (P.partner D.towerExp P.d 0 τ) +
          D.lowColumns j (P.partner D.towerExp P.d 0 τ)) + D.lowColumns j τ +
        min (D.lowBoxes j τ : ℝ) (D.lowBoxes j (P.partner D.towerExp P.d 0 τ)) ≤
      3 * (D.a / P.d / D.m) := by
  set τ' : D.Φ := P.partner D.towerExp P.d 0 τ
  have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
    ⟨towerDeg D.towerExp, rfl⟩ τ :=
    fun h_eq ↦ D.ne_d_of_placeClass_eq h_eq rfl
  set u : ℝ := D.a / P.d / D.m
  have h_columns (σ : D.Φ) : (D.lowColumns j σ : ℝ) ≤ u :=
    (lowColumns_le hj σ).trans D.le_of_hasLogBound
  have h_boxes (σ : D.Φ) (hσ : σ ∉ D.bPlaces) : (D.lowBoxes j σ : ℝ) ≤ u :=
    (lowBoxes_le hj σ).trans (by simpa [cast_weight, hσ] using D.le_of_hasLogBound)
  have h_rows : min (longRow S τ) (longRow S τ' + D.lowColumns j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
    · exact min_le_of_left_le (by simpa [longRow, h_not] using by positivity)
    · exact min_le_of_right_le (by simpa [longRow, h_not] using h_columns τ')
  have h_min : min (D.lowBoxes j τ : ℝ) (D.lowBoxes j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by grind [placeClass_of_mem_bPlaces]
    · exact min_le_of_left_le (h_boxes τ h_not)
    · exact min_le_of_right_le (h_boxes τ' h_not)
  linarith [h_columns τ]

/-- Let `p` be a prime, `j < m` (the number of lifts) and `S` a set of infinite places of `E`.
Remove from the diagrams `D.columnCount` the columns of height one at the places of `S`, and read
them at heights below `n_{j+1}`. Their `predictedDivisibility` at `p`, for the partner map
`P.partner D.towerExp p e τ = (-p ^ e) τ`, is by definition `v(π_p) = piPrimeValuation P.d p` times
the sum over all `e` and `τ` of `partnerTerm p j S τ e`, the term that compares the diagram at `τ`
with that at its partner, less a correction if `p = d`. The correction is at most `2 a / (p m)` for
each of the `f` places, where `a = D.a` is the length of a long row. -/
lemma sub_le_predictedDivisibility (hj : j < D.m) (S : Finset D.Φ) :
    piPrimeValuation P.d p * ∑ τ : D.Φ, ∑' e : ℕ, partnerTerm p j S τ e -
        D.f * (2 * (D.a / p / D.m)) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) := by
  simp only [predictedDivisibility, heightOneColumns_eraseHeightOne,
    lowColumnCount_eraseHeightOne, lowBoxCount_eraseHeightOne]
  rw [← Summable.tsum_finsetSum fun τ _ ↦ summable_partnerTerm j S τ]
  refine sub_le_sub (by simp only [partnerTerm, sum_ite_irrel, sum_const_zero, le_refl]) ?_
  split_ifs with h_ramified
  · subst h_ramified
    grw [sum_le_card_nsmul univ _ _ fun τ _ ↦
      min_longRow_add_lowColumns_add_min_lowBoxes_le hj S τ, nsmul_eq_mul]
    change (1 / 2 * (D.f * (3 * (D.a / P.d / D.m))) : ℝ) ≤ D.f * (2 * (D.a / P.d / D.m))
    linarith [show (0 : ℝ) ≤ D.f * (D.a / P.d / D.m) by positivity]
  · positivity

/-- For `j < D.m` and a place `τ`, the number `γ_p = gammaPrime P.d p` times the number
`D.lowColumns j τ` of columns at `τ` of height below `n_{j+1}` and different from `1` is at most
`D.a / p / D.m`. -/
lemma gammaPrime_mul_lowColumns_le (hj : j < D.m) (τ : D.Φ) :
    gammaPrime P.d p * D.lowColumns j τ ≤ D.a / p / D.m := by
  have h_inv : (1 / (p - 1) : ℝ) ≤ 2 / p := by
    rw [div_le_div_iff₀] <;> linarith [show (2 : ℝ) ≤ p from mod_cast q.out.two_le]
  calc _ ≤ 2 / p * (D.weight τ + D.x ^ 60) := by
        grw [gammaPrime_le_one_div, h_inv, lowColumns_le hj τ]
    _ ≤ D.a / p / D.m := by
        rw [div_mul_eq_mul_div, div_right_comm]
        exact div_le_div_of_nonneg_right D.le_of_hasLogBound p.cast_nonneg

open scoped Classical in
/-- The bound for the gain `D.gain p` at one infinite place `τ` of `E`. Let `j < m`, let the prime
`p` be below the cut-off `x₁` and non-split in `K = ℚ(√-d)`, and let `S` be a set of places whose
long rows are removed. Let `I_p = positivePartnerExponents P.d p`, `v = piPrimeValuation P.d p` and
`γ_p = gammaPrime P.d p = v ∑_{e ∈ I_p} 1 / p ^ e`. The weight `w = D.weight` is `a / x` at the
b-places and `a / x₁` elsewhere, `a = x b` being the product of two scales of the data, and
`s_p = localPrimeSum p` is the series `s_p(y, τ) = v ∑_{e ∈ I_p} (y / p ^ e - w((-p ^ e) τ))₊`. The
left side is the share of `τ` in `gain p / m`, namely `s_p(a, τ)` (for an a-place only, that is, of
class `1` modulo `q₀`) plus `k s_p(w(τ), τ)` with `k` the rank of the source, increased by
`v a / x₁` if `τ` is an a-place in `S`. It is at most `v` times the sum of three terms, plus `γ_p`
times the number `lowColumns j τ` of columns of height below `n_{j+1}` other than `1`, plus `γ_p a`
if `τ` is an a-place in `S`. The three terms are the series of `partnerTerm p j S τ e`, the series
of `a / p ^ e` over the `e ∈ I_p` such that `τ` and `(-p ^ e) τ` are a-places outside `S`
(collisions), and `2 x ^ 60` for each of the `clog p ⌈x₁⌉₊` exponents `e` with `p ^ e < x₁`. -/
lemma localPrimeSum_add_le_mul_tsum_partnerTerm_add (hj : j < D.m) (hp : D.IsSmallNonsplit p)
    (S : Finset D.Φ) (τ : D.Φ) :
    (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
        D.k * D.localPrimeSum p (D.weight τ) τ +
        piPrimeValuation P.d p * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
      piPrimeValuation P.d p * ((∑' e : ℕ, partnerTerm p j S τ e) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) +
          clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) +
        gammaPrime P.d p * (D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) := by
  -- Divide by `v`. Each of the seven terms is then the sum of a series in `e`; compare the series
  -- term by term.
  have hv_pos : 0 < piPrimeValuation P.d p := piPrimeValuation_pos P.d p
  suffices h_div :
      (if τ ∈ D.aPlaces then 1 else 0) * (D.localPrimeSum p D.a τ / piPrimeValuation P.d p) +
          D.k * (D.localPrimeSum p (D.weight τ) τ / piPrimeValuation P.d p) +
          (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
        ∑' e : ℕ, partnerTerm p j S τ e +
          (D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) * gammaPrime P.d p /
            piPrimeValuation P.d p +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) +
          clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60) by
    rw [← boole_mul (τ ∈ D.aPlaces)]
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left h_div hv_pos.le).trans_eq ?_)
    · field
    · field
  have h_gain (y : ℝ) : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
        (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ))⁺ else 0)
      (D.localPrimeSum p y τ / piPrimeValuation P.d p) := by
    rw [localPrimeSum, mul_div_cancel_left₀ _ hv_pos.ne']
    exact (D.summable_posPart_sub_weight p y τ).hasSum
  have h_surplus : HasSum
      (fun e : ℕ ↦ if e = 1 then (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) else 0)
      (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) :=
    hasSum_ite_eq 1 _
  have h_full : HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents P.d p then
        ((D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) / p ^ e : ℝ) else 0)
      ((D.lowColumns j τ + if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) * gammaPrime P.d p /
        piPrimeValuation P.d p) :=
    hasSum_div_pow_positivePartnerExponents P.d p _
  have h_coll : Summable fun e : ℕ ↦ if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0 := by
    refine (hasSum_div_pow_positivePartnerExponents P.d p D.a).summable.of_nonneg_of_le
      (fun e ↦ by positivity) fun e ↦ ?_
    by_cases h_collision : D.IsCollision p S τ e
    · rw [ite_eq_left h_collision, ite_eq_left h_collision.1]
    · rw [ite_eq_right h_collision]
      positivity
  have h_err : HasSum (fun e : ℕ ↦ if e ∈ range (clog p ⌈D.x₁⌉₊) then 2 * D.x ^ 60 else 0)
      (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) := by
    convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := range (clog p ⌈D.x₁⌉₊)) (fun e he ↦ ite_eq_right he) using 1
    simp [sum_ite_of_true]
  refine hasSum_le (fun e ↦ ?_)
    ((((h_gain D.a).mul_left _).add ((h_gain (D.weight τ)).mul_left _)).add h_surplus)
    ((((summable_partnerTerm j S τ).hasSum.add h_full).add h_coll.hasSum).add h_err)
  by_cases he : e ∈ positivePartnerExponents P.d p
  swap
  · have h_ne : e ≠ 1 := fun h_one ↦
      he (by simpa [h_one] using one_mem_positivePartnerExponents hp.2)
    simpa [partnerTerm, IsCollision, he, h_ne] using by positivity
  simp only [partnerTerm, he, ite_true, add_div, ite_div, zero_div, ite_mul, one_mul, zero_mul,
    ← ite_and, Parameters.partner]
  by_cases h_small : e ∈ range (clog p ⌈D.x₁⌉₊)
  · rw [ite_eq_left h_small]
    linarith [posPart_sub_weight_le_posPart_longRow hj hp S τ he, mul_posPart_weight_le hj τ
      (D.placeOfInt (-p ^ e) * τ) (pow_pos (Nat.cast_pos.2 q.out.pos) e)]
  · -- Here `p ^ e ≥ x₁`, so the terms of the gain vanish, as every weight is at least `a / x₁`.
    have h_pow : D.x₁ ≤ p ^ e := (Nat.le_ceil D.x₁).trans <| mod_cast
      (le_pow_clog q.out.one_lt _).trans (Nat.pow_le_pow_right q.out.pos (by simpa using h_small))
    have h_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : (y / p ^ e - D.weight σ)⁺ = 0 :=
      posPart_eq_zero.2 <| sub_nonpos.2 <|
        (div_le_div₀ (Nat.cast_nonneg _) hy (HasLogBound.pos D) h_pow).trans (D.weight_mem_Icc σ).1
    have h_ne : e ≠ 1 := fun h_one ↦ hp.1.not_ge (by simpa [h_one] using h_pow)
    simp only [h_zero le_rfl, h_zero (D.le_of_hasLogBound : (D.weight τ : ℝ) ≤ D.a), h_ne, h_small,
      false_and, ite_false, ite_self, mul_zero, add_zero, ← add_assoc, sub_add_cancel]
    positivity

/-- **Only collisions lose.** Let the prime `p` be below the cut-off `x₁` and non-split in
`K = ℚ(√-d)`, let `j < m`, the number of lifts, and let `S` be any set of infinite places of `E`.
The bound `divisibilityBound p j S` is the predicted divisibility at `p` of the diagrams
`D.columnCount`, read below height `n_{j+1}` and with the columns of height one at `S` removed, plus
`γ_p` for each removed box, less a logarithmic term. It is at least
`gain p / m = ∑_τ s_p(a, τ) + k ∑_σ s_p(w(σ), σ)` (with `τ` an a-place, that is, of class `1` modulo
`q₀`, `σ` any place, `s_p = localPrimeSum p` and `w = D.weight`), less `collisionSum p S`, the sum
of `a / p ^ e` over the pairs `(τ, e)` with `e ∈ I_p` and both `τ` and `(-p ^ e) τ` a-places outside
`S`, plus `v(π_p) a / x₁` for each a-place in `S`, less `f a (log b)² / (m p)`. Here
`v(π_p) = piPrimeValuation P.d p`, `a = x b` is the length of a long row, `log b = D.logB`, and `f`
is the number of infinite places of `E`. -/
lemma le_divisibilityBound (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
      D.divisibilityBound p j S := by
  classical
  -- Put `u = a / (p m)`. Apart from collisions the losses at one place add up to at most `5 u`.
  -- The sizes of the rank and of `p`, as instances for `D.le_of_hasLogBound`.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  set γ : ℝ := gammaPrime P.d p
  set v : ℝ := piPrimeValuation P.d p
  have hv_pos : 0 < v := piPrimeValuation_pos P.d p
  have hv_le : v ≤ 1 := piPrimeValuation_le_one P.d p
  have h_err : v * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
    grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
      Nat.ceil_lt_add_one (HasLogBound.pos D).le]
    exact D.le_of_hasLogBound
  have h_place (τ : D.Φ) :
      (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
          D.k * D.localPrimeSum p (D.weight τ) τ +
          v * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
        v * ∑' e, partnerTerm p j S τ e + γ * (if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + 2 * u := by
    -- A collision costs at most `v ≤ 1` times its term.
    linarith [localPrimeSum_add_le_mul_tsum_partnerTerm_add hj hp S τ,
      gammaPrime_mul_lowColumns_le (p := p) hj τ,
      mul_le_of_le_one_left (tsum_nonneg fun e ↦ by positivity :
        0 ≤ ∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) hv_le]
  have h_sum : ∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p +
        v * #(D.aPlaces ∩ S) * (D.a / D.x₁) ≤
      v * ∑ τ, ∑' e, partnerTerm p j S τ e + γ * (#(D.aPlaces ∩ S) * D.a) + D.collisionSum p S +
        D.f * (2 * u) := by
    simpa [sum_add_distrib, ← mul_sum, localPrimeSumTotal, collisionSum, mul_assoc, mul_left_comm,
      f,
      Core.numInfPlaces, Finset.univ_inter, -mem_inter] using
      sum_le_sum (s := univ) fun τ _ ↦ h_place τ
  have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
    u := by
    grw [one_add_logb_boxes_le hj]
    exact D.le_of_hasLogBound
  have h_losses : D.f * (5 * u) ≤ D.f * D.logB ^ 2 * (D.a / p) / D.m := by
    grw [mul_div_assoc, mul_assoc, ← hu, (D.le_of_hasLogBound : 5 ≤ D.logB ^ 2)]
  rw [divisibilityBound, boxes_sub_boxes_eraseHeightOne hj, gain,
    mul_div_cancel_left₀ _ (HasLogBound.pos D).ne', mul_assoc (D.f : ℝ) (_ ^ 3)]
  have h_predicted : v * ∑ τ, ∑' e, partnerTerm p j S τ e - D.f * (2 * u) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) :=
    sub_le_predictedDivisibility (p := p) hj S
  linarith [mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))]

end DivisibilityBound

end New.Data

end

end GrhPort9
