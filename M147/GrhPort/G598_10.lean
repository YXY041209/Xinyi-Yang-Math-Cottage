module

public import GrhPort.G582_8
public import GrhPort.G550_3
public import GrhPort.G590_8
public import Lib.Adelic.QuotientMeasure.Basic
public import GrhPort.G469_8
public import Lib.Weil.DualPair.WeilAction
public import GrhPort.G372_8
public import Lib.Weil.Periods.Grading
public import Lib.General.LinearAlgebra.MatricesNearIdentity
public import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
public import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Unfolding.MomentBounds
section GrhPort0

/-!
# The second moment over the whole group

This file proves the bound on the sum of the second moments of the operators `P_s = P* s P` over the
whole group, stated in terms of their blocks. It bounds the contribution of the cosets of `R̄₀` and
that of the elements that are not open.

The blocks of `P_s` are the complex conjugates of the sums `amplitudeSum` over all terms, divided by
`unipotentCovolume`, so `‖P_s‖²` (Hilbert–Schmidt norm) is the `secondMoment` of these sums at `s`.
In the same way the terms in the Bessel subgroup `R₀ = besselS` give `r_ψ(s)`, and those off it give
`P_s - r_ψ(s)`. The operator `r_ψ(s)` is `New.Filling.besselTranslate`; the passage from operators
to blocks is `New.Filling.HasAmplitudeBlocks`.

We write `R̄₀` for `reducedImage besselS`, `D_X` for `sourceDim`, `𝒟_id` for `identitySecondMoment`,
`𝒟_main` for `mainSecondMoment`, `b` for the parameter `S.b` of the filling, `p_i` for
`levelPrime i`, `M = p₀ p₁` for the level, `f` for the number of infinite places, `k = |κ|`,
`n = ϱ + 1` for the length of the frame, `e₁` for its vector of index `0` and `δ_l` for the leading
minors of `frameGram`. In `InScalarCoset ζ s` the scalar `ζ` is an integral adele, acting through
its residues.

## Main definitions and results

* `New.Filling.sum_secondMoment_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`, if `s ↦ ‖P_s‖²` has positive
  type and `‖P_1‖² ≤ 2 D_X`.
* `New.Filling.secondMoment_univ_eq_secondMoment_compl_besselS`: if `Ω` is disjoint from the
  reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel subgroup give `0` over `Ω`,
  so all terms and the terms off the Bessel subgroup have the same second moment over `Ω`.

Notions from other files:
* `termsOver c s c'`: the rational `γ` such that `h_c⁻¹ γ h_c'` (`translateByClassReps`) is integral
  with reduction `s`; such a `γ` lies over the block `(c, s, c')`.
* `amplitudeSum side T c s c'`: the sum of the amplitudes of the elements of `T` over that block.
* `secondMoment A Ω`: the sum of `‖A c s c'‖² / unipotentCovolume²` over all classes `c`, `c'` and
  `s ∈ Ω`.
* `reducedImage A`: the image in the finite group `ResidueGL` of the integral elements of `A`.
-/

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

namespace Filling

/-! ### The second moment over the whole group -/

/-- The second moment of a family of blocks at one element `σ`: `unipotentCovolume⁻²` times the sum
of the squared norms of the blocks over `σ`. -/
lemma secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

/-- The second moment of a family of blocks over a set `Ω` is the sum of its second moments at the
elements of `Ω`. -/
lemma secondMoment_eq_sum_secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

/-- If `Ω` is disjoint from the reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel
subgroup give `0` over `Ω`, so all terms and the terms off the Bessel subgroup have the same second
moment over `Ω`. -/
lemma secondMoment_univ_eq_secondMoment_compl_besselS [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {Ω : Set S.ResidueGL} (hΩ : ∀ s ∈ Ω, s ∉ S.reducedImage besselS) :
    secondMoment (S.amplitudeSum .full Set.univ) Ω =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
  classical
  rw [amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS, Set.univ_inter,
    Set.univ_inter]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.add_apply, amplitudeSum_besselS_eq_zero (hΩ s (mem_filter.1 hs).2), add_zero]

open scoped Classical in
/-- At most `M ^ f #R̄₀` elements lie in a coset of the reduction `R̄₀` of the Bessel subgroup by an
integral scalar (`InScalarCoset`), as only the residues of the scalar at the chosen places
matter. -/
lemma card_inScalarCoset_le : #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} ≤
    S.M ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) := by
  -- An element `s = ζ t` is determined by the residues of `ζ` and by `t`.
  have h_scalar (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) :
      ∃ (ζ : Ô E) (t : S.ResidueGL), t ∈ S.reducedImage besselS ∧ ∀ (i : Fin 2)
        (w : S.chosenPlaces i),
        (s.1 i w).1 = New.reduceAt w.1 ζ • (t i w).1 := s.2
  choose ζ t ht h_eq using h_scalar
  let φ (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) :
      (∀ (i : Fin 2) (w : S.chosenPlaces i), ResField w.1) × S.reducedImage besselS :=
    (fun _ w ↦ New.reduceAt w.1 (ζ s), ⟨t s, ht s⟩)
  have hφ : φ.Injective := fun s s' h ↦ by
    obtain ⟨h_res, h_t⟩ := Prod.ext_iff.1 h
    refine Subtype.ext (funext₂ fun i w ↦ Units.ext ?_)
    rw [h_eq, h_eq, show New.reduceAt w.1 (ζ s) = New.reduceAt w.1 (ζ s') from congrFun₂ h_res i w,
      show t s = t s' from congrArg Subtype.val h_t]
  rw [← Fintype.card_subtype, card_eq_nat_card]
  refine (Nat.card_le_card_of_injective φ hφ).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_pi, card_resField_eq_levelPrime, prod_const, card_univ,
    S.card_chosenPlaces, Fin.prod_univ_two, mul_pow]

/-- Let the filling `S` be admissible (`IsAdmissible`), which includes the bound
`b^(11kf) 𝒟_id ≤ 𝒟_main`. Then `b^(5kf) 𝒟_id ≤ b^(-6ka) 𝒟_main` for any set `places` of chosen
places above the level prime `p₀` (`chosenPlaces 0`), where `a = #places`. -/
lemma pow_mul_identitySecondMoment_le_mul_mainSecondMoment [hS : S.IsAdmissible]
    (places : Finset (S.chosenPlaces 0)) :
    S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_places : #places ≤ Core.numInfPlaces E :=
    places.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (S.b ^ (6 * 𝔰.k)) ^ Core.numInfPlaces E *
        (S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment) := by
        gcongr
        exact one_le_pow₀ hb
    _ = S.b ^ (11 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by ring
    _ ≤ S.mainSecondMoment := hS.mul_identitySecondMoment_le

/-- For each chosen place `w` above `p₀`, let `vectors w` be a nonzero vector of the span of the
frame modulo `w`. If its Boolean is `true`, it is taken modulo the conjugate of `w` instead. Let `s`
fix all of them. So `meetNorm s`, the product of the norms of the places at which `s` meets, is at
least `levelPrime 0 ^ numInfPlaces E`. -/
lemma levelPrime_pow_le_meetNorm_of_mem_fixer [S.IsAdmissible]
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL}
    (hs : s ∈ S.fixer univ vectors) : S.levelPrime 0 ^ Core.numInfPlaces E ≤ S.meetNorm s := by
  classical
  let φ (w : S.chosenPlaces 0) : (Σ j : Fin 2, S.chosenPlaces j) × Bool := (⟨0, w⟩, (vectors w).1)
  have hφ : φ.Injective := fun w w' h ↦ by simpa [φ] using congrArg Prod.fst h
  have h_meet : ∀ p ∈ univ.image φ, S.MeetsAt s p :=
    forall_mem_image.2 fun w hw ↦ meetsAt_of_mem_vectorFixer (mem_fixer.1 hs w hw)
  refine le_trans ?_ (prod_le_meetNorm h_meet)
  rw [prod_image hφ.injOn]
  simp [φ, S.card_chosenPlaces]

open scoped Classical in
/-- Let `E` contain a primitive `5040`-th root of unity and let the filling data `S` be admissible
(`IsAdmissible`). For `s` in `ResidueGL`, write `‖P_s‖²` for the `secondMoment` at `s` of the
amplitude sums of all terms. If `‖P_s‖² ≤ 2 D_X` for all `s`, with `D_X = sourceDim`, then the sum
of `‖P_s‖²` over the cosets of the reduction `R̄₀` of the Bessel subgroup by integral scalars
(`InScalarCoset`) is at most `2 M ^ f 𝒟_id`. -/
lemma sum_secondMoment_inScalarCoset_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s,
        secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      2 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment :=
  calc _ ≤ #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} • (2 * S.sourceDim : ℝ) :=
        sum_le_card_nsmul _ _ _ fun s _ ↦ h_le s
    _ ≤ _ := by
      grw [nsmul_eq_mul, card_inScalarCoset_le, identitySecondMoment]
      exact le_of_eq (by push_cast; ring)

/-- Let the filling `S` be admissible (`IsAdmissible`). Then `8 M ^ f 𝒟_id ≤ b^(-6kf) 𝒟_main`, as
`b^(11kf) 𝒟_id ≤ 𝒟_main`, `8 M ^ f ≤ b (b²³) ^ f` and `23 f + 1 ≤ 5 k f`. -/
lemma eight_mul_M_pow_mul_identitySecondMoment_le [S.IsAdmissible] :
    8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_exp : 23 * Core.numInfPlaces E + 1 ≤ 5 * (𝔰.k * Core.numInfPlaces E) := by
    nlinarith [S.thousand_mul_le_k, NeZero.one_le (n := Core.numInfPlaces E)]
  have hb : 1000 ≤ S.b := S.thousand_le_b
  calc _ ≤ S.b * (S.b ^ 23) ^ Core.numInfPlaces E * S.identitySecondMoment := by
        grw [M_le_b_pow, show (8 : ℝ) ≤ S.b by linarith]
    _ ≤ S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by
      grw [← pow_mul, ← pow_succ', pow_le_pow_right₀ S.one_le_b h_exp]
    _ ≤ _ := pow_mul_identitySecondMoment_le_mul_mainSecondMoment univ

/-- Let the filling `S` be admissible (`IsAdmissible`). The bound `(b^(2f) / p₀^f)^k 𝒟_main` on sums
over links is at most an eighth of `b^(-6kf) 𝒟_main`, as `b¹⁰ ≤ p₀` (`le_levelPrime`). -/
lemma div_levelPrime_pow_mul_mainSecondMoment_le [S.IsAdmissible] :
    (S.b ^ (2 * Core.numInfPlaces E) / (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k *
        S.mainSecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment / 8 := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_eight : 8 ≤ S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)) := by
    grw [← S.forty_le_k_mul_numInfPlaces, ← two_le_b]
    norm_num
  calc _ ≤ (S.b ^ (2 * Core.numInfPlaces E) / (S.b ^ 10) ^ Core.numInfPlaces E) ^ 𝔰.k *
        S.mainSecondMoment := by grw [Nat.cast_pow, ← le_levelPrime]
    _ = (S.b ^ (2 * (𝔰.k * Core.numInfPlaces E)))⁻¹ *
        ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment) := by
      rw [card_univ, S.card_chosenPlaces, inv_pow, div_pow]
      field
    _ ≤ _ := by grw [← div_eq_inv_mul, h_eight]

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `D_X = sourceDim` be the number of pairs of a class and a coordinate, and
suppose `‖P_s‖² ≤ 2 D_X` for all `s`. At each of the `f` chosen places `w` above `p₀`, `vectors w`
is a `FrameVector`: a nonzero vector in the span of the frame `e₁, …, e_ϱ, z`, taken modulo `w` or
modulo its conjugate. Then the sum over the group `fixer` of the `s` that fix all these vectors
satisfies `∑ ‖P_s‖² ≤ b^(-6kf) 𝒟_main`. -/
lemma secondMoment_fixer_univ_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    secondMoment (S.amplitudeSum .full Set.univ) (S.fixer univ vectors) ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  -- The scalar cosets are small. Off them the expansion of the squares applies, and its sums over
  -- links are small because every `s` in the fixer meets at `f` places above `p₀`.
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment
  have h_id_le_target : 8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤ target :=
    eight_mul_M_pow_mul_identitySecondMoment_le
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  let Ω : Set S.ResidueGL := {s | s ∈ S.fixer univ vectors ∧ ¬∃ ζ : Ô E, S.InScalarCoset ζ s}
  -- The scalar cosets have at most `M ^ f #R̄₀` elements, each with `β s ≤ 2 D_X`.
  have h_cosets : ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s ≤ target / 2 :=
    (sum_secondMoment_inScalarCoset_le h_le).trans (by linarith [show 0 ≤ target by positivity])
  -- On `Ω` the sums over links give at most `linkBound ≤ b^(-8kf) 𝒟_main`, as `b¹⁰ ≤ p₀`.
  let linkBound : ℝ := (S.b ^ (2 * Core.numInfPlaces E) /
    (S.levelPrime 0 ^ Core.numInfPlaces E : ℕ)) ^ 𝔰.k * S.mainSecondMoment
  have h_links : linkBound ≤ target / 8 := div_levelPrime_pow_mul_mainSecondMoment_le
  have h_id : (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment ≤ target / 8 := by
    have h_inv : (S.b ^ 15)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb))
    grw [h_inv, ← h_id_le_target, ← one_le_pow₀ (Nat.one_le_cast.2 (one_le_two.trans two_le_M))]
    linarith
  have h_rest : ∑ s : S.ResidueGL with s ∈ Ω, β s ≤ target / 2 := by
    have h_avoid : S.AvoidsScalarCosets Ω := fun ζ h_int _ _ s hs h ↦ hs.2 ⟨⟨ζ, h_int⟩, h⟩
    have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
      fun s hs h ↦ hs.2 ⟨1, inScalarCoset_one h⟩
    calc _ = secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
          rw [← secondMoment_eq_sum_secondMoment_singleton,
            secondMoment_univ_eq_secondMoment_compl_besselS h_off]
      _ ≤ (√linkBound + (S.b ^ 15)⁻¹ * √S.identitySecondMoment) ^ 2 := by
        rw [← Real.sqrt_le_left (by positivity)]
        exact sqrt_secondMoment_compl_besselS_le h_avoid (by positivity)
          (linkSecondMoment_le_of_le_meetNorm
          (pow_ne_zero _ (S.levelPrime_prime_and_ne 0).1.ne_zero)
          fun s hs ↦ levelPrime_pow_le_meetNorm_of_mem_fixer hs.1)
      _ ≤ 2 * (linkBound + (S.b ^ 15)⁻¹ ^ 2 * S.identitySecondMoment) := by
        grw [add_sq_le, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_id_nonneg]
      _ ≤ target / 2 := by linarith [h_links, h_id]
  calc _ = ∑ s : S.ResidueGL with s ∈ S.fixer univ vectors ∧ ∃ ζ : Ô E, S.InScalarCoset ζ s, β s +
        ∑ s : S.ResidueGL with s ∈ Ω, β s := by
        rw [secondMoment_eq_sum_secondMoment_singleton,
          ← sum_filter_add_sum_filter_not _ fun s : S.ResidueGL ↦ ∃ ζ : Ô E, S.InScalarCoset ζ s,
          filter_filter, filter_filter]
        congr!
    _ ≤ ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s + ∑ s : S.ResidueGL with s ∈ Ω,
      β s := by
      gcongr
      · exact fun s _ _ ↦ secondMoment_nonneg
      · exact And.right
    _ ≤ target := by linarith [h_cosets, h_rest]

/-- Let the filling `S` be admissible (`IsAdmissible`) and assume Weil data on `E`. Over the open
`s` that fix the given nonzero vectors of the span of the frame at a set of `a` chosen places above
`p₀` (`fixer`) we have `∑ ‖P_s‖² ≤ (1 + 4 b⁻⁴) b^(-6ka) 𝒟_main`. The element `s` is open if at some
chosen place above `p₀` no leading minor of size less than `n = ϱ + 1` of `frameGram`, the matrix of
the products of the frame with its image under `s`, vanishes. -/
lemma secondMoment_fixer_isOpenElement_le [S.IsAdmissible] [WeilData E]
    (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    secondMoment (S.amplitudeSum .full Set.univ)
        {s : S.ResidueGL | s ∈ S.fixer places vectors ∧ S.IsOpenElement s} ≤
      (1 + 4 / S.b ^ 4) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment) := by
  -- No open element lies in a scalar coset, so the expansion and the main term apply.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hb₁ : 1 ≤ S.b := S.one_le_b
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment with h_target_def
  have h_id : S.identitySecondMoment ≤ target := (le_mul_of_one_le_left identitySecondMoment_nonneg
    (one_le_pow₀ hb₁)).trans (pow_mul_identitySecondMoment_le_mul_mainSecondMoment places)
  have h_target_nonneg : 0 ≤ target := identitySecondMoment_nonneg.trans h_id
  set Ω : Set S.ResidueGL := {s | s ∈ S.fixer places vectors ∧ S.IsOpenElement s}
  have h_avoid : S.AvoidsScalarCosets Ω :=
    fun ζ h_int _ _ s hs h_coset ↦ h_coset.not_isOpenElement hs.2
  have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
    fun s hs h ↦ (inScalarCoset_one h).not_isOpenElement hs.2
  -- With `x = b⁻⁴` we have `(1 + x)^(1/2) ≤ 1 + x / 2` and `b⁻¹⁵ ≤ x / 2`.
  have hx₀ : 0 ≤ (S.b ^ 4)⁻¹ := by positivity
  have hx : (S.b ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
  have h_small : (S.b ^ 15)⁻¹ ≤ (S.b ^ 4)⁻¹ / 2 := by
    field_simp
    linarith [le_self_pow₀ hb₁ (by norm_num : 11 ≠ 0)]
  have h_bound : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      (1 + (S.b ^ 4)⁻¹) * √target :=
    calc _ ≤ √((1 + (S.b ^ 4)⁻¹) * target) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
          refine sqrt_secondMoment_compl_besselS_le h_avoid (by positivity) ?_
          rw [h_target_def, ← mul_assoc]
          exact linkSecondMoment_isOpenElement_le places vectors
      _ ≤ (1 + (S.b ^ 4)⁻¹ / 2) * √target + (S.b ^ 4)⁻¹ / 2 * √target := by
        grw [Real.sqrt_mul (by positivity), Real.sqrt_one_add_le (by linarith), h_small, h_id]
      _ = (1 + (S.b ^ 4)⁻¹) * √target := by ring
  calc _ ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * target := by
        grw [secondMoment_univ_eq_secondMoment_compl_besselS h_off, (Real.sqrt_le_iff.1 h_bound).2,
          mul_pow, Real.sq_sqrt h_target_nonneg]
    _ ≤ (1 + 4 / S.b ^ 4) * target := by
      gcongr
      rw [div_eq_mul_inv]
      nlinarith

/-- Let the filling `S` be admissible (`IsAdmissible`). For `l < n = ϱ + 1` we have
`p₀ ^ (l + r / 2) ≤ b ^ (6 k)`. Here `p₀ = levelPrime 0`, `b = S.b`, `k = |κ|`, and `r` is the rank
of the space, that is, the number of indices in `𝔰.BesselIndex`. -/
lemma levelPrime_pow_mul_sqrt_le [S.IsAdmissible] (l : Fin 𝔰.n) :
    (S.levelPrime 0 : ℝ) ^ l.val * √(S.levelPrime 0 ^ card 𝔰.BesselIndex) ≤ S.b ^ (6 * 𝔰.k) := by
  -- Square, and use `p₀ ≤ b¹¹`, `r = k + 2 n - 1` and `2000 n ≤ k`.
  have hb : 1 ≤ S.b := S.one_le_b
  have h_exp : 11 * (l.1 * 2 + card 𝔰.BesselIndex) ≤ 6 * 𝔰.k * 2 := by
    have h_rank : card 𝔰.BesselIndex = 2 * 𝔰.ϱ + 𝔰.k + 1 := by simp +arith
    linarith [S.thousand_mul_le_k, (l.2 : l.1 < 𝔰.ϱ + 1)]
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  calc _ = (S.levelPrime 0 : ℝ) ^ (l.1 * 2 + card 𝔰.BesselIndex) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add]
    _ ≤ S.b ^ (11 * (l.1 * 2 + card 𝔰.BesselIndex)) := by grw [S.levelPrime_le 0, ← pow_mul]
    _ ≤ (S.b ^ (6 * 𝔰.k)) ^ 2 := by grw [h_exp, ← pow_mul]

open scoped Classical in
/-- Let the filling `S` be admissible (`IsAdmissible`), with large parameter `b = S.b` and with
`k = 𝔰.k` the rank of `X₀`. Let `β ≥ 0` on `ResidueGL` have positive type. Let `Γ` be a subgroup and
`w` a chosen place above `p₀`. The frame consists of the `ϱ + 1` basis vectors `e₁, …, e_ϱ, z`, and
a `FrameVector` at `w` is a nonzero vector of their span, taken modulo `w` or modulo its conjugate.
Suppose that the stabilizer in `Γ` of any such vector carries at most a proportion `b^(-6k)` of the
sum of `β` over `Γ`. Let `l < 𝔰.n`, and let `δ_l` be the leading minor of size `l` of the
`frameGram` of the component `s 0 w` over the residue field at `w`. Then the `s` in `Γ` with
`δ_l = 0` carry at most a proportion `3 / b¹⁰`. -/
lemma sum_leadingMinor_eq_zero_le [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      (∑ s : Γ, β s.val) / S.b ^ (6 * 𝔰.k)) (l : Fin 𝔰.n) :
    ∑ s : Γ with leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram
        (s.val 0 w).val) l.castSucc = 0, β s.val ≤
      3 * (∑ s : Γ, β s.val) / S.b ^ 10 := by
  -- `δ_l` is the determinant of the pairings of the first `l` frame vectors with their images.
  have hb : 0 < S.b := b_pos
  set total : ℝ := ∑ s : Γ, β s.1
  set stabFactor : ℝ := S.b ^ (6 * 𝔰.k)
  have h_total_nonneg : 0 ≤ total := sum_nonneg fun s _ ↦ h_nonneg s
  -- The group `Γ` acts on the lattice modulo `w`; the residue field has `p₀` elements.
  let π : Γ →* GL 𝔰.BesselIndex (ResField w.1) := MonoidHom.mk' (fun s ↦ s.1 0 w) (by simp)
  have h_card : card (ResField w.1) = S.levelPrime 0 :=
    card_eq_nat_card.trans (card_resField_eq_levelPrime S 0 w)
  -- The columns of `e` are the first `l` frame vectors, those of `J * e` their linear forms.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.1) :=
    (S.latticeMiddle (ResField w.1)).splitGram
  let e : Matrix 𝔰.BesselIndex (Fin l.castSucc) (ResField w.1) :=
    frameImage 1 * inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le)
  have h_det (s : Γ) : ((J * e)ᵀ * (π s).1 * e).det =
      leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s.1 0 w).1) l.castSucc := by
    let ι : Fin l.castSucc → 𝔰.BesselIndex := 𝔰.besselFrame ∘ Fin.castLE l.castSucc.is_le
    rw [show e = inclMatrix (ResField w.1) ι from mul_inclMatrix _ _, mul_inclMatrix,
      mul_inclMatrix, transpose_submatrix, transpose_splitGram]
    rfl
  -- The stabilizer of a vector, or of a form, fixes a vector modulo `w`, or modulo its conjugate.
  have h_le_of_fixes (d : S.FrameVector w) (p : Γ → Prop) [DecidablePred p]
      (hp : ∀ s : Γ, p s → s.1 ∈ S.vectorFixer w d) :
      ∑ s : Γ with p s, β s.1 ≤ total / stabFactor :=
    (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ h ↦ hp s h)
      fun s _ _ ↦ h_nonneg s).trans (h_stab d)
  have h_coord (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le) *ᵥ v ≠ 0 :=
    (map_ne_zero_iff _ (inclMatrix_mulVecLin_injective (Fin.castLEEmb l.castSucc.is_le) _)).2 hv
  have h_fix_vector (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with e *ᵥ v = π s • e *ᵥ v, β s.1 ≤ total / stabFactor := by
    refine h_le_of_fixes ⟨false, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_false, mulVec_mulVec v]
    exact hs.symm
  have h_fix_form (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with (J * e) *ᵥ v = invTransposeGL (π s) • (J * e) *ᵥ v, β s.1 ≤ total / stabFactor := by
    refine h_le_of_fixes ⟨true, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_true, mulVec_mulVec v, mulVec_mulVec v]
    exact hs.symm
  rw [le_div_iff₀' (by positivity)]
  calc _ ≤ card (ResField w.1) * ∑ s with ((J * e)ᵀ * (π s).1 * e).det = 0, β s.1 := by
        simp only [h_det, h_card]
        exact mul_le_mul_of_nonneg_right (S.le_levelPrime 0) (sum_nonneg fun s _ ↦ h_nonneg s)
    _ ≤ 2 * total + card (ResField w.1) ^ card (Fin l.castSucc) *
        √(card (ResField w.1) ^ card 𝔰.BesselIndex) * (total / stabFactor) :=
      card_mul_sum_det_eq_zero_le π e (J * e) (fun s ↦ h_nonneg s) (fun a b ↦ h_posType a b) _
        (by positivity) h_fix_vector h_fix_form
    _ ≤ 2 * total + stabFactor * (total / stabFactor) := by
      grw [h_card, Fintype.card_fin, Fin.val_castSucc, levelPrime_pow_mul_sqrt_le]
    _ = 3 * total := by field

open scoped Classical in
/-- Let the filling `S` be admissible (`IsAdmissible`), with `k = 𝔰.k` the rank of `X₀` and `S.b`
its large parameter. Let `β ≥ 0` on `ResidueGL` have positive type: `β (a⁻¹ * b) = ⟪u a, u b⟫` for
all `a`, `b`, for a map `u` into an inner product space. Let `Γ` be a subgroup of `ResidueGL` and
`w` a chosen place above `p₀`. Suppose that for every nonzero vector of the span of the frame,
modulo `w` or its conjugate, the elements of `Γ` that fix it (`vectorFixer`) carry at most a
proportion `S.b^(-6k)` of the sum of `β` over `Γ`. Then the elements of `Γ` that are not open carry
at most a proportion `S.b⁻⁴` of that sum. -/
lemma sum_not_isOpenElement_le [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      (∑ s : Γ, β s.val) / S.b ^ (6 * 𝔰.k)) :
    ∑ s : Γ with ¬S.IsOpenElement s.val, β s.val ≤ (S.b ^ 4)⁻¹ * ∑ s : Γ, β s.val := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_total_nonneg : 0 ≤ ∑ s : Γ, β s.1 := sum_nonneg fun s _ ↦ h_nonneg s
  let δ (l : Fin 𝔰.n) (s : S.ResidueGL) : ResField w.1 :=
    leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).1) l.castSucc
  calc
    _ ≤ ∑ l : Fin 𝔰.n, ∑ s : Γ with δ l s.val = 0, β s.val := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun s _ ↦ ?_
      split_ifs with hs
      · exact sum_nonneg fun l _ ↦ ite_nonneg (h_nonneg s) le_rfl
      · obtain ⟨l, hl⟩ : ∃ l : Fin 𝔰.n, δ l s.val = 0 := by_contra fun h ↦ hs ⟨w, not_exists.1 h⟩
        refine le_trans ?_ (single_le_sum (fun l _ ↦ ite_nonneg (h_nonneg s) le_rfl) (mem_univ l))
        rw [ite_eq_left hl]
    _ ≤ card (Fin 𝔰.n) • (3 * (∑ s : Γ, β s.1) / S.b ^ 10) :=
      sum_le_card_nsmul _ _ _ fun l _ ↦ sum_leadingMinor_eq_zero_le h_nonneg h_posType h_stab l
    _ ≤ (S.b ^ 4)⁻¹ * ∑ s : Γ, β s.1 := by
      -- `3 n ≤ 3 b ≤ b⁶`
      have h_three : 3 ≤ S.b ^ 5 := le_trans (by linarith) (le_self_pow₀ S.one_le_b (by norm_num))
      grw [Fintype.card_fin, nsmul_eq_mul, S.succ_le_b, h_three]
      exact le_of_eq (by field)

/-- If `M ≤ (1 + 4 x) C + x M` with `0 ≤ x ≤ 1/10` and `C ≥ 0`, then `M ≤ (1 + 9 x) C`. -/
lemma le_one_add_nine_mul_of_le_add {x C M : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 10) (hC : 0 ≤ C)
    (h : M ≤ (1 + 4 * x) * C + x * M) : M ≤ (1 + 9 * x) * C := by
  -- `(1 - x) (1 + 9 x) - (1 + 4 x) = x (4 - 9 x)`
  have h_gain : 0 ≤ x * (4 - 9 * x) * C := mul_nonneg (mul_nonneg hx₀ (by linarith)) hC
  have h_mul : (1 - x) * M ≤ (1 - x) * ((1 + 9 * x) * C) := by linarith
  exact le_of_mul_le_mul_left h_mul (by linarith)

/-- Let the filling `S` over the CM field `E` be admissible (`IsAdmissible`) and assume Weil data on
`E`, which include a primitive `5040`-th root of unity. If `s ↦ ‖P_s‖²` has positive type, that is,
`‖P_(x⁻¹ y)‖² = ⟪u x, u y⟫` for vectors `u x` of an inner product space, and `‖P_1‖² ≤ 2 D_X`, then
`∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`. -/
theorem sum_secondMoment_le [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [WeilData E] (u : S.ResidueGL → V)
    (h_posType : ∀ a b : S.ResidueGL,
      ⟪u a, u b⟫_ℂ = (secondMoment (S.amplitudeSum .full Set.univ) {a⁻¹ * b} :
      ℝ))
    (h_one : secondMoment (S.amplitudeSum .full Set.univ) {1} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      (1 + 9 / S.b ^ 4) * S.mainSecondMoment := by
  classical
  -- Choose places and vectors maximizing `stabFactor ^ #places` times the sum over the fixer.
  -- Comparison with the empty set of places shows that it suffices to bound the sum for this
  -- choice.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  have h_nonneg (s : S.ResidueGL) : 0 ≤ β s := secondMoment_nonneg
  set stabFactor : ℝ := S.b ^ (6 * 𝔰.k)
  let mass (places : Finset (S.chosenPlaces 0))
      (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : ℝ :=
    ∑ s : S.ResidueGL with s ∈ S.fixer places vectors, β s
  have : Nonempty (∀ w : S.chosenPlaces 0, S.FrameVector w) := ⟨fun _ ↦ (true, ⟨1, one_ne_zero⟩)⟩
  obtain ⟨places, vectors, h_max⟩ : ∃ places vectors, ∀ places' vectors',
      stabFactor ^ #places' * mass places' vectors' ≤
        stabFactor ^ #places * mass places vectors := by
    simpa only [Prod.exists, Prod.forall, Function.uncurry_apply_pair] using Finite.exists_max
      (Function.uncurry fun places vectors ↦ stabFactor ^ #places * mass places vectors)
  suffices h_mass : mass places vectors ≤
      (1 + 9 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) by
    calc _ = stabFactor ^ #(∅ : Finset (S.chosenPlaces 0)) * mass ∅ vectors := by
          simp [mass, β, mem_fixer]
      _ ≤ stabFactor ^ #places * mass places vectors := h_max ∅ vectors
      _ ≤ stabFactor ^ #places *
          ((1 + 9 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment)) := by gcongr
      _ = (1 + 9 / S.b ^ 4) * S.mainSecondMoment := by
        rw [inv_pow]
        field
  obtain rfl | h_places := eq_or_ne places univ
  · calc _ = secondMoment (S.amplitudeSum .full Set.univ) (S.fixer univ vectors) :=
          (secondMoment_eq_sum_secondMoment_singleton _
            (S.fixer univ vectors : Set S.ResidueGL)).symm
      _ ≤ stabFactor⁻¹ ^ #univ * S.mainSecondMoment := secondMoment_fixer_univ_le vectors fun s ↦
        (le_apply_one_of_inner_eq (β := β) h_posType s).trans h_one
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  -- Take `w ∉ places`. Stabilizers of vectors at `w` are fixers for `insert w places`, so they are
  -- small by maximality.
  obtain ⟨w, hw⟩ : ∃ w : S.chosenPlaces 0, w ∉ places :=
    not_forall.1 (mt eq_univ_iff_forall.2 h_places)
  have mass_eq : mass places vectors = ∑ s : S.fixer places vectors, β s.1 :=
    sum_subtype _ (by simp) β
  have h_stab (d : S.FrameVector w) :
      ∑ s : S.fixer places vectors with s.1 ∈ S.vectorFixer w d, β s.1 ≤
        mass places vectors / stabFactor := by
    have h_le := h_max (insert w places) (Function.update vectors w d)
    rw [card_insert_of_notMem hw, pow_succ, mul_assoc, mul_le_mul_iff_right₀ (by positivity),
      ← le_div_iff₀' (by positivity)] at h_le
    rw [sum_subgroup_filter _ (· ∈ S.vectorFixer w d)]
    simpa only [mass, mem_fixer_insert hw] using h_le
  have h_other : ∑ s : S.fixer places vectors with ¬S.IsOpenElement s.1, β s.1 ≤
      (S.b ^ 4)⁻¹ * mass places vectors := by
    rw [mass_eq] at h_stab ⊢
    exact sum_not_isOpenElement_le h_nonneg h_posType h_stab
  have h_open : ∑ s : S.fixer places vectors with S.IsOpenElement s.1, β s.1 ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) := by
    refine le_trans (le_of_eq ?_) (secondMoment_fixer_isOpenElement_le places vectors)
    rw [sum_subgroup_filter, secondMoment_eq_sum_secondMoment_singleton]
    congr!
  have h_split : mass places vectors ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) + (S.b ^ 4)⁻¹ * mass places
        vectors := by
    grw [← h_open, ← h_other, sum_filter_add_sum_filter_not, mass_eq]
  simp only [div_eq_mul_inv _ (S.b ^ 4)] at h_split ⊢
  exact le_one_add_nine_mul_of_le_add (by positivity) (by grw [← hb]; norm_num) (by positivity)
    h_split

end Filling

end New

end GrhPort0

-- New.Spanning.Unfolding.Moments
section GrhPort1

/-!
# The second moments of the operators `P* s P`, and good forms

Let `S` be admissible filling data, with size parameter `b = S.b`. The finite group
`Ḡ = S.ResidueGL` has one factor for each of the two level primes `p_i = S.levelPrime i`, and
`R̄₀ = S.reducedImage besselS` is the image of the Bessel subgroup in it. The source is the space of
dimension `D_X = S.sourceDim` with coordinates indexed by the classes and the coordinates of the
Bessel function. For a map `P` from the source to a representation `ρ` of `Ḡ` put `P_s = P* ρ(s) P`;
all norms of operators are Hilbert–Schmidt norms. The file proves the two moment bounds for the
`P_s`, and deduces that `e₀ P` is almost an isometry for the projection `e₀` onto the target forms.
We write `𝒟_id = S.identitySecondMoment` and `𝒟_main = S.mainSecondMoment`.

## Main definitions and results

* `New.Filling.HasAmplitudeBlocks`: the blocks of `P_s` are the conjugates of the amplitude sums,
  divided by the covolume.
* `New.Filling.besselTranslate`: the unitary representation `r_ψ` of `R̄₀` on the source, extended
  by `0`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`: over `R̄₀`
  times one factor of `Ḡ`, `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id`.
* `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`: `‖P* P - 1‖² ≤ b⁻¹² D_X`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`
  over `Ḡ`.
* `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`: `e₀ P` is almost an isometry in
  mean square, with the error `5 b⁻⁴`.

Notions from other files:
* `New.Filling.reduction`: the homomorphism from the stabilizer `K = S.latticeStabilizer` of the
  lattice to `Ḡ` that reduces matrix entries modulo the chosen places above `p₀` and `p₁`.
* `New.Filling.termsOver`: the terms over a block `(c, s, c')`, the rational `γ` such that
  `h_c⁻¹ γ h_c'` lies in `K` and has reduction `s`.
* `New.Filling.amplitudeSum`: the sum of the amplitudes of the terms of a set over a block.
* `New.Filling.identitySecondMoment`, `New.Filling.mainSecondMoment`: the numbers `#R̄₀ · D_X` and
  `D_X² / (deg · mass)`, with `deg = S.besselDegree` and the mass `New.mass` of the genus of the
  standard lattice of rank `r`.

## Relation to the literature

For the normalised Poincaré map `P`, the mean over level translates `s` of `‖P* s P‖²` is at most
nearly `D_X² / D₀`, with `D₀` the expected dimension of the target, and bad types carry little of
`P`. In rank one, Poisson summation on a product of two Kloosterman sides with a sharp diagonal term
is known in the literature. Related work: Herman, Beyond endoscopy for the Rankin–Selberg
L-function, 2011; Iwaniec–Li, The orthogonality of Hecke eigenvalues, 2007;
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

See `New.Spanning.SecondMoment.SpanningTheorem` and `New.Spanning.RemainingTerms.Sum` for related
work.
-/

namespace New.Filling

/-!
## The operators `P_s` and `r_ψ(s)`, and the second moments

In statements about `P`, `ρ` is a representation of `Ḡ`, unitary where stated, on a space of finite
dimension.
-/

section Moments

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- In a unitary representation `ρ` of a finite group, a central idempotent `z` of the group algebra
(an idempotent whose coefficients form a class function) acts as an orthogonal projection. -/
lemma _root_.New.IsCentralProj.isSymmetricProjection {H : Type} [Group H] [Fintype H]
    {ρ : Representation ℂ H V} (hρ : ∀ (s : H) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {z : MonoidAlgebra ℂ H} (hz : IsCentralProj z) :
    (ρ.asAlgebraHom z).IsSymmetricProjection :=
  have h_idem : IsIdempotentElem z := hz.1
  ⟨h_idem.map ρ.asAlgebraHom, hz.self_adjoint ρ 1 (innerₛₗ ℂ) hρ⟩

open scoped Classical in
variable (S) in
/-- Let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the
chosen places of `S`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. For a representation `ρ` of `Ḡ` on `V` and a
linear map `P` from the source to `V`, this says that the block `(c, c')` of `P_s = P* ρ(s) P` is
the complex conjugate of `A(c, s, c') / ν`. Here `ν = unipotentCovolume`, and
`A(c, s, c') = amplitudeSum .full .univ c s c'` is the sum of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` over all terms, the rational `γ` such that
`h_c⁻¹ γ h_c'` is integral with reduction `s`; `h_c` represents the class `c` and
`β_c = classCutoff c`. This holds for the Poincaré map after scaling. -/
def HasAmplitudeBlocks (ρ : Representation ℂ S.ResidueGL V)
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V) : Prop :=
  ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord), ⟪ρ s (P (.single y 1)),
    P (.single x 1)⟫_ℂ =
    S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
omit ok [FiniteDimensional ℂ V] in
/-- Let `S` be filling data for a unitary group over the CM field `E`, and `Ḡ = S.ResidueGL` the
product of the general linear groups over the residue fields at the chosen places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map to `V` from the Euclidean space with basis `e_x`,
where `x` is a pair of a class (a double coset of the definite unitary group `U(X₀)` for the level)
and a coordinate of the Bessel function `W` at the infinite places. Suppose that
`⟪ρ(s) P e_y, P e_x⟫` is `c > 0` times the entry of `amplitudeSum .full .univ`, the sum over all
rational terms of the amplitude integrals of the uncut function `W`. Then `(c ν) ^ (-1/2) P`
satisfies `HasAmplitudeBlocks`, the same identity with `ν⁻¹` in place of `c`, where
`ν = S.unipotentCovolume > 0`. -/
lemma hasAmplitudeBlocks_smul_of_inner_eq {c : ℝ} (hc : 0 < c)
    (hP : ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord),
      ⟪ρ s (P (.single y 1)), P (.single x 1)⟫_ℂ =
        ofReal c * S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2)) :
    S.HasAmplitudeBlocks ρ (ofReal √(c * S.unipotentCovolume)⁻¹ • P) := by
  intro s x y
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
    hP, conj_ofReal, ← mul_assoc, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  field [ofReal_ne_zero.2 hc.ne']

omit ok in
/-- Let `S` be filling data (`Filling`) for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then the squared
Hilbert–Schmidt norm of `P_s` is `∑ ‖A(c, s, c')‖² / ν²` over pairs of classes, the second moment at
`s` of all terms (`.univ`) for the uncut function `W` (`.full`). -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sq_eq_secondMoment (hP : S.HasAmplitudeBlocks ρ P)
    (s : S.ResidueGL) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 =
      secondMoment (S.amplitudeSum .full .univ) {s} := by
  classical
  have h_entry (x y : S.Classes × S.BesselCoord) :
      ⟪(P.adjoint ∘ₗ ρ s ∘ₗ P) (.single y 1), .single x 1⟫_ℂ =
        S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume := by
    simpa [LinearMap.adjoint_inner_left] using hP s x y
  rw [hilbertSchmidtNorm_sq_eq_sum_entries (basisFun _ ℂ) (basisFun _ ℂ)]
  simp only [basisFun_apply, h_entry]
  simp [secondMoment, sum_filter, norm_sq_eq, sum_prod_type, sum_div, div_pow,
    sum_comm (α := S.Classes) (γ := S.BesselCoord)]

open scoped Classical in
variable (S) in
/-- The operator `r_ψ(s)` on the source: its blocks are the complex conjugates of the sums of
amplitudes (`amplitudeSum`) of the terms in the Bessel subgroup, divided by `unipotentCovolume`. For
`s` in the image `R̄₀` of the Bessel subgroup it is the translation by `s`, twisted by the
character: each class `c` has a term of the Bessel subgroup over some block `(c, s, c')`
(`exists_besselS_mem_termsOver`), its matrix is given by `besselFn_mul_of_eq_embedH`, and
`besselTranslate_apply` gives the value of the operator. -/
noncomputable def besselTranslate (s : S.ResidueGL) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  toEuclideanLin <| of fun x y ↦
    star (S.amplitudeSum .full (S.ratMiddle E).besselS x.1 s y.1 (x.2, y.2) / S.unipotentCovolume)

omit ok in
/-- The operator `r_ψ(s) = besselTranslate s`, whose blocks are sums over rational elements of the
Bessel subgroup with reduction `s`, vanishes for `s` off the image of that subgroup in
`S.ResidueGL`. -/
lemma besselTranslate_eq_zero {s : S.ResidueGL} (hs : s ∉ S.reducedImage besselS) :
    S.besselTranslate s = 0 := by
  ext φ x
  simp [besselTranslate, amplitudeSum_besselS_eq_zero hs, mulVec, dotProduct]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source `ℂ^(classes × Bessel coordinates)`
whose blocks are the complex conjugates of the normalised amplitude sums of the rational elements of
the Bessel subgroup `besselS`. Let `γ` be a rational element of that subgroup over the block
`(c, s, c')`: `h_c⁻¹ γ h_c'` is integral with reduction `s`, where `h_c` represents the class `c`.
Suppose `W(γ y) = M W(y)` for all points `y` of `G` at the infinite places, where
`W = S.besselFn .full` is the vector of Bessel functions. Then the value of `r_ψ(s) φ` at the class
`c` is the entrywise conjugate of `M` applied to the value of `φ` at `c'`. -/
lemma besselTranslate_apply [HasPrimitiveRoot5040 E] {γ : S.G E} {c c' : S.Classes}
    {s : S.ResidueGL} (hγ : γ ∈ besselS) (hγ_over : γ ∈ S.termsOver c s c')
    {M : Matrix S.BesselCoord S.BesselCoord ℂ}
    (hM : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn .full (S.ratToInf γ * y) = M *ᵥ S.besselFn .full y)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (i : S.BesselCoord) :
    S.besselTranslate s φ (c, i) = ∑ j : S.BesselCoord, star (M i j) * φ (c', j) := by
  classical
  simp [besselTranslate, mulVec, dotProduct, sum_prod_type,
    amplitudeSum_besselS_apply hγ hγ_over hM, apply_ite, ite_div, S.unipotentCovolume_pos.ne']

/-- For admissible filling data `S` over a CM field `E` with a primitive `5040`-th root of unity,
the operator `r_ψ(1) = besselTranslate 1` is the identity. -/
lemma besselTranslate_one [HasPrimitiveRoot5040 E] : S.besselTranslate 1 = 1 := by
  ext φ ⟨c, i⟩
  have h_over : (1 : S.G E) ∈ S.termsOver c 1 c := (S.classUnipotent c).one_mem.2
  rw [besselTranslate_apply (one_mem _) h_over (M := 1) (by simp)]
  simp [Matrix.one_apply, apply_ite]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Then
`r_ψ(s t) = r_ψ(s) r_ψ(t)` for `s` and `t` in `R̄₀`. -/
lemma besselTranslate_mul [HasPrimitiveRoot5040 E] {s t : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselS) (ht : t ∈ S.reducedImage besselS) :
    S.besselTranslate (s * t) = S.besselTranslate s * S.besselTranslate t := by
  -- If `γ` lies over `(c, s, c')` and `δ` over `(c', t, c'')`, then `γ δ` is over `(c, s t, c'')`.
  ext φ ⟨c, i⟩
  obtain ⟨c', γ, hγ, hγ_over⟩ := exists_besselS_mem_termsOver c hs
  obtain ⟨c'', δ, hδ, hδ_over⟩ := exists_besselS_mem_termsOver c' ht
  obtain ⟨M, -, hM⟩ := exists_unitary_besselFn_mul (side := .full) hγ
  obtain ⟨N, -, hN⟩ := exists_unitary_besselFn_mul (side := .full) hδ
  have hMN (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselFn .full (S.ratToInf (γ * δ) * y) = (M * N) *ᵥ S.besselFn .full y := by
    rw [map_mul, mul_assoc, hM, hN, mulVec_mulVec]
  have h_matrix : S.besselTranslate (s * t) φ (c, i) =
      ∑ k : S.BesselCoord, star ((M * N) i k) * φ (c'', k) :=
    besselTranslate_apply (mul_mem hγ hδ) (termsOver.mul hγ_over hδ_over) hMN φ i
  rw [h_matrix, End.mul_apply, besselTranslate_apply hγ hγ_over hM]
  simp only [besselTranslate_apply hδ hδ_over hN, Matrix.mul_apply, star_sum, star_mul', sum_mul,
    mul_sum, mul_assoc]
  exact sum_comm

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Then
`r_ψ(t s) = r_ψ(t) r_ψ(s)` for `t` in `R̄₀` and every `s` in `Ḡ`. -/
lemma besselTranslate_mul_left [HasPrimitiveRoot5040 E] {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) (s : S.ResidueGL) :
    S.besselTranslate (t * s) = S.besselTranslate t * S.besselTranslate s := by
  by_cases hs : s ∈ S.reducedImage besselS
  · exact besselTranslate_mul ht hs
  · rw [besselTranslate_eq_zero hs, mul_zero,
      besselTranslate_eq_zero (mt (mul_mem_cancel_left ht).1 hs)]

/-- Let `S` be admissible filling data over a CM field `E` with a primitive `5040`-th root of unity.
The adjoint of `r_ψ(s) = besselTranslate s` is `r_ψ(s⁻¹)`. So, by `besselTranslate_mul` and
`besselTranslate_one`, `r_ψ` is a unitary representation of the image of the Bessel subgroup. -/
lemma adjoint_besselTranslate [HasPrimitiveRoot5040 E] (s : S.ResidueGL) :
    (S.besselTranslate s).adjoint = S.besselTranslate s⁻¹ := by
  classical
  rw [besselTranslate, besselTranslate, ← toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  ext x y
  -- The block at `(c', s⁻¹, c)` is the adjoint of that at `(c, s, c')`.
  simp [amplitudeSum_besselS_inv y.1 x.1 s]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. For `t`
in `R̄₀` the operator `r_ψ(t)` is unitary, so composing an operator `A` of the source on the left
with it does not change the Hilbert–Schmidt norm. -/
lemma hilbertSchmidtNorm_besselTranslate_comp [HasPrimitiveRoot5040 E] {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS)
    (A : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    hilbertSchmidtNorm (S.besselTranslate t ∘ₗ A) = hilbertSchmidtNorm A := by
  have h_adjoint : (S.besselTranslate t).adjoint * S.besselTranslate t = 1 := by
    rw [adjoint_besselTranslate, ← besselTranslate_mul (inv_mem ht) ht, inv_mul_cancel,
      besselTranslate_one]
  have h_norm (x : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
      ‖S.besselTranslate t x‖ = ‖x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, ← End.mul_apply,
      h_adjoint, End.one_apply, ← norm_eq_sqrt_re_inner]
  exact le_antisymm (hilbertSchmidtNorm_le_of_norm_le fun x ↦ (h_norm (A x)).le)
    (hilbertSchmidtNorm_le_of_norm_le fun x ↦ (h_norm (A x)).ge)

/-- Let `S` be admissible filling data over a CM field `E` with a primitive `5040`-th root of unity.
The trace of `r_ψ(s) = besselTranslate s` is a sum over classes `c` and Bessel coordinates `i`. Each
summand is the `(i, i)` entry of the full amplitude sum `amplitudeSum` of the terms in the Bessel
subgroup `besselS` over the block `(c, s⁻¹, c)`, divided by `unipotentCovolume`. -/
lemma trace_besselTranslate [HasPrimitiveRoot5040 E] (s : S.ResidueGL) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (S.besselTranslate s) =
      ∑ y : S.Classes × S.BesselCoord,
        S.amplitudeSum .full (S.ratMiddle E).besselS y.1 s⁻¹ y.1 (y.2, y.2) /
          S.unipotentCovolume := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (basisFun _ ℂ)]
  simp [besselTranslate, inner_single_left, amplitudeSum_besselS_inv]

/-- Equivariance on the right. Let `S` be admissible filling data for a unitary group `G` over the
CM field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P`
a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Let `r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but
summed only over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times
`U(X₀)`), and let `R̄₀` be the image of that subgroup in `Ḡ`. Then `P_(s t) = P_s r_ψ(t)` for `t` in
`R̄₀`. -/
lemma HasAmplitudeBlocks.adjoint_comp_rep_mul_right [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (s : S.ResidueGL) {t : S.ResidueGL}
      (ht : t ∈ S.reducedImage besselS) :
    P.adjoint ∘ₗ ρ (s * t) ∘ₗ P = (P.adjoint ∘ₗ ρ s ∘ₗ P) ∘ₗ S.besselTranslate t := by
  classical
  refine (basisFun _ ℂ).toBasis.ext fun ⟨d, j⟩ ↦ ext_inner_right_basis (basisFun _ ℂ).toBasis ?_
  rintro ⟨c, i⟩
  -- A term `δ` of the Bessel subgroup over `(d, t⁻¹, d')` gives column `(d, j)` of `r_ψ(t)`.
  obtain ⟨d', δ, hδ, hδ_over⟩ := exists_besselS_mem_termsOver d (inv_mem ht)
  obtain ⟨N, -, hN⟩ := exists_unitary_besselFn_mul (side := .full) hδ
  have h_col : S.besselTranslate t (.single (d, j) 1) =
      ∑ k : S.BesselCoord, N j k • EuclideanSpace.single (d', k) 1 := by
    ext ⟨e, k⟩
    have h_block : starRingEnd ℂ (S.amplitudeSum .full (S.ratMiddle E).besselS e t d (k, j)) =
        if d' = e then S.unipotentCovolume * N j k else 0 := by
      rw [← Complex.star_def, ← amplitudeSum_besselS_inv, amplitudeSum_besselS_apply hδ hδ_over hN]
    by_cases h : d' = e
    · simp [besselTranslate, Function.swap, h_block, h, S.unipotentCovolume_pos.ne', Pi.single_apply]
    · simp [besselTranslate, h_block, h, Ne.symm h]
  -- The blocks of all terms transform in the same way, as the set of all terms is stable.
  have h_move : S.amplitudeSum .full .univ c (s * t) d (i, j) =
      ∑ k : S.BesselCoord, star (N j k) * S.amplitudeSum .full .univ c s d' (i, k) := by
    simpa using amplitudeSum_mul_inv_apply (by simp [IsStable] : S.IsStable Set.univ) hδ hδ_over
      (fun γ ↦ by simp) hN c s i j
  simp only [OrthonormalBasis.coe_toBasis, basisFun_apply]
  calc ⟪(P.adjoint ∘ₗ ρ (s * t) ∘ₗ P) (.single (d, j) 1), .single (c, i) 1⟫_ℂ
      = ∑ k : S.BesselCoord,
          star (N j k) * (S.amplitudeSum .full .univ c s d' (i, k) / S.unipotentCovolume) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.comp_apply,
          hP (s * t) (c, i) (d, j), h_move, sum_div]
        simp only [mul_div_assoc]
    _ = ⟪((P.adjoint ∘ₗ ρ s ∘ₗ P) ∘ₗ S.besselTranslate t) (.single (d, j) 1),
          .single (c, i) 1⟫_ℂ := by
        simp only [LinearMap.comp_apply, h_col, map_sum, map_smul, sum_inner, inner_smul_left,
          LinearMap.adjoint_inner_left, hP s (c, i), Complex.star_def]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`), and let
`R̄₀` be the image of that subgroup in `Ḡ`. Then `ρ(t) P = P r_ψ(t)` for `t` in `R̄₀`. -/
lemma HasAmplitudeBlocks.rep_comp_eq_comp_besselTranslate [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) :
    ρ t ∘ₗ P = P ∘ₗ S.besselTranslate t := by
  -- The difference `d` is orthogonal to all translates of the image of `P`, hence to itself.
  ext1 φ
  set d : V := ρ t (P φ) - P (S.besselTranslate t φ) with hd
  have h_orth (s : S.ResidueGL) (φ' : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
      ⟪ρ s (P φ'), d⟫_ℂ = 0 := by
    have h_apply : P.adjoint (ρ (s⁻¹ * t) (P φ)) =
        P.adjoint (ρ s⁻¹ (P (S.besselTranslate t φ))) :=
      LinearMap.congr_fun (hP.adjoint_comp_rep_mul_right s⁻¹ ht) φ
    have h_zero : P.adjoint (ρ s⁻¹ d) = 0 := by
      rw [hd, map_sub, map_sub, ← h_apply, map_mul, End.mul_apply, sub_self]
    rw [← hρ s⁻¹, ρ.inv_self_apply, ← LinearMap.adjoint_inner_right, h_zero, inner_zero_right]
  have h_self : ⟪d, d⟫_ℂ = 0 := by
    calc ⟪d, d⟫_ℂ = ⟪ρ t (P φ), d⟫_ℂ - ⟪P (S.besselTranslate t φ), d⟫_ℂ := inner_sub_left ..
      _ = 0 := by simpa [h_orth t φ] using h_orth 1 (S.besselTranslate t φ)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h_self)

/-- Equivariance on the left. Let `S` be admissible filling data for a unitary group `G` over the CM
field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V`
and `P` a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Let `r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but
summed only over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times
`U(X₀)`), and let `R̄₀` be the image of that subgroup in `Ḡ`. Then `P_(t s) = r_ψ(t) P_s` for `t` in
`R̄₀`. -/
lemma HasAmplitudeBlocks.adjoint_comp_rep_mul_left [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : S.ResidueGL)
    {t : S.ResidueGL} (ht : t ∈ S.reducedImage besselS) :
    P.adjoint ∘ₗ ρ (t * s) ∘ₗ P = S.besselTranslate t ∘ₗ (P.adjoint ∘ₗ ρ s ∘ₗ P) := by
  -- The adjoint of `t⁻¹ P = P r_ψ(t⁻¹)` is `P* t = r_ψ(t) P*`.
  have h_adjoint : P.adjoint ∘ₗ ρ t = S.besselTranslate t ∘ₗ P.adjoint := by
    simpa [LinearMap.adjoint_comp, adjoint_rep_of_unitary hρ, adjoint_besselTranslate] using
      congrArg LinearMap.adjoint (hP.rep_comp_eq_comp_besselTranslate hρ (inv_mem ht))
  rw [map_mul, End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h_adjoint]
  simp only [LinearMap.comp_assoc]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which contains
a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`. Suppose `HasAmplitudeBlocks`: the block
`(c, c')` of `P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where
`ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the rational `γ` in `G` such that
`h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs
(`h_c` represents the class `c`). Then the squared Hilbert–Schmidt norm of `P_s - r_ψ(s)` is the
second moment `∑ ‖A'(c, s, c')‖² / ν²` over pairs of classes, where `A'` is summed over the `γ`
outside the Bessel subgroup and `‖·‖` is the Euclidean norm of the entries. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sub_besselTranslate_sq [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (s : S.ResidueGL) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) {s} := by
  classical
  have h_entry (x y : S.Classes × S.BesselCoord) :
      ⟪(P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) (.single y 1), .single x 1⟫_ℂ =
        S.amplitudeSum .full (S.ratMiddle E).besselSᶜ x.1 s y.1 (x.2, y.2) /
          S.unipotentCovolume := by
    rw [LinearMap.sub_apply, inner_sub_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      LinearMap.comp_apply, hP s x y, amplitudeSum_eq_inter_compl_add_inter Set.univ
        (S.ratMiddle E).besselS]
    simp [besselTranslate, inner_single_right, add_div, Set.univ_inter]
  calc hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2
    _ = ∑ x : S.Classes × S.BesselCoord, ∑ y : S.Classes × S.BesselCoord,
        ‖S.amplitudeSum .full (S.ratMiddle E).besselSᶜ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume‖ ^
          2 :=
      by
        simp only [hilbertSchmidtNorm_sq_eq_sum_entries (basisFun _ ℂ) (basisFun _ ℂ),
          basisFun_apply, h_entry]
    _ = secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) {s} := by
      simp [secondMoment, sum_filter, norm_sq_eq, sum_prod_type, sum_div, div_pow,
        sum_comm (α := S.Classes) (γ := S.BesselCoord)]

open scoped Classical in
/-- **Second moment near the Bessel subgroup.** Let `S` be admissible filling data for a unitary
group `G` over the CM field `E`, which contains a primitive `5040`-th root of unity, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`), and let
`R̄₀` be the image of that subgroup in `Ḡ`. Then `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id` in Hilbert–Schmidt
norm, the sum being over the `s` that coincide with an element of `R̄₀` above the prime `p_(i+1)`
other than `p_i`. Here `b = S.b ≥ 1000` is the size parameter of `S`, and
`𝒟_id = S.identitySecondMoment` is `#R̄₀` times the dimension of the source. -/
theorem HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (i : Fin 2) :
    ∑ s : S.ResidueGL with ∃ t ∈ S.reducedImage besselS, s (i + 1) = t (i + 1),
      hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 ≤
      (S.b ^ 12)⁻¹ * S.identitySecondMoment := by
  simp only [hP.hilbertSchmidtNorm_sub_besselTranslate_sq]
  exact (secondMoment_eq_sum_secondMoment_singleton _
    {s | ∃ t ∈ S.reducedImage besselS, s (i + 1) = t (i + 1)}).symm.trans_le
      (secondMoment_compl_besselS_le (i + 1))

omit ok in
open scoped Classical in
/-- If `#R̄₀ · y ≤ b⁻¹² 𝒟_id`, then `y ≤ b⁻¹² D_X`. Here `R̄₀` is the image of the Bessel subgroup
in `S.ResidueGL`, `b = S.b`, `D_X = sourceDim` and `𝒟_id = identitySecondMoment = #R̄₀ · D_X`. -/
lemma le_sourceDim_div_of_card_nsmul_le {y : ℝ}
    (h_le : #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • y ≤
      (S.b ^ 12)⁻¹ * S.identitySecondMoment) :
    y ≤ S.sourceDim / S.b ^ 12 := by
  rw [identitySecondMoment, nsmul_eq_mul, ← Fintype.card_subtype, card_eq_nat_card, mul_left_comm,
    ← div_eq_inv_mul] at h_le
  exact le_of_mul_le_mul_left h_le (Nat.cast_pos.2 Nat.card_pos)

/-- **Near isometry.** Let `S` be admissible filling data for a unitary group `G` over the CM field
`E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the product of
the general linear groups over the residue fields at the chosen places above the two level primes
`p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a
double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the
Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P` a
linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Then `‖P* P - 1‖² ≤ b⁻¹² D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the
dimension of the source and `b = S.b ≥ 1000` is the size parameter of `S`. -/
theorem HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P - 1) ^ 2 ≤ S.sourceDim / S.b ^ 12 := by
  classical
  -- For `s ∈ R̄₀` we have `P_s - r_ψ(s) = (P* P - 1) r_ψ(s)`, which has the norm of `P* P - 1`.
  set D : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := P.adjoint ∘ₗ P - 1 with hD
  have h_eq (s : S.ResidueGL) (hs : s ∈ S.reducedImage besselS) :
      hilbertSchmidtNorm D = hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) := by
    have h_right : P.adjoint ∘ₗ ρ s ∘ₗ P = (P.adjoint ∘ₗ P) ∘ₗ S.besselTranslate s := by
      simpa [End.one_eq_id] using hP.adjoint_comp_rep_mul_right 1 hs
    calc hilbertSchmidtNorm D
      _ = hilbertSchmidtNorm (S.besselTranslate s⁻¹ ∘ₗ D.adjoint) := by
        rw [hilbertSchmidtNorm_besselTranslate_comp (inv_mem hs), hilbertSchmidtNorm_adjoint]
      _ = hilbertSchmidtNorm (D ∘ₗ S.besselTranslate s) := by
        rw [← adjoint_besselTranslate, ← LinearMap.adjoint_comp, hilbertSchmidtNorm_adjoint]
      _ = hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) := by
        rw [h_right, hD, LinearMap.sub_comp, End.one_eq_id, LinearMap.id_comp]
  refine le_sourceDim_div_of_card_nsmul_le ?_
  calc #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • hilbertSchmidtNorm D ^ 2
    _ ≤ ∑ s with s ∈ S.reducedImage besselS,
        hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 :=
      card_nsmul_le_sum _ _ _ fun s hs ↦ by rw [h_eq s (mem_filter.1 hs).2]
    _ ≤ ∑ s with ∃ t ∈ S.reducedImage besselS, s (0 + 1) = t (0 + 1),
        hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ hs ↦ ⟨s, hs, rfl⟩)
        fun s _ _ ↦ sq_nonneg _
    _ ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment :=
      hP.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le 0

omit ok in
/-- The identity of the source has squared Hilbert–Schmidt norm `D_X = sourceDim`. -/
lemma hilbertSchmidtNorm_one_sq_eq_sourceDim :
    hilbertSchmidtNorm (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) ^ 2 =
      S.sourceDim := by
  classical
  simp [hilbertSchmidtNorm_sq_eq_sum (basisFun _ ℂ), sourceDim]

/-- Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary group `G` over the
CM field `E`, which contains a primitive `5040`-th root of unity, and let `Ḡ = S.ResidueGL` be the
product of the general linear groups over the residue fields at the chosen places above the two
level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. Let `ρ` be a representation of `Ḡ` on `V` and `P`
a linear map from the source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of
`P_s = P* ρ(s) P` is the conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and
`A(c, s, c')` is the sum, over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, of an integral of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class
`c`). Then `‖P* P‖² ≤ 2 D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the dimension of
the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_adjoint_comp_sq_le [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) :
    hilbertSchmidtNorm (P.adjoint ∘ₗ P) ^ 2 ≤ 2 * S.sourceDim := by
  -- `‖P* P‖ ≤ ‖P* P - 1‖ + ‖1‖ ≤ (1/3 + 1) ‖1‖`
  have hb : 1000 ≤ S.b := S.thousand_le_b
  set one : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := 1
  have h_triangle : hilbertSchmidtNorm (P.adjoint ∘ₗ P) ≤ hilbertSchmidtNorm (P.adjoint ∘ₗ P - one)
    + hilbertSchmidtNorm one := by
    simpa [hilbertSchmidtNorm] using norm_add_le (hilbertSchmidtVector (P.adjoint ∘ₗ P - one))
      (hilbertSchmidtVector one)
  have h_near : hilbertSchmidtNorm (P.adjoint ∘ₗ P - one) ≤ hilbertSchmidtNorm one / 3 := by
    have h_sq : hilbertSchmidtNorm (P.adjoint ∘ₗ P - one) ^ 2 ≤ (hilbertSchmidtNorm one / 3) ^
      2 := by
      grw [hP.hilbertSchmidtNorm_sub_one_sq_le, div_pow, hilbertSchmidtNorm_one_sq_eq_sourceDim,
        ← hb]
      gcongr
      norm_num
    exact (abs_le_of_sq_le_sq' h_sq (div_nonneg (hilbertSchmidtNorm_nonneg _) zero_le_three)).2
  have h_le : hilbertSchmidtNorm (P.adjoint ∘ₗ P) ≤ 4 / 3 * hilbertSchmidtNorm one := by linarith
  rw [← hilbertSchmidtNorm_one_sq_eq_sourceDim]
  nlinarith [hilbertSchmidtNorm_nonneg (P.adjoint ∘ₗ P), hilbertSchmidtNorm_nonneg one]

/-- **Second moment.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Then
`∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main` in Hilbert–Schmidt norm, the sum being over all `s` in `Ḡ`. Here
`b = S.b ≥ 1000` is the size parameter of `S`, and `𝒟_main = S.mainSecondMoment` is the square of
the dimension of the source divided by the product of `S.besselDegree` (the product of the degree
constants of the local Bessel systems) and `New.mass` (the sum of `1 / #Aut` over the genus of the
standard lattice). -/
theorem HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le [WeilData E] (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∑ s : S.ResidueGL, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P) ^ 2 ≤
      (1 + 9 / S.b ^ 4) * S.mainSecondMoment := by
  -- `s ↦ ‖P_s‖²` has positive type and `‖P_1‖² ≤ 2 D_X`, so `sum_secondMoment_le` applies.
  have h_gram (s t : S.ResidueGL) : ⟪hilbertSchmidtVector ((ρ s ∘ₗ P) ∘ₗ (ρ s ∘ₗ P).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ P) ∘ₗ (ρ t ∘ₗ P).adjoint)⟫_ℂ =
        (secondMoment (S.amplitudeSum .full .univ) {s⁻¹ * t} : ℝ) := by
    rw [inner_hilbertSchmidtVector_translate hρ, hP.hilbertSchmidtNorm_sq_eq_secondMoment]
  have h_one : secondMoment (S.amplitudeSum .full .univ) {1} ≤ 2 * S.sourceDim := by
    rw [← hP.hilbertSchmidtNorm_sq_eq_secondMoment, map_one, End.one_eq_id (M := V),
      LinearMap.id_comp]
    exact hP.hilbertSchmidtNorm_adjoint_comp_sq_le
  simpa [hP.hilbertSchmidtNorm_sq_eq_secondMoment] using sum_secondMoment_le _ h_gram h_one

/-! ## Good forms: the remainder -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
omit ok in
/-- **The remainder.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which contains a primitive `5040`-th root of unity, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. The source is the Euclidean space with coordinates
`(c, i)`, where `c` is a class (a double coset of the definite unitary group `U(X₀)` for the level)
and `i` is a coordinate of the Bessel function `W` at the infinite places. Let `ρ` be a unitary
representation of `Ḡ` on `V` and `P` a linear map from the source to `V`. Suppose
`HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the conjugate of
`A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum, over the
rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral of
`W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source with the same blocks, but summed only
over the `γ` in the Bessel subgroup `besselS` (block unitriangular elements times `U(X₀)`). Write
`Ḡ = G_0 × G_1`, where `G_i` is the factor above `p_i`, made of matrices indexed by the basis
`𝔰.BesselIndex` of the hermitian space of shape `𝔰`, and embedded by `Pi.mulSingle i`. Then for a
central idempotent `x = ∑ x(t) t` of `ℂ[G_i]` (an idempotent whose coefficients form a class
function; it is then self-adjoint) we have `‖∑ x(t) (P_t - r_ψ(t))‖² ≤ b⁻¹² D_X` in Hilbert–Schmidt
norm, the sum being over `t` in `G_i`. Here `b = S.b ≥ 1000` is the size parameter of `S` and
`D_X = S.sourceDim` is the dimension of the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le [S.IsAdmissible]
    [HasPrimitiveRoot5040 E] {ρ : Representation ℂ S.ResidueGL V}
    {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V} (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) :
    hilbertSchmidtNorm (∑ t : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val),
        x.coeff t •
          (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t))) ^ 2 ≤
      S.sourceDim / S.b ^ 12 := by
  -- Put `P'_s = P_s - r_ψ(s)` and `P'_x = ∑ x(t) P'_t`. The map `f ↦ ∑ x(t) f(· t)` is a
  -- contraction on functions on the group. Apply it to `P'` cut down to `Ω = R̄₀ G_i`, where `R̄₀`
  -- is the image of the Bessel subgroup; the value at `s ∈ R̄₀` is `r_ψ(s) P'_x`, which has the
  -- norm of `P'_x`.
  let G (j : Fin 2) : Type := ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)
  let φ : G i →* S.ResidueGL := MonoidHom.mulSingle G i
  let P' (s : S.ResidueGL) : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :=
    P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s
  let Ω : Set S.ResidueGL := {s | ∃ r ∈ S.reducedImage besselS, s (i + 1) = r (i + 1)}
  -- `f` is `P'` cut down to `Ω`, with values in the Hilbert space of operators.
  let f (s : S.ResidueGL) :
      PiLp 2 fun _ : Fin (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) ↦
        EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
    if s ∈ Ω then hilbertSchmidtVector (P' s) else 0
  have h_left {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) (u : S.ResidueGL) :
      P' (s * u) = S.besselTranslate s ∘ₗ P' u := by
    simp only [P', hP.adjoint_comp_rep_mul_left hρ u hs, besselTranslate_mul_left hs,
      LinearMap.comp_sub, End.mul_eq_comp]
  have h_value {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) :
      ‖∑ t : G i, x.coeff t • f (s * φ t)‖ = hilbertSchmidtNorm
        (∑ t : G i, x.coeff t • P' (φ t)) := by
    -- `φ t` is trivial above the other prime, so `s * φ t` lies in `Ω`.
    have h_mem (t : G i) : s * φ t ∈ Ω := ⟨s, hs, by simp [φ]⟩
    have h_sum : ∑ t : G i, x.coeff t • f (s * φ t) =
        hilbertSchmidtVector (S.besselTranslate s ∘ₗ ∑ t : G i, x.coeff t • P' (φ t)) := by
      simp only [f, h_mem, ite_true, h_left hs, ← End.mul_eq_comp, mul_sum, mul_smul_comm, map_sum,
        map_smul]
    rw [h_sum, ← hilbertSchmidtNorm, hilbertSchmidtNorm_besselTranslate_comp hs]
  have h_conv : ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 ≤
      ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := by
    calc ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2
      _ = ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f ((φ t)⁻¹ * s)⁻¹‖ ^ 2 := by
        rw [← Equiv.sum_comp (Equiv.inv S.ResidueGL)]
        simp
      _ ≤ ∑ s : S.ResidueGL, ‖f s⁻¹‖ ^ 2 := hx.sum_norm_sq_conv_le φ fun s ↦ f s⁻¹
      _ = ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := Equiv.sum_comp (Equiv.inv S.ResidueGL) fun s ↦ ‖f s‖ ^ 2
  refine le_sourceDim_div_of_card_nsmul_le ?_
  calc #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • hilbertSchmidtNorm
         (∑ t : G i, x.coeff t • P' (φ t)) ^ 2
    _ ≤ ∑ s : S.ResidueGL with s ∈ S.reducedImage besselS, ‖∑ t : G i,
      x.coeff t • f (s * φ t)‖ ^ 2 :=
      card_nsmul_le_sum _ _ _ fun s hs ↦ by rw [h_value (mem_filter.1 hs).2]
    _ ≤ ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 := by grw [← subset_univ]
    _ ≤ ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := h_conv
    _ = ∑ s : S.ResidueGL with s ∈ Ω, hilbertSchmidtNorm (P' s) ^ 2 := by
      simp [f, sum_filter, apply_ite (‖·‖), ite_pow, hilbertSchmidtNorm]
    _ ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment :=
      hP.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le i

end Moments

/-! ## Good forms: the trace of `r_ψ` against a central idempotent of one factor -/

section BesselTrace

open NumberField Pi MeasureTheory Floors IntegralPlace Finset ENNReal Complex
open scoped Classical

open scoped BigOperators

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
  (S : Filling E 𝔰) [ok : S.IsAdmissible]

/-- For a finite group `G` and a central idempotent `x` of the complex group algebra
`MonoidAlgebra ℂ G` (`IsCentralProj x`), `∑ s, ‖x.coeff s‖² = (x.coeff 1).re`. -/
lemma sum_norm_sq_coeff_of_isCentralProj {G : Type*} [Group G] [Fintype G] {x : MonoidAlgebra ℂ G}
    (hx : IsCentralProj x) :
    ∑ s : G, ‖x.coeff s‖ ^ 2 = (x.coeff 1).re := by
  -- `x s⁻¹ = conj (x s)` as `|G| x` is a character; compare the coefficients of `1` in `x * x = x`.
  have h_inv (s : G) : x.coeff s⁻¹ = starRingEnd ℂ (x.coeff s) := by
    simpa using hx.isChar_card_mul_coeff.apply_inv s
  simpa [h_inv, x.coeff_mul_apply_left, Complex.sq_norm, Finsupp.sum_fintype, mul_conj] using
    congr_arg (fun y ↦ (y.coeff 1).re) hx.1

/-- Let `S` be admissible filling data over a CM field `E` with Weil data. Let `γ` be in the Bessel
subgroup and `k = translateByClassReps c c γ`, that is `h_c⁻¹ γ h_c` for the representative `h_c` of
the class `c`. If `k` lies in the stabilizer `latticeStabilizer` of the lattice and reduces to `1`
at the chosen places above the level prime `p_j`, then `k` lies in the unipotent subgroup
`besselU`. -/
lemma mem_besselU_of_reduction_eq_one {c : S.Classes} {γ : S.G E} {j : Fin 2}
    {k : S.latticeStabilizer}
    (hγ : γ ∈ (S.ratMiddle E).besselS) (hk : k.val = S.translateByClassReps c c γ)
    (hk_red : S.reduction k j = 1) :
    k.val ∈ (S.latticeMiddle (𝔸f E)).besselU := by
  -- Write `γ = u δ` with `u` unipotent and `δ` in `U(X₀)`; then `k = u' y` with `y = h_c⁻¹ δ h_c`
  -- and `u'` unipotent. It remains to see that `δ = 1`.
  obtain ⟨u, hu, δ, rfl⟩ : ∃ u ∈ besselU, ∃ g : U 1, γ = u * toBesselH 𝔰 (S.N : E) g :=
    exists_besselU_mul_toBesselH hγ S.isUnit_natCast_N
  let y : Gf E 𝔰.κ := c.out⁻¹ * stdEmbFin δ * c.out
  have hy : k * (S.inclHFin y)⁻¹ ∈ besselU := by
    simpa [y, hk, translateByClassReps, ratToFin_toBesselH, mul_assoc] using
      hu.translateByClassReps_mem_besselU c
  -- The `H`-part of an integral element of `𝖴 H` is integral.
  have hyK : S.inclHFin y ∈ S.latticeStabilizer :=
    (mem_unitaryLevel_of_besselU_mul hy (inclHFin_mem_besselH y)
      (unitaryLevel_one.ge (by simpa [latticeStabilizer] using k.prop))).1
  -- Each entry of `y` is the entry of `k` or of `1`, so `y` reduces to `1` where `k` does.
  have h_red (w : S.chosenPlaces j) : S.reduction ⟨S.inclHFin y, hyK⟩ j w = 1 := by
    ext a b
    rcases besselH_apply_eq_or hy (inclHFin_mem_besselH y) a b with h_entry | h_entry
    · rw [reduction_apply_congr k j w (by simpa using h_entry), hk_red]
      simp only [Pi.one_apply, Units.val_one]
    · rw [reduction_apply_congr 1 j w h_entry, map_one]
      simp only [Pi.one_apply, Units.val_one]
  -- Freeness: a rational `δ` whose conjugate `y` is integral and reduces to `1` is `1`.
  obtain rfl := eq_one_of_reduceAt_eq_one le_rfl j _ fun w ↦
    (S.reduction_inclHFin_eq_one_iff hyK j w).mp (h_red w)
  -- Now `δ = 1`, hence `y = 1` and `k = k y⁻¹`.
  simpa [y] using hy

/-- The character `ψ_U` on the image `Ū₀` of the integral unipotent elements in the finite group
`S.ResidueGL`, extended by `0`. Its value at `s` is `S.unipotentChar k` for a unipotent `k` that
reduces to `s`; the choice does not matter (`extendedBesselChar_toPlaces_eq_reducedChar`). -/
noncomputable def reducedChar (s : S.ResidueGL) : ℂ :=
  if h : ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction k = s
    then
    S.unipotentChar h.choose
  else
    0

/-- The mean `ψ_U^♮(s)` of `ψ_U = reducedChar`, extended by `0`, over the conjugates of `s` in the
finite group `S.ResidueGL`. -/
noncomputable def reducedCharMean (s : S.ResidueGL) : ℂ := 𝔼 g : S.ResidueGL,
  S.reducedChar (g * s * g⁻¹)

omit ok [WeilData E] in
/-- The mean `ψ_U^♮` of `ψ_U` over conjugates is a class function. -/
lemma reducedCharMean_conj (g s : S.ResidueGL) :
    S.reducedCharMean (g * s * g⁻¹) = S.reducedCharMean s :=
  expect_equiv (.mulRight g) (by simp) fun t _ ↦ by simp [mul_assoc]

/-- Let `S` be admissible filling data over a CM field `E` with Weil data, and let `s` in
`S.ResidueGL` be `1` above the level prime `p_j`. The trace of `r_ψ(s) = S.besselTranslate s`, the
translation of the source by `s` twisted by the Bessel character, is `D_X ψ_U(s)`. Here
`D_X = S.sourceDim` and `ψ_U = S.reducedChar` is the character of the integral unipotent group, read
on reductions and extended by `0` off its image. -/
lemma trace_besselTranslate_eq_mul_reducedChar {j : Fin 2} {s : S.ResidueGL} (hs : s j = 1) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (S.besselTranslate s) =
      S.sourceDim * S.reducedChar s := by
  rw [trace_besselTranslate, reducedChar]
  split_ifs with h
  · -- If `s` is the reduction of a unipotent `k`, the block at `s⁻¹` is `ψ_U(k)` times the block at
    -- `1`, which is the covolume times the identity.
    obtain ⟨hk_unip, hk_red⟩ :
        h.choose.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction h.choose = s := h.choose_spec
    have h_move (c : S.Classes) :
        S.amplitudeSum .full (S.ratMiddle E).besselS c s⁻¹ c =
          S.unipotentChar h.choose • S.amplitudeSum .full (S.ratMiddle E).besselS c 1 c := by
      simpa [hk_red] using
        amplitudeSum_besselU_mul isStable_besselS (u := 1) (one_mem _) hk_unip c 1 c
    simp [h_move, amplitudeSum_besselS_one_eq_ite, S.unipotentCovolume_pos.ne', sourceDim]
  · -- Otherwise there is no term: its translate `k` by the class representatives would be unipotent
    -- with the reduction `s⁻¹`.
    have h_empty (c : S.Classes) :
        IsEmpty ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c s⁻¹ c) := by
      refine ⟨fun ⟨γ, hγ, k, hk_red, hk⟩ ↦ ?_⟩
      have hk_unip : k.val ∈ (S.latticeMiddle (𝔸f E)).besselU :=
        S.mem_besselU_of_reduction_eq_one (j := j) hγ hk (by simp [hk_red, hs])
      exact h ⟨k⁻¹, inv_mem hk_unip, by simp [hk_red]⟩
    simp [amplitudeSum, tsum_empty]

omit ok [WeilData E] in
/-- Let `S` be filling data for a unitary group `G` over the CM field `E`, with level primes `p₀`,
`p₁`, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields
at the chosen places above them. Let `M = p₀ p₁`, and let `T` be a finite conjugation-stable set of
finite places off which `M⁻¹` is integral, so that `T` contains the places above `M`. Over the
product `LocProd T` of the completions at `T`, let `K` be the group of integral points of `G` and
`K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum (`IsFillingData`):
a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)` orthonormal vectors, for
the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus `F.levelUnit = M` and local character
`ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The function
`χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `χ_M` at the component of `l` at `T` is
`ψ_U` at the reduction of `l`, where `ψ_U = S.reducedChar` is the character `u ↦ ψ_f(-σ(u) / (M ϖ))`
of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended by `0`. -/
lemma extendedBesselChar_toPlaces_eq_reducedChar {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    extendedBesselChar F.levelUnit (S.toPlaces T l) = S.reducedChar (S.reduction l) := by
  rw [reducedChar]
  split_ifs with h
  · obtain ⟨hk_unip, hk_red⟩ :
        h.choose.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction h.choose = S.reduction l :=
      h.choose_spec
    have h_local : S.toPlaces T h.choose ∈ (S.latticeMiddle (LocProd T)).besselU :=
      hk_unip.map_mem_agreeWithOneOn _
    have h_cong : (S.toPlaces T h.choose)⁻¹ * S.toPlaces T l ∈
        unitaryLevel hInt.integers F.levelUnit (S.latticeMiddle (LocProd T)).splitGram :=
      (hF.reduction_eq_iff _ l).mp hk_red
    rw [extendedBesselChar_eq h_local h_cong,
      hF.psi_simpleRootSum_eq_unipotentChar (mem_latticeStabilizer_iff.mp h.choose.prop).1]
  · -- If `l ∈ u K(M)` at `T` with `u` unipotent, lift `u` to an integral unipotent element.
    by_contra h_ne
    obtain ⟨u, hu, hul⟩ : ∃ u ∈ (S.latticeMiddle (LocProd T)).besselU,
        u⁻¹ * S.toPlaces T l ∈ unitaryLevel hInt.integers F.levelUnit
          (S.latticeMiddle (LocProd T)).splitGram :=
      exists_besselU_of_extendedBesselChar_ne_zero h_ne
    obtain ⟨k, rfl, hk_off, hk_unip, -⟩ := S.exists_isIntegralOff_toPlaces_eq u
    have hk_int : k ∈ S.latticeStabilizer := by
      refine mem_latticeStabilizer_iff.mpr ⟨hk_off, ?_⟩
      -- `k = l (k⁻¹ l)⁻¹`, and both factors are integral at `T`.
      simpa using
        div_mem (mem_latticeStabilizer_iff.mp l.prop).2 (unitaryLevel_le_unitaryLevel_one hul)
    exact h ⟨⟨k, hk_int⟩, hk_unip hu, (hF.reduction_eq_iff ⟨k, hk_int⟩ l).mpr hul⟩

omit [WeilData E] in
/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, and let
`Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the chosen
places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a finite
conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the places
above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of integral
points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a filling datum
(`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and `k - (6ϱ + 13)`
orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with modulus
`F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the different. The
function `χ_M = extendedBesselChar F.levelUnit` is `ψ(σ(u) / M)` on `u K(M)` for `u` in the block
unitriangular group `𝖴 = besselU`, with `σ(u)` the sum of the entries at the simple roots, and `0`
off `𝖴 K(M)`. Then for `l` in the stabilizer of the lattice, `∫_K χ_M(y l y⁻¹) dy` for the measure
`dy = F.groupMeasure` is `vol(K)` times the value at the reduction of `l` of `S.reducedCharMean`,
the mean of `ψ_U` over conjugates. Here `ψ_U = S.reducedChar` is the character
`u ↦ ψ_f(-σ(u) / (M ϖ))` of the integral points of `𝖴`, read on their reductions in `Ḡ` and extended
by `0`. -/
lemma integral_extendedBesselChar_conj_eq {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) (l : S.latticeStabilizer) :
    ∫ y : (S.latticeMiddle (LocProd T)).G
        in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
        extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹) ∂F.groupMeasure =
      F.groupMeasure.real (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) •
        S.reducedCharMean (S.reduction l) := by
  -- Translate `y` by a lift `σ s` of each `s` in `S.ResidueGL` and sum; the integrand becomes
  -- constant.
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let φ (y : (S.latticeMiddle (LocProd T)).G) : ℂ :=
    extendedBesselChar F.levelUnit (y * S.toPlaces T l * y⁻¹)
  choose σ hσ using ok.reduction_surjective
  have h_translate (g : S.ResidueGL) :
      ∫ y in K, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure = ∫ y in K, φ y ∂F.groupMeasure := by
    have h_mem : S.toPlaces T (σ g) ∈ K := (mem_latticeStabilizer_iff.mp (σ g).prop).2
    rw [← (measurePreserving_mul_left F.groupMeasure _).setIntegral_image_emb
      (measurableEmbedding_mulLeft _)]
    simp [Set.preimage, mul_mem_cancel_left, h_mem]
  have h_const (y : (S.latticeMiddle (LocProd T)).G) (hy : y ∈ K) :
      ∑ g : S.ResidueGL, φ (S.toPlaces T (σ g) * y) =
        Fintype.card S.ResidueGL * S.reducedCharMean (S.reduction l) := by
    obtain ⟨k, rfl, hk_off, -⟩ := S.exists_isIntegralOff_toPlaces_eq y
    lift k to S.latticeStabilizer using mem_latticeStabilizer_iff.2 ⟨hk_off, hy⟩
    rw [← S.reducedCharMean_conj (S.reduction k), reducedCharMean, Fintype.card_mul_expect]
    refine sum_congr rfl fun g _ ↦ ?_
    -- The integrand is `extendedBesselChar F.levelUnit` at the integral element
    -- `(σ g k) l (σ g k)⁻¹`.
    simpa [φ, hσ, mul_assoc] using
      S.extendedBesselChar_toPlaces_eq_reducedChar hF (σ g * k * l * (σ g * k)⁻¹)
  refine mul_left_cancel₀ (a := (Fintype.card S.ResidueGL : ℂ)) (by simp) ?_
  calc Fintype.card S.ResidueGL * ∫ y in K, φ y ∂F.groupMeasure
      = ∑ g : S.ResidueGL, ∫ y in K, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure := by
        simp only [h_translate, sum_const, card_univ, nsmul_eq_mul]
    _ = ∫ y in K, ∑ g : S.ResidueGL, φ (S.toPlaces T (σ g) * y) ∂F.groupMeasure :=
        (integral_finsetSum _ fun g _ ↦
          ContinuousOn.integrableOn_compact unitaryLevel_open_compact.2 (by fun_prop)).symm
    _ = Fintype.card S.ResidueGL * F.groupMeasure.real K • S.reducedCharMean (S.reduction l) := by
        rw [setIntegral_congr_fun measurableSet_unitaryLevel h_const, setIntegral_const,
          mul_smul_comm]

/-- Let `S` be admissible filling data for a unitary group `G` over the CM field `E`, which carries
Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue
fields at the chosen places above the two level primes `p₀`, `p₁`. Let `M = p₀ p₁`, and let `T` be a
finite conjugation-stable set of finite places off which `M⁻¹` is integral, so that `T` contains the
places above `M`. Over the product `LocProd T` of the completions at `T`, let `K` be the group of
integral points of `G` and `K(M)` its principal congruence subgroup of level `M`. Let `F` be a
filling datum (`IsFillingData`): a large lattice datum with `3ϱ + 6` hyperbolic pairs and
`k - (6ϱ + 13)` orthonormal vectors, for the ranks `ϱ = 𝔰.ϱ` and `k = 𝔰.k` of the shape, with
modulus `F.levelUnit = M` and local character `ψ(x) = ψ_f(-x / ϖ)`, where `ϖ` generates the
different. The function `χ_M = extendedBesselChar F.levelUnit` is `ψ(τ(u) / M)` on `u K(M)` for `u`
in the block unitriangular group `𝖴 = besselU`, with `τ(u)` the sum of the entries at the simple
roots, and `0` off `𝖴 K(M)`. Suppose that `T` consists of chosen places and their conjugates, and
put `a z = ∫_K χ_M(y z y⁻¹) dy` for the measure `dy = F.groupMeasure`. For a finite family `σ` in
the stabilizer of the lattice whose members have different reductions in `Ḡ` we have
`∑ |a (σ s)|² ≤ 2 vol(K)²`, where `a` is evaluated at the component of `σ s` at `T`. -/
lemma sum_sq_norm_integral_extendedBesselChar_conjugate_le {T : Finset (FinPlace E)} [T.StarStable]
    [Fact (S.ideleM⁻¹.val ∈ integralOff T)] (hT : T ⊆ S.chosenPlacesAndConj)
    [hInt : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (hF : S.IsFillingData T F) {ι : Type*} [Fintype ι] {σ : ι → S.latticeStabilizer}
    (hσ : Function.Injective fun s : ι ↦ S.reduction (σ s)) :
    ∑ s : ι,
        ‖∫ y : (S.latticeMiddle (LocProd T)).G
            in unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram,
          extendedBesselChar F.levelUnit (y * S.toPlaces T (σ s) * y⁻¹) ∂F.groupMeasure‖ ^ 2 ≤
      2 * F.groupMeasure.real
        (unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram) ^ 2 := by
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  let a (z : (S.latticeMiddle (LocProd T)).G) : ℂ := ∫ y in K,
    extendedBesselChar F.levelUnit (y * z * y⁻¹) ∂F.groupMeasure
  -- `a` is constant on the cosets `C s = σ(s) K(M)`: `K` normalises `K(M)`, and `χ_M` is right
  -- invariant under `K(M)`.
  let C (s : ι) : Set (U (S.latticeMiddle (LocProd T)).splitGram) :=
    ((S.toPlaces T (σ s))⁻¹ * ·) ⁻¹' F.congruenceSubgroup
  have hC_meas (s : ι) : MeasurableSet (C s) := measurable_const_mul _ measurableSet_unitaryLevel
  have ha_const (s : ι) : ∀ z ∈ C s, a z = a (S.toPlaces T (σ s)) := fun z hz ↦
    setIntegral_congr_fun measurableSet_unitaryLevel fun y hy ↦ by
      simpa using extendedBesselChar_mul_of_mem_unitaryLevel (y := y * S.toPlaces T (σ s) * y⁻¹)
        (conj_mem_unitaryLevel hy hz)
  -- The cosets are disjoint, since the `σ s` have different reductions.
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun z hs ht ↦ hst <| hσ <| ?_
    simpa [← hF.reduction_eq_iff, eq_comm] using div_mem hs.out ht.out
  -- The integral of `|a|²` over these cosets is at most `massIntegral K = ∫ |a|²`; bound this by
  -- `IsLargeLatticeData.massIntegral_le_main_add_error` with `Q = 2`, and by
  -- `2⁻¹ ^ n ≤ groupMeasure(K)`.
  have h_lintegral :
      (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup ≤
        2 * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
    have h_coset (s : ι) : ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure =
        ‖a (S.toPlaces T (σ s))‖ₑ ^ 2 * F.groupMeasure F.congruenceSubgroup := by
      rw [setLIntegral_congr_fun (hC_meas s) fun z hz ↦ by rw [ha_const s z hz]]
      simp [C, Set.univ_inter]
    have h_rank : 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
      obtain ⟨h_pow_four, h_pow_six, h_pow_seven⟩ := S.pow_chain
      have h_n_le : 𝔰.n ≤ 𝔰.n ^ 6 := Nat.le_self_pow (n := 6) (by norm_num) 𝔰.n
      have h_two : 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4 :=
        Nat.mul_le_mul_right (𝔰.n ^ 4) (by norm_num)
      omega
    calc (∑ s : ι, ‖a (S.toPlaces T (σ s))‖ₑ ^ 2) * F.groupMeasure F.congruenceSubgroup
        = ∑' s : ι, ∫⁻ z in C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := by
          simp only [h_coset, sum_mul, tsum_fintype]
      _ = ∫⁻ z in ⋃ s, C s, ‖a z‖ₑ ^ 2 ∂F.groupMeasure := (lintegral_iUnion hC_meas hC_disj _).symm
      _ ≤ F.massIntegral K := setLIntegral_le_lintegral ..
      _ ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure K + 2⁻¹ ^ 𝔰.n) :=
          hF.massIntegral_le_main_add_error ⟨_, unitaryLevel_le_unitaryLevel_one, le_rfl⟩ le_rfl
            IsLargeLatticeData.modulus_le_half h_rank
      _ ≤ 2 * F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup := by
          grw [hF.inv_two_pow_le_groupMeasure (volume_integers_diff_intUnits_le hT)]
          exact le_of_eq (by ring)
  -- Pass to real numbers and cancel `groupMeasure(K(M)) > 0`.
  have h_pos : 0 < F.groupMeasure.real F.congruenceSubgroup :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := F.levelUnit)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  refine le_of_mul_le_mul_right ?_ h_pos
  simpa [toReal_sum, Measure.real] using
    toReal_mono (by simp [mul_eq_top, K, hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one])
      h_lintegral

omit ok [WeilData E] in
/-- Let `S` be filling data over the CM field `E`, with level primes `p₀`, `p₁` and, for each `p_i`,
a chosen set `S.chosenPlaces i` of places of norm `p_i`, such that the chosen places and their
conjugates have product `M = p₀ p₁`. If a finite set `T` of finite places contains all of these,
then the inverse of the finite idele `S.ideleM` of `M` is integral off `T`. -/
lemma inv_ideleM_mem_integralOff {T : Finset (FinPlace E)}
    (hT_mem : ∀ (i : Fin 2) (w : S.chosenPlaces i), w.val ∈ T ∧ star w.val ∈ T) :
    S.ideleM⁻¹.val ∈ integralOff T := by
  -- `M` divides the idempotent of the places off `T`, as it vanishes at the places of `T`.
  let r : Ô E := ⟨idem (↑T : Set (FinPlace E))ᶜ, idem_mem_Ô _⟩
  have h_vanish (i : Fin 2) (w : S.chosenPlaces i) :
      reduceAt w.val r = 0 ∧ reduceAt w.val (star r) = 0 := by
    grind [reduceAt_idem, star_idem, coe_star_Ô]
  have h_idem : S.ideleM⁻¹ • idem Tᶜ ∈ Ô E := by
    refine (S.inv_ideleM_smul_mem_iff r).2 ?_
    rintro ⟨⟨i, w⟩, _ | _⟩
    · rw [reduceAboveM_false, (h_vanish i w).1]
    · rw [reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply, (h_vanish i w).2]
  exact (mem_integralOff T).2 (idem_mul_mem_Ô.1 (by rwa [mul_comm]))

omit ok in
/-- **The induced character.** Let `S` be admissible filling data for a unitary group `G` over the
CM field `E`, which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general
linear groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`.
Let `ψ_U = S.reducedChar` be the additive character (`unipotentChar`) of the integral block
unitriangular elements of `G`, read on their reductions in `Ḡ` and extended by `0`, and let
`ψ_U^♮(s) = S.reducedCharMean s` be its mean over the conjugates of `s`. Then `∑ |ψ_U^♮(s)|² ≤ 2`,
the sum being over all `s` in `Ḡ`. -/
theorem sum_norm_reducedCharMean_sq_le [ok : S.IsAdmissible] :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖ ^ 2 ≤ 2 := by
  -- Work at the set `T` of the chosen places and their conjugates, with a lift `σ s` of each `s`.
  choose σ hσ using ok.reduction_surjective
  let T : Finset (FinPlace E) := S.chosenPlacesAndConj
  have : T.StarStable := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨i, s, hs, rfl | rfl⟩ := mem_chosenPlacesAndConj.1 hw
    · exact mem_chosenPlacesAndConj.2 ⟨i, w, hs, .inr rfl⟩
    · exact mem_chosenPlacesAndConj.2 ⟨i, s, hs, .inl (star_star s)⟩
  have hT_mem (i : Fin 2) (w : S.chosenPlaces i) : w.val ∈ T ∧ star w.val ∈ T :=
    ⟨mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inl rfl⟩,
      mem_chosenPlacesAndConj.2 ⟨i, w, w.prop, .inr rfl⟩⟩
  have : Fact (S.ideleM⁻¹.val ∈ integralOff T) := ⟨S.inv_ideleM_mem_integralOff hT_mem⟩
  -- The product of the completions at `T` has a large lattice datum `F` of modulus `M`.
  obtain ⟨hInt, F, hF⟩ := S.exists_isFillingData T
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel hInt.integers 1 (S.latticeMiddle (LocProd T)).splitGram
  have hK_pos : 0 < F.groupMeasure.real K :=
    toReal_pos ((unitaryLevel_open_compact.1 (g := 1)).measure_ne_zero _ (by simp))
      (hF.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  -- The integrals in `sum_sq_norm_integral_extendedBesselChar_conjugate_le` are the measure of `K`
  -- times `ψ_U^♮(s)`.
  have h_sq : F.groupMeasure.real K ^ 2 * ∑ s, ‖S.reducedCharMean s‖ ^ 2 ≤
      F.groupMeasure.real K ^ 2 * 2 := by
    have h_inj : Function.Injective fun s : S.ResidueGL ↦ S.reduction (σ s) := fun s t hst ↦ by
      simpa [hσ] using hst
    simpa only [S.integral_extendedBesselChar_conj_eq hF, hσ,
      norm_smul_of_nonneg measureReal_nonneg, mul_pow,
      ← mul_sum, mul_comm (2 : ℝ)] using S.sum_sq_norm_integral_extendedBesselChar_conjugate_le
        (T := T) subset_rfl hF h_inj
  exact le_of_mul_le_mul_left h_sq (pow_pos hK_pos 2)

attribute [local instance low] Fintype.ofFinite in
/-- **The trace.** Let `S` be admissible filling data for a unitary group `G` over the CM field `E`,
which carries Weil data, and let `Ḡ = S.ResidueGL` be the product of the general linear groups over
the residue fields at the chosen places above the two level primes `p₀`, `p₁`. Let
`r_ψ(s) = S.besselTranslate s` be the operator on the source `ℂ^(classes × Bessel coordinates)`
whose blocks are the complex conjugates of the normalised amplitude sums of the rational elements of
the Bessel subgroup `besselS`. Let `x` be a central idempotent of the group algebra of the factor of
`Ḡ` above `p_i`, made of matrices indexed by the basis `𝔰.BesselIndex` of the hermitian space, with
`Re x(1) ≤ b⁻⁸ / 2`. Then the trace of `r_ψ(x) = ∑ x(s) r_ψ(s)` has real part at most `b⁻⁴ D_X`. -/
lemma re_sum_coeff_mul_trace_besselTranslate_le {i : Fin 2}
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    (∑ s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val), x.coeff s *
        LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
          (S.besselTranslate (mulSingle i s))).re ≤
      (S.b ^ 4)⁻¹ * S.sourceDim := by
  -- The element `mulSingle i s` is `1` above the other prime, so the trace is `D_X ψ_U(s)`.
  have h_trace (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      LinearMap.trace ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))
        (S.besselTranslate (mulSingle i s)) = S.sourceDim * S.reducedChar (mulSingle i s) :=
    S.trace_besselTranslate_eq_mul_reducedChar (j := i + 1) (by simp)
  -- As `x` is a class function, `ψ_U` may be replaced by its mean over conjugates.
  have h_mean : ∑ s, x.coeff s * S.reducedChar (mulSingle i s) =
      ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s) := by
    have h_conj (g : S.ResidueGL) : ∑ s, x.coeff s * S.reducedChar (g * mulSingle i s * g⁻¹) =
        ∑ s, x.coeff s * S.reducedChar (mulSingle i s) := by
      refine Fintype.sum_equiv (MulAut.conj (g i)) _ _ fun s ↦ ?_
      have h_single : g * mulSingle i s * g⁻¹ = mulSingle i (g i * s * (g i)⁻¹) :=
        Function.eq_update_iff.2 (by simp +contextual)
      rw [h_single, EquivLike.coe_coe, MulAut.conj_apply, hx.2]
    simp only [reducedCharMean, mul_expect, ← expect_sum_comm, h_conj, Fintype.expect_const]
  have h_sq : ∑ s, ‖S.reducedCharMean (mulSingle i s)‖ ^ 2 ≤ 2 := by
    refine .trans ?_ S.sum_norm_reducedCharMean_sq_le
    rw [← sum_image (f := fun s ↦ ‖S.reducedCharMean s‖ ^ 2) (mulSingle_injective i).injOn]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  -- Cauchy–Schwarz, with `∑ |x s|² = Re x(1) ≤ b⁻⁸ / 2` and `∑ |ψ_U^♮|² ≤ 2`.
  have h_bound : ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ≤ (S.b ^ 4)⁻¹ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ ^ 2
        ≤ (∑ s, ‖x.coeff s‖ * ‖S.reducedCharMean (mulSingle i s)‖) ^ 2 := by
          grw [norm_sum_le, norm_mul_le]
      _ ≤ (S.b ^ 8)⁻¹ / 2 * 2 := by
          grw [sum_mul_sq_le_sq_mul_sq, sum_norm_sq_coeff_of_isCentralProj hx, hx_small, h_sq]
      _ = (S.b ^ 4)⁻¹ ^ 2 := by ring
  calc (∑ s, x.coeff s * LinearMap.trace ℂ _ (S.besselTranslate (mulSingle i s))).re
      = (S.sourceDim * ∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)).re := by
        simp only [← h_mean, h_trace, mul_left_comm (x.coeff _), mul_sum]
    _ ≤ S.sourceDim * ‖∑ s, x.coeff s * S.reducedCharMean (mulSingle i s)‖ := by
        grw [re_le_norm, norm_mul, norm_natCast]
    _ ≤ (S.b ^ 4)⁻¹ * S.sourceDim := by
        grw [h_bound, mul_comm]

end BesselTrace

/-! ## Good forms: one prime and both primes -/

section GoodForms

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
/-- **One prime.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `x` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, made of matrices indexed by the basis
`𝔰.BesselIndex` of the hermitian space, with `Re x(1) ≤ b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size
parameter of `S`. Then `‖x P‖² ≤ 2 b⁻⁴ D_X` in Hilbert–Schmidt norm, where `x` acts on `V` through
`ρ` and `D_X = S.sourceDim` is the dimension of the source. -/
lemma HasAmplitudeBlocks.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) (hx_small : (x.coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle
          (fun j : Fin 2 ↦ ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)) i)) x ∘ₗ
          P) ^ 2 ≤
      2 * (S.b ^ 4)⁻¹ * S.sourceDim := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  set e : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) x with he_def
  have he : e.IsSymmetricProjection :=
    hx.isSymmetricProjection (ρ := ρ.comp (.mulSingle _ i)) fun _ ↦ hρ _
  set P' : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := ∑ t, x.coeff t •
    (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t)) with hP'
  -- `‖x P‖² = tr (P* x P) = tr r_ψ(x) + tr P'_x`, with `r_ψ(x) = ∑ x(t) r_ψ(t)`, `P'_x = P'`.
  have h_trace : hilbertSchmidtNorm (e ∘ₗ P) ^ 2 =
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re +
        (LinearMap.trace ℂ _ P').re := by
    have h_proj : (e ∘ₗ P).adjoint ∘ₗ e ∘ₗ P = P.adjoint ∘ₗ e ∘ₗ P := by
      rw [LinearMap.adjoint_comp, he.isSymmetric.adjoint_eq, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc P e e, ← End.mul_eq_comp, he.isIdempotentElem.eq]
    have h_sum : P.adjoint ∘ₗ e ∘ₗ P =
        ∑ t, x.coeff t • (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P) := by
      ext1 v
      simp [he_def, asAlgebraHom_eq_sum]
    rw [← ofReal_re (_ ^ 2), hilbertSchmidtNorm_sq_eq_trace, h_proj, h_sum, ← add_re, hP']
    simp [mul_sub]
  have h_bessel :
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re ≤
        (S.b ^ 4)⁻¹ * S.sourceDim :=
    S.re_sum_coeff_mul_trace_besselTranslate_le hx hx_small
  -- `|tr P'_x| ≤ ‖1‖ ‖P'_x‖`
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ (S.b ^ 4)⁻¹ * S.sourceDim := by
    have h_inner : LinearMap.trace ℂ _ P' = ⟪hilbertSchmidtVector 1,
      hilbertSchmidtVector P'⟫_ℂ := by
      rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
    rw [h_inner]
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    suffices h_sq : (‖hilbertSchmidtVector
      (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))‖ *
        ‖hilbertSchmidtVector P'‖) ^ 2 ≤ ((S.b ^ 4)⁻¹ * S.sourceDim) ^ 2 from
      (abs_le_of_sq_le_sq' h_sq (by positivity)).2
    calc
      _ = S.sourceDim * hilbertSchmidtNorm P' ^ 2 := by
        rw [mul_pow, ← hilbertSchmidtNorm_one_sq_eq_sourceDim, hilbertSchmidtNorm,
          hilbertSchmidtNorm]
      _ ≤ S.sourceDim * (S.sourceDim / S.b ^ 12) := by
        grw [hP.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le hρ i hx]
      _ ≤ S.sourceDim * (S.sourceDim / S.b ^ 8) := by gcongr <;> linarith
      _ = ((S.b ^ 4)⁻¹ * S.sourceDim) ^ 2 := by ring
  linarith

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

omit ok [FiniteDimensional ℂ V] in
/-- The source has dimension `D_X = S.sourceDim`. -/
lemma finrank_source_eq_sourceDim :
    (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) : ℝ) = S.sourceDim := by
  simp [sourceDim]

/-- **Both primes.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`‖(1 - e₀) P‖² ≤ 4 b⁻⁴ D_X` in Hilbert–Schmidt norm, where `D_X = S.sourceDim` is the dimension of
the source. -/
theorem HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,
      y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      4 * (S.b ^ 4)⁻¹ * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ 2 * (S.b ^ 4)⁻¹ *
    S.sourceDim := by
    simpa [e] using hP.hilbertSchmidtNorm_asAlgebraHom_comp_sq_le hρ i (hg i).one_sub (hg_small i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ 4 * (S.b ^ 4)⁻¹ * S.sourceDim := by linarith [h_prime 0, h_prime 1]

/-- **Good forms.** Let `S` be admissible filling data (`Filling`, `IsAdmissible`) for a unitary
group `G` over the CM field `E`, which carries Weil data (a primitive `5040`-th root of unity and a
splitting character, see `WeilData`), and let `Ḡ = S.ResidueGL` be the product of the general linear
groups over the residue fields at the chosen places above the two level primes `p₀`, `p₁`. The
source is the Euclidean space with coordinates `(c, i)`, where `c` is a class (a double coset of the
definite unitary group `U(X₀)` for the level) and `i` is a coordinate of the Bessel function `W` at
the infinite places. Let `ρ` be a unitary representation of `Ḡ` on `V` and `P` a linear map from the
source to `V`. Suppose `HasAmplitudeBlocks`: the block `(c, c')` of `P_s = P* ρ(s) P` is the
conjugate of `A(c, s, c') / ν`, where `ν = S.unipotentCovolume > 0` and `A(c, s, c')` is the sum,
over the rational `γ` in `G` such that `h_c⁻¹ γ h_c'` is integral with reduction `s`, of an integral
of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs (`h_c` represents the class `c`). Let `g_i` be a central
idempotent (an idempotent whose coefficients form a class function; it is then self-adjoint) of the
group algebra of the factor of `Ḡ` above `p_i`, such that the coefficient of `1 - g_i` at `1` has
real part at most `b⁻⁸ / 2`, where `b = S.b ≥ 1000` is the size parameter of `S`. Let
`e₀ = piTensorElem g` be the tensor product `g₀ ⊗ g₁` in `ℂ[Ḡ]`, acting on `V` through `ρ`. Then
`e₀ P` is almost an isometry from below in mean square (`IsNearIsometry`) with error `5 b⁻⁴`:
`‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` in Hilbert–Schmidt norm for every subspace `U` of the source,
where `pr_U` is the orthogonal projection onto `U` and `D_X` is the dimension of the source. -/
theorem HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp [WeilData E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    (hg_small : ∀ i : Fin 2, ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) :
    IsNearIsometry (ρ.asAlgebraHom (piTensorElem g) ∘ₗ P) (5 * (S.b ^ 4)⁻¹) := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  -- `P` itself is almost an isometry, as `‖P* P - 1‖² ≤ b⁻¹² D_X`.
  have h_isom : IsNearIsometry P (S.b ^ 4)⁻¹ := by
    refine isNearIsometry_of_hilbertSchmidtNorm_le (by positivity)
      (hP.hilbertSchmidtNorm_sub_one_sq_le.trans ?_)
    rw [finrank_source_eq_sourceDim, inv_pow, ← pow_mul, ← div_eq_inv_mul]
    gcongr <;> linarith
  have h_bad : hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      4 * (S.b ^ 4)⁻¹ * finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := by
    rw [finrank_source_eq_sourceDim]
    exact hP.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le hρ hg hg_small
  have h_proj : (ρ.asAlgebraHom (piTensorElem g)).IsSymmetricProjection :=
    (IsCentralProj.piTensorElem hg).isSymmetricProjection hρ
  exact (h_isom.proj_comp h_proj h_bad).mono (le_of_eq (by ring))

end GoodForms

end New.Filling

end GrhPort1

-- Lib.Adelic.QuotientMeasure.MovingTheQuotient
section GrhPort2

/-!
# Moving a quotient from one variable to another

Let `Λ → R` be a homomorphism from a countable group to a subgroup `R` of a group `G`, and let `F`
on `R × G` be invariant under the diagonal action of `Λ`. The integral of `F` over
`Λ \ (R × G)` may be computed as an integral over `R × (Λ \ G)` or over `(Λ \ R) × G`
(`New.integral_cutoff_swap`).

Notions from other files:
* `New.orbitMeasure ν μ`: the measure `μ` weighted by a chosen cutoff; it computes integrals over
  the quotient.

## Relation to the literature

A consequence of a known result: the integral over a quotient does not depend on the cutoff. See
`Lib.Adelic.QuotientMeasure.Basic`.
-/

open MeasureTheory Measure

namespace New

/-- Let `ν` be an inversion invariant measure on a group `H`, `μ` an `H`-invariant measure on `X`
and `β` a cutoff, that is, a measurable weight with `∫_H β (h • x) dν = 1` for every `x`. A
measurable `H`-invariant function `f` is integrable for the quotient measure `orbitMeasure ν μ`
(the measure `μ` weighted by a chosen cutoff) if and only if `β • f` is integrable for `μ`. -/
lemma IsCutoff.integrable_orbitMeasure_iff {H X : Type*} [Group H] [MeasurableSpace H]
    [MeasurableInv H] [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
    {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {β : X → ENNReal} (hβ : IsCutoff ν β) {f : X → ℂ}
    (h_inv : ∀ (h : H) (x : X), f (h • x) = f x) (hf : Measurable f) :
    Integrable f (orbitMeasure ν μ) ↔ Integrable (fun x : X ↦ (β x).toReal • f x) μ := by
  have hβ_meas : Measurable β := hβ.1
  rw [(identDistrib_orbitMeasure hβ hf h_inv).integrable_iff,
    integrable_withDensity_iff_integrable_smul' hβ_meas hβ.ae_cutoff_lt_top]

/-- **Moving the quotient from one variable to the other.** Let `R` be a subgroup of `G`, with left
invariant measures `ν` and `μ`, and let `i` be a homomorphism from a countable group `Λ` to `R`.
Let the translates under `Λ` of the measurable weight `β` on `G` add up to one, so that `β μ` and
`β ν` compute integrals over `Λ \ G` and `Λ \ R`. If `F` on `R × G` is measurable, invariant under
the diagonal action of `Λ` and integrable over `(Λ \ R) × G`, then
`∫_{Λ \ G} ∫_R F = ∫_{Λ \ R} ∫_G F`. -/
theorem integral_cutoff_swap {G Λ : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Group Λ] [Countable Λ] {R : Subgroup G} [MeasurableMul R]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (ν : Measure R) [SFinite ν] [ν.IsMulLeftInvariant] (i : Λ →* R) {β : G → ENNReal}
    (hβ : Measurable β) (hβ_one : ∀ x : G, ∑' l : Λ, β (i l * x) = 1) {F : R × G → ℂ}
    (hF : Measurable F) (hF_inv : ∀ (l : Λ) (s : R) (x : G), F (i l * s, i l * x) = F (s, x))
    (h_int : Integrable (fun p : R × G ↦ (β p.1).toReal • F p) (ν.prod μ)) :
    ∫ x : G, (β x).toReal • ∫ s : R, F (s, x) ∂ν ∂μ =
      ∫ s : R, (β s).toReal • ∫ x : G, F (s, x) ∂μ ∂ν := by
  -- Both `β s` and `β x` are cutoffs for the diagonal action of `Λ` on `R × G`, and the integral of
  -- an invariant function does not depend on the cutoff.
  let : MeasurableSpace Λ := ⊤
  let : MulAction Λ (R × G) := .compHom (R × G) i
  have h_smul (l : Λ) (p : R × G) : l • p = (i l * p.1, i l * p.2) := rfl
  have : MeasurableSMul₂ Λ (R × G) :=
    ⟨measurable_from_prod_countable_right fun l ↦
      (measurable_fst.const_mul (i l)).prodMk (measurable_snd.const_mul (i l : G))⟩
  have h_pres (l : Λ) : MeasurePreserving (fun p : R × G ↦ l • p) (ν.prod μ) (ν.prod μ) :=
    (measurePreserving_mul_left ν (i l)).prod (measurePreserving_mul_left μ (i l : G))
  have : SMulInvariantMeasure Λ (R × G) (ν.prod μ) :=
    ⟨fun l T hT ↦ (h_pres l).measure_preimage hT.nullMeasurableSet⟩
  have : IsInvInvariant (count : Measure Λ) := ⟨(measurePreserving_count (Equiv.inv Λ)).map_eq⟩
  have h_fst : IsCutoff (count : Measure Λ) fun p : R × G ↦ β p.1 :=
    ⟨by fun_prop, fun p ↦ by simpa [lintegral_count, h_smul] using hβ_one p.1⟩
  have h_snd : IsCutoff (count : Measure Λ) fun p : R × G ↦ β p.2 :=
    ⟨by fun_prop, fun p ↦ by simpa [lintegral_count, h_smul] using hβ_one p.2⟩
  have h_inv (l : Λ) (p : R × G) : F (l • p) = F p := hF_inv l p.1 p.2
  have h_int_snd : Integrable (fun p : R × G ↦ (β p.2).toReal • F p) (ν.prod μ) := by
    rwa [← h_snd.integrable_orbitMeasure_iff h_inv hF, h_fst.integrable_orbitMeasure_iff h_inv hF]
  calc ∫ x : G, (β x).toReal • ∫ s : R, F (s, x) ∂ν ∂μ
      = ∫ p : R × G, (β p.2).toReal • F p ∂ν.prod μ := by
        simp only [integral_prod_symm _ h_int_snd, integral_smul]
    _ = ∫ p : R × G, (β p.1).toReal • F p ∂ν.prod μ := by
        rw [← h_snd.integral_orbitMeasure h_inv hF, h_fst.integral_orbitMeasure h_inv hF]
    _ = ∫ s : R, (β s).toReal • ∫ x : G, F (s, x) ∂μ ∂ν := by
        simp only [integral_prod _ h_int, integral_smul]

/-- If `a` is integrable on a subgroup `R` of `G` and `e` is integrable on `G` for a left invariant
measure, then `(s, x) ↦ a s * e (g * s⁻¹ * x)` is integrable on `R × G`. -/
lemma integrable_mul_comp_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {ν : Measure R} [SFinite ν] {a : R → ℂ} (ha : Integrable a ν) {e : G → ℂ}
    (he : Integrable e μ) (g : G) :
    Integrable (fun p : R × G ↦ a p.1 * e (g * (p.1 : G)⁻¹ * p.2)) (ν.prod μ) := by
  -- The shear `(s, x) ↦ (s, g * s⁻¹ * x)` preserves the product measure.
  have h_shear : MeasurePreserving (fun p : R × G ↦ (p.1, g * (p.1 : G)⁻¹ * p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun (s : R) (x : G) ↦ g * (s : G)⁻¹ * x)
      (by fun_prop) (.of_forall fun s ↦ map_mul_left_eq_self μ (g * (s : G)⁻¹))
  exact h_shear.integrable_comp_of_integrable (ha.mul_prod he)

end New

end GrhPort2

-- Lib.Weil.Periods.BesselIntegral
section GrhPort3

/-!
# Integrals over the Bessel subgroup and the orbits surviving unipotent twists

A hermitian space `V` is graded by `Y`, which presents it as `X` plus a string of `s` vectors, and
`B` is its Bessel (Fourier–Jacobi) subgroup. For a second space `V'` graded by `Y'` with a string of
length `s - 1`, the file determines which terms of a Fourier expansion over rational maps
`w : V → V'` survive the unipotent twists. Each such `w` can be moved to a map of type
`New.Grading.AgreesWithStringMap`, and if that map also survives with degrees `Y'.gradeOf`, then
that map minus `Y.stringMap Y'` has degree `≥ 0`.

## Main definitions and results

* `New.Grading.isCocompact_ratBessel`: the adelic group `B` is compact modulo its rational points.
* `New.Grading.besselMeasure`: the measure that integrates over `B` modulo its rational points.
* `New.Grading.integral_besselMeasure_eq_of_mean`: such an integral is a fixed multiple of an
  integral over `U(X)` modulo its rational points, after averaging over the row of the unipotent
  part.
* `New.Grading.Survives`: no unipotent twist kills the term at `w`.
* `New.Grading.exists_agreesWithStringMap`: a rational `w` that is not killed can be moved by a
  rational unitary element of `V'` to a map of type `New.Grading.AgreesWithStringMap`;
  `New.Grading.agreesWithStringMap_mul_iff`: that element is unique up to `Y'.besselGroup`.
* `New.Grading.hasDegreeGe_of_survives`: a map of type `New.Grading.AgreesWithStringMap` is killed
  unless `w - Y.stringMap Y'` has degree `≥ 0`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.eichlerMap`: `eichlerMap J x u ς` is v ↦ v + h(u, v)x − h(x, v)(u + ςx), h the form of J.
* `New.Space.homBicharacter`: the phase `ψ ((j / 2) tr (y† x))` of two adelic maps `x`, `y`.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## The Bessel subgroup, Eichler maps and integrals over [B]

`Y : New.Grading V N X s` presents the hermitian space `V` as `X` plus a string of `s` vectors, with
Gram matrix `gradedGram` built from a nonzero scalar `N : E`, graded by `New.Grading.gradeOf` (0 on
`X`, `s - 1 - 2 i` on the string). `New.Grading.unipotent` is the unipotent group that raises
grades, `New.Grading.inclX` embeds `U(X)`, and `New.Grading.besselGroup` is the Bessel
(Fourier–Jacobi) subgroup `B` that contains both. `Y.genericConst` is a nonzero scalar of `E`
carried by `Y`; with `c` for this scalar, the factors of `Y.shift` are `c`, `-N c` and `-N c²`.

`G E ε` is the adelic group containing the isometries of `V`; `U(X)` is `G E (1 : X → ℤˣ)`, the
group of the definite space `stdSpace E X`. `New.Space.ratCoordMatrix` is the matrix `x g x⁻¹` of
`g` in rational coordinates.

`Subgroup.quotMeasure` is the measure that integrates invariant functions over the quotient by a
subgroup (Haar measure times a cutoff). `New.IsContPeriodic` says that a function is continuous and
periodic under a subgroup of translations, and `New.quotMean` is its mean over the quotient.
-/

namespace New.Grading

open Space Matrix MeasureTheory Measure Subgroup Fintype

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- A matrix over `E` can be defined by downward recursion on a level `w : ι → ℤ`. Let `n - 1`
strictly lower the level (its entry `(i, l)` vanishes unless `w i < w l`), and let `q : 𝔸 E → E`
be any map. Then some `Z` is the identity on and below the diagonal blocks of `w`, and each entry
of `Z` above them is `q` of the same entry of `(n - 1) * Z`. -/
private lemma exists_matrix_eq_ite_of_sub_one_lowers (w : ι → ℤ) (q : 𝔸 E → E)
    {n : Matrix ι ι (𝔸 E)} (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ Z : Matrix ι ι E, ∀ i k : ι,
      Z i k = if w k ≤ w i then (1 : Matrix ι ι E) i k else q (((n - 1) * Z.map toAdele) i k) := by
  -- Row `i` of `Z` is computed from the rows `l` with `w i < w l`. This relation is well founded
  -- as `ι` is finite: use the preorder pulled back along `w`.
  have wf : WellFounded (fun l i : ι ↦ w i < w l) := by
    let := Preorder.lift w
    exact wellFounded_gt
  let step (k i : ι) (Z : ∀ l : ι, w i < w l → E) : E :=
    if w k ≤ w i then (1 : Matrix ι ι E) i k
    else q (∑ l : ι, (n - 1) i l * if h : w i < w l then toAdele (Z l h) else 0)
  let Z : Matrix ι ι E := fun i k ↦ wf.fix (step k) i
  refine ⟨Z, fun i k ↦ ?_⟩
  -- Only the rows `l` with `w i < w l` enter the sum, since `(n - 1) i l = 0` for the others.
  have h_sum : (∑ l : ι, (n - 1) i l * if h : w i < w l then toAdele (Z l k) else 0) =
      ((n - 1) * Z.map toAdele) i k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : w i < w l
    · rw [dite_eq_left h, Matrix.map_apply]
    · rw [dite_eq_right h, hn i l h, zero_mul, zero_mul]
  rw [← h_sum]
  exact wf.fix_eq (step k) i

/-- A rational unitriangular matrix moves `n` to bounded entries. Let `q a` be a rational shift of
each adele `a` into `A` (`toAdele (q a) + a ∈ A`), and let `n - 1` strictly lower the level `w`.
Then some rational `r`, unitriangular for `w`, makes every entry of `n * r` equal to `0`, `1` or an
element of `A`. -/
private lemma exists_unitriangular_mul_map_mem_matrix (w : ι → ℤ) {A : Set (𝔸 E)} {q : 𝔸 E → E}
    (hq : ∀ a : 𝔸 E, toAdele (q a) + a ∈ A) (n : Matrix ι ι (𝔸 E))
    (hn : ∀ i l : ι, ¬w i < w l → (n - 1) i l = 0) :
    ∃ r ∈ unitriangular w E,
      n * (r : Matrix ι ι E).map toAdele ∈ (insert 0 (insert 1 A)).matrix := by
  -- `Z` is the identity on and below the diagonal blocks, and above them each entry of `Z` is the
  -- rational shift of the entry of `(n - 1) * Z`; so `n * Z = Z + (n - 1) * Z` has entries in `A`
  -- above the diagonal blocks, and those of `1` on and below them.
  obtain ⟨Z, hZ⟩ := exists_matrix_eq_ite_of_sub_one_lowers w q hn
  have Z_tri (i k : ι) (h : w k ≤ w i) : Z i k = (1 : Matrix ι ι E) i k :=
    (hZ i k).trans (ite_eq_left h)
  have Z_det : IsUnit Z.det := by
    rw [det_eq_one_of_unitriangular Z_tri]
    exact isUnit_one
  obtain ⟨r, rfl⟩ : IsUnit Z := (isUnit_iff_isUnit_det Z).mpr Z_det
  refine ⟨r, mem_agreeWithOneOn.mpr Z_tri, fun i k ↦ ?_⟩
  have h_entry_eq : (n * (r : Matrix ι ι E).map toAdele) i k =
      toAdele ((r : Matrix ι ι E) i k) + ((n - 1) * (r : Matrix ι ι E).map toAdele) i k := by
    simp [sub_mul]
  rw [h_entry_eq, hZ i k]
  split_ifs with h
  · -- On and below the diagonal blocks `(n - 1) * r` vanishes, and `n * r` has the entries of `1`.
    have h_sub_one_mul_eq_zero : ((n - 1) * (r : Matrix ι ι E).map toAdele) i k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : w i < w l
      · have hlk : l ≠ k := by grind
        rw [Matrix.map_apply, Z_tri l k (h.trans hl.le), one_apply_ne hlk, map_zero, mul_zero]
      · rw [hn i l hl, zero_mul]
    simp [h_sub_one_mul_eq_zero, apply_ite, Matrix.one_apply]
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hq _))

open scoped Pointwise in
/-- The rational points are cocompact in the adelic Bessel subgroup B of Y: there is a compact C ⊆ B
such that every g ∈ B has a rational γ ∈ B with γg ∈ C. -/
lemma isCocompact_ratBessel : (Y.ratBessel.subgroupOf Y.besselGroup).IsCocompact := by
  -- Reduce first the image of `g` in `U(X)`, which is compact modulo rational points, and then the
  -- unipotent part, whose entries are moved into a compact set by a rational unitriangular matrix.
  -- Adding the rational `q a` moves an adele `a` into the compact set `A`.
  obtain ⟨A, hA, adele_cover⟩ : ∃ A : Set (𝔸 E), IsCompact A ∧
      ∀ a : 𝔸 E, ∃ γ ∈ ratAdeles E, γ + a ∈ A :=
    IsCovolOneLattice.exists_compact_cover (ratAdeles E)
  have rational_shift (a : 𝔸 E) : ∃ x : E, toAdele x + a ∈ A := by
    obtain ⟨γ, γ_rat, γ_mem⟩ := adele_cover a
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp γ_rat
    exact ⟨x, γ_mem⟩
  choose q hq using rational_shift
  -- `U(X)` is definite: the rational point `δ a` moves `a` into the compact set `D`.
  obtain ⟨D, hD, definite_cover⟩ : ∃ D : Set (G E (1 : X → ℤˣ)), IsCompact D ∧
      ∀ a : G E (1 : X → ℤˣ), ∃ γ ∈ (stdSpace E X).Γ, γ * a ∈ D :=
    (stdSpace E X).isCocompact_of_definite
  choose δ hδ δ_mem using definite_cover
  -- The unipotent part raises grades, so it strictly lowers the level `w = -grade`.
  let w (i : ι) : ℤ := -Y.gradeOf i
  -- If `m⁻¹` in rational coordinates times a rational unitriangular matrix has entries in
  -- `A ∪ {0, 1}`, a rational unitriangular isometry `β` moves `m` into the compact set `K`.
  obtain ⟨K, hK, exists_unitriangular_mul_mem_K⟩ : ∃ K : Set (G E ε), IsCompact K ∧
      ∀ (m : G E ε) (r : unitriangular w E),
        V.ratCoordMatrix m⁻¹ * ((r : GL ι E) : Matrix ι ι E).map toAdele ∈
          (insert 0 (insert 1 A)).matrix →
        ∃ β : U V.J, V.ratEmbed β * m ∈ K ∧ (β : GL ι E) ∈ unitriangular w E :=
    V.exists_isCompact_of_bounded_frame ((hA.insert 1).insert 0).matrix (unitriangular w E)
  -- `p` is the projection to `U(X)`: `r * (Y.inclX (p r))⁻¹` is unipotent and `p ∘ Y.inclX = id`.
  obtain ⟨p, -, p_unipotent, p_section, -⟩ := Y.exists_besselGroup_proj
  refine ⟨Subtype.val ⁻¹' (K * Y.inclX '' D),
    (hK.mul (hD.image_of_continuous Y.inclX)).preimage_val,
    fun g ↦ ?_⟩
  -- The rational point `γ` moves the `U(X)` part of `g` into `D`, and a rational unitriangular
  -- `β` moves the unipotent part `m` of `γ * g` into `K`.
  let γ : Y.besselGroup := ⟨Y.inclX (δ (p g)), Y.inclX_mem_besselGroup (δ (p g))⟩
  have γ_rat : (γ : G E ε) ∈ Y.ratBessel := Y.inclX_mem_ratBessel (hδ (p g))
  let m : G E ε := ↑(γ * g) * (Y.inclX (p (γ * g)))⁻¹
  have m_unipotent : m ∈ Y.unipotent := p_unipotent (γ * g)
  have m_inv_raises : ∀ i l : ι, ¬w i < w l → (V.ratCoordMatrix m⁻¹ - 1) i l = 0 := by
    intro i l h_not_lt
    have h_grade : Y.gradeOf i < Y.gradeOf l + 1 := by lia
    exact Y.mem_unipotent.mp (inv_mem m_unipotent) i l h_grade
  obtain ⟨r, hr, r_mem⟩ := exists_unitriangular_mul_map_mem_matrix w hq _ m_inv_raises
  obtain ⟨β, β_mem, β_uni⟩ := exists_unitriangular_mul_mem_K m ⟨r, hr⟩ r_mem
  -- `β` agrees with `1` wherever the grade does not rise, so it lies in the Bessel group.
  have β_bessel : V.ratEmbed β ∈ Y.besselGroup := by
    have h_matrix :
        V.ratCoordMatrix (V.ratEmbed β) = ((β : GL ι E) : Matrix ι ι E).map toAdele := by
      simp [ratEmbed, U.map, ratCoordMatrix]
    rw [mem_besselGroup_iff]
    intro i k h_grade_le _
    have β_ik : ((β : GL ι E) : Matrix ι ι E) i k = (1 : Matrix ι ι E) i k :=
      mem_agreeWithOneOn.mp β_uni i k (neg_le_neg h_grade_le)
    rw [h_matrix, Matrix.map_apply, β_ik]
    simp [Matrix.one_apply, apply_ite]
  have β_rat : V.ratEmbed β ∈ Y.ratBessel := Subgroup.mem_inf.mpr ⟨⟨β, rfl⟩, β_bessel⟩
  let βB : Y.besselGroup := ⟨V.ratEmbed β, β_bessel⟩
  have βγ_rat : βB * γ ∈ Y.ratBessel.subgroupOf Y.besselGroup :=
    Subgroup.mem_subgroupOf.mpr (Y.ratBessel.mul_mem β_rat γ_rat)
  -- `β * γ * g` is the moved unipotent part `β * m` times `Y.inclX (δ (p g) * p g)`.
  have h_factor : ((βB * γ * g : Y.besselGroup) : G E ε) =
      V.ratEmbed β * m * Y.inclX (δ (p g) * p g) := by
    simp [βB, m, γ, p_section, mul_assoc]
  refine ⟨βB * γ, βγ_rat, ?_⟩
  rw [Set.mem_preimage, h_factor]
  exact Set.mul_mem_mul β_mem (Set.mem_image_of_mem Y.inclX (δ_mem (p g)))

/-- Let `J` be the Gram matrix of `V` mapped to the adeles, and `h(v, w) = vᴴ J w` its form. Let
`x` be supported in grades above `max 0 k` (hypothesis `hx`) and `y` in grade `-k` (hypothesis
`hy`). Then the Eichler map of `x`, `y` and `h(y, y) / 2` is the matrix, in rational coordinates,
of an element of the unipotent group `Y.unipotent`. -/
lemma exists_ratCoordMatrix_eq_eichlerMap (x y : ι → 𝔸 E) (k : ℤ)
    (hx : ∀ p : ι, Y.gradeOf p ≤ 0 ⊔ k → x p = 0)
    (hy : ∀ q : ι, Y.gradeOf q ≠ -k → y q = 0) :
    let J : Matrix ι ι (𝔸 E) := V.J.map toAdele
    ∃ u ∈ Y.unipotent, V.ratCoordMatrix u = eichlerMap J x y (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) := by
  intro J
  have herm : Jᴴ = J := V.isHermitian_J.map _ fun a ↦ (star_toAdele a).symm
  -- `J` pairs the grades `a` and `-a`: entry `a` of `z* J` is `z̄` at the dual index `σ a`, of
  -- grade `-grade a`, times an entry of the Gram matrix.
  have h_vecMul (z : ι → 𝔸 E) (a : ι) : (star z ᵥ* J) a =
      star z (Y.stringReversal a) * gradedGram Y.indexEquiv N (Y.stringReversal a) a :=
    Y.vecMul_J_apply (star z) a
  -- A vector `z` that vanishes at the duals of the grades above `max 0 k` (where `x` lives) is
  -- orthogonal to `x`. This applies to `x` itself, of positive grades, and to `y`, of grade `-k`.
  have orth_x (z : ι → 𝔸 E) (hz : ∀ a : ι, ¬Y.gradeOf a ≤ 0 ⊔ k → z (Y.stringReversal a) = 0) :
      star z ⬝ᵥ J *ᵥ x = 0 := by
    rw [dotProduct_mulVec, dotProduct]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : Y.gradeOf a ≤ 0 ⊔ k
    · rw [hx a ha, mul_zero]
    · rw [h_vecMul, Pi.star_apply, hz a ha, star_zero, zero_mul, zero_mul]
  have h_iso : star x ⬝ᵥ J *ᵥ x = 0 := orth_x x fun a ha ↦ hx _ (by grind [gradeOf_stringReversal])
  have h_orth : star y ⬝ᵥ J *ᵥ x = 0 := orth_x y fun a ha ↦ hy _ (by grind [gradeOf_stringReversal])
  -- The form is hermitian, so `h(y, y)` is fixed by `star` and is the trace of its half.
  have half : toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y + star (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) =
      star y ⬝ᵥ J *ᵥ y := by
    norm_num [star_mul', star_dotProduct_mulVec_comm herm y y, star_toAdele, ← add_mul, ← map_add]
  obtain ⟨u, hu⟩ : ∃ u : G E ε,
      V.ratCoordMatrix u = eichlerMap J x y (toAdele 2⁻¹ * star y ⬝ᵥ J *ᵥ y) :=
    V.toRatCoords.surjective.exists.mp (New.exists_unitary_eq_eichlerMap herm h_iso h_orth half)
  refine ⟨u, ?_, hu⟩
  -- `u - 1 = x (y* J) - (y + ς x) (x* J)`. Its entry `(i, l)` needs `x i ≠ 0` and `y (σ l) ≠ 0`, or
  -- `(y + ς x) i ≠ 0` and `x (σ l) ≠ 0`; either forces `grade i > grade l`.
  have h_sub (ς : 𝔸 E) : eichlerMap J x y ς - 1 =
      vecMulVec x (star y ᵥ* J) - vecMulVec (y + ς • x) (star x ᵥ* J) := by
    rw [eichlerMap]
    abel
  rw [Y.mem_unipotent, hu, h_sub, HasDegreeGe]
  intro i l h_grade
  have dual_grade : Y.gradeOf (Y.stringReversal l) = -Y.gradeOf l := Y.gradeOf_stringReversal l
  have first_term : x i * (star y ᵥ* J) l = 0 := by
    by_cases hi : Y.gradeOf i ≤ 0 ⊔ k
    · rw [hx i hi, zero_mul]
    · rw [h_vecMul, Pi.star_apply, hy _ (by omega), star_zero, zero_mul, mul_zero]
  have second_term (ς : 𝔸 E) : (y + ς • x) i * (star x ᵥ* J) l = 0 := by
    by_cases hl : Y.gradeOf (Y.stringReversal l) ≤ 0 ⊔ k
    · rw [h_vecMul, Pi.star_apply, hx _ hl, star_zero, zero_mul, mul_zero]
    · rw [Pi.add_apply, Pi.smul_apply, hy i (by omega), hx i (by omega), smul_zero, add_zero,
        zero_mul]
  rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, first_term, second_term, sub_zero]

/-- The measure on the Bessel (Fourier–Jacobi) subgroup B of Y that computes integrals over the
quotient of B by its rational points: Haar measure times a chosen cutoff. -/
noncomputable abbrev besselMeasure : Measure Y.besselGroup :=
  (Y.ratBessel.subgroupOf Y.besselGroup).quotMeasure haar

/-- The measure `New.Grading.besselMeasure` is finite, since the rational points are cocompact in
`B`. -/
instance isFiniteMeasure_besselMeasure : IsFiniteMeasure Y.besselMeasure :=
  isFiniteMeasure_quotMeasure_of_cocompact _ Y.isCocompact_ratBessel

/-- The left Haar measure of the adelic Bessel group `B` is right invariant, that is, `B` is
unimodular, since its rational points have finite covolume. -/
instance isMulRightInvariant_haar_besselGroup : IsMulRightInvariant (G := Y.besselGroup) haar :=
  isMulRightInvariant_of_finite_covolume Y.isFiniteMeasure_besselMeasure

/-- The row of `n` over which the integral over the Bessel group is averaged: at `(j, x)` it is
`Y.genericConst` times the entry of `n - 1`, in rational coordinates, in the row of the grade-1
index `v j` and the column of the basis vector `x` of `X`. -/
private noncomputable def besselRow {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1}) (n : G E ε)
    (p : q × X) : 𝔸 E :=
  ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))

omit [Fintype X] in
/-- On the unipotent group the row adds: the row of `n * m` is the row of `n` plus that of `m`.
The cross term `(n - 1) (m - 1)` raises grades by at least `2`, while the row has entries from
grade `0` to grade `1`. -/
private lemma besselRow_mul_of_mem_unipotent {q : Type*} (v : q ↪ {l : ι // Y.gradeOf l = 1})
    {n m : G E ε} (hn : n ∈ Y.unipotent) (hm : m ∈ Y.unipotent) :
    Y.besselRow v (n * m) = Y.besselRow v n + Y.besselRow v m := by
  funext p
  have cross : HasDegreeGe Y.gradeOf Y.gradeOf (1 + 1)
      ((V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1)) :=
    (Y.mem_unipotent.mp hn).mul (Y.mem_unipotent.mp hm) le_rfl
  have h_expand : V.ratCoordMatrix (n * m) - 1 = (V.ratCoordMatrix n - 1) +
      (V.ratCoordMatrix m - 1) + (V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1) := by
    rw [map_mul]
    noncomm_ring
  have h_grade : Y.gradeOf (v p.fst) < Y.gradeOf (Y.indexEquiv (.inl p.snd)) + (1 + 1) := by
    simp [(v p.fst).property]
  have h_cross_entry : ((V.ratCoordMatrix n - 1) * (V.ratCoordMatrix m - 1))
      (v p.fst) (Y.indexEquiv (.inl p.snd)) = 0 := cross _ _ h_grade
  simp only [besselRow, h_expand, Matrix.add_apply, h_cross_entry, add_zero, mul_add, Pi.add_apply]

/-- The Eichler map of `x`, the indicator of the grade-1 indices, and of `y`, which on each basis
vector `x'` of `X` is `Y.genericConst⁻¹` times the sum of the conjugates `b̄ (j, x')` and vanishes
on the string, has row `b`, whatever its last argument `ς`. -/
private lemma besselRow_eq_of_ratCoordMatrix_eq_eichlerMap {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) (b : q × X → 𝔸 E) (ς : 𝔸 E) {u : G E ε}
    (hu : V.ratCoordMatrix u = eichlerMap (V.J.map toAdele) (Pi.single 1 1 ∘ Y.gradeOf)
      (fun l : ι ↦ ∑ k : q × X,
        (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)) ς) :
    Y.besselRow v u = b := by
  funext ⟨j, x'⟩
  -- There is at most one index of grade `1`, as the grades `s - 1 - 2 i` of the string differ.
  have string_grade_inj (a₁ : Fin s) (h₁ : (s : ℤ) - 1 - 2 * (a₁ : ℕ) = 1) (a₂ : Fin s)
      (h₂ : (s : ℤ) - 1 - 2 * (a₂ : ℕ) = 1) : a₁ = a₂ := Fin.ext (by omega)
  have grade_one_subsingleton : Subsingleton {l : ι // Y.gradeOf l = 1} := by
    constructor
    simpa [reindex_equiv Y.indexEquiv] using string_grade_inj
  have q_subsingleton : Subsingleton q := v.injective.subsingleton
  set x : ι → 𝔸 E := Pi.single 1 1 ∘ Y.gradeOf
  set y : ι → 𝔸 E := fun l ↦ ∑ k : q × X,
    (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)
  -- The row at `(j, x')` is `Y.genericConst` times
  -- `x (v j) (ȳ J) x' - (y + ς x) (v j) (x̄ J) x'`, where:
  have h_x : x (v j) = 1 := by simp [x, (v j).property]
  have h_xJ : (star x ᵥ* V.J.map toAdele) (Y.indexEquiv (.inl x')) = 0 := by
    simp [x, Y.vecMul_J_apply, stringReversal]
  have h_yJ : (star y ᵥ* V.J.map toAdele) (Y.indexEquiv (.inl x')) = ↑(Y.genericConst : E)⁻¹ * b
    (j, x') := by
    simp [y, Y.vecMul_J_apply, stringReversal, gradedGram, Y.genericConst.property, sum_prod_type,
      sum_subsingleton _ j]
  simp [besselRow, hu, eichlerMap, vecMulVec_apply, h_x, h_xJ, h_yJ, ← mul_assoc, ← map_mul,
    Y.genericConst.property]

/-- Eichler maps translate the row. There is a continuous family `u b` of elements of the unipotent
group, indexed by the row vectors `b`, such that the row of `n * u b` is `b` plus the row of `n`
for every unipotent `n`; `u b` is the Eichler map of
`New.Grading.besselRow_eq_of_ratCoordMatrix_eq_eichlerMap`. -/
private lemma exists_continuous_unipotent_besselRow_mul {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    ∃ u : (q × X → 𝔸 E) → G E ε, Continuous u ∧ (∀ b : q × X → 𝔸 E, u b ∈ Y.unipotent) ∧
      ∀ n : G E ε, n ∈ Y.unipotent → ∀ b : q × X → 𝔸 E,
        Y.besselRow v (n * u b) = b + Y.besselRow v n := by
  -- `x` is the indicator of grade `1`, and `y b` lives on `X`, in grade `0`.
  let J : Matrix ι ι (𝔸 E) := V.J.map toAdele
  let x : ι → 𝔸 E := Pi.single 1 1 ∘ Y.gradeOf
  let y (b : q × X → 𝔸 E) (l : ι) : 𝔸 E := ∑ k : q × X,
    (if l = Y.indexEquiv (.inl k.snd) then ↑(Y.genericConst : E)⁻¹ else 0) * star (b k)
  have x_supp (p : ι) (hp : Y.gradeOf p ≤ 0 ⊔ 0) : x p = 0 :=
    Pi.single_eq_of_ne (by omega : Y.gradeOf p ≠ 1) 1
  have y_supp (b : q × X → 𝔸 E) (l : ι) (hl : Y.gradeOf l ≠ -0) : y b l = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have l_ne : l ≠ Y.indexEquiv (.inl k.snd) := by
      rintro rfl
      exact hl (Y.gradeOf_inl k.snd)
    rw [ite_eq_right l_ne, zero_mul]
  have exists_u (b : q × X → 𝔸 E) : ∃ u ∈ Y.unipotent,
      V.ratCoordMatrix u = eichlerMap J x (y b) (toAdele 2⁻¹ * star (y b) ⬝ᵥ J *ᵥ y b) :=
    Y.exists_ratCoordMatrix_eq_eichlerMap x (y b) 0 x_supp (y_supp b)
  choose u u_mem u_mat using exists_u
  have u_cont : Continuous u :=
    V.isEmbedding_ratCoordMatrix.continuous_iff.mpr
      ((continuous_congr u_mat).mpr (by fun_prop [eichlerMap]))
  refine ⟨u, u_cont, u_mem, fun n hn b ↦ ?_⟩
  have h_add : Y.besselRow v (n * u b) = Y.besselRow v n + Y.besselRow v (u b) :=
    Y.besselRow_mul_of_mem_unipotent v hn (u_mem b)
  have row_u : Y.besselRow v (u b) = b :=
    Y.besselRow_eq_of_ratCoordMatrix_eq_eichlerMap v b _ (u_mat b)
  rw [h_add, row_u, add_comm]

/-- Haar measure on the preimage `S` of the rational points of `U(X)` under a homomorphism `pr`
from the Bessel group is right invariant, when `S` is closed and `pr` keeps rational points
rational: the rational points of the Bessel group then lie in `S` and are cocompact in it. -/
private lemma isMulRightInvariant_haar_comap_Gamma {pr : Y.besselGroup →* G E (1 : X → ℤˣ)}
    [S_closed : IsClosed ((stdSpace E X).Γ.comap pr).carrier]
    (pr_rat : ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → pr r ∈ (stdSpace E X).Γ) :
    (haar : Measure ((stdSpace E X).Γ.comap pr)).IsMulRightInvariant := by
  obtain ⟨C, hC, cover⟩ : ∃ C : Set Y.besselGroup, IsCompact C ∧
      ∀ g : Y.besselGroup, ∃ γ ∈ Y.ratBessel.subgroupOf Y.besselGroup, γ * g ∈ C :=
    Y.isCocompact_ratBessel
  refine isMulRightInvariant_of_finite_covolume
    (isFiniteMeasure_quotMeasure_of_cocompact haar
      (Γ := (Y.ratBessel.subgroupOf Y.besselGroup).subgroupOf ((stdSpace E X).Γ.comap pr))
      ⟨_, hC.preimage_val S_closed, fun g ↦ ?_⟩)
  -- A rational `γ` with `γ * g ∈ C` lies in `S`, since `pr γ` is rational.
  obtain ⟨γ, γ_rat, hγ⟩ := cover g
  exact ⟨⟨γ, pr_rat γ γ_rat⟩, γ_rat, hγ⟩

omit [DecidableEq X] in
/-- A continuous function `F` on the adelic vectors that is periodic under the rational vectors
differs from its mean by a function of integral `0` modulo the rational vectors, also after a
translation by any `c`. -/
private lemma integral_add_sub_quotMean_eq_zero {q : Type*} [Fintype q] {F : (q × X → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (ratVectors E (q × X)) F) (c : q × X → 𝔸 E) :
    ∫ b : q × X → 𝔸 E, F (b + c) - quotMean (ratVectors E (q × X)) F
      ∂(ratVectors E (q × X)).quotMeasure = 0 := by
  -- The translate of `F` by `c` is periodic with the same mean.
  have periodic : IsContPeriodic (ratVectors E (q × X)) (fun b ↦ F (b + c)) :=
    hF.imp (by fun_prop) (by simp +contextual [add_assoc])
  rw [← quotMean_translate hF, ← average_quotMeasure_eq_quotMean _ volume periodic,
    integral_sub_average]

/-- Integration over `B = Y.besselGroup` modulo its rational points reduces to `U(X)`. Let `v`
embed `q` into the basis indices of grade `1` (there is at most one, so `q` has at most one
element), and let `row n` be the adelic vector with entry `Y.genericConst` times `(n - 1) (v j, x)`
at `(j, x)`, for `n` in rational coordinates and `x` a basis vector of `X`. There is one constant
`κ` such that `∫ φ = κ * ∫ M` for all `φ`, `f`, `M` with
(a) `φ : B → ℂ` continuous and left invariant under the rational points `Y.ratBessel` of `B`;
(b) `φ (n * a) = f a (row n)` for `n` unipotent and `a` in `U(X)`;
(c) each `f a` continuous and periodic under the rational vectors, with mean `M a` over the
adelic vectors modulo the rational ones;
(d) `M` continuous and left invariant under the rational points of `U(X)`. -/
lemma integral_besselMeasure_eq_of_mean {q : Type*} [Fintype q]
    (v : q ↪ {l : ι // Y.gradeOf l = 1}) :
    let row (n : G E ε) (p : q × X) : 𝔸 E :=
      ↑Y.genericConst * (V.ratCoordMatrix n - 1) (v p.fst) (Y.indexEquiv (.inl p.snd))
    ∃ κ : ℂ, ∀ {φ : Y.besselGroup → ℂ} {f : G E (1 : X → ℤˣ) → (q × X → 𝔸 E) → ℂ}
      {M : G E (1 : X → ℤˣ) → ℂ},
      (φ_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft φ) → (φ_cont : Continuous φ) →
      (φ_eq : ∀ (n : G E ε) (hn : n ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)),
        φ (⟨n, Y.unipotent_le_besselGroup hn⟩ * ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩) =
          f a (row n)) →
      (f_mean : ∀ a : G E (1 : X → ℤˣ), IsContPeriodic (ratVectors E (q × X)) (f a) ∧
        quotMean (ratVectors E (q × X)) (f a) = M a) →
      (M_cont : Continuous M) → (M_inv : (stdSpace E X).Γ.FixesLeft M) →
      ∫ r : Y.besselGroup, φ r ∂Y.besselMeasure =
        κ * ∫ a : G E (1 : X → ℤˣ), M a ∂(stdSpace E X).quotMeasure := by
  -- Let `pr : Y.besselGroup → U(X)` be the projection. Averaging `φ - M ∘ pr` over the Eichler maps
  -- `u b` gives 0, so its integral for `Y.besselMeasure` vanishes; and `M ∘ pr` integrates to a
  -- multiple of `∫ M`.
  intro row
  obtain ⟨pr, pr_cont, unip_part, pr_section, mem_unip, pr_rat⟩ :
      ∃ pr : Y.besselGroup →* G E (1 : X → ℤˣ), Continuous pr ∧
        (∀ r : Y.besselGroup, (r : G E ε) * (Y.inclX (pr r))⁻¹ ∈ Y.unipotent) ∧
        (∀ a : G E (1 : X → ℤˣ), pr ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a) ∧
        (∀ r : Y.besselGroup, (r : G E ε) ∈ Y.unipotent ↔ pr r = 1) ∧
        ∀ r : Y.besselGroup, (r : G E ε) ∈ Y.ratBessel → pr r ∈ (stdSpace E X).Γ :=
    Y.exists_besselGroup_proj
  obtain ⟨u, u_cont, u_mem, row_mul⟩ : ∃ u : (q × X → 𝔸 E) → G E ε, Continuous u ∧
      (∀ b : q × X → 𝔸 E, u b ∈ Y.unipotent) ∧
      ∀ n : G E ε, n ∈ Y.unipotent → ∀ b : q × X → 𝔸 E, row (n * u b) = b + row n :=
    Y.exists_continuous_unipotent_besselRow_mul v
  let S : Subgroup Y.besselGroup := (stdSpace E X).Γ.comap pr
  have S_closed : IsClosed S.carrier := isClosed_of_discreteTopology.preimage pr_cont
  have unimodular : (haar : Measure S).IsMulRightInvariant :=
    Y.isMulRightInvariant_haar_comap_Gamma pr_rat
  -- `∫ M ∘ pr = κ • ∫ M`, so it remains to see `∫ φ = ∫ M ∘ pr`.
  obtain ⟨κ, push⟩ : ∃ κ : ℝ, ∀ F : G E (1 : X → ℤˣ) → ℂ, Measurable F →
      (stdSpace E X).Γ.FixesLeft F →
      ∫ r : Y.besselGroup, F (pr r) ∂Y.besselMeasure = κ • ∫ a, F a ∂(stdSpace E X).quotMeasure :=
    exists_integral_comp_quotMeasure_eq_smul (V := ℂ) (Γ := (stdSpace E X).Γ)
      (Y.ratBessel.subgroupOf Y.besselGroup) volume haar
      pr_cont (fun a ↦ ⟨⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩, pr_section a⟩) pr_rat
  refine ⟨κ, fun {φ f M} φ_inv φ_cont φ_eq f_mean M_cont M_inv ↦
    .trans ?_ (push M M_cont.measurable M_inv)⟩
  have M_comp_pr_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft (fun r ↦ M (pr r)) := by
    intro γ hγ r
    show M (pr (γ * r)) = M (pr r)
    rw [map_mul, M_inv _ (pr_rat γ hγ)]
  rw [← sub_eq_zero, ← integral_sub (integrable_of_isCocompact Y.isCocompact_ratBessel φ_cont φ_inv)
    (integrable_of_isCocompact Y.isCocompact_ratBessel (by fun_prop) M_comp_pr_inv)]
  -- At `r`, average over the elements `j r b = u b * (r * (Y.inclX (pr r))⁻¹)⁻¹` of `S`. Right
  -- translation keeps the Haar measure of `S` (factor 1), while the average is 0 (factor 0); as the
  -- factors differ, the integral vanishes (`integral_quotMeasure_eq_zero_of_mean`).
  let j₀ (r : Y.besselGroup) (b : q × X → 𝔸 E) : Y.besselGroup :=
    ⟨u b, Y.unipotent_le_besselGroup (u_mem b)⟩ * ⟨_, Y.unipotent_le_besselGroup (unip_part r)⟩⁻¹
  have pr_j₀ (r : Y.besselGroup) (b : q × X → 𝔸 E) : pr (j₀ r b) = 1 := by
    have pr_u : pr ⟨u b, Y.unipotent_le_besselGroup (u_mem b)⟩ = 1 := (mem_unip _).mp (u_mem b)
    have pr_unip : pr ⟨_, Y.unipotent_le_besselGroup (unip_part r)⟩ = 1 :=
      (mem_unip _).mp (unip_part r)
    simp only [j₀, map_mul, map_inv, pr_u, pr_unip, inv_one, mul_one]
  have j_mem (r : Y.besselGroup) (b : q × X → 𝔸 E) : j₀ r b ∈ S := by
    show pr (j₀ r b) ∈ (stdSpace E X).Γ
    rw [pr_j₀ r b]
    exact one_mem _
  let j (r : Y.besselGroup) (b : q × X → 𝔸 E) : S := ⟨j₀ r b, j_mem r b⟩
  have diff_inv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft (fun r ↦ φ r - M (pr r)) :=
    fun γ hγ r ↦ congrArg₂ HSub.hSub (φ_inv γ hγ r) (M_comp_pr_inv γ hγ r)
  have translate_one (r : Y.besselGroup) (b : q × X → 𝔸 E) :
      (haar : Measure S).map (· * j r b) = (1 : NNReal) • haar := by
    rw [one_smul]
    exact unimodular.map_mul_right_eq_self (j r b)
  have j_meas (r : Y.besselGroup) : Measurable (j r) := by fun_prop
  refine integral_quotMeasure_eq_zero_of_mean _ diff_inv (by fun_prop)
    (fun γ hγ ↦ mem_comap.mpr (pr_rat γ hγ)) (ratVectors E (q × X)).quotMeasure j j_meas 1
    translate_one zero_ne_one fun g r ↦ ?_
  -- Write `g = Y.inclX (pr g) * n` with `pr g` rational and `n` unipotent.
  let n : G E ε := (Y.inclX (pr g))⁻¹ * g
  have n_mem : n ∈ Y.unipotent := by simpa [n] using inv_mem (unip_part g⁻¹)
  -- Here `g * (j r b * r) = Y.inclX (pr g) * (n * u b * Y.inclX (pr r))`.
  have value (b : q × X → 𝔸 E) : φ (g * (j r b * r)) = f (pr r) (b + row n) := by
    have h_factor : (g : Y.besselGroup) * (j r b * r) =
        ⟨Y.inclX (pr g), Y.inclX_mem_besselGroup (pr g)⟩ *
          (⟨n * u b, Y.unipotent_le_besselGroup (mul_mem n_mem (u_mem b))⟩ *
            ⟨Y.inclX (pr r), Y.inclX_mem_besselGroup (pr r)⟩) := by
      ext1
      simp [j, j₀, n, mul_assoc]
    rw [h_factor, φ_inv ⟨Y.inclX (pr g), Y.inclX_mem_besselGroup (pr g)⟩
        (Y.inclX_mem_ratBessel g.property),
      φ_eq _ (mul_mem n_mem (u_mem b))]
    exact congrArg (f (pr r)) (row_mul n n_mem b)
  have pr_value (b : q × X → 𝔸 E) : M (pr (g * (j r b * r))) = M (pr r) := by
    simp only [map_mul, j, pr_j₀, one_mul, M_inv _ g.property]
  suffices ∫ b, f (pr r) (b + row n) - M (pr r) ∂(ratVectors E (q × X)).quotMeasure = 0 by
    simpa only [coe_mul, mul_assoc, value, pr_value, zero_smul, zero_mul]
  obtain ⟨f_periodic, f_quotMean⟩ := f_mean (pr r)
  rw [← f_quotMean]
  exact integral_add_sub_quotMean_eq_zero f_periodic (row n)

end New.Grading

/-!
## Rational maps surviving unipotent twists

`New.Grading.gradeOf` is the weight of a basis vector and `New.Grading.stringReversal` the dual
index. `New.HasDegreeGe w' w d x` says that `x` raises weights by at least `d`.
`New.Space.formAdjoint` is the adjoint `†`. `New.Grading.stringMap` is the standard map `T` of
degree `-1`. `New.Grading.AgreesWithStringMap` is agreement with `T` in negative degree on the
vectors of positive weight.
-/

section SurvivingOrbit

namespace New.Grading

open Matrix WeilData Finset Space Finite

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' (s - 1)) [WeilData E]

/-- The term at the rational map `w` survives the unipotent twists, for target weights `D`. Let `T`
be `Y.stringMap Y'`, and take any `u` in `Y.unipotent` such that `u - 1` has degree at least `2` and
`w (u - 1)` has degree at least `1` (weights `D` on the target), with `u` written in rational
coordinates. Then `New.Space.homBicharacter` takes the same value at `(T u, T)` and at
`(w u, w)`. -/
abbrev Survives (D : ι' → ℤ) (w : Matrix ι' ι (𝔸 E)) : Prop :=
  ∀ u ∈ Y.unipotent,
    HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) ∧
    HasDegreeGe D Y.gradeOf 1 (w * (V.ratCoordMatrix u - 1)) →
    V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') =
      V.homBicharacter V' (w * V.ratCoordMatrix u) w

omit [Fintype X'] in
/-- Let `T` be `Y.stringMap Y'`, the rational map V → V' that kills `X` and the last string vector
and sends each other string vector to a multiple of the string vector of `V'` with the same number.
Suppose that `w` survives the unipotent twists for target weights `D` (`New.Grading.Survives`:
`homBicharacter` agrees at (T u, T) and (w u, w) for the relevant u in `Y.unipotent`). Then `T† T v`
and `w† w v` (with † the form adjoint) have the same coordinate `k`, provided that `v p = 0` unless
the weight of `p` is at least `1` and at least that of `k` plus `2` (`hv`); `(w v) p = 0` unless
`D p` is nonnegative and above the weight of `k` (`hwv`); and the entry of `w` in row `p` and the
column dual to `k` vanishes, or `v q = 0`, whenever `D p` plus the weight of `q` is at most `0`
(`hw_col`). -/
lemma formAdjoint_mul_self_mulVec_apply_eq_of_survives {w : Matrix ι' ι (𝔸 E)} {D : ι' → ℤ}
    (survives : Y.Survives Y' D w) (v : ι → 𝔸 E) (k : ι)
    (hv : ∀ p : ι, Y.gradeOf p < 1 ⊔ (2 + Y.gradeOf k) → v p = 0)
    (hwv : ∀ p : ι', D p ≤ Y.gradeOf k ⊔ -1 → (w *ᵥ v) p = 0)
    (hw_col : ∀ (p : ι') (q : ι), D p + Y.gradeOf q ≤ 0 → w p (Y.stringReversal k) = 0 ∨ v q = 0) :
    ((V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y') *ᵥ v) k =
      ((V.formAdjoint V' w * w) *ᵥ v) k := by
  -- Test with the Eichler map `u` of `v` and a multiple `x` of the basis vector dual to `k`: the
  -- phases of `u` at `Y.stringMap Y'` and at `w` agree, and `stdAddChar` is nondegenerate.
  refine sub_eq_zero.mp (eq_zero_of_forall_stdAddChar_eq_one fun t ↦ ?_)
  let x : ι → 𝔸 E :=
    Pi.single (Y.stringReversal k) (star (↑(j⁻¹ * V.J⁻¹ k (Y.stringReversal k)) * t))
  have v_supp (p : ι) (hp : Y.gradeOf p ≤ 0 ⊔ Y.gradeOf k) : v p = 0 := hv p (by omega)
  have x_supp (q : ι) (hq : Y.gradeOf q ≠ -Y.gradeOf k) : x q = 0 := by
    have q_ne : q ≠ Y.stringReversal k := by
      rintro rfl
      exact hq (Y.gradeOf_stringReversal k)
    exact Pi.single_eq_of_ne q_ne _
  obtain ⟨u, u_mem, u_mat⟩ : ∃ u ∈ Y.unipotent, V.ratCoordMatrix u =
      eichlerMap (V.J.map toAdele) v x (toAdele 2⁻¹ * star x ⬝ᵥ V.J.map toAdele *ᵥ x) :=
    Y.exists_ratCoordMatrix_eq_eichlerMap v x (Y.gradeOf k) v_supp x_supp
  -- `stdAddChar a` depends only on `a + star a` (`stdAddChar_inv_two_mul_add_star`); compare these
  -- sums.
  have phase (y : Matrix ι' ι (𝔸 E)) :
      V.homBicharacter V' (y * V.ratCoordMatrix u) y =
        stdAddChar E (toAdele j * star x ⬝ᵥ (yᴴ * V'.J.map toAdele * y) *ᵥ v) := by
    suffices h_sum : toAdele ((j : E) / 2) * (V.formAdjoint V' y * (y * V.ratCoordMatrix u)).trace +
          star (toAdele ((j : E) / 2) * (V.formAdjoint V' y * (y * V.ratCoordMatrix u)).trace) =
        toAdele (j : E) * star x ⬝ᵥ (yᴴ * V'.J.map toAdele * y) *ᵥ v +
          star (toAdele (j : E) * star x ⬝ᵥ (yᴴ * V'.J.map toAdele * y) *ᵥ v) by
      rw [homBicharacter_eq, ← stdAddChar_inv_two_mul_add_star,
        ← stdAddChar_inv_two_mul_add_star (toAdele j * star x ⬝ᵥ (yᴴ * V'.J.map toAdele * y) *ᵥ v)]
      exact congrArg (fun z ↦ (stdAddChar E (toAdele 2⁻¹ * z) : ℂ)) h_sum
    simp [u_mat, formAdjoint, ← dotProduct_mulVec, dotProduct_comm _ (_ ᵥ* _), ← Matrix.mul_assoc,
      mul_eq_one_symm V.map_J_inv_mul_map_J, (isHermitian_J _).eq, ← trace_conjTranspose,
      conjTranspose_nonsing_inv, trace_mul_comm _ (map _ _), Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mul_add, eichlerMap, mul_sub, mul_vecMulVec,
        star_dotProduct_mulVec_comm]
    -- The trace terms and the terms in `star x ⬝ᵥ J *ᵥ x` cancel; the pairings of `x` with `v`
    -- add up.
    have h_half : toAdele ((j : E) / 2) + toAdele ((j : E) / 2) = toAdele (j : E) := by
      rw [← map_add, add_halves]
    rw [neg_div, map_neg, ← h_half]
    ring
  have u_deg :
      HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) ∧
      HasDegreeGe D Y.gradeOf 1 (w * (V.ratCoordMatrix u - 1)) := by
    -- The entries are terms in `v`, `x` and `w *ᵥ v` at weights that `hv`, `hwv` and `hw_col`
    -- exclude.
    simp [u_mat, Y.vecMul_J_apply, vecMulVec_apply, x, -single_vecMul, Pi.single_apply,
      Matrix.one_apply, sub_eq_zero, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mul_sub,
      Matrix.mul_add, HasDegreeGe, eichlerMap, mul_vecMulVec, mulVec_neg]
    grind [gradeOf_stringReversal, star_zero]
  have h_phase : V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') =
      V.homBicharacter V' (w * V.ratCoordMatrix u) w :=
    survives u u_mem u_deg
  rw [phase, phase] at h_phase
  simpa [x, AddChar.map_sub_eq_div, div_eq_one, Circle.ext_iff, ← mul_assoc, ← map_mul,
    formAdjoint, Y.J_inv_eq_gradedGram, map_gradedGram_mul_apply, mulVec_apply_eq_sum, mul_sum,
    mul_comm t (toAdele _), j_ne_zero, Matrix.mul_assoc, mul_sub] using h_phase

omit [WeilData E] [Fintype X] in
/-- Let `k` be an index of `Y'` whose weight is at least `0` if `k` is on the string and at least
`1` otherwise; as the weight off the string is `0`, `k` is on the string. Write `T` for
`Y.stringMap Y'`. There is an index `a` of `Y` with (a) weight one more than `k`; (b) `T k a` a
unit; (c) for every `w` of type `AgreesWithStringMap` and every row `m` that vanishes in weights
above that of `k`, the product of `m` with column `a` of `w` is `m k * T k a`. -/
lemma exists_gradeOf_succ_isUnit_stringMap (k : ι')
    (hk : (if (Y'.indexEquiv.symm k).isRight then 0 else 1) ≤ Y'.gradeOf k) :
    ∃ a : ι,
      Y.gradeOf a = Y'.gradeOf k + 1 ∧
      IsUnit (Y.stringMap Y' k a) ∧
      ∀ {w : Matrix ι' ι (𝔸 E)}, Y.AgreesWithStringMap Y' w → ∀ m : ι' → 𝔸 E,
        (∀ l : ι', Y'.gradeOf l ≤ Y'.gradeOf k ∨ m l = 0) →
        m ⬝ᵥ (fun l : ι' ↦ w l a) = m k * Y.stringMap Y' k a := by
  -- `k` lies on the string: off it the weight is `0` and the hypothesis asks for weight `≥ 1`.
  obtain ⟨x' | k', rfl⟩ := Y'.indexEquiv.surjective k
  · simp at hk
  -- Take for `a` the index at the same position of the longer string.
  refine ⟨Y.indexEquiv (.inr ⟨k', by omega⟩), ?_, ?_, ?_⟩
  · simp
    omega
  · simp [stringMap] at hk ⊢
    grind [Y.N_ne_zero_and_star_eq]
  · -- Up to the weight of `k`, column `a` of `w` is that of `stringMap`, whose only entry is in
    -- row `k`.
    intro w hw m hm
    simp [reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv, stringMap, dotProduct]
      at hk hw hm ⊢
    grind [sum_eq_single k', sum_eq_zero]

omit [WeilData E] in
/-- Let `w` be of type `New.Grading.AgreesWithStringMap` and let `γ` lie in `Y.besselGroup`. Then
`δ w γ` is again of type `AgreesWithStringMap` exactly when `δ` lies in `Y'.besselGroup`. Here `δ`
and `γ` are taken in rational coordinates. -/
lemma agreesWithStringMap_mul_iff {w : Matrix ι' ι (𝔸 E)} {γ : G E ε} (hγ : γ ∈ Y.besselGroup)
    (hw : Y.AgreesWithStringMap Y' w) (δ : G E ε') :
    Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ)) ↔ δ ∈
      Y'.besselGroup := by
  -- Write `δ * (w * γ) - stringMap = δ * (w - stringMap) * γ + (δ * stringMap * γ - stringMap)`,
  -- with `δ` and `γ` of degree `≥ 0`; the last term has degree `≥ 0` by
  -- `hasDegreeGe_zero_mul_stringMap_mul_sub`.
  have of_mem {δ : G E ε'} (hδ : δ ∈ Y'.besselGroup) :
      Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ)) := by
    grind [→ hasDegreeGe_zero_of_mem_besselGroup, → hasDegreeGe_zero_mul_stringMap_mul_sub,
      Matrix.mul_apply, Matrix.sub_apply, HasDegreeGe, hasDegreeGe_neg_one_stringMap]
  have agrees : Y.AgreesWithStringMap Y' (w * V.ratCoordMatrix γ) := by
    simpa using of_mem (one_mem _)
  refine ⟨fun hδ ↦ Y'.mem_besselGroup_iff_sub_one.mpr fun b ↦ ?_, of_mem⟩
  -- Show that the entry `(b, k)` of `δ - 1` vanishes, by downward induction on the weight of `k`.
  refine int_weight_induction (fun l : ι' ↦ -Y'.gradeOf l) fun k ih hk hbk ↦ ?_
  obtain ⟨a, ha, unit, col⟩ := Y.exists_gradeOf_succ_isUnit_stringMap Y' k hk
  -- By `ih`, row `b` of `δ - 1` vanishes in the weights above that of `k`.
  have h_row : ∀ l : ι', Y'.gradeOf l ≤ Y'.gradeOf k ∨ (V'.ratCoordMatrix δ - 1) b l = 0 := by
    grind
  -- The entry `(b, a)` of `(δ - 1) * (w * γ)` is this entry times a unit (`col`, using `ih`), and
  -- it vanishes because `δ * (w * γ)` and `w * γ` both agree with `stringMap` there.
  rw [← unit.mul_left_eq_zero, ← col agrees _ h_row, ← Matrix.mul_apply', Matrix.sub_mul]
  show (V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) -
      (1 : Matrix ι' ι' (𝔸 E)) * (w * V.ratCoordMatrix γ)) b a = 0
  simp (disch := grind) [hδ b a, agrees b a]

/-- Let `T = Y.stringMap Y'` be the map that kills `X` and the last string vector of `V` and sends
each other string vector to a multiple of the same-numbered string vector of `V'`. Suppose `w`
agrees with `T` at every entry `(b, a)` where `a` has positive grade and `b` has grade below that
of `a`. Suppose also that `w` survives the unipotent twists with target weights `Y'.gradeOf`
(`New.Grading.Survives`): for every `u` in `Y.unipotent` with `u - 1` of degree at least `2` and
`w (u - 1)` of degree at least `1`, `New.Space.homBicharacter` takes the same value at `(T u, T)`
and at `(w u, w)`. Then `w - T` has degree at least `0`, i.e. its `(b, a)` entry vanishes whenever
the grade of `b` (`Y'.gradeOf`) is less than the grade of `a` (`Y.gradeOf`). -/
lemma hasDegreeGe_of_survives {w : Matrix ι' ι (𝔸 E)} (hw : Y.AgreesWithStringMap Y' w)
    (survives : Y.Survives Y' Y'.gradeOf w) :
    HasDegreeGe Y'.gradeOf Y.gradeOf 0 (w - Y.stringMap Y') := by
  -- Every entry `(b, a)` of negative degree of `w - stringMap` vanishes, by induction on the weight
  -- of `b`.
  refine int_weight_induction Y'.gradeOf fun b ih a hab ↦ ?_
  rw [Matrix.sub_apply, sub_eq_zero]
  -- Suppose that the entry `(b, a)` of `w` differs from that of `stringMap`.
  by_cases h_eq : w b a = Y.stringMap Y' b a
  · exact h_eq
  -- By `hw` a bad entry has `gradeOf b < gradeOf a ≤ 0`, so the index dual to `b` has positive
  -- weight.
  have h_rev_pos : (if (Y'.indexEquiv.symm (Y'.stringReversal b)).isRight then 0 else 1) ≤
      Y'.gradeOf (Y'.stringReversal b) := by
    grind [gradeOf_stringReversal]
  obtain ⟨i, hi, unit, col⟩ :=
    Y.exists_gradeOf_succ_isUnit_stringMap Y' (Y'.stringReversal b) h_rev_pos
  -- On the basis vector `i`, the coordinate dual to `a` of `w† w` is this entry of `w†` times a
  -- unit (`col`, using `ih`); likewise for `stringMap`.
  have adj_eq :
      V.formAdjoint V' (Y.stringMap Y') (Y.stringReversal a) (Y'.stringReversal b) =
        V.formAdjoint V' w (Y.stringReversal a) (Y'.stringReversal b) := by
    have h_entry :
        ((V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y') *ᵥ Pi.single i 1)
            (Y.stringReversal a) =
          ((V.formAdjoint V' w * w) *ᵥ Pi.single i 1) (Y.stringReversal a) := by
      refine Y.formAdjoint_mul_self_mulVec_apply_eq_of_survives Y' survives (Pi.single i 1)
        (Y.stringReversal a) ?_ ?_ ?_
      · grind [gradeOf_stringReversal]
      · simp only [mulVec_single_one, Matrix.col_apply]
        grind [HasDegreeGe, gradeOf_stringReversal, hasDegreeGe_neg_one_stringMap]
      · grind [HasDegreeGe, gradeOf_stringReversal, Matrix.sub_apply, hasDegreeGe_neg_one_stringMap]
    simpa (disch := grind [Y.formAdjoint_apply Y', HasDegreeGe, gradeOf_stringReversal, star_zero,
      Matrix.sub_apply, hasDegreeGe_neg_one_stringMap]) [Matrix.mul_apply', col,
      unit.mul_left_inj] using h_entry
  -- By `formAdjoint_apply` this entry of the adjoint determines the entry `(b, a)`.
  rw [← V.formAdjoint_formAdjoint _ w, Y'.formAdjoint_apply Y, ← adj_eq, ← formAdjoint_apply,
    formAdjoint_formAdjoint]

/-- Let the map `x` over `E` survive the unipotent twists (target weights `0`). Then `x` is
injective on the span of the basis vectors of positive weight: its restriction to them has a left
inverse. -/
private lemma hasLeftInv_submatrix_of_survives {x : Matrix ι' ι E}
    (hx : Y.Survives Y' 0 (x.map toAdele)) :
    HasLeftInv (k := univ.filter fun a : ι ↦ 0 < Y.gradeOf a) (x.submatrix id (↑)) := by
  set A : Finset ι := univ.filter fun a : ι ↦ 0 < Y.gradeOf a with hA
  -- A kernel vector `u` vanishes, by induction on the weight of the coordinate.
  refine .of_ker_le_bot fun u hu ↦ funext (int_weight_induction (fun a : A ↦ Y.gradeOf a) ?_)
  -- Indices of positive weight lie on the string; let `a` be the last one there with `u a ≠ 0`.
  simp [A, reindex_equiv Y.indexEquiv]
  show ∀ (b : Fin s) (hb : 2 * ((b : ℕ) : ℤ) < (s : ℤ) - 1),
    (∀ (b' : Fin s) (hb' : 2 * ((b' : ℕ) : ℤ) < (s : ℤ) - 1), b < b' →
      u ⟨Y.indexEquiv (.inr b'), _⟩ = 0) → u ⟨Y.indexEquiv (.inr b), _⟩ = 0
  by_contra! ⟨a, a_pos, ih, u_ne⟩
  -- `v` is `u` extended by zero, as an adelic vector.
  let v : ι → 𝔸 E := toAdele ∘ Finsupp.indicator A (u ⟨·, ·⟩)
  have v_ker : x.map toAdele *ᵥ v = 0 := by
    simpa [v, A, funext_iff, mulVec_apply_eq_sum, ← map_mul, ← map_sum, sum_dite] using hu
  -- At the next index `k`, the shift `T† T` agrees on `v` with `x† x`, which kills `v`; but
  -- `(Y.shift *ᵥ v) k` is a nonzero multiple of `u a`.
  let k : ι := Y.indexEquiv (.inr ⟨a + 1, by omega⟩)
  have shift_eq :
      (Y.shift *ᵥ v) k = ((V.formAdjoint V' (x.map toAdele) * x.map toAdele) *ᵥ v) k := by
    -- The three conditions of `formAdjoint_mul_self_mulVec_apply_eq_of_survives`: `v` lives in the
    -- weights at or above that of `a`.
    obtain ⟨hv, hwv, hw_col⟩ : (∀ p : ι, Y.gradeOf p < 1 ⊔ (2 + Y.gradeOf k) → v p = 0) ∧
        (∀ p : ι', (0 : ι' → ℤ) p ≤ Y.gradeOf k ⊔ -1 → (x.map toAdele *ᵥ v) p = 0) ∧
        ∀ (p : ι') (q : ι), (0 : ι' → ℤ) p + Y.gradeOf q ≤ 0 →
          x.map toAdele p (Y.stringReversal k) = 0 ∨ v q = 0 := by
      rw [v_ker]
      simp [v, k, A, reindex_equiv Y.indexEquiv]
      grind
    obtain ⟨h_shift, -⟩ : V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y' = Y.shift ∧
        (Y'.genericConst = Y.genericConst → Y.stringMap Y' * V.formAdjoint V' (Y.stringMap Y') =
          Y'.shift) :=
      Y.formAdjoint_stringMap_mul_stringMap (Y' := Y')
    rw [← h_shift, Y.formAdjoint_mul_self_mulVec_apply_eq_of_survives Y' hx v k hv hwv hw_col]
  rw [← mulVec_mulVec, v_ker, mulVec_zero] at shift_eq
  simp [shift, v, k, A, mulVec_apply_eq_sum, reindex_equiv Y.indexEquiv, -mul_dite, ← map_mul,
    ← map_sum, Fin.val_inj, a_pos] at shift_eq
  -- The factor `c`, `-N c` or `-N c²` of the shift, with `c = Y.genericConst`, is nonzero, and so
  -- is `u a`.
  split_ifs at shift_eq <;> simp [Y.N_ne_zero_and_star_eq.1, Y.genericConst.prop.1,
    u_ne] at shift_eq

/-- Let `w` be a rational map `V → V'`, meaning an adelic matrix coming from a matrix over `E`, that
survives the unipotent twists with target weights `0` (`New.Grading.Survives`). That is, for every
`u` in `Y.unipotent` with `u - 1` of degree at least `2` and `w (u - 1)` of degree at least `1`,
`New.Space.homBicharacter` takes the same value at `(T u, T)` and at `(w u, w)`. Here
`T = Y.stringMap Y'` is the rational map that kills `X` and the last string vector of `V` and sends
each other string vector to a multiple of the same-numbered string vector of `V'`. Then some
rational unitary `δ` of `V'` makes `δ w` (in rational coordinates) agree with `T` at every entry
`(b, a)` where `a` has positive grade and `b` has grade below that of `a`
(`New.Grading.AgreesWithStringMap`). -/
lemma exists_agreesWithStringMap (w : Matrix ι' ι (𝔸 E)) (hw : w ∈ ratMatrices E ι' ι)
    (survives : Y.Survives Y' 0 w) :
    ∃ δ ∈ V'.Γ, Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * w) := by
  -- On the basis vectors of positive weight, `w` and `stringMap` are injective and have the same
  -- Gram matrix; Witt's theorem moves one to the other.
  obtain ⟨w, rfl⟩ := hw
  let A : Finset ι := univ.filter fun a : ι ↦ 0 < Y.gradeOf a
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Matrix ι' ι E, T₀.map toAdele = Y.stringMap Y' := ⟨_, rfl⟩
  let incl : A → ι := (↑)
  -- The Gram matrix of `w` is `V.J * (w† w)`, so `formAdjoint_mul_self_mulVec_apply_eq_of_survives`
  -- compares the entries.
  have h_gram : (w.submatrix id incl)ᴴ * V'.J * w.submatrix id incl =
      (T₀.submatrix id incl)ᴴ * V'.J * T₀.submatrix id incl := by
    refine ext fun k i ↦ toAdele.injective ?_
    have gram_adj (y : Matrix ι' ι (𝔸 E)) :
        yᴴ * V'.J.map toAdele * y = V.J.map toAdele * (V.formAdjoint V' y * y) := by
      simp [formAdjoint, ← Matrix.mul_assoc, mul_eq_one_symm V.map_J_inv_mul_map_J]
    have h_gram_entry : ((Y.stringMap Y')ᴴ * V'.J.map toAdele * Y.stringMap Y') k i =
        ((w.map toAdele)ᴴ * V'.J.map toAdele * w.map toAdele) k i := by
      rw [gram_adj, gram_adj]
      have h_adj :
          ((V.formAdjoint V' (Y.stringMap Y') * Y.stringMap Y') *ᵥ Pi.single i 1)
              (Y.stringReversal k) =
            ((V.formAdjoint V' (w.map toAdele) * w.map toAdele) *ᵥ Pi.single i 1)
              (Y.stringReversal k) := by
        -- Both `i` and `k` have positive weight, and the target weights are `0`.
        refine Y.formAdjoint_mul_self_mulVec_apply_eq_of_survives Y' survives (Pi.single i 1)
          (Y.stringReversal k) ?_ ?_ ?_
        · grind [gradeOf_stringReversal]
        · simp only [Pi.zero_apply]
          grind [gradeOf_stringReversal]
        · simp only [Pi.zero_apply]
          grind
      -- Row `k` of `V.J * M` is a multiple of the row of `M` dual to `k`.
      simpa [Y.gram_eq, map_gradedGram_mul_apply] using
        congrArg (fun z ↦ V.J.map toAdele k (Y.stringReversal k) * z) h_adj
    simpa [← hT₀, Matrix.mul_apply, incl] using h_gram_entry.symm
  -- `T₀` survives trivially, as the two phases are the same.
  have hT₀_survives : Y.Survives Y' 0 (T₀.map toAdele) := fun u _ _ ↦ by rw [hT₀]
  obtain ⟨g, hg⟩ : ∃ g : U V'.J,
      (g : Matrix ι' ι' E) * w.submatrix id incl = T₀.submatrix id incl :=
    V'.witt (Y.hasLeftInv_submatrix_of_survives Y' survives)
      (Y.hasLeftInv_submatrix_of_survives Y' hT₀_survives) h_gram
  refine ⟨V'.ratEmbed g, ⟨g, rfl⟩, fun b a a_pos _ ↦ ?_⟩
  have ha_mem : a ∈ A := by simpa [A] using a_pos
  have h_entry : toAdele (((g : Matrix ι' ι' E) * w.submatrix id incl) b ⟨a, ha_mem⟩) =
      toAdele (T₀.submatrix id incl b ⟨a, ha_mem⟩) := by rw [hg]
  simpa [Matrix.mul_apply, ratCoordMatrix, ratEmbed, ← hT₀, incl, U.map] using h_entry

end New.Grading

end SurvivingOrbit

end GrhPort3

-- Lib.Weil.Periods.Equivariant
section GrhPort4

/-!
# The character `ψ_U` and the function `𝒲_φ`

Let `Y` be a grading of the hermitian space `V` (`New.Grading`): a splitting of its basis into a
set `X` and a string of `s` vectors. It gives the Bessel group `R = U ⋊ H`
(`New.Grading.besselGroup`). Here `U` (`New.Grading.unipotent`) is the group of points whose matrix
in rational coordinates, minus `1`, raises grades, and `H` is the unitary group of the standard
definite space on `X`, embedded by `New.Grading.inclX`. Write `U^{≥2}` for the points whose matrix
minus `1` raises grades by at least `2`.

This file defines the projection `R → H` (`New.Grading.leviPart`) and the function
`ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` (`New.Grading.unipotentChar`). It shows that `ψ_U` is a character on
`U^{≥2}(𝔸)`, trivial on rational points and invariant under conjugation by `H(𝔸)`. It defines
`ψ_U`-equivariant functions on `[R]` (`New.Grading.IsEquivariant`) and the function `𝒲_φ`
(`New.Grading.sourceFn`) of an algebraic form `φ`. It shows that `𝒲_φ` is `ψ_U`-equivariant when `s`
is odd, since then `U = U^{≥2}`, and that it is the only such function with its values on `H`.

Notions from other files:
* `New.Grading.gradeOf`: the grade of a basis index, `0` on `X` and `s - 1 - 2 i` on the string
  vector `i`.
* `New.HasDegreeGe w' w d x`: the matrix `x` raises grades by at least `d`, that is `x b a = 0`
  whenever `w' b < w a + d`.
* `New.Grading.shift`: the rational endomorphism `𝔢` of `V` that sends each string vector to a
  multiple of the next one and kills `X` and the last string vector.
* `New.algFormCoeff 1 t φ`: the function `h ↦ t (conjWeylRep κ e h_∞⁻¹ (φ h_fin))` on `H(𝔸)` of an
  algebraic form `φ` and a linear functional `t` on its values.

## Relation to the literature

Known; see `Lib.Weil.Periods.Unfolding` for sources.
-/

open MeasureTheory Matrix
noncomputable section
namespace New.Grading
variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-! ### The factor in `H` of an element of `R = U ⋊ H` -/

/-- The factor `h ∈ H` of an element `u h` of `R = U ⋊ H`: the continuous homomorphism `R → H`
given by `New.Grading.exists_besselGroup_proj`, a retraction of `New.Grading.inclX` with kernel
`U`. -/
def leviPart : Y.besselGroup →* G E (1 : X → ℤˣ) := Y.exists_besselGroup_proj.choose

@[fun_prop]
lemma continuous_leviPart : Continuous Y.leviPart := by
  obtain ⟨h_cont, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_cont

lemma mul_inv_inclX_leviPart_mem (r : Y.besselGroup) :
    r * (Y.inclX (Y.leviPart r))⁻¹ ∈ Y.unipotent := by
  obtain ⟨-, h_mem, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_mem r

/-- The projection `R → H` is a retraction of the inclusion of `H`. -/
lemma leviPart_inclX (a : G E (1 : X → ℤˣ)) :
    Y.leviPart ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = a := by
  obtain ⟨-, -, h_inclX, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_inclX a

/-- The kernel of the projection `R → H` is `U`. -/
lemma leviPart_eq_one_iff {r : Y.besselGroup} : Y.leviPart r = 1 ↔ (r : G E ε) ∈ Y.unipotent := by
  obtain ⟨-, -, -, h_ker, -⟩ := Y.exists_besselGroup_proj.choose_spec
  exact (h_ker r).symm

/-- The projection `R → H` sends rational points to rational points. -/
lemma leviPart_mem_Gamma {r : Y.besselGroup} (hr : (r : G E ε) ∈ V.Γ) :
    Y.leviPart r ∈ (stdSpace E X).Γ := by
  obtain ⟨-, -, -, -, h_rat⟩ := Y.exists_besselGroup_proj.choose_spec
  exact h_rat r ⟨hr, r.property⟩

/-- For `u ∈ U` and `a ∈ H`, the factor in `H` of `u a` is `a`. -/
lemma leviPart_mul_inclX {u : G E ε} (hu : u ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)) :
    Y.leviPart ⟨u * Y.inclX a,
      mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ = a := by
  have h_unip : Y.leviPart ⟨u, Y.unipotent_le_besselGroup hu⟩ = 1 := Y.leviPart_eq_one_iff.mpr hu
  calc Y.leviPart (⟨u, Y.unipotent_le_besselGroup hu⟩ * ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩)
      = Y.leviPart ⟨u, Y.unipotent_le_besselGroup hu⟩ *
          Y.leviPart ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ := by rw [map_mul]
    _ = a := by rw [h_unip, leviPart_inclX, one_mul]

omit [Fintype X] in
/-- If `u` lies in `U`, so does its finite part `(1, u_fin)`. -/
lemma mk_one_snd_mem_unipotent {u : G E ε} (hu : u ∈ Y.unipotent) : (1, u.2) ∈ Y.unipotent := by
  refine Y.mem_unipotent.mpr fun i j hij ↦ ?_
  have h_entry : V.ratCoordMatrix u i j = (1 : Matrix ι ι (𝔸 E)) i j :=
    sub_eq_zero.mp (Y.mem_unipotent.mp hu i j hij)
  rw [Matrix.sub_apply, sub_eq_zero, V.ratCoordMatrix_inr, V.ratCoordMatrixFin_snd, map_apply,
    h_entry]
  by_cases h_eq : i = j <;> simp [h_eq, Matrix.one_apply]

/-- The inclusion of `H` sends the finite part `(1, a_fin)` of `a` to the finite part of the
inclusion of `a`. -/
lemma inclX_mk_one_snd (a : G E (1 : X → ℤˣ)) : Y.inclX (1, a.2) = (1, (Y.inclX a).2) := by
  refine V.isEmbedding_ratCoordMatrix.injective (Matrix.ext fun i j ↦ ?_)
  rw [Y.inclX_inr, V.ratCoordMatrix_inr, V.ratCoordMatrix_inr, ratCoordMatrixFin_inclXFin,
    V.ratCoordMatrixFin_snd, ratCoordMatrix_inclX]
  -- Compare the entries block by block along `Y.indexEquiv`.
  obtain ⟨x | k, rfl⟩ := Y.indexEquiv.surjective i <;>
    obtain ⟨y | l, rfl⟩ := Y.indexEquiv.surjective j <;> simp [Matrix.one_apply, apply_ite]

/-- The factor in `H` of a real point of `R` (a point with finite part `1`) is a real point. -/
lemma leviPart_snd_eq_one {r : Y.besselGroup} (hr : (r : G E ε).2 = 1) :
    (Y.leviPart r).2 = 1 := by
  -- With `a` the factor in `H`, `(1, (a r⁻¹)_fin)` lies in `U`; since `r_fin = 1` it is
  -- `(1, (inclX a)_fin)`, the inclusion of `(1, a_fin)` (`inclX_mk_one_snd`).
  have h_inv_mem : ((r : G E ε) * (Y.inclX (Y.leviPart r))⁻¹)⁻¹ ∈ Y.unipotent :=
    inv_mem (Y.mul_inv_inclX_leviPart_mem r)
  have h_snd : ((r : G E ε) * (Y.inclX (Y.leviPart r))⁻¹)⁻¹.2 = (Y.inclX (Y.leviPart r)).2 := by
    rw [_root_.mul_inv_rev, inv_inv, Prod.snd_mul, Prod.snd_inv, hr, inv_one, mul_one]
  have h_mem : Y.inclX (1, (Y.leviPart r).2) ∈ Y.unipotent := by
    rw [inclX_mk_one_snd, ← h_snd]
    exact Y.mk_one_snd_mem_unipotent h_inv_mem
  have h_one : Y.leviPart ⟨Y.inclX (1, (Y.leviPart r).2), Y.inclX_mem_besselGroup _⟩ = 1 :=
    Y.leviPart_eq_one_iff.mpr h_mem
  exact congrArg Prod.snd ((Y.leviPart_inclX _).symm.trans h_one)

/-! ### The character `ψ_U` -/

/-- The part of degree `d` of a matrix on the basis of `V`: it keeps the entries `(b, a)` with
`gradeOf b = gradeOf a + d` and replaces the others by `0`. -/
def degreePart (d : ℤ) : Matrix ι ι (𝔸 E) →+ Matrix ι ι (𝔸 E) where
  toFun A := of fun b a ↦ if Y.gradeOf b = Y.gradeOf a + d then A b a else 0
  map_zero' := Matrix.ext fun b a ↦ by simp
  map_add' A B := Matrix.ext fun b a ↦ by
    by_cases h : Y.gradeOf b = Y.gradeOf a + d <;> simp [h]

omit [Fintype X] in
lemma degreePart_apply (d : ℤ) (A : Matrix ι ι (𝔸 E)) (b a : ι) :
    Y.degreePart d A b a = if Y.gradeOf b = Y.gradeOf a + d then A b a else 0 := rfl

omit [Fintype X] in
/-- A matrix that raises grades by at least `d'` has no part of degree `d < d'`. -/
lemma degreePart_eq_zero {d d' : ℤ} {A : Matrix ι ι (𝔸 E)}
    (hA : HasDegreeGe Y.gradeOf Y.gradeOf d' A) (hd : d < d') : Y.degreePart d A = 0 := by
  refine Matrix.ext fun b a ↦ ?_
  rw [degreePart_apply, Matrix.zero_apply, ite_eq_right_iff]
  exact fun h_grade ↦ hA b a (by omega)

omit [Fintype X] in
lemma degreePart_one {d : ℤ} (hd : d ≠ 0) : Y.degreePart d 1 = 0 := by
  refine Matrix.ext fun b a ↦ ?_
  rw [degreePart_apply, Matrix.zero_apply, ite_eq_right_iff]
  exact fun h_grade ↦ one_apply_ne (by rintro rfl; omega)

omit [Fintype X] in
/-- On `U^{≥2}` the part of degree `2` of the matrix in rational coordinates is additive:
`(u u')₂ = u₂ + u'₂`, because `(u - 1) (u' - 1)` raises grades by at least `4`. -/
lemma degreePart_two_ratCoordMatrix_mul {u u' : G E ε}
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hu' : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u' - 1)) :
    Y.degreePart 2 (V.ratCoordMatrix (u * u')) =
      Y.degreePart 2 (V.ratCoordMatrix u) + Y.degreePart 2 (V.ratCoordMatrix u') := by
  have h_high : HasDegreeGe Y.gradeOf Y.gradeOf 4
      ((V.ratCoordMatrix u - 1) * (V.ratCoordMatrix u' - 1)) := hu.mul hu' le_rfl
  have h_expand : V.ratCoordMatrix (u * u') =
      (V.ratCoordMatrix u - 1) * (V.ratCoordMatrix u' - 1) +
        (V.ratCoordMatrix u + V.ratCoordMatrix u') - 1 := by
    rw [map_mul]
    noncomm_ring
  rw [h_expand, map_sub, map_add, map_add, Y.degreePart_eq_zero h_high (by norm_num),
    Y.degreePart_one two_ne_zero, zero_add, sub_zero]

omit [Fintype X] in
/-- The shift `𝔢` lowers grades by `2`: its entry `(a, b)` vanishes unless
`gradeOf b = gradeOf a + 2`. -/
lemma shift_apply_eq_zero {a b : ι} (hab : Y.gradeOf b ≠ Y.gradeOf a + 2) : Y.shift a b = 0 := by
  -- The shift vanishes outside the string; on the string its entry `(i, k)` needs `i = k + 1`.
  obtain ⟨x | i, rfl⟩ := Y.indexEquiv.surjective a <;>
    obtain ⟨y | k, rfl⟩ := Y.indexEquiv.surjective b
  · simp [shift]
  · simp [shift]
  · simp [shift]
  · have h_ne : (i : ℕ) ≠ k + 1 := by
      rw [gradeOf_inr, gradeOf_inr] at hab
      omega
    simp [shift, h_ne]

omit [Fintype X] in
/-- Let `𝔢 = Y.shift` be the matrix that kills `X` and the last string vector and sends each string
vector to a multiple of the next one, so that it lowers grades by `2`. Then for every adelic matrix
`A` on the basis of `V`, `tr (𝔢 A) = tr (𝔢 A₂)`, where `A₂ = Y.degreePart 2 A` keeps only the
entries `(b, a)` with `gradeOf b = gradeOf a + 2`. -/
lemma trace_shift_mul (A : Matrix ι ι (𝔸 E)) :
    (Y.shift * A).trace = (Y.shift * Y.degreePart 2 A).trace := by
  simp only [trace, diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : Y.gradeOf b = Y.gradeOf a + 2 <;>
    simp [degreePart_apply, hab, Y.shift_apply_eq_zero]

/-- The matrix in rational coordinates of a point of `H` commutes with the shift `𝔢`. -/
lemma commute_shift_ratCoordMatrix_inclX (a : G E (1 : X → ℤˣ)) :
    Commute Y.shift (V.ratCoordMatrix (Y.inclX a)) := by
  simp [commute_iff_eq, ratCoordMatrix_inclX, shift, ← submatrix_map, fromBlocks_map,
    submatrix_mul_equiv, fromBlocks_multiply]

/-- Conjugation by an element `r` of `R` keeps the property that the matrix of `u`, minus `1`,
raises grades by at least `d`. -/
lemma hasDegreeGe_conj {d : ℤ} {r u : G E ε} (hr : r ∈ Y.besselGroup)
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf d (V.ratCoordMatrix u - 1)) :
    HasDegreeGe Y.gradeOf Y.gradeOf d (V.ratCoordMatrix (r * u * r⁻¹) - 1) := by
  have h_conj : V.ratCoordMatrix (r * u * r⁻¹) - 1 =
      V.ratCoordMatrix r * (V.ratCoordMatrix u - 1) * V.ratCoordMatrix r⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have h_left :
      HasDegreeGe Y.gradeOf Y.gradeOf d (V.ratCoordMatrix r * (V.ratCoordMatrix u - 1)) :=
    (Y.hasDegreeGe_zero_of_mem_besselGroup hr).mul hu (zero_add d).ge
  rw [h_conj]
  exact h_left.mul (Y.hasDegreeGe_zero_of_mem_besselGroup (inv_mem hr)) (add_zero d).ge

variable [WeilData E]

/-- The function `ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` on `G`, where `ψ` is the standard additive character,
`ȷ` is the element of the Weil data, `𝔢 = Y.shift`, and `u` stands for its matrix in rational
coordinates. -/
def unipotentChar (u : G E ε) : ℂ :=
  stdAddChar E (↑(WeilData.j / 2 : E) * (Y.shift * V.ratCoordMatrix u).trace)

omit [Fintype X] in
@[fun_prop]
lemma continuous_unipotentChar : Continuous Y.unipotentChar := by
  have h_mat : Continuous V.ratCoordMatrix := V.isEmbedding_ratCoordMatrix.continuous
  exact continuous_subtype_val.comp (continuous_stdAddChar.comp (by fun_prop))

omit [Fintype X] in
/-- For a grading `Y` presenting `V` as `X ⊕ J_s`, and Weil data on `E`, consider
`ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` (`Y.unipotentChar`, with `𝔢 = Y.shift` and `u` taken as its matrix in
rational coordinates). This function is multiplicative on elements `u` of `G` for which `u - 1`
raises grades by at least `2`: `ψ_U (u u') = ψ_U (u) ψ_U (u')`. So on `U^{≥2}(𝔸)` the function `ψ_U`
is a character. -/
lemma unipotentChar_mul {u u' : G E ε}
    (hu : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hu' : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u' - 1)) :
    Y.unipotentChar (u * u') = Y.unipotentChar u * Y.unipotentChar u' := by
  have h_trace : (Y.shift * V.ratCoordMatrix (u * u')).trace =
      (Y.shift * V.ratCoordMatrix u).trace + (Y.shift * V.ratCoordMatrix u').trace := by
    rw [trace_shift_mul, Y.degreePart_two_ratCoordMatrix_mul hu hu', mul_add, trace_add,
      ← trace_shift_mul,
      ← trace_shift_mul]
  rw [unipotentChar, h_trace, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, unipotentChar,
    unipotentChar]

omit [Fintype X] in
/-- For a grading `Y` presenting `V` as `X ⊕ J_s`, and Weil data on `E`, the function
`ψ_U (u) = ψ (½ ȷ tr (𝔢 u))` (`Y.unipotentChar`, with `𝔢 = Y.shift`) equals `1` at every rational
point `u ∈ V.Γ` of `G`, not only on the unipotent part. -/
lemma unipotentChar_of_mem_Gamma {u : G E ε} (hu : u ∈ V.Γ) : Y.unipotentChar u = 1 := by
  choose a ha using (Space.mem_Gamma_iff_ratCoordMatrix.mp hu :
    ∀ i k : ι, ∃ c : E, toAdele c = V.ratCoordMatrix u i k)
  have h_mat : V.ratCoordMatrix u = (of a).map toAdele := Matrix.ext fun i k ↦ (ha i k).symm
  rw [unipotentChar, shift, h_mat, ← Matrix.map_mul, ← AddMonoidHom.map_trace, ← map_mul,
    stdAddChar_toAdele, Circle.coe_one]

/-- The function `ψ_U` is invariant under conjugation by `H(𝔸)`. -/
lemma unipotentChar_conj (a : G E (1 : X → ℤˣ)) (u : G E ε) :
    Y.unipotentChar (Y.inclX a * u * (Y.inclX a)⁻¹) = Y.unipotentChar u := by
  have h_trace : (Y.shift * V.ratCoordMatrix (Y.inclX a * u * (Y.inclX a)⁻¹)).trace =
      (Y.shift * V.ratCoordMatrix u).trace :=
    calc (Y.shift * V.ratCoordMatrix (Y.inclX a * u * (Y.inclX a)⁻¹)).trace
        = (V.ratCoordMatrix (Y.inclX a) *
            (Y.shift * V.ratCoordMatrix u * V.ratCoordMatrix (Y.inclX a)⁻¹)).trace := by
          rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc,
            (Y.commute_shift_ratCoordMatrix_inclX a).eq, mul_assoc, mul_assoc, mul_assoc]
      _ = (Y.shift * V.ratCoordMatrix u).trace := by
          rw [trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [unipotentChar, h_trace, unipotentChar]

/-! ### Equivariant functions and the function `𝒲_φ` -/

/-- A function `W` on `R(𝔸)` is `ψ_U`-equivariant if it is continuous, left invariant under `R(F)`
(a function on `[R] = R(F) \ R(𝔸)`), and `W (u r) = ψ_U (u) W (r)` for `u ∈ U^{≥2}(𝔸)`. -/
structure IsEquivariant (W : Y.besselGroup → ℂ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous W
  /-- The function is left invariant under `R(F)`. -/
  rat_mul : ∀ γ : Y.besselGroup, (γ : G E ε) ∈ V.Γ → ∀ r : Y.besselGroup, W (γ * r) = W r
  /-- The function transforms by `ψ_U` under `U^{≥2}(𝔸)`. -/
  unipotent_mul : ∀ u : Y.besselGroup,
    HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1) →
      ∀ r : Y.besselGroup, W (u * r) = Y.unipotentChar u * W r

variable {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) X κ e)

/-- The function `𝒲_φ (u h) = ψ_U (u) (φ (h_fin), π_X (h_∞) v_*)` on `R(𝔸)`. The vector `v_*` enters
through the linear form `t = (·, v_*)`. The values of `φ` transform under `ȟ = ᵗh⁻¹`
(`conjWeylRep`), and `(ȟ ζ, π_X (h) v) = (ζ, v)`, so the second factor is `t (ȟ_∞⁻¹ φ (h_fin))`,
which is `algFormCoeff 1 t φ h`. -/
def sourceFn (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) X κ e)
    (r : Y.besselGroup) : ℂ :=
  Y.unipotentChar (r * (Y.inclX (Y.leviPart r))⁻¹) * algFormCoeff 1 t φ (Y.leviPart r)

/-- Let `u` lie in the unipotent subgroup `U = Y.unipotent`, and let `a` lie in `H`, the adelic
unitary group of the standard definite space on `X`, embedded by `inclX`. Then the source function
`𝒲_φ = Y.sourceFn t φ` of the algebraic form `φ` satisfies
`𝒲_φ (u a) = ψ_U (u) · algFormCoeff 1 t φ a`, where `ψ_U = Y.unipotentChar` and the second factor is
`t (ρ(a_∞⁻¹) φ(a_fin))` with `ρ = conjWeylRep`. For `t = (·, v_*)` this is the formula
`𝒲_φ (u a) = ψ_U (u) (φ (a_fin), π_X (a_∞) v_*)`. -/
lemma sourceFn_mul {u : G E ε} (hu : u ∈ Y.unipotent) (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn t φ ⟨u * Y.inclX a,
        mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ =
      Y.unipotentChar u * algFormCoeff 1 t φ a := by
  rw [sourceFn, Y.leviPart_mul_inclX hu a, mul_inv_cancel_right]

/-- This is the case `t = gramForm v` of `New.Grading.sourceFn_mul`, where `v` stands for the
complex conjugate of `v_*` and `gramForm` is the Gram pairing `(ξ, η) ↦ ξ* G η`. Let `u` lie in the
unipotent subgroup `Y.unipotent`, and let `a` lie in the adelic unitary group of the standard
definite space on `X`, embedded by `inclX`. Then the source function of the algebraic form `φ`
satisfies `Y.sourceFn (gramForm v) φ (u a) = ψ_U (u) · gramForm (conjWeylRep κ e a.1 v) (φ.1 a.2)`,
where `a.1` is the infinite (real) part of `a` and `a.2` is its finite part. -/
lemma sourceFn_gramForm_mul_inclX (v : WeylIndex X κ → ℂ) {u : G E ε} (hu : u ∈ Y.unipotent)
    (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn (gramForm v) φ ⟨u * Y.inclX a,
        mul_mem (Y.unipotent_le_besselGroup hu) (Y.inclX_mem_besselGroup a)⟩ =
      Y.unipotentChar u * gramForm (conjWeylRep κ e a.1 v) (φ.1 a.2) := by
  have h_invariant : gramForm (conjWeylRep κ e a.1 v) (φ.1 a.2) =
      gramForm v (conjWeylRep κ e a.1⁻¹ (φ.1 a.2)) := by
    -- `conjWeylRep κ e a.1` preserves the Gram product and undoes `conjWeylRep κ e a.1⁻¹`.
    rw [← gramForm_conjWeylRep (e := e) a.1 v, Representation.self_inv_apply]
  rw [Y.sourceFn_mul (gramForm v) φ hu, algFormCoeff_apply, h_invariant]

/-- On `H`, the function `𝒲_φ` is the coefficient function `algFormCoeff 1 t φ` of `φ`. -/
lemma sourceFn_inclX (a : G E (1 : X → ℤˣ)) :
    Y.sourceFn t φ ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = algFormCoeff 1 t φ a := by
  rw [sourceFn, leviPart_inclX, mul_inv_cancel, Y.unipotentChar_of_mem_Gamma (one_mem _), one_mul]

omit [WeilData E] in
/-- The algebraic form `algFormRep κ e a φ` is the right translate `g ↦ φ (g a)`. -/
private lemma algFormRep_apply (a g : Gf E X) (φ : AlgForm (E := E) X κ e) :
    (algFormRep κ e a φ : Gf E X → WeylIndex X κ → ℂ) g =
      (φ : Gf E X → WeylIndex X κ → ℂ) (g * a) := rfl

/-- Right translation of `𝒲_φ` by a finite point of `H` is right translation of `φ`. -/
lemma sourceFn_mul_inclX (r : Y.besselGroup) (a : Gf E X) :
    Y.sourceFn t φ (r * ⟨Y.inclX (1, a), Y.inclX_mem_besselGroup (1, a)⟩) =
      Y.sourceFn t (algFormRep κ e a φ) r := by
  rw [sourceFn, sourceFn, map_mul, leviPart_inclX, map_mul, Subgroup.coe_mul, _root_.mul_inv_rev,
    mul_assoc, mul_inv_cancel_left, algFormCoeff_apply, algFormCoeff_apply, Prod.fst_mul, mul_one,
    Prod.snd_mul, algFormRep_apply]

lemma sourceFn_add (ψ : AlgForm (E := E) X κ e) (r : Y.besselGroup) :
    Y.sourceFn t (φ + ψ) r = Y.sourceFn t φ r + Y.sourceFn t ψ r := by
  rw [sourceFn, map_add, Pi.add_apply, mul_add, sourceFn, sourceFn]

lemma sourceFn_smul (c : ℂ) (r : Y.besselGroup) :
    Y.sourceFn t (c • φ) r = c * Y.sourceFn t φ r := by
  rw [sourceFn, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, sourceFn]

lemma sourceFn_smul_left (c : ℂ) (r : Y.besselGroup) :
    Y.sourceFn (c • t) φ r = c * Y.sourceFn t φ r := by
  rw [sourceFn, sourceFn, algFormCoeff_apply, algFormCoeff_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- If `X^⊥` (the string) has odd rank `s`, so that `U = U^{≥2}`, then `𝒲_φ = Y.sourceFn t φ` is a
`ψ_U`-equivariant function on `[R]`. Here `𝒲_φ (u h) = ψ_U (u) (φ (h_fin), π_X (h_∞) v_*)`, with
`t = (·, v_*)`. Equivariant means continuous, left `R(F)`-invariant, and
`𝒲_φ (u r) = ψ_U (u) 𝒲_φ (r)` for `u ∈ U^{≥2}(𝔸)`. -/
lemma isEquivariant_sourceFn (hs : Odd s) (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ)
    (φ : AlgForm (E := E) X κ e) : Y.IsEquivariant (Y.sourceFn t φ) := by
  have h_aut : (stdSpace E X).IsAutomorphic (algFormCoeff 1 t φ) :=
    Space.isAutomorphic_algFormCoeff φ
  have h_deg (r : Y.besselGroup) : HasDegreeGe Y.gradeOf Y.gradeOf 2
      (V.ratCoordMatrix (r * (Y.inclX (Y.leviPart r))⁻¹) - 1) :=
    Y.hasDegreeGe_two_of_odd hs (Y.mul_inv_inclX_leviPart_mem r)
  -- Write `r = u a` with `u` in `U = U^{≥2}` and `a` in `H`. Then `𝒲_φ` is continuous, the factor
  -- `ψ_U (u)` is multiplicative in `r`, and rational points act trivially on both factors.
  have h_mul (p r : Y.besselGroup) :
      Y.unipotentChar (↑(p * r) * (Y.inclX (Y.leviPart (p * r)))⁻¹) =
        Y.unipotentChar (p * (Y.inclX (Y.leviPart p))⁻¹) *
          Y.unipotentChar (r * (Y.inclX (Y.leviPart r))⁻¹) := by
    -- The factor in `U` of `p r` is that of `p` times a conjugate under `H` of that of `r`.
    have h_factor : (↑(p * r) : G E ε) * (Y.inclX (Y.leviPart (p * r)))⁻¹ =
        ((p : G E ε) * (Y.inclX (Y.leviPart p))⁻¹) *
          (Y.inclX (Y.leviPart p) * ((r : G E ε) * (Y.inclX (Y.leviPart r))⁻¹) *
            (Y.inclX (Y.leviPart p))⁻¹) := by
      rw [map_mul, map_mul, Subgroup.coe_mul]
      group
    rw [h_factor, Y.unipotentChar_mul (h_deg p)
      (Y.hasDegreeGe_conj (Y.inclX_mem_besselGroup _) (h_deg r)), Y.unipotentChar_conj]
  refine { continuous := ?_, rat_mul := fun γ hγ r ↦ ?_, unipotent_mul := fun u hu r ↦ ?_ }
  · have h_cont : Continuous (algFormCoeff 1 t φ) := h_aut.continuous
    unfold sourceFn
    fun_prop
  · have h_levi : Y.leviPart γ ∈ (stdSpace E X).Γ := Y.leviPart_mem_Gamma hγ
    obtain ⟨h_inclX_rat, -⟩ := Y.inclX_mem_ratBessel h_levi
    rw [sourceFn, h_mul, Y.unipotentChar_of_mem_Gamma (mul_mem hγ (inv_mem h_inclX_rat)), one_mul,
      map_mul, h_aut.rat_mul _ h_levi, sourceFn]
  · have h_levi : Y.leviPart u = 1 :=
      Y.leviPart_eq_one_iff.mpr (Y.mem_unipotent.mpr fun b a h_lt ↦ hu b a (by omega))
    rw [sourceFn, h_mul, map_mul, h_levi, map_one, inv_one, mul_one, one_mul, mul_assoc, sourceFn]

variable {Y t φ} in
/-- Let the grading `Y` of `V` have a string of odd length `s`, so that `U = U^{≥2}`. A
`ψ_U`-equivariant function `W` on `R(𝔸)` that agrees on `H` with `algFormCoeff 1 t φ`, the values
of `𝒲_φ` there, is `𝒲_φ`. -/
lemma IsEquivariant.eq_sourceFn {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W) (hs : Odd s)
    (h_levi : ∀ a : G E (1 : X → ℤˣ),
      W ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩ = algFormCoeff 1 t φ a) :
    W = Y.sourceFn t φ := by
  funext ⟨r, hr⟩
  -- Write `r = u a` with `u` in `U` and `a` in `H`.
  obtain ⟨u, hu, a, rfl⟩ : ∃ u ∈ Y.unipotent, ∃ a : G E (1 : X → ℤˣ), r = u * Y.inclX a :=
    Y.exists_unipotent_mul_inclX hr
  rw [Y.sourceFn_mul t φ hu, ← h_levi]
  exact hW.unipotent_mul ⟨u, Y.unipotent_le_besselGroup hu⟩ (Y.hasDegreeGe_two_of_odd hs hu)
    ⟨Y.inclX a, Y.inclX_mem_besselGroup a⟩

/-- The group `R(F_∞)` of real points of `R`. -/
def besselReal : Subgroup (GInf E ε) := Y.besselGroup.comap (MonoidHom.inl (GInf E ε) (Gf E ι))

/-- The group `R(F_∞)` of real points of `R` is closed. -/
instance : IsClosed (Y.besselReal : Set (GInf E ε)) :=
  (inferInstance : IsClosed (Y.besselGroup : Set (G E ε))).preimage (Continuous.prodMk_left 1)

end New.Grading

end

end GrhPort4

-- Lib.Weil.Periods.RealAndFinitePoints
section GrhPort5

/-!
# Real and finite points of the Bessel group

The Bessel group `R(𝔸)` splits as `R(F_∞) × R(𝔸_fin)`, and both factors are unimodular. A function
on `R(𝔸)` that is supported on one coset of a level in the finite variable, and depends there only
on the real variable, has an integral that reduces to `R(F_∞)`.

Notions used in the statements:
* `G E ε = GInf E ε × Gf E ι` is the adelic unitary group `G(𝔸) = G_∞ × G_f`.
* `Y.besselGroup` is the Bessel (Fourier–Jacobi) subgroup `R(𝔸)` of the grading
  `Y : Grading V N X s` of the space `V : Space E ι ε` over the CM field `E` (both defined in
  earlier files); its real points `R(F_∞)` are `Y.besselReal`, and its finite points `R(𝔸_fin)` are
  `Y.besselFin`.
* A level `K` (`IsLevel K`) is an open subgroup of `G_f` inside the standard compact subgroup.
-/

open MeasureTheory Measure

noncomputable section

/-- If the product `μ × η` of two nonzero σ-finite measures on groups `A` and `B` is right
invariant, then both factors are right invariant. -/
lemma New.isMulRightInvariant_of_prod {A B : Type*} [Group A] [MeasurableSpace A] [MeasurableMul A]
    [Group B] [MeasurableSpace B] [MeasurableMul B] {μ : Measure A} {η : Measure B}
    [SigmaFinite μ] [SigmaFinite η] [NeZero μ] [NeZero η]
    (h_prod : (μ.prod η).IsMulRightInvariant) :
    μ.IsMulRightInvariant ∧ η.IsMulRightInvariant := by
  -- Right translation by `(a, b)` keeps the measure of a rectangle `S × T`.
  have h_rect (a : A) (b : B) {S : Set A} {T : Set B} (hS : MeasurableSet S)
      (hT : MeasurableSet T) :
      μ ((fun x : A ↦ x * a) ⁻¹' S) * η ((fun y : B ↦ y * b) ⁻¹' T) = μ S * η T := by
    have h_meas : Measurable fun q : A × B ↦ q * (a, b) :=
      (measurable_fst.mul_const a).prodMk (measurable_snd.mul_const b)
    have h_preimage : (fun q : A × B ↦ q * (a, b)) ⁻¹' (S ×ˢ T) =
        ((fun x : A ↦ x * a) ⁻¹' S) ×ˢ ((fun y : B ↦ y * b) ⁻¹' T) := Set.ext fun q ↦ by simp
    calc _ = μ.prod η ((fun q : A × B ↦ q * (a, b)) ⁻¹' (S ×ˢ T)) := by rw [h_preimage, prod_prod]
      _ = (μ.prod η).map (fun q : A × B ↦ q * (a, b)) (S ×ˢ T) :=
        (Measure.map_apply h_meas (hS.prod hT)).symm
      _ = μ S * η T := by rw [map_mul_right_eq_self, prod_prod]
  -- Take `a = 1` or `b = 1` and cancel a side of finite positive measure.
  obtain ⟨U, hU_meas, -, hU_pos, hU_fin⟩ :
      ∃ U : Set A, MeasurableSet U ∧ U ⊆ Set.univ ∧ 0 < μ U ∧ μ U < ⊤ :=
    μ.exists_subset_measure_lt_top MeasurableSet.univ (measure_univ_pos.2 (NeZero.ne μ))
  obtain ⟨V, hV_meas, -, hV_pos, hV_fin⟩ :
      ∃ V : Set B, MeasurableSet V ∧ V ⊆ Set.univ ∧ 0 < η V ∧ η V < ⊤ :=
    η.exists_subset_measure_lt_top MeasurableSet.univ (measure_univ_pos.2 (NeZero.ne η))
  constructor
  · refine (forall_measure_preimage_mul_right_iff μ).1 fun a S hS ↦ ?_
    have h_left : μ ((fun x : A ↦ x * a) ⁻¹' S) * η V = μ S * η V := by
      simpa only [mul_one, Set.preimage_id'] using h_rect a 1 hS hV_meas
    exact (ENNReal.mul_left_inj hV_pos.ne' hV_fin.ne).1 h_left
  · refine (forall_measure_preimage_mul_right_iff η).1 fun b T hT ↦ ?_
    have h_right : μ U * η ((fun y : B ↦ y * b) ⁻¹' T) = μ U * η T := by
      simpa only [mul_one, Set.preimage_id'] using h_rect 1 b hU_meas hT
    exact (ENNReal.mul_right_inj hU_pos.ne' hU_fin.ne).1 h_right

namespace New.Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- A real point `x` lies in `R(F_∞)` if and only if `(x, 1)` lies in the Bessel group `R(𝔸)`. -/
private lemma mem_besselReal_iff {x : GInf E ε} :
    x ∈ Y.besselReal ↔ ((x, 1) : G E ε) ∈ Y.besselGroup := Iff.rfl

/-- A finite point `t` lies in `R(𝔸_fin)` if and only if `(1, t)` lies in the Bessel group
`R(𝔸)`. -/
private lemma mem_besselFin_iff {t : Gf E ι} :
    t ∈ Y.besselFin ↔ ((1, t) : G E ε) ∈ Y.besselGroup := Iff.rfl

/-- A real point `s` and a finite point `t` of the Bessel group `R(𝔸)` give the point `(s, t)` of
`R(𝔸)`. -/
lemma mk_mem_besselGroup (z : Y.besselReal × Y.besselFin) :
    (((z.1 : GInf E ε), (z.2 : Gf E ι)) : G E ε) ∈ Y.besselGroup := by
  -- `(s, t) = (s, 1) (1, t)`, and both factors lie in the Bessel group.
  simpa using mul_mem (Y.mem_besselReal_iff.mp z.1.prop) (Y.mem_besselFin_iff.mp z.2.prop)

/-- The real component `r_∞` of a point `r` of the Bessel group `R(𝔸)` is a real point of the
Bessel group. -/
lemma fst_mem_besselReal (r : Y.besselGroup) : (r : G E ε).1 ∈ Y.besselReal := by
  -- `(r_∞, 1) = r (1, r_fin)⁻¹`, and `(1, r_fin)` lies in the Bessel group.
  have h_fin : ((1 : GInf E ε), (r : G E ε).2) ∈ Y.besselGroup :=
    Y.mem_besselFin_iff.mp (Y.snd_mem_besselFin r.prop)
  simpa [Y.mem_besselReal_iff, Prod.mul_def] using mul_mem r.prop (inv_mem h_fin)

/-- The decomposition `R(𝔸) = R(F_∞) × R(𝔸_fin)`: the map `(s, t) ↦ (s, t)` from the real points
times the finite points of the Bessel group to the Bessel group, as an isomorphism of
topological groups. -/
def besselProdEquiv : Y.besselReal × Y.besselFin ≃ₜ* Y.besselGroup where
  toFun z := ⟨(z.1.1, z.2.1), Y.mk_mem_besselGroup z⟩
  invFun r := (⟨r.1.1, Y.fst_mem_besselReal r⟩, ⟨r.1.2, Y.snd_mem_besselFin r.2⟩)
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The image of the product of the Haar measures of `R(F_∞)` and `R(𝔸_fin)` is a Haar measure
on `R(𝔸)`. -/
lemma isHaarMeasure_map_besselProdEquiv :
    ((haar.prod haar).map Y.besselProdEquiv : Measure Y.besselGroup).IsHaarMeasure :=
  have : (haar.prod haar : Measure (Y.besselReal × Y.besselFin)).IsHaarMeasure :=
    prod.instIsHaarMeasure haar haar
  Y.besselProdEquiv.isHaarMeasure_map _

/-- The groups `R(F_∞)` and `R(𝔸_fin)` of real and finite points of the Bessel subgroup `R` are
unimodular: their left Haar measures are right invariant. -/
theorem isMulRightInvariant_haar_besselReal_besselFin [Fintype X] :
    (haar : Measure Y.besselReal).IsMulRightInvariant ∧
    (haar : Measure Y.besselFin).IsMulRightInvariant := by
  -- The group `R(𝔸)` is unimodular and is the product of the two groups.
  let ν : Measure Y.besselGroup := (haar.prod haar).map Y.besselProdEquiv
  have : ν.IsHaarMeasure := Y.isHaarMeasure_map_besselProdEquiv
  have h_right : ν.IsMulRightInvariant := by
    rw [isMulLeftInvariant_eq_smul ν haar]
    infer_instance
  -- Pulling `ν` back along the isomorphism gives the product measure.
  have h_emb : MeasurableEmbedding Y.besselProdEquiv :=
    Y.besselProdEquiv.toHomeomorph.measurableEmbedding
  have h_prod : (haar.prod haar : Measure (Y.besselReal × Y.besselFin)).IsMulRightInvariant := by
    rw [← h_emb.comap_map (haar.prod haar)]
    exact IsMulRightInvariant.comap ν (f := Y.besselProdEquiv.toMulEquiv.toMonoidHom) h_emb
  exact isMulRightInvariant_of_prod h_prod

/-- Let `K` be a level and `J = R(𝔸_fin) ∩ K`. There is a constant `c ≠ 0`, the volume of `J`
for compatible Haar measures, with this property. Let `t₀` be a point of `R(𝔸_fin)`, and let `f`
be integrable on `R(𝔸)`, vanish off `R(F_∞) × t₀ J` and equal `a s` at the points `(s, t)` of this
set. Then `a` is integrable on `R(F_∞)` and `∫_{R(𝔸)} f = c ∫_{R(F_∞)} a`. -/
lemma exists_integral_eq_mul_integral_besselReal (K : Subgroup (Gf E ι)) [hK : IsLevel K] :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (t₀ : Y.besselFin) {f : Y.besselGroup → ℂ} {a : Y.besselReal → ℂ},
      (∀ (s : Y.besselReal) (t : Y.besselFin), f (Y.besselProdEquiv (s, t₀ * t)) =
        a s * (K : Set (Gf E ι)).indicator 1 (t : Gf E ι)) →
      Integrable f haar →
        Integrable a haar ∧
        ∫ r : Y.besselGroup, f r ∂haar = c * ∫ s : Y.besselReal, a s ∂haar := by
  -- The image `ν` of the product Haar measure is a Haar measure on `R(𝔸)`, so a multiple of `haar`.
  let ν : Measure Y.besselGroup := (haar.prod haar).map Y.besselProdEquiv
  have : ν.IsHaarMeasure := Y.isHaarMeasure_map_besselProdEquiv
  obtain ⟨c, hc_pos, h_haar⟩ : ∃ c : NNReal, 0 < c ∧ haar = c • ν := ⟨haarScalarFactor haar ν,
    haarScalarFactor_pos_of_isHaarMeasure haar ν, isMulLeftInvariant_eq_smul haar ν⟩
  have h_emb : MeasurableEmbedding Y.besselProdEquiv :=
    Y.besselProdEquiv.toHomeomorph.measurableEmbedding
  let J : Set Y.besselFin := Subtype.val ⁻¹' K
  have hJ_open : IsOpen J := hK.isOpen.preimage continuous_subtype_val
  have hJ_compact : IsCompact J :=
    (IsClosed.isClosedEmbedding_subtypeVal inferInstance).isCompact_preimage hK.isCompact
  have hJ_pos : haar J ≠ 0 := hJ_open.measure_ne_zero haar ⟨1, one_mem K⟩
  refine ⟨c * haar.real J, ?_, fun t₀ f a h_eq hf ↦ ?_⟩
  · simp [hc_pos.ne', Measure.real, ENNReal.toReal_eq_zero_iff, hJ_pos, hJ_compact.measure_ne_top]
  -- Translate by `t₀`; in the coordinates `(s, t)` the function is a product.
  let τ : Y.besselGroup := Y.besselProdEquiv (1, t₀)
  have h_prod (p : Y.besselReal × Y.besselFin) :
      f (τ * Y.besselProdEquiv p) = a p.1 * J.indicator 1 p.2 := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, h_eq]
    rfl
  have h_int : Integrable (fun p : Y.besselReal × Y.besselFin ↦ a p.1 * J.indicator 1 p.2)
      (haar.prod haar) := by
    have hf_τ : Integrable (fun r : Y.besselGroup ↦ f (τ * r)) (c • ν) := by
      simpa only [← h_haar] using hf.comp_mul_left τ
    rw [ENNReal.smul_def, integrable_smul_measure (mod_cast hc_pos.ne') ENNReal.coe_ne_top,
      h_emb.integrable_map_iff] at hf_τ
    simpa only [Function.comp_def, h_prod] using hf_τ
  obtain ⟨t, ht, h_slice⟩ :
      ∃ t ∈ J, Integrable (fun s : Y.besselReal ↦ a s * J.indicator 1 t) haar :=
    exists_mem_of_measure_ne_zero_of_ae hJ_pos (ae_restrict_of_ae h_int.prod_left_ae)
  refine ⟨by simpa [ht] using h_slice, ?_⟩
  calc ∫ r, f r ∂haar = ∫ r, f (τ * r) ∂c • ν := by rw [← h_haar, integral_mul_left_eq_self]
    _ = c * ∫ p : Y.besselReal × Y.besselFin, a p.1 * J.indicator 1 p.2 ∂haar.prod haar := by
        simp only [integral_smul_nnreal_measure, ν, h_emb.integral_map, h_prod, NNReal.smul_def,
          Complex.real_smul]
    _ = (c * haar.real J : ℝ) * ∫ s : Y.besselReal, a s ∂haar := by
        simp [integral_prod_mul, integral_indicator hJ_open.measurableSet, mul_assoc, mul_comm,
          Set.univ_inter]

end New.Grading

end

end GrhPort5

-- New.Appendix.DiscreteSeries.MinorSecondOrder
section GrhPort6

/-!
# One minor of a product of three exponentials, to second order

For an orthogonal projection `Q` and small matrices `A₁`, `A₂`, `A₃` we expand
`log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` to second order. The rest vanishes to order three in
the `Aᵢ` and to order two in their parts that cross `Q`; Schwarz's lemma turns this into the bound
`O(δ ζ²)`, where `δ` bounds the `Aᵢ` and `ζ` bounds the commutators `⁅Q, Aᵢ⁆`. All norms are
Hilbert–Schmidt (Frobenius) norms, and no constant depends on the dimension.

The main result is `exists_det_one_add_proj_mul_eq_exp`. The order three is obtained by direct
estimates of the exponential series and of the integral that defines the logarithm. The rest
`logMinorRemainder` is a principal logarithm, holomorphic in the factor `τ` that scales the crossing
parts, and Schwarz's lemma is applied in `τ`.

Notions from other files:
* `logOneAdd M = ∫ s in 0..1, (1 + s M)⁻¹ M` is the matrix logarithm `log (1 + M)`, used for
  `‖M‖ ≤ 1 / 2`.
* `IsStarProjection Q` says that `Q` is an orthogonal projection: self-adjoint and idempotent.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

noncomputable section

open Matrix Norms.Frobenius Complex

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {Q A A₁ A₂ A₃ L L' M S S' Y Y' : Matrix n n ℂ}
  {δ ζ ρ ρ' : ℝ}

/-! ### Expansion of a determinant to second order -/

/-- For a matrix `A` of Frobenius norm at most `1 / 2`, the exponential series after its terms of
order at most two is `A` times a matrix `R` of norm at most `‖A‖ ^ 2`. -/
lemma exists_exp_eq_add_mul (hA : ‖A‖ ≤ 1 / 2) :
    ∃ R : Matrix n n ℂ, NormedSpace.exp A = 1 + A + (2 : ℂ)⁻¹ • (A * A) + A * R ∧
      ‖R‖ ≤ ‖A‖ ^ 2 := by
  let term (k : ℕ) : Matrix n n ℂ := ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 2)
  have h_geometric : HasSum (fun k : ℕ ↦ ‖A‖ ^ 2 / 2 / 2 ^ k) (‖A‖ ^ 2) := hasSum_geometric_two' _
  have h_term (k : ℕ) : ‖term k‖ ≤ ‖A‖ ^ 2 / 2 / 2 ^ k :=
    calc ‖term k‖ ≤ 2⁻¹ * (‖A‖ ^ k * ‖A‖ ^ 2) := by
          rw [norm_smul, norm_inv, norm_natCast, ← pow_add]
          gcongr
          · exact_mod_cast Nat.factorial_le (show 2 ≤ k + 3 by omega)
          · exact norm_pow_le' A (by omega)
      _ ≤ 2⁻¹ * ((1 / 2) ^ k * ‖A‖ ^ 2) := by gcongr
      _ = ‖A‖ ^ 2 / 2 / 2 ^ k := by
          rw [_root_.one_div_pow]
          ring
  have h_summable : Summable term := .of_norm_bounded h_geometric.summable h_term
  refine ⟨∑' k, term k, ?_, tsum_of_norm_bounded h_geometric h_term⟩
  have h_tail : HasSum (fun k : ℕ ↦ ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 3))
      (A * ∑' k, term k) := by
    simpa only [term, mul_smul_comm, ← pow_succ'] using h_summable.hasSum.mul_left A
  have h_tail_exp : HasSum (fun k : ℕ ↦ ((k + 3).factorial : ℂ)⁻¹ • A ^ (k + 3))
      (NormedSpace.exp A - ∑ k ∈ Finset.range 3, (k.factorial : ℂ)⁻¹ • A ^ k) :=
    (hasSum_nat_add_iff' 3).2 (NormedSpace.exp_series_hasSum_exp' A)
  rw [← h_tail_exp.unique h_tail]
  simp [Finset.sum_range_succ, pow_two]

/-- For `‖M‖ ≤ 1 / 2` in Frobenius norm and `0 ≤ s ≤ 1`, the trace of `(1 + s M)⁻¹ M` is
`tr M - s tr M²` up to an error of at most `2 ‖M‖³`. -/
lemma norm_trace_inv_one_add_smul_mul_sub_le (hM : ‖M‖ ≤ 2⁻¹) {s : ℝ} (hs_nonneg : 0 ≤ s)
    (hs_le : s ≤ 1) :
    ‖((1 + s • M)⁻¹ * M).trace - (M.trace - s * (M * M).trace)‖ ≤ 2 * ‖M‖ ^ 3 := by
  -- With `V = (1 + s M)⁻¹` we have `V M = M - s M² + s² M² V M`.
  have h_smul : ‖s • M‖ ≤ ‖M‖ := norm_smul_le_of_le_one s le_rfl ⟨hs_nonneg, hs_le⟩
  set V : Matrix n n ℂ := (1 + s • M)⁻¹
  have h_small : ‖s • M‖ ≤ 2⁻¹ := h_smul.trans hM
  have h_near : ‖V - 1‖ ≤ 1 := by linarith [norm_inv_one_add_sub_one_le h_small]
  have h_expand : V * M - (M - s • M * M) = s • M * (s • M) * (V * M) := by
    have h_mul : (1 + s • M) * V = 1 := one_add_mul_inv_one_add (h_small.trans_lt two_inv_lt_one)
    generalize s • M = N at h_mul ⊢
    linear_combination (norm := noncomm_ring) (1 - N) * h_mul * M
  have hVM : ‖V * M‖ ≤ 2 * ‖M‖ :=
    calc ‖V * M‖ = ‖M + (V - 1) * M‖ := by rw [sub_one_mul, add_sub_cancel]
      _ ≤ 2 * ‖M‖ := by grw [norm_add_le, norm_mul_le, h_near, one_mul, two_mul]
  calc ‖(V * M).trace - (M.trace - s * (M * M).trace)‖
      = ‖(s • M * (s • M) * (V * M)).trace‖ := by
        rw [← h_expand, trace_sub, trace_sub, smul_mul_assoc, trace_smul, real_smul]
    _ ≤ ‖M‖ * ‖M‖ * (2 * ‖M‖) := norm_trace_mul_le (norm_mul_le_of_le h_smul h_smul) hVM
    _ = 2 * ‖M‖ ^ 3 := by ring

/-- For a matrix `M` of Frobenius norm at most `1 / 2`, the trace of the matrix logarithm
`logOneAdd M = log (1 + M)` is `tr M - tr M² / 2` up to an error of at most `2 ‖M‖³`. -/
lemma norm_trace_logOneAdd_sub_le (hM : ‖M‖ ≤ 2⁻¹) :
    ‖(logOneAdd M).trace - (M.trace - (M * M).trace / 2)‖ ≤ 2 * ‖M‖ ^ 3 := by
  -- Integrate the expansion of `tr ((1 + s M)⁻¹ M)` over `0 ≤ s ≤ 1`.
  have h_int : IntervalIntegrable (fun s : ℝ ↦ ((1 + s • M)⁻¹ * M).trace)
      MeasureTheory.volume 0 1 := by
    simpa only [one_mul] using intervalIntegrable_trace_mul_inv_one_add_smul_mul hM 1
  have h_log : ∫ s : ℝ in 0..1, ((1 + s • M)⁻¹ * M).trace = (logOneAdd M).trace := by
    simpa only [one_mul] using integral_trace_mul_inv_one_add_smul_mul hM 1
  have h_main : ∫ s : ℝ in 0..1, (M.trace - s * (M * M).trace) = M.trace - (M * M).trace / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    simp [div_eq_inv_mul]
  calc ‖(logOneAdd M).trace - (M.trace - (M * M).trace / 2)‖
      = ‖∫ s : ℝ in 0..1, (((1 + s • M)⁻¹ * M).trace - (M.trace - s * (M * M).trace))‖ := by
        rw [intervalIntegral.integral_sub h_int (Continuous.intervalIntegrable (by fun_prop) 0 1),
          h_log, h_main]
    _ ≤ 2 * ‖M‖ ^ 3 * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact norm_trace_inv_one_add_smul_mul_sub_le hM hs.1.le hs.2
    _ = 2 * ‖M‖ ^ 3 := by simp

/-- `IsExpansion Q Y L S ρ` says that `Y = L + S + ⋯` is an expansion in a small quantity `ρ`:
the term `L` is of first order, `Y - L` is of second order, and the rest `Y - L - S` is of third
order when measured by the trace against `Q`, which keeps the bound free of the dimension. -/
structure IsExpansion (Q Y L S : Matrix n n ℂ) (ρ : ℝ) : Prop where
  /-- The term `L` is of first order. -/
  norm_linear_le : ‖L‖ ≤ ρ
  /-- The difference `Y - L` is of second order. -/
  norm_sub_linear_le : ‖Y - L‖ ≤ ρ ^ 2
  /-- The trace of `Q` times the rest is of third order. -/
  norm_trace_rest_le : ‖(Q * (Y - L - S)).trace‖ ≤ ρ ^ 3

lemma IsExpansion.nonneg (h : IsExpansion Q Y L S ρ) : 0 ≤ ρ :=
  (norm_nonneg L).trans h.norm_linear_le

/-- If `Y = L + S + ⋯` is an expansion in `ρ ≤ 1 / 3`, so that `‖L‖ ≤ ρ` and `‖Y - L‖ ≤ ρ ^ 2`,
then `‖Y‖ ≤ 4 ρ / 3`. -/
lemma IsExpansion.norm_le (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) : ‖Y‖ ≤ 4 / 3 * ρ :=
  calc ‖Y‖ ≤ ‖L‖ + ‖Y - L‖ := norm_le_norm_add_norm_sub' Y L
    _ ≤ ρ + ρ ^ 2 := add_le_add h.norm_linear_le h.norm_sub_linear_le
    _ ≤ 4 / 3 * ρ := by nlinarith [h.nonneg]

/-- For an orthogonal projection `Q` and `‖A‖ ≤ ρ ≤ 1 / 2` in Frobenius norm, the series
`exp A - 1 = A + A² / 2 + ⋯` is an expansion in `ρ`: `‖A‖ ≤ ρ`, `‖exp A - 1 - A‖ ≤ ρ ^ 2`, and the
trace of `Q` times the rest `exp A - 1 - A - A² / 2` has norm at most `ρ ^ 3`. -/
lemma isExpansion_exp (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    IsExpansion Q (NormedSpace.exp A - 1) A ((2 : ℂ)⁻¹ • (A * A)) ρ := by
  obtain ⟨R, h_exp, hR_norm⟩ := exists_exp_eq_add_mul (hA.trans hρ)
  have hR : ‖R‖ ≤ ρ ^ 2 := hR_norm.trans (by gcongr)
  have h_rest : NormedSpace.exp A - 1 - A - (2 : ℂ)⁻¹ • (A * A) = A * R := by
    linear_combination (norm := abel) h_exp
  refine ⟨hA, ?_, ?_⟩
  · calc ‖NormedSpace.exp A - 1 - A‖ = ‖(2 : ℂ)⁻¹ • (A * A) + A * R‖ := by
          rw [← h_rest, add_sub_cancel]
      _ ≤ 2⁻¹ * (ρ * ρ) + 1 / 2 * ρ ^ 2 := by
          grw [norm_add_le, norm_smul, norm_mul_le_of_le hA hA, norm_mul_le_of_le (hA.trans hρ) hR]
          simp
      _ = ρ ^ 2 := by ring
  · calc ‖(Q * (NormedSpace.exp A - 1 - A - (2 : ℂ)⁻¹ • (A * A))).trace‖
        = ‖(Q * A * R).trace‖ := by rw [h_rest, mul_assoc]
      _ ≤ ρ * ρ ^ 2 := norm_trace_mul_le (norm_proj_mul_le hQ hA) hR
      _ = ρ ^ 3 := by ring

/-- Expansions multiply. Let `Q` be an orthogonal projection. Let `Y - 1 = L + S + ⋯` be an
expansion in `ρ ≤ 1 / 3`, that is, `‖L‖ ≤ ρ`, `‖Y - 1 - L‖ ≤ ρ²` and
`‖tr Q (Y - 1 - L - S)‖ ≤ ρ³`, and let `Y' - 1 = L' + S' + ⋯` be one in `ρ' ≤ 1 / 3`. Then
`Y Y' - 1 = (L + L') + (S + S' + L L') + ⋯` is an expansion in `ρ + ρ'`. -/
lemma IsExpansion.mul (hQ : IsStarProjection Q) (h : IsExpansion Q (Y - 1) L S ρ)
    (h' : IsExpansion Q (Y' - 1) L' S' ρ') (hρ : ρ ≤ 1 / 3) (hρ' : ρ' ≤ 1 / 3) :
    IsExpansion Q (Y * Y' - 1) (L + L') (S + S' + L * L') (ρ + ρ') := by
  have h_second : Y * Y' - 1 - (L + L') = (Y - 1 - L) + (Y' - 1 - L') + (Y - 1) * (Y' - 1) := by
    noncomm_ring
  have h_third : Q * (Y * Y' - 1 - (L + L') - (S + S' + L * L')) =
      Q * (Y - 1 - L - S) + Q * (Y' - 1 - L' - S') +
        Q * (Y - 1 - L) * (Y' - 1) + Q * L * (Y' - 1 - L') := by
    noncomm_ring
  refine ⟨norm_add_le_of_le h.norm_linear_le h'.norm_linear_le, ?_, ?_⟩
  · calc ‖Y * Y' - 1 - (L + L')‖ ≤ ρ ^ 2 + ρ' ^ 2 + 4 / 3 * ρ * (4 / 3 * ρ') := by
          grw [h_second, norm_add₃_le, h.norm_sub_linear_le, h'.norm_sub_linear_le,
            norm_mul_le_of_le (h.norm_le hρ) (h'.norm_le hρ')]
      _ ≤ (ρ + ρ') ^ 2 := by nlinarith [mul_nonneg h.nonneg h'.nonneg]
  · calc ‖(Q * (Y * Y' - 1 - (L + L') - (S + S' + L * L'))).trace‖
        ≤ ρ ^ 3 + ρ' ^ 3 + ρ ^ 2 * (4 / 3 * ρ') + ρ * ρ' ^ 2 := by
          grw [h_third, trace_add, trace_add, trace_add, norm_add_le, norm_add₃_le,
            h.norm_trace_rest_le, h'.norm_trace_rest_le,
            norm_trace_mul_le (norm_proj_mul_le hQ h.norm_sub_linear_le) (h'.norm_le hρ'),
            norm_trace_mul_le (norm_proj_mul_le hQ h.norm_linear_le) h'.norm_sub_linear_le]
      _ ≤ (ρ + ρ') ^ 3 := by
          nlinarith [mul_nonneg (sq_nonneg ρ) h'.nonneg, mul_nonneg h.nonneg (sq_nonneg ρ')]

/-- Let `Q` be an orthogonal projection and `Y = L + S + ⋯` an expansion in `ρ ≤ 1 / 3`. Then
`det (1 + Q Y)` is the exponential of `tr Q L + tr Q S - tr (Q L)² / 2 + r` with `‖r‖ ≤ 8 ρ³`. -/
lemma IsExpansion.exists_det_one_add_mul_eq_exp (hQ : IsStarProjection Q)
    (h : IsExpansion Q Y L S ρ) (hρ : ρ ≤ 1 / 3) :
    ∃ r : ℂ, (1 + Q * Y).det =
        cexp ((Q * L).trace + ((Q * S).trace - (Q * L * (Q * L)).trace / 2) + r) ∧
      ‖r‖ ≤ 8 * ρ ^ 3 := by
  have hQY : ‖Q * Y‖ ≤ 4 / 3 * ρ := norm_proj_mul_le hQ (h.norm_le hρ)
  have h_small : ‖Q * Y‖ ≤ 2⁻¹ := by linarith
  -- The rest has three parts: that of the logarithm, that of `tr Q Y`, and that of `tr (Q Y)²`.
  let rLog : ℂ := (logOneAdd (Q * Y)).trace - ((Q * Y).trace - (Q * Y * (Q * Y)).trace / 2)
  let rSquare : ℂ := (Q * (Y - L) * (Q * Y)).trace + (Q * L * (Q * (Y - L))).trace
  have h_square : (Q * Y * (Q * Y)).trace = (Q * L * (Q * L)).trace + rSquare := by
    simp only [rSquare, mul_sub, sub_mul, trace_sub]
    ring
  refine ⟨rLog + (Q * (Y - L - S)).trace - rSquare / 2, ?_, ?_⟩
  · rw [det_one_add_eq_exp_trace_logOneAdd h_small]
    congr 1
    simp only [rLog, h_square, mul_sub Q Y, mul_sub Q (Y - L) S, trace_sub]
    ring
  · have hQ_sub : ‖Q * (Y - L)‖ ≤ ρ ^ 2 := norm_proj_mul_le hQ h.norm_sub_linear_le
    have h_log : ‖rLog‖ ≤ 2 * (4 / 3 * ρ) ^ 3 :=
      (norm_trace_logOneAdd_sub_le h_small).trans (by gcongr)
    have h_rSquare : ‖rSquare‖ ≤ ρ ^ 2 * (4 / 3 * ρ) + ρ * ρ ^ 2 :=
      norm_add_le_of_le (norm_trace_mul_le hQ_sub hQY)
        (norm_trace_mul_le (norm_proj_mul_le hQ h.norm_linear_le) hQ_sub)
    calc ‖rLog + (Q * (Y - L - S)).trace - rSquare / 2‖
        ≤ 2 * (4 / 3 * ρ) ^ 3 + ρ ^ 3 + (ρ ^ 2 * (4 / 3 * ρ) + ρ * ρ ^ 2) / 2 := by
          grw [norm_sub_le, norm_add_le, norm_div, Complex.norm_ofNat, h_log,
            h.norm_trace_rest_le, h_rSquare]
      _ ≤ 8 * ρ ^ 3 := by nlinarith [pow_nonneg h.nonneg 3]

/-- The trace of `Q A (1 - Q) B`. For a projection `Q` it involves only the blocks of `A` and `B`
that cross `Q`, that is, that map the range of `Q` to its kernel or the kernel to the range. -/
def crossTrace (Q A B : Matrix n n ℂ) : ℂ := (Q * A * (1 - Q) * B).trace

/-- The crossing trace `tr Q A (1 - Q) B` is `tr Q A B - tr Q A Q B`. -/
lemma crossTrace_eq_trace_sub_trace (Q A B : Matrix n n ℂ) :
    crossTrace Q A B = (Q * (A * B)).trace - (Q * A * (Q * B)).trace := by
  simp [crossTrace, mul_sub, sub_mul, mul_assoc]

/-- The sum of the crossing traces `crossTrace Q Aᵢ Aⱼ = tr Q Aᵢ (1 - Q) Aⱼ` over `i ≤ j`, with the
terms `i = j` halved: `∑ᵢ tr Q Aᵢ (1 - Q) Aᵢ / 2 + ∑_{i < j} tr Q Aᵢ (1 - Q) Aⱼ`. -/
def crossTraceSum (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (crossTrace Q A₁ A₁ + crossTrace Q A₂ A₂ + crossTrace Q A₃ A₃) / 2 +
    crossTrace Q A₁ A₂ + crossTrace Q A₁ A₃ + crossTrace Q A₂ A₃

/-- The determinant `det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`. For an orthogonal projection `Q` it
is the principal minor of `exp A₁ exp A₂ exp A₃` on the range of `Q`. -/
def expMinor (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det

/-- The terms of first and second order in `log (expMinor Q A₁ A₂ A₃)`, namely
`∑ᵢ tr Q Aᵢ + ∑ᵢ tr Q Aᵢ (1 - Q) Aᵢ / 2 + ∑_{i < j} tr Q Aᵢ (1 - Q) Aⱼ`. -/
def logMinorQuadratic (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  (Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃

/-- The principal logarithm of the quotient of the minor `expMinor Q A₁ A₂ A₃` by the exponential
of the main terms `logMinorQuadratic Q A₁ A₂ A₃`. For small `Aᵢ` it is the sum of the terms of order
three and more in `log (expMinor Q A₁ A₂ A₃)`. -/
def logMinorRemainder (Q A₁ A₂ A₃ : Matrix n n ℂ) : ℂ :=
  log (expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃))

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the
exponential of `logMinorQuadratic Q A₁ A₂ A₃ + r` for some `r` with `‖r‖ ≤ 216 ρ³`. -/
lemma exists_expMinor_eq_cexp (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ∃ r : ℂ, expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 216 * ρ ^ 3 := by
  have h_exp {A : Matrix n n ℂ} (hA : ‖A‖ ≤ ρ) :
      IsExpansion Q (NormedSpace.exp A - 1) A ((2 : ℂ)⁻¹ • (A * A)) ρ :=
    isExpansion_exp hQ hA (by linarith)
  have hρ_le_third : ρ ≤ 1 / 3 := by linarith
  let L : Matrix n n ℂ := A₁ + A₂ + A₃
  let S : Matrix n n ℂ :=
    (2 : ℂ)⁻¹ • (A₁ * A₁) + (2 : ℂ)⁻¹ • (A₂ * A₂) + A₁ * A₂ + (2 : ℂ)⁻¹ • (A₃ * A₃) + (A₁ + A₂) * A₃
  have h_product : IsExpansion Q
      (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1) L S (ρ + ρ + ρ) :=
    ((h_exp h₁).mul hQ (h_exp h₂) hρ_le_third hρ_le_third).mul hQ (h_exp h₃) (by linarith)
      hρ_le_third
  -- The square `tr (∑ Q Aᵢ)² / 2` is a sum over `i ≤ j`, as the trace is cyclic.
  have h_main : (Q * L).trace + ((Q * S).trace - (Q * L * (Q * L)).trace / 2) =
      logMinorQuadratic Q A₁ A₂ A₃ := by
    simp only [L, S, logMinorQuadratic, crossTraceSum, crossTrace_eq_trace_sub_trace, mul_add,
      add_mul, trace_add, mul_smul_comm, trace_smul, smul_eq_mul, trace_mul_comm (Q * A₂) (Q * A₁),
      trace_mul_comm (Q * A₃) (Q * A₁), trace_mul_comm (Q * A₃) (Q * A₂)]
    ring
  obtain ⟨r, h_det, hr⟩ := h_product.exists_det_one_add_mul_eq_exp hQ (by linarith)
  exact ⟨r, by rw [expMinor, h_det, h_main], hr.trans_eq (by ring)⟩

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the
exponential of the traces `logMinorQuadratic` of first and second order in the `Aᵢ` plus the rest
`logMinorRemainder`, the principal logarithm of the minor divided by `exp logMinorQuadratic`. -/
lemma expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder (hQ : IsStarProjection Q)
    (hρ : ρ ≤ 1 / 10) (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ = cexp (logMinorQuadratic Q A₁ A₂ A₃ + logMinorRemainder Q A₁ A₂ A₃) := by
  obtain ⟨r, h_minor, -⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have h_quotient : expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃) = cexp r := by
    rw [h_minor, ← Complex.exp_add, add_neg_cancel_comm]
  rw [Complex.exp_add, logMinorRemainder, h_quotient, exp_log (exp_ne_zero r), h_minor,
    Complex.exp_add]

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the rest `logMinorRemainder Q A₁ A₂ A₃`, the sum of the terms of order three and
more in `log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`, has norm at most `216 ρ³`. -/
lemma norm_logMinorRemainder_le_of_norm_le (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * ρ ^ 3 := by
  obtain ⟨r, h_minor, hr⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg A₁).trans h₁
  have hr_small : ‖r‖ ≤ 216 * (1 / 10) ^ 3 := hr.trans (by gcongr)
  -- As `r` is small, it is the principal logarithm of `exp r`.
  have h_im : |r.im| < Real.pi := by linarith [abs_im_le_norm r, Real.pi_gt_three]
  have h_rest : logMinorRemainder Q A₁ A₂ A₃ = r := by
    rw [logMinorRemainder, h_minor, ← Complex.exp_add, add_neg_cancel_comm,
      log_exp (neg_lt_of_abs_lt h_im) (lt_of_abs_lt h_im).le]
  rwa [h_rest]

/-- Let `Q` be an orthogonal projection and let `A₁`, `A₂`, `A₃` have Frobenius norm at most
`ρ ≤ 1 / 10`. Then the minor `expMinor Q A₁ A₂ A₃ = det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` divided
by the exponential of `logMinorQuadratic Q A₁ A₂ A₃ = ∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ`
(the terms `i = j` halved) lies in the slit plane, away from the cut of the principal logarithm. -/
lemma expMinor_mul_mem_slitPlane (hQ : IsStarProjection Q) (hρ : ρ ≤ 1 / 10)
    (h₁ : ‖A₁‖ ≤ ρ) (h₂ : ‖A₂‖ ≤ ρ) (h₃ : ‖A₃‖ ≤ ρ) :
    expMinor Q A₁ A₂ A₃ * cexp (-logMinorQuadratic Q A₁ A₂ A₃) ∈ slitPlane := by
  obtain ⟨r, h_minor, hr⟩ := exists_expMinor_eq_cexp hQ hρ h₁ h₂ h₃
  have hρ_nonneg : 0 ≤ ρ := (norm_nonneg A₁).trans h₁
  have hr_small : ‖r‖ ≤ 216 * (1 / 10) ^ 3 := hr.trans (by gcongr)
  have h_near : ‖cexp r - 1‖ < 1 := by
    linarith [Complex.norm_exp_sub_one_le (x := r) (by linarith)]
  rw [h_minor, ← Complex.exp_add, add_neg_cancel_comm, ← add_sub_cancel 1 (cexp r)]
  exact mem_slitPlane_of_norm_lt_one h_near

/-- If `Q` is idempotent and commutes with `A`, then `1 + Q (exp A - 1) = exp (Q A)`. -/
lemma one_add_mul_exp_sub_one (hQ : IsIdempotentElem Q) (hA : Commute Q A) :
    1 + Q * (NormedSpace.exp A - 1) = NormedSpace.exp (Q * A) := by
  -- On the range of `Q` the matrix `Q A` acts as `A`, and on its kernel as `0`.
  have h_range : SemiconjBy Q (Q * A) A := by rw [SemiconjBy, ← mul_assoc, hQ.eq, hA.eq]
  have h_kernel : SemiconjBy (1 - Q) (Q * A) 0 := by
    rw [SemiconjBy, ← mul_assoc, hQ.one_sub_mul_self, zero_mul, zero_mul]
  have h_exp_range : Q * NormedSpace.exp (Q * A) = NormedSpace.exp A * Q := h_range.exp_right.eq
  have h_exp_kernel : (1 - Q) * NormedSpace.exp (Q * A) = NormedSpace.exp 0 * (1 - Q) :=
    h_kernel.exp_right.eq
  rw [NormedSpace.exp_zero] at h_exp_kernel
  linear_combination (norm := noncomm_ring) hA.exp_right.eq - h_exp_range - h_exp_kernel

/-- If `Q` is idempotent and commutes with `A₁`, `A₂`, `A₃`, then the rest
`logMinorRemainder Q A₁ A₂ A₃` vanishes. -/
lemma logMinorRemainder_eq_zero (hQ : IsIdempotentElem Q)
    (h₁ : Commute Q A₁) (h₂ : Commute Q A₂) (h₃ : Commute Q A₃) :
    logMinorRemainder Q A₁ A₂ A₃ = 0 := by
  -- The minor is `exp tr Q (A₁ + A₂ + A₃)`, and the terms of second order vanish.
  have h_mul {X Y : Matrix n n ℂ} (hX : Commute Q X) :
      1 + Q * (X * Y - 1) = (1 + Q * (X - 1)) * (1 + Q * (Y - 1)) := by
    linear_combination (norm := noncomm_ring)
      Q * hX.eq * (Y - 1) - hQ.eq * X * (Y - 1) + hQ.eq * (Y - 1)
  have h_minor : expMinor Q A₁ A₂ A₃ = cexp (Q * (A₁ + A₂ + A₃)).trace := by
    rw [expMinor, h_mul (h₁.exp_right.mul_right h₂.exp_right), h_mul h₁.exp_right,
      one_add_mul_exp_sub_one hQ h₁, one_add_mul_exp_sub_one hQ h₂, one_add_mul_exp_sub_one hQ h₃,
      det_mul, det_mul]
    simp only [det_exp, mul_add, trace_add, Complex.exp_add]
  have h_cross {A : Matrix n n ℂ} (hA : Commute Q A) (B : Matrix n n ℂ) : crossTrace Q A B = 0 := by
    rw [crossTrace, hA.eq, mul_assoc A, hQ.mul_one_sub_self, mul_zero, zero_mul, trace_zero]
  simp [logMinorRemainder, logMinorQuadratic, crossTraceSum, h_minor, h_cross h₁, h_cross h₂,
    h_cross h₃, ← Complex.exp_add]

/-- The rest `logMinorRemainder`, the logarithm of the quotient of
`det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` by the exponential of the traces `logMinorQuadratic` of
first and second order, does not change when the `Aᵢ` are conjugated by an involution `U` that
commutes with `Q`. -/
lemma logMinorRemainder_conj {U : Matrix n n ℂ} (hU : U * U = 1) (hUQ : Commute U Q) :
    logMinorRemainder Q (U * A₁ * U) (U * A₂ * U) (U * A₃ * U) = logMinorRemainder Q A₁ A₂ A₃ := by
  have hQ : U * Q * U = Q := by rw [hUQ.eq, mul_assoc, hU, mul_one]
  have h_mul (X Y : Matrix n n ℂ) : U * X * U * (U * Y * U) = U * (X * Y) * U := by
    linear_combination (norm := noncomm_ring) U * X * hU * Y * U
  have h_exp (X : Matrix n n ℂ) : NormedSpace.exp (U * X * U) = U * NormedSpace.exp X * U := by
    have h_semiconj : SemiconjBy U X (U * X * U) := by
      rw [SemiconjBy, mul_assoc (U * X), hU, mul_one]
    have h_exp_semiconj : U * NormedSpace.exp X = NormedSpace.exp (U * X * U) * U :=
      h_semiconj.exp_right.eq
    rw [h_exp_semiconj, mul_assoc _ U U, hU, mul_one]
  have h_det (X : Matrix n n ℂ) : (1 + Q * (U * X * U - 1)).det = (1 + Q * (X - 1)).det := by
    have h_conj : 1 + Q * (U * X * U - 1) = U * (1 + Q * (X - 1)) * U := by
      linear_combination (norm := noncomm_ring) hQ - hU - hUQ.eq * X * U
    rw [h_conj, det_mul_comm, ← mul_assoc, hU, one_mul]
  have h_trace (X : Matrix n n ℂ) : (Q * (U * X * U)).trace = (Q * X).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hQ]
  have h_cross (X Y : Matrix n n ℂ) : crossTrace Q (U * X * U) (U * Y * U) = crossTrace Q X Y := by
    have h_conj : Q * (U * X * U) * (1 - Q) * (U * Y * U) = Q * (U * (X * (1 - Q) * Y) * U) := by
      linear_combination (norm := noncomm_ring) Q * U * X * (hU - hQ) * Y * U
    rw [crossTrace, h_conj, h_trace, crossTrace, mul_assoc Q, mul_assoc Q]
  -- Hence neither the minor nor its main terms change.
  simp only [logMinorRemainder, expMinor, logMinorQuadratic, crossTraceSum, h_exp, h_mul, h_det,
    h_cross, mul_add Q, trace_add, h_trace]

/-! ### Scaling the crossing parts -/

/-- The crossing part `Q A (1 - Q) + (1 - Q) A Q` of `A`: for a projection `Q`, the two off-diagonal
blocks of `A` with respect to the range and the kernel of `Q`. -/
def crossPart (Q A : Matrix n n ℂ) : Matrix n n ℂ := Q * A * (1 - Q) + (1 - Q) * A * Q

/-- The matrix `A` with its crossing part `Q A (1 - Q) + (1 - Q) A Q` multiplied by `τ`. -/
def scaleCross (Q A : Matrix n n ℂ) (τ : ℂ) : Matrix n n ℂ :=
  A - crossPart Q A + τ • crossPart Q A

lemma scaleCross_one : scaleCross Q A 1 = A := by simp [scaleCross]

/-- For an idempotent `Q`, the matrix `scaleCross Q A 0`, that is `A` without its crossing part
`Q A (1 - Q) + (1 - Q) A Q`, commutes with `Q`. -/
lemma commute_scaleCross_zero (hQ : IsIdempotentElem Q) : Commute Q (scaleCross Q A 0) := by
  have h_blocks : scaleCross Q A 0 = Q * A * Q + (1 - Q) * A * (1 - Q) := by
    rw [scaleCross, zero_smul, add_zero, crossPart]
    noncomm_ring
  rw [h_blocks]
  calc Q * (Q * A * Q + (1 - Q) * A * (1 - Q))
      = Q * A * Q := by simp [mul_add, ← mul_assoc, hQ.eq, hQ.mul_one_sub_self]
    _ = (Q * A * Q + (1 - Q) * A * (1 - Q)) * Q := by
        simp [add_mul, mul_assoc, hQ.eq, hQ.one_sub_mul_self]

/-- For an idempotent `Q`, conjugation by the involution `2 Q - 1` changes the sign of the factor
`τ` by which `scaleCross Q A τ` multiplies the crossing part `Q A (1 - Q) + (1 - Q) A Q` of the
matrix `A`. -/
lemma scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    scaleCross Q A (-τ) = (2 * Q - 1) * scaleCross Q A τ * (2 * Q - 1) := by
  -- The involution is `1` on the range of `Q` and `-1` on its kernel.
  have h_left : (2 * Q - 1) * Q = Q := by
    rw [sub_one_mul, mul_assoc, hQ.eq, two_mul, add_sub_cancel_right]
  have h_right : Q * (2 * Q - 1) = Q := by linear_combination (norm := noncomm_ring) 2 * hQ.eq
  have h_conj : (2 * Q - 1) * A * (2 * Q - 1) = A - 2 * crossPart Q A := by
    rw [crossPart]
    noncomm_ring
  have h_cross : (2 * Q - 1) * crossPart Q A * (2 * Q - 1) = -crossPart Q A := by
    calc (2 * Q - 1) * crossPart Q A * (2 * Q - 1)
        = (2 * Q - 1) * Q * A * (2 * Q - 1) + (2 * Q - 1) * A * (Q * (2 * Q - 1)) -
            2 * ((2 * Q - 1) * Q * A * (Q * (2 * Q - 1))) := by
          rw [crossPart]
          noncomm_ring
      _ = -crossPart Q A := by
          rw [h_left, h_right, crossPart]
          noncomm_ring
  rw [scaleCross, scaleCross, mul_add, add_mul, mul_sub _ A, sub_mul _ _ (2 * Q - 1),
    mul_smul_comm, smul_mul_assoc, h_conj, h_cross, neg_smul, smul_neg]
  noncomm_ring

/-- For an orthogonal projection `Q`, the crossing part `Q A (1 - Q) + (1 - Q) A Q` has the same
Frobenius norm as the commutator `⁅Q, A⁆`. -/
lemma norm_crossPart (hQ : IsStarProjection Q) : ‖crossPart Q A‖ = ‖⁅Q, A⁆‖ := by
  have h_eq : crossPart Q A = (2 * Q - 1) * ⁅Q, A⁆ := by
    rw [crossPart, Ring.lie_def]
    linear_combination (norm := noncomm_ring) -2 * hQ.isIdempotentElem.eq * A
  rw [h_eq, frobenius_norm_mul_of_unitary
    (Unitary.star_mul_self_of_mem hQ.two_mul_sub_one_mem_unitary)]

/-- For an orthogonal projection `Q`, removing from `A` its crossing part
`Q A (1 - Q) + (1 - Q) A Q` does not increase the Frobenius norm. -/
lemma norm_sub_crossPart_le (hQ : IsStarProjection Q) : ‖A - crossPart Q A‖ ≤ ‖A‖ := by
  -- The matrix is the mean of `A` and of its conjugate by the unitary matrix `2 Q - 1`.
  have h_unitary : 2 * Q - 1 ∈ unitary (Matrix n n ℂ) := hQ.two_mul_sub_one_mem_unitary
  have h_left {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) :
      ‖U * X‖ = ‖X‖ := frobenius_norm_mul_of_unitary (Unitary.star_mul_self_of_mem hU) X
  have h_conj : ‖(2 * Q - 1) * A * (2 * Q - 1)‖ = ‖A‖ := by
    rw [mul_assoc, h_left h_unitary, ← norm_star, star_mul, h_left (Unitary.star_mem h_unitary),
      norm_star]
  have h_mean : (2 : ℝ) • (A - crossPart Q A) = A + (2 * Q - 1) * A * (2 * Q - 1) := by
    rw [crossPart, two_smul]
    noncomm_ring
  have h_norm : 2 * ‖A - crossPart Q A‖ ≤ ‖A‖ + ‖A‖ := by
    grw [← norm_smul_of_nonneg zero_le_two, h_mean, norm_add_le, h_conj]
  linarith

/-- Let `Q` be an orthogonal projection, `‖A‖ ≤ δ` and `‖⁅Q, A⁆‖ ≤ ζ` (Frobenius norms). Multiplying
the crossing part `Q A (1 - Q) + (1 - Q) A Q` of `A` by `τ` with `‖τ‖ ζ ≤ δ` gives a matrix of norm
at most `2 δ`. -/
lemma norm_scaleCross_le (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) (hζ : ‖⁅Q, A⁆‖ ≤ ζ) {τ : ℂ}
    (hτ : ‖τ‖ * ζ ≤ δ) : ‖scaleCross Q A τ‖ ≤ 2 * δ :=
  calc ‖scaleCross Q A τ‖ ≤ ‖A‖ + ‖τ‖ * ‖⁅Q, A⁆‖ := by
        grw [scaleCross, norm_add_le, norm_smul, norm_sub_crossPart_le hQ, norm_crossPart hQ]
    _ ≤ 2 * δ := by grw [hA, hζ, hτ, two_mul]

lemma differentiable_matrix_det : Differentiable ℂ (det : Matrix n n ℂ → ℂ) := by
  -- The Leibniz formula makes it a polynomial in the entries.
  have h_entry (i j : n) : Differentiable ℂ fun X : Matrix n n ℂ ↦ X i j :=
    (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiable
  rw [funext (det_apply' (n := n) (R := ℂ))]
  fun_prop

/-- The minor `det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is an entire function of the factor `τ` that
multiplies the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q` of the `Aᵢ`. -/
lemma differentiable_expMinor_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      expMinor Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_exp : Differentiable ℂ (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) :=
    fun X ↦ (NormedSpace.exp_analytic X).differentiableAt
  have h_det : Differentiable ℂ (det : Matrix n n ℂ → ℂ) := differentiable_matrix_det
  have hB (A : Matrix n n ℂ) :
      Differentiable ℂ fun τ : ℂ ↦ NormedSpace.exp (A - crossPart Q A + τ • crossPart Q A) :=
    h_exp.comp (((differentiable_const _).sub (differentiable_const _)).add
      (differentiable_id.smul_const (crossPart Q A)))
  unfold expMinor scaleCross
  refine h_det.comp ?_
  refine (differentiable_const (1 : Matrix n n ℂ)).add ?_
  refine (differentiable_const Q).mul ?_
  exact (((hB A₁).mul (hB A₂)).mul (hB A₃)).sub (differentiable_const 1)

/-- The sum `∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ` (the terms `i = j` halved) is an entire
function of the factor `τ` that multiplies the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q`. -/
lemma differentiable_logMinorQuadratic_scaleCross :
    Differentiable ℂ fun τ : ℂ ↦
      logMinorQuadratic Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_trace : Differentiable ℂ (trace : Matrix n n ℂ → ℂ) :=
    (traceLinearMap n ℂ ℂ).toContinuousLinearMap.differentiable
  unfold logMinorQuadratic crossTraceSum crossTrace scaleCross
  fun_prop

/-- Schwarz's lemma for an even function: if `f` is holomorphic and bounded by `C` on the disc of
radius `R`, even, and zero at the origin, then `‖f z‖ ≤ C (‖z‖ / R) ^ 2` on the disc. -/
lemma norm_le_mul_sq_of_even {f : ℂ → ℂ} {R C : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (h_even : ∀ w : ℂ, f (-w) = f w)
    (h_zero : f 0 = 0) (h_bound : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖f w‖ ≤ C)
    (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ C * (‖z‖ / R) ^ 2 := by
  have hR : 0 < R := Metric.nonempty_ball.1 ⟨z, hz⟩
  have h_deriv_zero : deriv f 0 = 0 := by
    simpa [h_even, self_eq_neg] using deriv_comp_neg f 0
  have h_order : (fun w : ℂ ↦ f w - f 0) =o[nhds 0] fun w : ℂ ↦ ‖w - 0‖ ^ 1 := by
    simpa [h_deriv_zero] using
      (hf.differentiableAt (Metric.ball_mem_nhds 0 hR)).hasDerivAt.isLittleO.norm_right
  simpa [h_zero] using dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (R₂ := C) hf
    (fun w hw ↦ by simpa [h_zero] using h_bound w hw) h_order hz

/-- For an idempotent `Q`, multiply the crossing parts `Q Aᵢ (1 - Q) + (1 - Q) Aᵢ Q` of the `Aᵢ` by
`τ`, which gives `Bᵢ = scaleCross Q Aᵢ τ`. Then the rest `logMinorRemainder Q B₁ B₂ B₃`, the
principal logarithm of the quotient of `det (1 + Q (exp B₁ exp B₂ exp B₃ - 1))` by the exponential
of the traces `logMinorQuadratic` of first and second order, is an even function of `τ`. -/
lemma logMinorRemainder_scaleCross_neg (hQ : IsIdempotentElem Q) (τ : ℂ) :
    logMinorRemainder Q (scaleCross Q A₁ (-τ)) (scaleCross Q A₂ (-τ)) (scaleCross Q A₃ (-τ)) =
      logMinorRemainder Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ) (scaleCross Q A₃ τ) := by
  have h_involution : (2 * Q - 1) * (2 * Q - 1) = 1 := by
    linear_combination (norm := noncomm_ring) 4 * hQ.eq
  have h_commute : Commute (2 * Q - 1) Q :=
    ((Commute.ofNat_left 2 Q).mul_left (.refl Q)).sub_left (.one_left Q)
  simpa only [scaleCross_neg hQ] using logMinorRemainder_conj h_involution h_commute

/-- Let `Q` be an orthogonal projection, `0 < ζ < δ ≤ 1 / 20`, and let `A₁`, `A₂`, `A₃` have
Frobenius norm at most `δ` and commutators with `Q` of Frobenius norm at most `ζ`. Then
`logMinorRemainder Q A₁ A₂ A₃`, the sum of the terms of order three and more in
`log det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))`, has norm at most `216 (2 δ)³ (ζ / δ)²`. -/
lemma norm_logMinorRemainder_le (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20) (hζ : 0 < ζ)
    (hζδ : ζ < δ) (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * (2 * δ) ^ 3 * (ζ / δ) ^ 2 := by
  -- Multiply the crossing parts by `τ` with `ζ ‖τ‖ < δ`. The rest `f τ` is holomorphic, bounded,
  -- even and zero at the origin, so Schwarz's lemma bounds `f 1`.
  let f (τ : ℂ) : ℂ := logMinorRemainder Q (scaleCross Q A₁ τ) (scaleCross Q A₂ τ)
    (scaleCross Q A₃ τ)
  have hQ_idem : IsIdempotentElem Q := hQ.isIdempotentElem
  have h_double : 2 * δ ≤ 1 / 10 := by linarith
  have h_norm {A : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hζA : ‖⁅Q, A⁆‖ ≤ ζ) {τ : ℂ}
      (hτ : τ ∈ Metric.ball (0 : ℂ) (δ / ζ)) : ‖scaleCross Q A τ‖ ≤ 2 * δ :=
    norm_scaleCross_le hQ hA hζA ((lt_div_iff₀ hζ).1 (mem_ball_zero_iff.1 hτ)).le
  have h_holomorphic : DifferentiableOn ℂ f (Metric.ball 0 (δ / ζ)) :=
    (differentiable_expMinor_scaleCross.mul
      differentiable_logMinorQuadratic_scaleCross.neg.cexp).differentiableOn.clog fun τ hτ ↦
        expMinor_mul_mem_slitPlane hQ h_double
          (h_norm h₁ hζ₁ hτ) (h_norm h₂ hζ₂ hτ) (h_norm h₃ hζ₃ hτ)
  have h_bound (τ : ℂ) (hτ : τ ∈ Metric.ball (0 : ℂ) (δ / ζ)) : ‖f τ‖ ≤ 216 * (2 * δ) ^ 3 :=
    norm_logMinorRemainder_le_of_norm_le hQ h_double
      (h_norm h₁ hζ₁ hτ) (h_norm h₂ hζ₂ hτ) (h_norm h₃ hζ₃ hτ)
  have h_zero : f 0 = 0 :=
    logMinorRemainder_eq_zero hQ_idem (commute_scaleCross_zero hQ_idem)
      (commute_scaleCross_zero hQ_idem) (commute_scaleCross_zero hQ_idem)
  have h_even (τ : ℂ) : f (-τ) = f τ := logMinorRemainder_scaleCross_neg hQ_idem τ
  simpa [f, scaleCross_one] using norm_le_mul_sq_of_even h_holomorphic h_even h_zero h_bound
    (z := 1) (by simpa [one_lt_div hζ])

/-- Let `Q` be an orthogonal projection, `δ ≤ 1 / 20`, and let `A₁`, `A₂`, `A₃` have Frobenius norm
at most `δ` and commutators with `Q` of Frobenius norm at most `ζ`. Then
`det (1 + Q (exp A₁ exp A₂ exp A₃ - 1))` is the exponential of
`∑ᵢ tr Q Aᵢ + ∑'_{i ≤ j} tr Q Aᵢ (1 - Q) Aⱼ + r` with `‖r‖ ≤ 10⁴ δ ζ²`, where `∑'` halves the terms
`i = j`; the second sum is `crossTraceSum Q A₁ A₂ A₃`. -/
theorem exists_det_one_add_proj_mul_eq_exp (hQ : IsStarProjection Q) (hδ : δ ≤ 1 / 20)
    (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ)
    (hζ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hζ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hζ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ∃ r : ℂ, (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp A₂ * NormedSpace.exp A₃ - 1)).det =
        cexp ((Q * (A₁ + A₂ + A₃)).trace + crossTraceSum Q A₁ A₂ A₃ + r) ∧
      ‖r‖ ≤ 10 ^ 4 * δ * ζ ^ 2 := by
  have hδ_small : δ ≤ 1 / 10 := by linarith
  refine ⟨logMinorRemainder Q A₁ A₂ A₃, by simpa only [expMinor, logMinorQuadratic] using
    expMinor_eq_cexp_logMinorQuadratic_add_logMinorRemainder hQ hδ_small h₁ h₂ h₃, ?_⟩
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg A₁).trans h₁
  -- For `δ ≤ ζ` the bound of third order is enough, and for `ζ = 0` the `Aᵢ` commute with `Q`.
  rcases le_or_gt δ ζ with hδζ | hζδ
  · calc ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * δ * δ ^ 2 :=
          (norm_logMinorRemainder_le_of_norm_le hQ hδ_small h₁ h₂ h₃).trans_eq (by ring)
      _ ≤ 10 ^ 4 * δ * ζ ^ 2 := by
          gcongr
          norm_num
  rcases ((norm_nonneg ⁅Q, A₁⁆).trans hζ₁).eq_or_lt with rfl | hζ
  · simp [logMinorRemainder_eq_zero hQ.isIdempotentElem, commute_iff_lie_eq, norm_le_zero_iff.1 hζ₁,
      norm_le_zero_iff.1 hζ₂, norm_le_zero_iff.1 hζ₃]
  · calc ‖logMinorRemainder Q A₁ A₂ A₃‖ ≤ 216 * (2 * δ) ^ 3 * (ζ / δ) ^ 2 :=
          norm_logMinorRemainder_le hQ hδ hζ hζδ h₁ h₂ h₃ hζ₁ hζ₂ hζ₃
      _ = 1728 * δ * ζ ^ 2 := by
          field_simp [(hζ.trans hζδ).ne']
          norm_num
      _ ≤ 10 ^ 4 * δ * ζ ^ 2 := by nlinarith [mul_nonneg hδ_nonneg (sq_nonneg ζ)]

end New.DiscreteSeries

end

end GrhPort6

-- New.Appendix.DiscreteSeries.OneMinor
section GrhPort7

/-!
# One minor near the identity

Estimates for one principal minor `det_S`, in terms of the blocks that cross the set `S` of indices,
that is, the entries `(i, j)` with exactly one of `i`, `j` in `S`: its size on a unitary matrix
(`norm_principalMinor_sq_le_exp`), and its form on `kᴴ ĝ k` for `k` unitary and block diagonal and
`ĝ = reducedExp ε o Z` for a small `Z` in the Lie algebra of `U(J)`, with `o` injective and
`o i < o j` whenever `i ∈ S` and `j ∉ S` (`exists_principalMinor_conj_reducedExp_eq_cexp`): up to an
error, `exp (tr P Z + ‖[P, Z]‖² / 4)`, where `P` is the projection to `S` and `‖[P, Z]‖` is the norm
of the two blocks of `Z` that cross `S`. A third estimate for one minor is
`exists_det_one_add_proj_mul_eq_exp` in `New.Appendix.DiscreteSeries.MinorSecondOrder`.

The matrix `ĝ` differs from `exp Z` by unipotent factors. Block diagonal triangular factors multiply
Flensted-Jensen's coefficient by a character of their diagonal if the matrices involved are
accretive (`flenstedJensen_triangular_mul_mul_triangular`), so for small `Z` the coefficient is the
same at `ĝ` and at `exp Z` (`flenstedJensen_reducedExp`).

All norms of matrices are Frobenius norms, and `ε : n → ℤˣ` is a vector of signs. Notation:
* `principalMinor X p`, `coordProj p`: the principal minor `det_S X` and the diagonal projection for
  the set `S` of indices satisfying `p`.
* `blockDiagAlg ε`: the matrices that vanish at `(i, j)` whenever `ε i ≠ ε j`.
* `lowerMask ε o Z`: the matrix that keeps the entries `(i, j)` of `Z` with `o j < o i` and
  `ε i = ε j`.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

open Matrix Finset Norms.Frobenius Complex ComplexConjugate ComplexOrder

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}
  {A B P Q X Y Z k u : Matrix n n ℂ} {δ ζ : ℝ} {p : n → Prop} [DecidablePred p]

/-! ### The size of one minor -/

/-- The square of `|det Y|` is at most `exp (tr (Yᴴ Y - 1))`; this trace is real. -/
lemma norm_det_sq_le_exp (Y : Matrix n n ℂ) :
    ‖Y.det‖ ^ 2 ≤ Real.exp (Yᴴ * Y - 1).trace.re := by
  -- Use `x ≤ exp (x - 1)` on the eigenvalues `x ≥ 0` of `Yᴴ Y`.
  have hY : (Yᴴ * Y).IsHermitian := isHermitian_conjTranspose_mul_self Y
  have nonneg : ∀ i, 0 ≤ hY.eigenvalues i := eigenvalues_conjTranspose_mul_self_nonneg Y
  have trace_eq : (Yᴴ * Y - 1).trace.re = ∑ i, (hY.eigenvalues i - 1) := by
    rw [trace_sub, hY.trace_eq_sum_eigenvalues]
    simp
  calc ‖Y.det‖ ^ 2 = ‖(Yᴴ * Y).det‖ := by
        rw [det_mul, det_conjTranspose, norm_mul, norm_star, sq]
    _ = ∏ i, hY.eigenvalues i := by
        simp [hY.det_eq_prod_eigenvalues, abs_of_nonneg (nonneg _)]
    _ ≤ ∏ i, Real.exp (hY.eigenvalues i - 1) :=
        prod_le_prod₀ (fun i _ ↦ nonneg i) fun i _ ↦ by
          linarith [Real.add_one_le_exp (hY.eigenvalues i - 1)]
    _ = Real.exp (Yᴴ * Y - 1).trace.re := by rw [trace_eq, Real.exp_sum]

/-- The principal minor of `X` on the indices satisfying `p` is `det (1 + P (X - 1))`, where `P` is
the diagonal projection to these indices. -/
lemma principalMinor_eq_det_coordProj (X : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] :
    principalMinor X p = (1 + coordProj p * (X - 1)).det := by
  rw [principalMinor_eq_det, coordProj, sub_eq_add_neg, ← mul_neg, neg_sub]

/-- For a unitary matrix `k` and an orthogonal projection `P`, the crossing block
`M = (1 - P) k P` satisfies `Mᴴ M = P - P kᴴ P k P`. -/
lemma conjTranspose_mul_self_one_sub_mul_mul (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ((1 - P) * k * P)ᴴ * ((1 - P) * k * P) = P - P * kᴴ * P * k * P := by
  have hPP : P * P = P := hP.isIdempotentElem
  have hP_adj : Pᴴ = P := hP.isSelfAdjoint
  simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP_adj]
  linear_combination (norm := noncomm_ring) P * kᴴ * hPP * k * P + P * hk * P + hPP

/-- For a unitary matrix `k` and an orthogonal projection `P`, the Frobenius norms of the
commutator and of the block `(1 - P) k P` satisfy `‖[P, k]‖² = 2 ‖(1 - P) k P‖²`. -/
lemma norm_lie_sq_of_unitary (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖⁅P, k⁆‖ ^ 2 = 2 * ‖(1 - P) * k * P‖ ^ 2 := by
  have hk' : k * kᴴ = 1 := mul_eq_one_symm hk
  have hPP : P * P = P := hP.isIdempotentElem
  have hP_adj : Pᴴ = P := hP.isSelfAdjoint
  -- Both sides are `2 (tr P - tr (P kᴴ P k))`.
  have lie_eq : ⁅P, k⁆ᴴ * ⁅P, k⁆ = kᴴ * (P * k) - kᴴ * (P * k * P) - P * kᴴ * P * k + P := by
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hP_adj]
    linear_combination (norm := noncomm_ring) kᴴ * hPP * k + P * hk * P + hPP
  have trace_conj : (kᴴ * (P * k)).trace = P.trace := by
    rw [trace_mul_comm, mul_assoc, hk', mul_one]
  have trace_left : (kᴴ * (P * k * P)).trace = (P * kᴴ * P * k).trace := by
    simp only [← mul_assoc, trace_mul_comm _ P]
  have trace_right : (P * kᴴ * P * k * P).trace = (P * kᴴ * P * k).trace := by
    simp only [trace_mul_comm _ P, ← mul_assoc, hPP]
  have block_eq : ((1 - P) * k * P)ᴴ * ((1 - P) * k * P) = P - P * kᴴ * P * k * P :=
    conjTranspose_mul_self_one_sub_mul_mul hP hk
  rw [← ofReal_inj, ofReal_mul, ← trace_star_mul_self_eq_norm_sq,
    ← trace_star_mul_self_eq_norm_sq, lie_eq, block_eq]
  simp only [trace_add, trace_sub, trace_conj, trace_left, trace_right, ofReal_ofNat]
  ring

/-- Size of one minor: let `k` be a unitary matrix, `S` the set of indices satisfying `p`, and
`P = coordProj p` the diagonal projection to `S`. Then the principal minor of `k` on `S` satisfies
`|det_S k|² ≤ exp (-‖[P, k]‖² / 2)`. -/
theorem norm_principalMinor_sq_le_exp (p : n → Prop) [DecidablePred p] (hk : kᴴ * k = 1) :
    ‖principalMinor k p‖ ^ 2 ≤ Real.exp (-(‖⁅coordProj p, k⁆‖ ^ 2 / 2)) := by
  -- With `M = (1 - P) k P` and `Y = (1 - P) + P k P` we have `det_S k = det Y` and
  -- `Yᴴ Y = (1 - P) + P kᴴ P k P = 1 - Mᴴ M`, while `‖[P, k]‖² = 2 ‖M‖²`.
  have hP : IsStarProjection (coordProj p) := isStarProjection_coordProj p
  set P : Matrix n n ℂ := coordProj p
  have hPP : P * P = P := hP.isIdempotentElem
  let M : Matrix n n ℂ := (1 - P) * k * P
  let Y : Matrix n n ℂ := 1 - P + P * k * P
  have minor_eq : principalMinor k p = Y.det := by
    have Y_eq : Y = 1 + P * (k - 1) * P := by
      simp [Y, mul_sub, sub_mul, hPP, sub_add_eq_add_sub, add_sub_assoc]
    rw [principalMinor_eq_det_coordProj, Y_eq, det_one_add_mul_comm (P * (k - 1)), ← mul_assoc, hPP]
  have Y_sq : Yᴴ * Y = 1 - P + P * kᴴ * P * k * P := by
    simp [Y, hP.isSelfAdjoint.star_eq, ← star_eq_conjTranspose, add_mul, mul_add, mul_sub, sub_mul,
      ← mul_assoc, mul_assoc _ P P, hPP]
  have gram_eq : Yᴴ * Y - 1 = -(Mᴴ * M) := by
    rw [Y_sq, conjTranspose_mul_self_one_sub_mul_mul hP hk]
    abel
  calc ‖principalMinor k p‖ ^ 2 ≤ Real.exp (Yᴴ * Y - 1).trace.re := by
        rw [minor_eq]
        exact norm_det_sq_le_exp Y
    _ = Real.exp (-‖M‖ ^ 2) := by
        rw [gram_eq, trace_neg, trace_star_mul_self_eq_norm_sq, neg_re, ofReal_re]
    _ = Real.exp (-(‖⁅P, k⁆‖ ^ 2 / 2)) := by
        rw [norm_lie_sq_of_unitary hP hk, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### Unipotent factors -/

/-- Let the integer vector `o` order the indices, and let the matrix `u` be strictly lower
triangular for this order, that is, its entry `(i, j)` vanishes whenever `o i ≤ o j`. Then at these
positions the entry of `exp u` is the entry of the identity matrix. In particular, the diagonal
entries of `exp u` are `1`. -/
lemma exp_apply_eq_one_apply_of_le (hu : ∀ i j : n, o i ≤ o j → u i j = 0) {i j : n}
    (hij : o i ≤ o j) :
    NormedSpace.exp u i j = (1 : Matrix n n ℂ) i j := by
  -- The positive powers of `u` are strictly triangular, so only the first term of the series stays.
  have pow_apply_eq_zero (m : ℕ) : ∀ a b : n, o a ≤ o b → (u ^ (m + 1)) a b = 0 := by
    induction m with
    | zero => simpa using hu
    | succ m ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply]
      refine sum_eq_zero fun c _ ↦ ?_
      rcases le_total (o a) (o c) with hac | hca
      · rw [ih a c hac, zero_mul]
      · rw [hu c b (hca.trans hab), mul_zero]
  have entry_series : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ • u ^ m) i j)
      (NormedSpace.exp u i j) :=
    Pi.hasSum.1 (Pi.hasSum.1 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) u) i) j
  have higher_term : ∀ m ≠ 0, ((m.factorial : ℂ)⁻¹ • u ^ m) i j = 0
    | 0, hm => absurd rfl hm
    | m + 1, _ => by rw [Matrix.smul_apply, pow_apply_eq_zero m i j hij, smul_zero]
  simpa using entry_series.unique (hasSum_single 0 higher_term)

/-- The entry `(i, j)` of `exp (-u)` with `o i ≤ o j` is that of the identity matrix, where
`u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with `ε i = ε j` and `o j < o i`. -/
lemma exp_neg_lowerMask_apply_of_le (ε : n → ℤˣ) (Z : Matrix n n ℂ) {i j : n} (hij : o i ≤ o j) :
    NormedSpace.exp (-lowerMask ε o Z) i j = (1 : Matrix n n ℂ) i j := by
  exact exp_apply_eq_one_apply_of_le (fun a b hab ↦ by simp [hab.not_gt]) hij

/-- The matrix `exp (-u)` is block diagonal for the signs `ε`, where `u = lowerMask ε o Z` keeps
the entries `(i, j)` of `Z` with `ε i = ε j` and `o j < o i`. -/
lemma exp_neg_lowerMask_mem_blockDiagAlg (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    NormedSpace.exp (-lowerMask ε o Z) ∈ blockDiagAlg ε := by
  have block : -lowerMask ε o Z ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 fun i j hij ↦ by simp [hij]
  exact mem_blockDiagAlg_iff_commute.2 (mem_blockDiagAlg_iff_commute.1 block).exp_right

/-- The matrix `exp (-u)` is invertible and lower triangular for the order `o`
(`IsBorelMatrix (-o)`), where `u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with
`ε i = ε j` and `o j < o i`. -/
lemma isBorelMatrix_exp_neg_lowerMask (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (NormedSpace.exp (-lowerMask ε o Z)) := by
  refine ⟨fun i j hij ↦ ?_, by simp [det_exp]⟩
  have lt : o i < o j := neg_lt_neg_iff.1 hij
  rw [exp_neg_lowerMask_apply_of_le ε Z lt.le, one_apply_ne (ne_of_apply_ne o lt.ne)]

/-- The product `diagChar w (exp (-u)) = ∏ i, exp (-u) i i ^ w i` over the diagonal entries of
`exp (-u)` is `1`, where `u = lowerMask ε o Z` keeps the entries `(i, j)` of `Z` with `ε i = ε j`
and `o j < o i`. -/
lemma diagChar_exp_neg_lowerMask (ε : n → ℤˣ) (o w : n → ℤ) (Z : Matrix n n ℂ) :
    diagChar w (NormedSpace.exp (-lowerMask ε o Z)) = 1 := by
  exact prod_eq_one fun i _ ↦ by
    rw [exp_neg_lowerMask_apply_of_le ε Z le_rfl, one_apply_eq, _root_.one_zpow]

/-- The matrix `ĝ = exp (-u) exp Z exp (-v)`, where `u = lowerMask ε (-o) Z` and
`v = lowerMask ε o Z` are the strictly lower and strictly upper triangular parts, in the order of
decreasing `o`, of the block diagonal (compact) part of `Z` for the signs `ε`. -/
noncomputable def reducedExp (ε : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (-lowerMask ε (-o) Z) * NormedSpace.exp Z * NormedSpace.exp (-lowerMask ε o Z)

/-- Let `ĝ = reducedExp ε o Z = exp (-u) exp Z exp (-v)`, where `u = lowerMask ε (-o) Z` and
`v = lowerMask ε o Z` keep the entries of `Z` at equal signs that are strictly triangular in the
one or the other direction for the order `o`. Then `det ĝ = exp (tr Z)`, as `u` and `v` have trace
`0`. -/
lemma det_reducedExp : (reducedExp ε o Z).det = cexp Z.trace := by
  have trace_zero (c : n → ℤ) : (-lowerMask ε c Z).trace = 0 := by simp [trace]
  simp only [reducedExp, det_mul, det_exp, trace_zero, exp_zero, one_mul, mul_one]

/-- If `X` and `Y` are within `ρ` and `σ` of the identity in the Frobenius norm, then their product
is within `ρ σ + ρ + σ` of it. -/

lemma norm_mul_sub_one_le {ρ σ : ℝ} (hX : ‖X - 1‖ ≤ ρ) (hY : ‖Y - 1‖ ≤ σ) :
    ‖X * Y - 1‖ ≤ ρ * σ + ρ + σ := by
  rw [show X * Y - 1 = (X - 1) * (Y - 1) + (X - 1) + (Y - 1) by noncomm_ring]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hX hY) hX) hY

/-- Let `ε` be a vector of signs; a matrix is block diagonal if its entry `(i, j)` vanishes whenever
`ε i ≠ ε j`. Let the integer vector `l = 2λ : HCParam ε` be a doubled Harish-Chandra parameter of
gap `h`: its entries are distinct and congruent to `card n - 1` mod 2, and `|λ i - λ j| ≥ h`
whenever `ε i ≠ ε j`. Let `Z` have Frobenius norm at most `1 / 20`. Flensted-Jensen's coefficient
`l.flenstedJensen 1 z` is the integral of `|m_Λ k|² / m_{-λ-ρ} (kᴴ z k)` over the group `K` of
unitary block diagonal matrices `k`, divided by the integral of `|m_Λ k|²`. Here `m_w` is the
product of principal minors `weightMinors w`, `Λ` is the highest weight of the lowest `K`-type, `ρ`
is the half sum of the roots positive for `l`, and the argument `1` is the matrix `g` in the general
numerator `m_Λ (g k) conj (m_Λ k)`. This coefficient takes the same value at `z = exp Z` and at
`z = reducedExp ε l Z = exp (-u) exp Z exp (-v)`. Here `u = lowerMask ε (-l) Z` keeps the entries
`(i, j)` of `Z` with `ε i = ε j` and `l i < l j`, and `v = lowerMask ε l Z` keeps those with
`ε i = ε j` and `l j < l i`. -/
lemma flenstedJensen_reducedExp {ε : n → ℤˣ} {Z : Matrix n n ℂ} {h : ℕ} {l : HCParam ε}
    (hl : l.HasGap h) (hZ : ‖Z‖ ≤ 1 / 20) :
    l.flenstedJensen 1 (reducedExp ε l Z) = l.flenstedJensen 1 (NormedSpace.exp Z) := by
  -- The matrices `exp Z` and `b' * exp Z * b` are near `1`, hence accretive.
  have near {A : Matrix n n ℂ} (hA : ‖A‖ ≤ ‖Z‖) : ‖NormedSpace.exp A - 1‖ ≤ 1 / 10 :=
    calc ‖NormedSpace.exp A - 1‖ ≤ 2 * ‖A‖ := norm_exp_sub_one_le (by linarith)
      _ ≤ 1 / 10 := by linarith
  have near_tri (c : n → ℤ) : ‖NormedSpace.exp (-lowerMask ε c Z) - 1‖ ≤ 1 / 10 :=
    near ((norm_neg _).trans_le norm_entryMask_le)
  set b' : Matrix n n ℂ := NormedSpace.exp (-lowerMask ε (-l) Z)
  set b : Matrix n n ℂ := NormedSpace.exp (-lowerMask ε l Z)
  have near_exp : ‖NormedSpace.exp Z - 1‖ ≤ 1 / 10 := near le_rfl
  have near_left : ‖b' * NormedSpace.exp Z - 1‖ ≤ 1 / 4 :=
    (norm_mul_sub_one_le (near_tri (-l)) near_exp).trans (by norm_num)
  have near_both : ‖b' * NormedSpace.exp Z * b - 1‖ ≤ 1 / 2 :=
    (norm_mul_sub_one_le near_left (near_tri l)).trans (by norm_num)
  have accretive {A : Matrix n n ℂ} (hA : ‖A - 1‖ ≤ 1 / 2) : A.IsAccretive :=
    isAccretive_of_norm_sub_one_lt (hA.trans_lt (by norm_num))
  have hb'_mem : b' ∈ blockDiagAlg ε := exp_neg_lowerMask_mem_blockDiagAlg ε (-l) Z
  have hb'_tri : IsBorelMatrix l b' := by
    simpa only [neg_neg] using isBorelMatrix_exp_neg_lowerMask ε (-l) Z
  have hb'_char : diagChar l.lowestKType b' = 1 :=
    diagChar_exp_neg_lowerMask ε (-l) l.lowestKType Z
  have hb_mem : b ∈ blockDiagAlg ε := exp_neg_lowerMask_mem_blockDiagAlg ε l Z
  have hb_tri : IsBorelMatrix (-l) b := isBorelMatrix_exp_neg_lowerMask ε l Z
  have hb_char : diagChar l.lowestKType b = 1 := diagChar_exp_neg_lowerMask ε l l.lowestKType Z
  rw [reducedExp, flenstedJensen_triangular_mul_mul_triangular hl hb'_mem hb'_tri hb_mem hb_tri
    (accretive (near_exp.trans (by norm_num))) (accretive near_both), hb'_char, hb_char, one_mul,
    one_mul]

/-- The absolute value of an entry of a matrix is at most the Frobenius norm of the matrix. -/

lemma norm_apply_le (X : Matrix n n ℂ) (i j : n) : ‖X i j‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum]
  exact (single_le_sum (fun b _ ↦ sq_nonneg ‖X i b‖) (mem_univ j)).trans
    (single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ sq_nonneg ‖X a b‖) (mem_univ i))

/-- The entry `(i, j)` of the commutator of `X` with the diagonal projection to the indices
satisfying `p` has the norm of `X i j` if exactly one of `p i`, `p j` holds, else it is `0`. -/
lemma norm_lie_coordProj_apply (X : Matrix n n ℂ) (i j : n) :
    ‖⁅coordProj p, X⁆ i j‖ = if p i ↔ p j then 0 else ‖X i j‖ := by
  by_cases hi : p i <;> by_cases hj : p j <;> simp [coordProj, Ring.lie_def, hi, hj]

/-- Keeping only the entries `(i, j)` with `r i j`, by `entryMask r`, commutes with taking the
commutator with the diagonal projection `coordProj p`. -/
lemma lie_coordProj_entryMask (r : n → n → Prop) [DecidableRel r] :
    ⁅coordProj p, entryMask r X⁆ = entryMask r ⁅coordProj p, X⁆ := by
  ext i j
  by_cases hij : r i j <;> simp [coordProj, Ring.lie_def, hij]

/-- Conjugation by a unitary matrix `k` moves an orthogonal projection `P` by `‖[P, k]‖`. -/
lemma norm_conj_sub_eq (hP : IsStarProjection P) (hk : kᴴ * k = 1) :
    ‖k * P * kᴴ - P‖ = ‖⁅P, k⁆‖ := by
  have factor : k * P * kᴴ - P = -(k * ⁅P, k⁆ᴴ) := by
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      show Pᴴ = P from hP.isSelfAdjoint]
    linear_combination (norm := noncomm_ring) mul_eq_one_symm hk * P
  rw [factor, norm_neg, frobenius_norm_mul_of_unitary hk, ← star_eq_conjTranspose, norm_star]

/-- Let `A`, `P`, `Q` be complex square matrices, with the Frobenius norm. If `‖A‖ ≤ δ`, the norm of
the commutator `[P, A]` grows by at most `2 δ ‖Q - P‖` when `Q` replaces `P`. -/
lemma norm_lie_le_add {A P Q : Matrix n n ℂ} {δ : ℝ} (hA : ‖A‖ ≤ δ) :
    ‖⁅Q, A⁆‖ ≤ ‖⁅P, A⁆‖ + 2 * δ * ‖Q - P‖ :=
  calc ‖⁅Q, A⁆‖ = ‖⁅P, A⁆ + ((Q - P) * A - A * (Q - P))‖ := by
        simp only [Ring.lie_def]
        congr 1
        noncomm_ring
    _ ≤ ‖⁅P, A⁆‖ + (‖Q - P‖ * δ + δ * ‖Q - P‖) :=
        norm_add_le_of_le le_rfl
          (norm_sub_le_of_le (norm_mul_le_of_le le_rfl hA) (norm_mul_le_of_le hA le_rfl))
    _ = ‖⁅P, A⁆‖ + 2 * δ * ‖Q - P‖ := by ring

/-- Let `k` be a unitary matrix and let `P = coordProj p` be the diagonal projection to the indices
satisfying `p`. The absolute values of the diagonal entries of `k P kᴴ - P` have sum at most
`‖[P, k]‖²`, the squared Frobenius norm of the commutator. -/
lemma sum_norm_conj_coordProj_sub_le {k : Matrix n n ℂ} {p : n → Prop} [DecidablePred p]
    (hk : kᴴ * k = 1) :
    ∑ a : n, ‖(k * coordProj p * kᴴ - coordProj p) a a‖ ≤ ‖⁅coordProj p, k⁆‖ ^ 2 := by
  have factor : k * coordProj p * kᴴ - coordProj p = -(⁅coordProj p, k⁆ * kᴴ) := by
    rw [Ring.lie_def]
    linear_combination (norm := noncomm_ring) coordProj p * mul_eq_one_symm hk
  -- An entry of `[P, k]` is `0` or has the norm of the entry of `k`.
  have entry (a b : n) : ‖⁅coordProj p, k⁆ a b * kᴴ b a‖ = ‖⁅coordProj p, k⁆ a b‖ ^ 2 := by
    rw [norm_mul, norm_lie_coordProj_apply, Matrix.conjTranspose_apply, norm_star]
    split_ifs <;> simp [sq]
  rw [factor, frobenius_norm_sq_eq_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  exact norm_sum_le_of_le _ fun b _ ↦ (entry a b).le

/-- Let `o` be injective, let `k` be unitary and block diagonal for the signs `ε`, and let
`‖Z‖ ≤ δ` in the Frobenius norm. Let `P = coordProj p` be the diagonal projection to the indices
satisfying `p`, and let `u = lowerMask ε (-o) Z` and `v = lowerMask ε o Z` be the two strictly
triangular parts of `Z` inside the blocks of `ε`. Then the trace of `k P kᴴ (-u + Z - v)` differs
from the trace of `P Z` by at most `δ ‖[P, k]‖²`. -/
lemma norm_trace_conj_coordProj_mul_sub_le (ho : o.Injective) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ‖(k * coordProj p * kᴴ * (-lowerMask ε (-o) Z + Z + -lowerMask ε o Z)).trace -
        (coordProj p * Z).trace‖ ≤
      δ * ‖⁅coordProj p, k⁆‖ ^ 2 := by
  -- Inside the blocks `Z - u - v` is diagonal, and `Q = k P kᴴ` vanishes outside the blocks, so
  -- only the diagonal of `Q` matters.
  set Q : Matrix n n ℂ := k * coordProj p * kᴴ with hQ
  have Q_mem : Q ∈ blockDiagAlg ε := by
    rw [hQ, ← inv_eq_left_inv hk]
    exact mul_mem (mul_mem hk_mem (diagonal_mem_blockDiagAlg _)) (blockDiagAlg.inv_mem hk_mem)
  set W : Matrix n n ℂ := -lowerMask ε (-o) Z + Z + -lowerMask ε o Z with hW
  have off_diagonal (a b : n) (hab : b ≠ a) : Q a b * W b a = 0 := by
    by_cases hε : ε a = ε b
    · rcases lt_or_gt_of_ne (ho.ne hab) with lt | lt <;> simp [hW, hε, lt, lt.not_gt]
    · simp [mem_blockDiagAlg.1 Q_mem a b hε]
  have trace_Q : (Q * W).trace = ∑ a : n, Q a a * Z a a := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply, Fintype.sum_eq_single a (off_diagonal a)]
    simp [hW]
  have trace_P : (coordProj p * Z).trace = ∑ a : n, coordProj p a a * Z a a := by
    simp [coordProj, trace]
  calc ‖(Q * W).trace - (coordProj p * Z).trace‖
      = ‖∑ a, (Q - coordProj p) a a * Z a a‖ := by
        simp only [trace_Q, trace_P, ← sum_sub_distrib, Matrix.sub_apply, sub_mul]
    _ ≤ ∑ a, ‖(Q - coordProj p) a a‖ * δ :=
        norm_sum_le_of_le _ fun a _ ↦
          norm_mul_le_of_le le_rfl ((norm_apply_le Z a a).trans hZ_le)
    _ ≤ δ * ‖⁅coordProj p, k⁆‖ ^ 2 := by
        grw [← sum_mul, sum_norm_conj_coordProj_sub_le hk, mul_comm]
        exact (norm_nonneg _).trans hZ_le

/-- Multiplication on the right by an orthogonal projection does not increase the Frobenius
norm. -/

lemma norm_mul_proj_le {ρ : ℝ} (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖X * P‖ ≤ ρ := by
  rw [← norm_star, star_mul, hP.isSelfAdjoint.star_eq]
  exact norm_proj_mul_le hP (by rwa [norm_star])

/-- The block `P A (1 - P)` of a matrix `A`, which maps the kernel of an orthogonal projection `P`
to its range, has Frobenius norm at most that of the commutator `[P, A] = P A - A P`. -/
lemma norm_cross_le (hP : IsStarProjection P) : ‖P * A * (1 - P)‖ ≤ ‖⁅P, A⁆‖ := by
  have hPP : P * P = P := hP.isIdempotentElem
  rw [show P * A * (1 - P) = P * ⁅P, A⁆ by
    rw [Ring.lie_def]
    linear_combination (norm := noncomm_ring) -hPP * A]
  exact norm_proj_mul_le hP le_rfl

/-- For an orthogonal projection `P`, consider the block `P A (1 - P)` of a matrix `A`, which maps
the kernel of `P` to its range. If `‖A‖ ≤ δ` in the Frobenius norm, then these blocks for two
orthogonal projections `P` and `Q` differ in Frobenius norm by at most `2 δ ‖Q - P‖`. -/
lemma norm_cross_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ) :
    ‖Q * A * (1 - Q) - P * A * (1 - P)‖ ≤ 2 * δ * ‖Q - P‖ :=
  calc ‖Q * A * (1 - Q) - P * A * (1 - P)‖
      = ‖(Q - P) * A * (1 - Q) - P * A * (Q - P)‖ := by
        congr 1
        noncomm_ring
    _ ≤ ‖(Q - P) * A * (1 - Q)‖ + ‖P * A * (Q - P)‖ := norm_sub_le _ _
    _ ≤ ‖Q - P‖ * δ + δ * ‖Q - P‖ :=
        add_le_add (norm_mul_proj_le hQ.one_sub (norm_mul_le_of_le le_rfl hA))
          (norm_mul_le_of_le (norm_proj_mul_le hP hA) le_rfl)
    _ = 2 * δ * ‖Q - P‖ := by ring

/-- Let `P` and `Q` be orthogonal projections and let `A` and `B` be matrices with `‖A‖, ‖B‖ ≤ δ`
and `‖[P, A]‖, ‖[Q, B]‖ ≤ ζ`. Then `crossTrace Q A B = tr (Q A (1 - Q) B)` differs from
`crossTrace P A B` by at most `4 δ ‖Q - P‖ ζ`. -/
lemma norm_crossTrace_sub_le (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hA : ‖A‖ ≤ δ)
    (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ) (hQB : ‖⁅Q, B⁆‖ ≤ ζ) :
    ‖crossTrace Q A B - crossTrace P A B‖ ≤ 4 * δ * ‖Q - P‖ * ζ := by
  -- The term is the trace of `R A (1 - R)` times `(1 - R) B R`, for `R = P` or `R = Q`.
  have crossTrace_eq {R : Matrix n n ℂ} (hR : IsStarProjection R) :
      crossTrace R A B = (R * A * (1 - R) * ((1 - R) * B * (1 - (1 - R)))).trace := by
    rw [sub_sub_cancel, ← mul_assoc, trace_mul_comm _ R]
    simp only [← mul_assoc, hR.isIdempotentElem.eq, mul_assoc _ (1 - R) (1 - R),
      hR.one_sub.isIdempotentElem.eq, crossTrace]
  have second_le : ‖(1 - Q) * B * (1 - (1 - Q))‖ ≤ ζ := by
    have lie_one_sub : ⁅1 - Q, B⁆ = -⁅Q, B⁆ := by simp only [Ring.lie_def]; noncomm_ring
    grw [norm_cross_le hQ.one_sub, lie_one_sub, norm_neg, hQB]
  have second_move : ‖(1 - Q) * B * (1 - (1 - Q)) - (1 - P) * B * (1 - (1 - P))‖ ≤
      2 * δ * ‖Q - P‖ := by
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev P] using
      norm_cross_sub_le hP.one_sub hQ.one_sub hB
  calc ‖crossTrace Q A B - crossTrace P A B‖
      = ‖((Q * A * (1 - Q) - P * A * (1 - P)) * ((1 - Q) * B * (1 - (1 - Q)))).trace +
          (P * A * (1 - P) *
            ((1 - Q) * B * (1 - (1 - Q)) - (1 - P) * B * (1 - (1 - P)))).trace‖ := by
        rw [crossTrace_eq hP, crossTrace_eq hQ, sub_mul (Q * A * (1 - Q)), trace_sub,
          mul_sub (P * A * (1 - P)), trace_sub, sub_add_sub_cancel]
    _ ≤ 2 * δ * ‖Q - P‖ * ζ + ζ * (2 * δ * ‖Q - P‖) :=
        norm_add_le_of_le (norm_trace_mul_le (norm_cross_sub_le hP hQ hA) second_le)
          (norm_trace_mul_le ((norm_cross_le hP).trans hPA) second_move)
    _ = 4 * δ * ‖Q - P‖ * ζ := by ring

/-- Let `P` and `Q` be orthogonal projections, and let `A₁`, `A₂`, `A₃` be matrices of Frobenius
norm at most `δ` whose commutators with `P` and with `Q` have Frobenius norm at most `ζ`. Then
`crossTraceSum Q A₁ A₂ A₃`, the sum of `tr (Q Aᵢ (1 - Q) Aⱼ)` over `i ≤ j` with the terms `i = j`
halved, differs from `crossTraceSum P A₁ A₂ A₃` by at most `18 δ ‖Q - P‖ ζ`, with `‖Q - P‖` the
Frobenius norm. -/
lemma norm_crossTraceSum_sub_le {A₁ A₂ A₃ : Matrix n n ℂ} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hA₁ : ‖A₁‖ ≤ δ) (hA₂ : ‖A₂‖ ≤ δ) (hA₃ : ‖A₃‖ ≤ δ)
    (hP₁ : ‖⁅P, A₁⁆‖ ≤ ζ) (hP₂ : ‖⁅P, A₂⁆‖ ≤ ζ) (hP₃ : ‖⁅P, A₃⁆‖ ≤ ζ)
    (hQ₁ : ‖⁅Q, A₁⁆‖ ≤ ζ) (hQ₂ : ‖⁅Q, A₂⁆‖ ≤ ζ) (hQ₃ : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ‖crossTraceSum Q A₁ A₂ A₃ - crossTraceSum P A₁ A₂ A₃‖ ≤ 18 * δ * ‖Q - P‖ * ζ := by
  let move (A B : Matrix n n ℂ) : ℂ := crossTrace Q A B - crossTrace P A B
  let bound : ℝ := 4 * δ * ‖Q - P‖ * ζ
  have move_le {A B : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hB : ‖B‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ ζ)
      (hQB : ‖⁅Q, B⁆‖ ≤ ζ) : ‖move A B‖ ≤ bound :=
    norm_crossTrace_sub_le hP hQ hA hB hPA hQB
  calc ‖crossTraceSum Q A₁ A₂ A₃ - crossTraceSum P A₁ A₂ A₃‖
      = ‖(move A₁ A₁ + move A₂ A₂ + move A₃ A₃) / 2 +
          move A₁ A₂ + move A₁ A₃ + move A₂ A₃‖ := by
        simp only [crossTraceSum, move]
        ring_nf
    _ ≤ (‖move A₁ A₁‖ + ‖move A₂ A₂‖ + ‖move A₃ A₃‖) / 2 +
          ‖move A₁ A₂‖ + ‖move A₁ A₃‖ + ‖move A₂ A₃‖ := by
        grw [norm_add_le, norm_add₃_le, norm_div, norm_add₃_le, Complex.norm_two]
    _ ≤ 9 / 2 * bound := by
        linarith [move_le hA₁ hA₁ hP₁ hQ₁, move_le hA₂ hA₂ hP₂ hQ₂, move_le hA₃ hA₃ hP₃ hQ₃,
          move_le hA₁ hA₂ hP₁ hQ₂, move_le hA₁ hA₃ hP₁ hQ₃, move_le hA₂ hA₃ hP₂ hQ₃]
    _ = 18 * δ * ‖Q - P‖ * ζ := by ring

/-- For the coordinate projection `P` onto the indices satisfying `p`, the trace
`crossTrace P A B = tr (P A (1 - P) B)` is the sum of `A i j * B j i` over `i` inside and `j`
outside the set. -/
lemma crossTrace_coordProj :
    crossTrace (coordProj p) A B =
      ∑ i : n, ∑ j : n, if p i ∧ ¬p j then A i j * B j i else 0 := by
  simp only [crossTrace, trace, diag_apply, Matrix.mul_apply (M := coordProj p * A * (1 - coordProj p))]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hi : p i <;> by_cases hj : p j <;> simp [coordProj, mul_sub, hi, hj]

/-- Let `P` be the coordinate projection onto the indices satisfying `p`. Passing from `Z` to
`-lowerMask ε o Z`, minus its strictly triangular part for the order `o` inside the blocks of `ε`,
does not increase the Frobenius norm of the commutator with `P`. -/
lemma norm_lie_coordProj_neg_lowerMask_le :
    ‖⁅coordProj p, -lowerMask ε o Z⁆‖ ≤ ‖⁅coordProj p, Z⁆‖ := by
  have lie_eq : ⁅coordProj p, -lowerMask ε o Z⁆ = -⁅coordProj p, lowerMask ε o Z⁆ := by
    simp only [Ring.lie_def, mul_neg, neg_mul, neg_sub']
  rw [lie_eq, norm_neg, lie_coordProj_entryMask]
  exact norm_entryMask_le

/-- Let `Z` lie in the Lie algebra of `U(J)`, where `J` is the diagonal matrix of the signs `ε`.
Then `Z` is skew-Hermitian on the entries at equal signs (the compact part) and Hermitian on the
entries at opposite signs (the noncompact part). -/
lemma apply_of_mem_unitaryLie (hZ : Z ∈ unitaryLie (signMatrix ε)) (i j : n) :
    Z i j = if ε i = ε j then -conj (Z j i) else conj (Z j i) := by
  have lie_eq : Zᴴ * signMatrix ε + signMatrix ε * Z = 0 := hZ
  have entry : conj (Z j i) * ε j + ε i * Z i j = 0 := by
    simpa [signMatrix] using congrFun₂ lie_eq i j
  refine mul_left_cancel₀ (Int.cast_ne_zero.2 (ε j).ne_zero : ((ε j : ℤ) : ℂ) ≠ 0) ?_
  split_ifs with hε
  · rw [hε] at entry
    linear_combination entry
  · rw [Int.units_ne_iff_eq_neg.1 hε, Units.val_neg, Int.cast_neg] at entry
    linear_combination -entry

/-- Let `Z` lie in the Lie algebra of `U(J)`, that is, `Zᴴ J + J Z = 0`, where `J = signMatrix ε` is
the diagonal matrix of the signs `ε`. Let `P = coordProj p` be the diagonal projection to the set
`S` of indices satisfying `p`. Then the squared Frobenius norm `‖[P, Z]‖²` of the commutator is
twice the sum of `|Z j i|²` over `i` in `S` and `j` outside `S`, because `|Z i j| = |Z j i|`. -/
lemma norm_lie_coordProj_sq_of_mem_unitaryLie {ε : n → ℤˣ} {Z : Matrix n n ℂ} {p : n → Prop}
    [DecidablePred p] (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    ‖⁅coordProj p, Z⁆‖ ^ 2 = 2 * ∑ i : n, ∑ j : n, if p i ∧ ¬p j then ‖Z j i‖ ^ 2 else 0 := by
  have norm_swap (i j : n) : ‖Z i j‖ = ‖Z j i‖ := by
    rw [apply_of_mem_unitaryLie hZ i j]
    split_ifs <;> simp
  have entry (i j : n) : ‖⁅coordProj p, Z⁆ i j‖ ^ 2 =
      (if p j ∧ ¬p i then ‖Z i j‖ ^ 2 else 0) + if p i ∧ ¬p j then ‖Z j i‖ ^ 2 else 0 := by
    rw [norm_lie_coordProj_apply, norm_swap j i]
    by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj]
  simp only [frobenius_norm_sq_eq_sum, entry, sum_add_distrib]
  rw [sum_comm, two_mul]

/-- Let `P = coordProj p` be the diagonal projection to the indices satisfying `p`, on which `o` is
smaller than on the other indices, and let `Z` lie in the Lie algebra of `U(J)`, where
`J = signMatrix ε` is the diagonal matrix of the signs `ε`. Let `(A₁, A₂, A₃) = (-u, Z, -v)`, where
`u = lowerMask ε (-o) Z` and `v = lowerMask ε o Z` are the two strictly triangular parts of `Z`
inside the blocks of `ε`. Then `crossTraceSum P A₁ A₂ A₃`, the sum of `tr (P Aᵢ (1 - P) Aⱼ)` over
`i ≤ j` with the terms `i = j` halved, is a quarter of the squared Frobenius norm of the
commutator `[P, Z]`. -/
lemma crossTraceSum_coordProj_eq (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) :
    crossTraceSum (coordProj p) (-lowerMask ε (-o) Z) Z (-lowerMask ε o Z) =
      (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) := by
  classical
  -- `compact` and `noncompact` are the squared norms of the entries of `Z` with row outside and
  -- column inside the set, at equal and at opposite signs. Each of the six terms is a combination
  -- of these two numbers.
  let part (q : n → n → Prop) : ℂ :=
    ∑ i : n, ∑ j : n, if p i ∧ ¬p j then (if q i j then (‖Z j i‖ : ℂ) ^ 2 else 0) else 0
  let compact : ℂ := part fun i j ↦ ε i = ε j
  let noncompact : ℂ := part fun i j ↦ ε i ≠ ε j
  have term {A B : Matrix n n ℂ} (c d : ℂ)
      (h_eq : ∀ i j : n, o i < o j → ε i = ε j → A i j * B j i = c * ‖Z j i‖ ^ 2)
      (h_ne : ∀ i j : n, ε i ≠ ε j → A i j * B j i = d * ‖Z j i‖ ^ 2) :
      crossTrace (coordProj p) A B = c * compact + d * noncompact := by
    simp only [crossTrace_coordProj, compact, noncompact, part, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : p i ∧ ¬p j
    · by_cases hε : ε i = ε j <;> simp [hij, hε, h_eq i j (ho_lt i j hij.1 hij.2), h_ne i j]
    · simp [hij]
  have skew (i j : n) (hε : ε i = ε j) : Z i j * Z j i = -‖Z j i‖ ^ 2 := by
    rw [apply_of_mem_unitaryLie hZ i j, ite_eq_left hε, neg_mul, conj_mul']
  have hermitian (i j : n) (hε : ε i ≠ ε j) : Z i j * Z j i = ‖Z j i‖ ^ 2 := by
    rw [apply_of_mem_unitaryLie hZ i j, ite_eq_right hε, conj_mul']
  have term_self (c : n → ℤ) : crossTrace (coordProj p) (-lowerMask ε c Z) (-lowerMask ε c Z) =
      0 * compact + 0 * noncompact :=
    term 0 0 (fun i j _ _ ↦ by rcases le_total (c i) (c j) with le | le <;> simp [le.not_gt])
      fun i j hε ↦ by simp [hε]
  have term₂₂ : crossTrace (coordProj p) Z Z = -1 * compact + 1 * noncompact :=
    term (-1) 1 (fun i j _ hε ↦ by simp [skew i j hε]) fun i j hε ↦ by simp [hermitian i j hε]
  have term₁₂ : crossTrace (coordProj p) (-lowerMask ε (-o) Z) Z = 1 * compact + 0 * noncompact :=
    term 1 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε]
  have term₂₃ : crossTrace (coordProj p) Z (-lowerMask ε o Z) = 1 * compact + 0 * noncompact :=
    term 1 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε.symm]
  have term₁₃ : crossTrace (coordProj p) (-lowerMask ε (-o) Z) (-lowerMask ε o Z) =
      -1 * compact + 0 * noncompact :=
    term (-1) 0 (fun i j lt hε ↦ by simp [lt, hε, skew i j hε]) fun i j hε ↦ by simp [hε]
  have norm_sq_eq : ((‖⁅coordProj p, Z⁆‖ ^ 2 : ℝ) : ℂ) = 2 * (compact + noncompact) := by
    simp only [norm_lie_coordProj_sq_of_mem_unitaryLie hZ, compact, noncompact, part,
      ← sum_add_distrib, ofReal_mul, ofReal_sum]
    congr! 3 with i _ j _
    by_cases hε : ε i = ε j <;> simp [hε, apply_ite ofReal]
  rw [crossTraceSum, term_self, term_self, term₂₂, term₁₂, term₁₃, term₂₃, ofReal_div, norm_sq_eq,
    ofReal_ofNat]
  ring

/-- For a unitary matrix `k`, the principal minor of `kᴴ X k` on the indices satisfying `p` is
`det (1 + k P kᴴ (X - 1))`, where `P` is the coordinate projection onto these indices. -/
lemma principalMinor_conj_eq_det (hk : kᴴ * k = 1) :
    principalMinor (kᴴ * X * k) p = (1 + k * coordProj p * kᴴ * (X - 1)).det := by
  rw [principalMinor_eq_det_coordProj, mul_assoc k, mul_assoc k, det_one_add_mul_comm k]
  congr 1
  linear_combination (norm := noncomm_ring) coordProj p * hk

/-- For `δ, κ, ζ ≥ 0` and `ζ ≤ x + κ`, the error terms of
`exists_principalMinor_conj_reducedExp_eq_cexp` satisfy `δ κ² + 18 δ κ ζ + 10⁴ δ ζ² ≤ 10⁵ δ (x² +
κ²)`. -/
private lemma mul_sq_add_add_le_mul_sq_add_sq {x κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hζ_le : ζ ≤ x + κ) :
    δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2 ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) :=
  calc δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2
      ≤ δ * κ ^ 2 + 18 * δ * κ * (x + κ) + 10 ^ 4 * δ * (x + κ) ^ 2 := by gcongr
    _ ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) := by
        nlinarith [mul_nonneg hδ (sq_nonneg (x - κ)), mul_nonneg hδ (sq_nonneg x),
          mul_nonneg hδ (sq_nonneg κ)]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `o` be injective, let `S` be the set of indices satisfying `p`, on which `o` is smaller than
on the other indices, and let `P = coordProj p` be the coordinate projection onto `S`. Let `Z` lie
in the Lie algebra of `U(J)`, where `J = signMatrix ε` is the diagonal matrix of the signs `ε`, with
`‖Z‖ ≤ δ ≤ 1 / 20`, and let `k` be unitary and block diagonal for the signs `ε`. Then the principal
minor on `S` of `kᴴ ĝ k`, where `ĝ = reducedExp ε o Z = exp (-u) exp Z exp (-v)` for the two
strictly triangular parts `u`, `v` of `Z` inside the blocks of `ε`, is
`exp (tr (P Z) + ‖[P, Z]‖² / 4 + r)` with `‖r‖ ≤ 10⁵ δ (‖[P, Z]‖² + ‖[P, k]‖²)`. -/
theorem exists_principalMinor_conj_reducedExp_eq_cexp (ho : o.Injective)
    (ho_lt : ∀ i j : n, p i → ¬p j → o i < o j)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) (hδ : δ ≤ 1 / 20) (hZ_le : ‖Z‖ ≤ δ) (hk : kᴴ * k = 1)
    (hk_mem : k ∈ blockDiagAlg ε) :
    ∃ r : ℂ, principalMinor (kᴴ * reducedExp ε o Z * k) p =
        cexp ((coordProj p * Z).trace + (‖⁅coordProj p, Z⁆‖ ^ 2 / 4 : ℝ) + r) ∧
      ‖r‖ ≤ 10 ^ 5 * δ * (‖⁅coordProj p, Z⁆‖ ^ 2 + ‖⁅coordProj p, k⁆‖ ^ 2) := by
  -- The minor is the determinant in `exists_det_one_add_proj_mul_eq_exp` for the three exponents
  -- `A₁`, `Z`, `A₃` of `ĝ` and `Q = k P kᴴ`, with `ζ = |[P, Z]| + 2 δ |[P, k]|`. The two sums in
  -- the exponent are compared with their values at `P` in place of `Q`.
  have hP : IsStarProjection (coordProj p) := isStarProjection_coordProj p
  set P : Matrix n n ℂ := coordProj p
  let Q : Matrix n n ℂ := k * P * kᴴ
  set x : ℝ := ‖⁅P, Z⁆‖
  set κ : ℝ := ‖⁅P, k⁆‖
  let ζ : ℝ := x + 2 * δ * κ
  let A₁ : Matrix n n ℂ := -lowerMask ε (-o) Z
  let A₃ : Matrix n n ℂ := -lowerMask ε o Z
  have hA₁ : ‖A₁‖ ≤ δ := (norm_neg _).trans_le (norm_entryMask_le.trans hZ_le)
  have hA₃ : ‖A₃‖ ≤ δ := (norm_neg _).trans_le (norm_entryMask_le.trans hZ_le)
  have hP₁ : ‖⁅P, A₁⁆‖ ≤ x := norm_lie_coordProj_neg_lowerMask_le
  have hP₃ : ‖⁅P, A₃⁆‖ ≤ x := norm_lie_coordProj_neg_lowerMask_le
  have hQ : IsStarProjection Q :=
    hP.map (Unitary.conjStarAlgAut ℂ _ ⟨k, hk, mul_eq_one_symm hk⟩)
  have hQP : ‖Q - P‖ = κ := norm_conj_sub_eq hP hk
  have hκ_nonneg : 0 ≤ κ := norm_nonneg _
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg Z).trans hZ_le
  have hx_le : x ≤ ζ := le_add_of_nonneg_right (by positivity)
  have hζ_le : ζ ≤ x + κ := add_le_add_right (mul_le_of_le_one_left hκ_nonneg (by linarith)) x
  have lie_Q_le {A : Matrix n n ℂ} (hA : ‖A‖ ≤ δ) (hPA : ‖⁅P, A⁆‖ ≤ x) : ‖⁅Q, A⁆‖ ≤ ζ := by
    grw [norm_lie_le_add (P := P) hA, hPA, hQP]
  let second (R : Matrix n n ℂ) : ℂ := crossTraceSum R A₁ Z A₃
  obtain ⟨rest, det_eq, rest_le⟩ : ∃ rest : ℂ,
      (1 + Q * (NormedSpace.exp A₁ * NormedSpace.exp Z * NormedSpace.exp A₃ - 1)).det =
          cexp ((Q * (A₁ + Z + A₃)).trace + second Q + rest) ∧
        ‖rest‖ ≤ 10 ^ 4 * δ * ζ ^ 2 :=
    exists_det_one_add_proj_mul_eq_exp hQ hδ hA₁ hZ_le hA₃ (lie_Q_le hA₁ hP₁)
      (lie_Q_le hZ_le le_rfl) (lie_Q_le hA₃ hP₃)
  have first_le : ‖(Q * (A₁ + Z + A₃)).trace - (P * Z).trace‖ ≤ δ * κ ^ 2 :=
    norm_trace_conj_coordProj_mul_sub_le ho hZ_le hk hk_mem
  have second_eq : second P = (x ^ 2 / 4 : ℝ) := crossTraceSum_coordProj_eq ho_lt hZ
  have second_le : ‖second Q - second P‖ ≤ 18 * δ * κ * ζ := by
    rw [← hQP]
    exact norm_crossTraceSum_sub_le hP hQ hA₁ hZ_le hA₃ (hP₁.trans hx_le) hx_le
      (hP₃.trans hx_le) (lie_Q_le hA₁ hP₁) (lie_Q_le hZ_le le_rfl) (lie_Q_le hA₃ hP₃)
  refine ⟨((Q * (A₁ + Z + A₃)).trace - (P * Z).trace) + (second Q - second P) + rest, ?_, ?_⟩
  · rw [principalMinor_conj_eq_det hk, reducedExp, det_eq, ← second_eq]
    congr 1
    ring
  · calc ‖((Q * (A₁ + Z + A₃)).trace - (P * Z).trace) + (second Q - second P) + rest‖
        ≤ δ * κ ^ 2 + 18 * δ * κ * ζ + 10 ^ 4 * δ * ζ ^ 2 :=
          norm_add_le_of_le (norm_add_le_of_le first_le second_le) rest_le
      _ ≤ 10 ^ 5 * δ * (x ^ 2 + κ ^ 2) :=
          mul_sq_add_add_le_mul_sq_add_sq hδ_nonneg hκ_nonneg ((norm_nonneg _).trans hx_le) hζ_le

end New.DiscreteSeries

end GrhPort7

-- New.Appendix.DiscreteSeries.GaussianShape
section GrhPort8

/-!
# The Gaussian shape of the coefficient

Near `1` the coefficient `l.dsCoeff g` of a discrete series with a large gap is nearly the phase
`exp (tr μ log g)` times a number in `[0, 1]`, where `μ` is the weight `l.lowestKType`
(`exists_norm_dsCoeff_div_cexp_sub_le`). The coefficient is a mean over `K` of a quotient of
products of minors, and the estimates for one minor are multiplied over the sets `{i | t ≤ w i}` of
a weight `w`. In the comments, `λ^ρ` is `paramAddRho l`, `Q_w` is `gapWeightedNormSq w`, and `ĝ` is
`reducedExp ε l Z`. The Gaussian is `exp (-q)` with `q = Q_{-λ^ρ} (log g) / 4`; note `Q_{-w} = Q_w`.
Except in the first section, the norm of a matrix is the Frobenius norm.

* `USign ε` is the unitary group of the form `diag ε`; `K = maxCompactU ε` is its subgroup of
  unitary matrices, with the Haar measure `haarK ε` of mass one.
* `l : HCParam ε` is a doubled Harish-Chandra parameter `2λ`; `paramAddRho l` is `λ + ρ` and
  `l.lowestKType` is `λ + ρ - 2ρ_c`.
* `weightMinors w g` is the product over `t : ℤ` of the principal minors of `g` on the sets
  `{i | t ≤ w i}`, those with `t ≤ 0` divided by `det g`; `w.kTypeNormSq` is the mean of its
  squared modulus over `K`.
* `l.flenstedJensen g z` is the mean over `k ∈ K` of
  `weightMinors μ (g k) * conj (weightMinors μ k) / weightMinors (-paramAddRho l) (kᴴ z k)`,
  divided by `μ.kTypeNormSq` (Flensted-Jensen's integral); the matrix coefficient `l.dsCoeff` is
  defined through it.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work.
-/

open Matrix MeasureTheory Finset Fintype Ring Complex ComplexConjugate

namespace New.DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε} {δ T q : ℝ}
  {h L A : ℕ} {a b : ℤ} {w : n → ℤ} {Z : Matrix n n ℂ}

section Dimension

open Norms.L2Operator

/-- Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` (the entries of `λ` are distinct, and those
with different signs `ε` are this far apart) and `|l i| ≤ L`. Then the mean `μ.kTypeNormSq` over
`K = maxCompactU ε` of the squared modulus of the highest weight coefficient `weightMinors μ`, for
`μ = l.lowestKType`, is at least `1 / (4 (2000 (n + L + 1) ^ 6) ^ (2 n ^ 2))`. -/
lemma one_le_pow_mul_kTypeNormSq [Nonempty n] (hl : l.HasLargeGap A) (hL : ∀ i : n, |l i| ≤ L) :
    1 ≤ (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * (4 * l.lowestKType.kTypeNormSq) := by
  -- Compare volume and integral on `K`, which has mass one: all of `K` lies in the unit ball for
  -- the operator norm (opened in this section), and `l.dsCoeff k = weightMinors μ k` there.
  have h_univ : {k : maxCompactU ε | ‖(k : Matrix n n ℂ)‖ ≤ 1} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦
      (CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup ⟨_, k.property⟩)).le
  have h_ball : haarK ε {k : maxCompactU ε | ‖(k : Matrix n n ℂ)‖ ≤ 1} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * 1 ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (∫ k : maxCompactU ε, 4 * ‖l.dsCoeff k‖ ^ 2 ∂haarK ε) :=
    measure_ball_le_integral_dsCoeff (hg := hl) hL (haarK ε) (maxCompactU ε).subtype
      integrable_of_compactSpace 1 le_rfl
  rw [← ENNReal.one_le_ofReal, ENNReal.ofReal_mul (by positivity)]
  simpa [h_univ, dsCoeff_of_mem_maxCompactU, integral_const_mul] using h_ball

/-- Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` and `|l i| ≤ L`, and let `T` be at least
`1`, `n ^ 2` and `n ^ 2 log (n + L + 1)`. Then the mean `μ.kTypeNormSq` over `K = maxCompactU ε` of
the squared modulus of the highest weight coefficient `weightMinors μ`, for `μ = l.lowestKType`, is
at least `exp (-5000 T)`. The inverse of `μ.kTypeNormSq` plays the part of the dimension of the
lowest `K`-type, so this takes the place of the bound from Weyl's dimension formula. -/
lemma exp_neg_le_kTypeNormSq [Nonempty n] (hl : l.HasLargeGap A) (hL : ∀ i : n, |l i| ≤ L)
    (hT : 1 ≤ T) (hT_card : card n ^ 2 ≤ T)
    (hT_log : card n ^ 2 * Real.log (card n + L + 1) ≤ T) :
    Real.exp (-(5000 * T)) ≤ l.lowestKType.kTypeNormSq := by
  have h_pos : 0 < l.lowestKType.kTypeNormSq := kTypeNormSq_pos l.lowestKType
  -- Take logarithms in the lower bound.
  have h_log : 0 ≤ 2 * card n ^ 2 * (Real.log 2000 + 6 * Real.log (card n + L + 1)) +
      (Real.log 4 + Real.log l.lowestKType.kTypeNormSq) := by
    simpa (disch := positivity) [Real.log_mul, Real.log_pow] using
      Real.log_nonneg (one_le_pow_mul_kTypeNormSq hl hL)
  -- Here `log 2000 ≤ 2000` and `log 4 ≤ 4` suffice.
  have h_mul : (card n : ℝ) ^ 2 * Real.log 2000 ≤ card n ^ 2 * 2000 := by
    grw [Real.log_le_self (by norm_num)]
  exact (Real.le_log_iff_exp_le h_pos).1
    (by linarith [Real.log_le_self (zero_le_four : (0 : ℝ) ≤ 4)])

end Dimension

open Norms.Frobenius

/-- The quadratic form `Q_w (X) = ∑_{i, j} |w i - w j| |X i j| ^ 2`. -/
noncomputable abbrev gapWeightedNormSq (w : n → ℤ) (X : Matrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, |w i - w j| * ‖X i j‖ ^ 2

omit [DecidableEq n] in
lemma gapWeightedNormSq_nonneg (w : n → ℤ) (X : Matrix n n ℂ) : 0 ≤ gapWeightedNormSq w X := by
  positivity

/-- Let the entries of `w` lie in `[a, b]`, and let `P_t = coordProj (t ≤ w ·)` be the projection
to the coordinates `{i | t ≤ w i}`. The squared Frobenius norms of the commutators `[P_t, X]`,
`a < t ≤ b`, add up to `Q_w (X) = ∑_{i, j} |w i - w j| |X i j| ^ 2`, because exactly
`|w i - w j|` of these sets separate `i` from `j`. -/
lemma sum_norm_lie_coordProj_sq (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) (X : Matrix n n ℂ) :
    ∑ t ∈ Ioc a b, ‖⁅coordProj (t ≤ w ·), X⁆‖ ^ 2 = gapWeightedNormSq w X := by
  have h_card (i j : n) : (#{t ∈ Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)} : ℤ) = |w i - w j| := by
    rw [show {t ∈ Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)} = Ioc (w i ⊓ w j) (w i ⊔ w j) by grind,
      Int.card_Ioc, max_sub_min_eq_abs', Int.toNat_of_nonneg (abs_nonneg _)]
  have h_entry (t : ℤ) (i j : n) :
      ‖⁅coordProj (t ≤ w ·), X⁆ i j‖ ^ 2 = if t ≤ w i ↔ t ≤ w j then 0 else ‖X i j‖ ^ 2 := by
    simp [norm_lie_coordProj_apply, ite_pow]
  simp only [frobenius_norm_sq_eq_sum, h_entry, (Ioc a b).sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by simp [sum_ite, ← h_card]

/-- If the entries of `w` lie in `[a, b]`, the projections `coordProj (t ≤ w ·)` to the coordinates
`{i | t ≤ w i}`, `a < t ≤ b`, add up to `diag w - a`; this is the resulting identity for their
traces against `X`. -/
lemma sum_trace_coordProj_mul (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) (X : Matrix n n ℂ) :
    ∑ t ∈ Ioc a b, (coordProj (t ≤ w ·) * X).trace = (intDiagonal w * X).trace - a * X.trace := by
  have h_card (i : n) : (#{t ∈ Ioc a b | t ≤ w i} : ℤ) = w i - a := by
    rw [show {t ∈ Ioc a b | t ≤ w i} = Ioc a (w i) by grind, Int.card_Ioc,
      Int.toNat_of_nonneg (sub_nonneg.2 (hw i).1)]
  simp only [trace, diag_apply, coordProj, diagonal_mul, (Ioc a b).sum_comm, mul_sum,
    ← sum_sub_distrib, ← sub_mul]
  exact sum_congr rfl fun i _ ↦ by simp [sum_ite, ← Int.cast_sub, ← h_card]

/-- An element of `K = maxCompactU ε` is a unitary matrix. -/
lemma maxCompactU_conjTranspose_mul_self (k : maxCompactU ε) :
    (k : Matrix n n ℂ)ᴴ * (k : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (U_one_mem_unitaryGroup ⟨_, k.property⟩)

/-- On `K = maxCompactU ε`, the product of principal minors `weightMinors w` decays like a Gaussian:
its squared modulus at `k` is at most `exp (-Q_w (k) / 2)`. -/
lemma norm_weightMinors_sq_le_exp (w : n → ℤ) (k : maxCompactU ε) :
    ‖weightMinors w k‖ ^ 2 ≤ Real.exp (-(gapWeightedNormSq w k / 2)) := by
  -- Multiply the bounds for one minor, and use that `det k` has modulus one.
  let M : ℤ := ∑ j : n, |w j|
  have hw : ∀ i : n, -M ≤ w i ∧ w i ≤ M := neg_sum_abs_le_and_le_sum_abs w
  calc ‖weightMinors w k‖ ^ 2
      = ∏ t ∈ Ioc (-M) M, ‖principalMinor (k : Matrix n n ℂ) (t ≤ w ·)‖ ^ 2 := by
        rw [weightMinors_eq_det_zpow_mul_prod (GeneralLinearGroup.det_ne_zero _) _ _ hw, norm_mul,
          norm_zpow, U.norm_det, _root_.one_zpow, one_mul, norm_prod, prod_pow]
    _ ≤ ∏ t ∈ Ioc (-M) M, Real.exp (-(‖⁅coordProj (t ≤ w ·), (k : Matrix n n ℂ)⁆‖ ^ 2 / 2)) :=
        prod_le_prod₀ (fun t _ ↦ sq_nonneg _) fun t _ ↦
          norm_principalMinor_sq_le_exp _ (maxCompactU_conjTranspose_mul_self k)
    _ = Real.exp (-(gapWeightedNormSq w k / 2)) := by
        rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, sum_norm_lie_coordProj_sq hw]

/-- Let `l` have distinct entries, let `w` be a weight whose order is opposite to that of `l`, let
`Z` lie in the Lie algebra of `U(diag ε)` with Frobenius norm at most `δ ≤ 1 / 20`, and let
`k ∈ K = maxCompactU ε`. Put `ĝ = reducedExp ε l Z = exp (-u) exp Z exp (-v)`, where `u` and `v` are
the strictly lower and the strictly upper triangular part, in the order of decreasing `l`, of the
block diagonal part of `Z` (the entries `Z i j` with `ε i = ε j`). Then the highest weight
coefficient `weightMinors w (kᴴ ĝ k)` is `exp (tr (diag w * Z) + Q_w (Z) / 4 + r)` with
`|r| ≤ 10 ^ 5 δ (Q_w (Z) + Q_w (k))`. -/
lemma exists_weightMinors_conj_reducedExp_eq_cexp (hl : Function.Injective l)
    (hw : ∀ i j : n, w j < w i → l i < l j) (hZ : Z ∈ unitaryLie (signMatrix ε))
    (hδ : δ ≤ 1 / 20) (hZ_le : ‖Z‖ ≤ δ) (k : maxCompactU ε) :
    ∃ r : ℂ,
      weightMinors w ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * k) =
        cexp ((intDiagonal w * Z).trace + (gapWeightedNormSq w Z / 4 : ℝ) + r) ∧
      ‖r‖ ≤ 10 ^ 5 * δ * (gapWeightedNormSq w Z + gapWeightedNormSq w k) := by
  -- Multiply the formulas for one minor over the sets `{i | t ≤ w i}`.
  have hk : (k : Matrix n n ℂ)ᴴ * k = 1 := maxCompactU_conjTranspose_mul_self k
  have h_det : ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * k).det = cexp Z.trace := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hk, det_one, one_mul, det_reducedExp]
  have h_minor (t : ℤ) : ∃ r : ℂ,
      principalMinor ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * (k : Matrix n n ℂ)) (t ≤ w ·) =
        cexp ((coordProj (t ≤ w ·) * Z).trace + (‖⁅coordProj (t ≤ w ·), Z⁆‖ ^ 2 / 4 : ℝ) + r) ∧
      ‖r‖ ≤ 10 ^ 5 * δ *
        (‖⁅coordProj (t ≤ w ·), Z⁆‖ ^ 2 + ‖⁅coordProj (t ≤ w ·), (k : Matrix n n ℂ)⁆‖ ^ 2) :=
    exists_principalMinor_conj_reducedExp_eq_cexp hl
      (fun i j hi hj ↦ hw i j ((not_le.1 hj).trans_le hi)) hZ hδ
      hZ_le hk (mem_maxCompactU.1 k.2)
  choose r hr_eq hr_le using h_minor
  let M : ℤ := ∑ j : n, |w j|
  have h_range : ∀ i : n, -M ≤ w i ∧ w i ≤ M := neg_sum_abs_le_and_le_sum_abs w
  refine ⟨∑ t ∈ Ioc (-M) M, r t, ?_, ?_⟩
  · have h_prod : ∏ t ∈ Ioc (-M) M,
        principalMinor ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * (k : Matrix n n ℂ)) (t ≤ w ·) =
          cexp ((intDiagonal w * Z).trace + M * Z.trace + (gapWeightedNormSq w Z / 4 : ℝ) +
            ∑ t ∈ Ioc (-M) M, r t) := by
      rw [prod_congr rfl fun t _ ↦ hr_eq t, ← exp_sum, sum_add_distrib, sum_add_distrib,
        ← ofReal_sum, ← sum_div, sum_norm_lie_coordProj_sq h_range,
        sum_trace_coordProj_mul h_range, Int.cast_neg, neg_mul, sub_neg_eq_add]
    rw [weightMinors_eq_det_zpow_mul_prod (h_det.trans_ne (exp_ne_zero _)) _ _ h_range, h_det,
      h_prod, ← exp_int_mul, ← exp_add, Int.cast_neg]
    exact congrArg cexp (by ring)
  · refine (norm_sum_le_of_le _ fun t _ ↦ hr_le t).trans_eq ?_
    simp only [← mul_sum, sum_add_distrib, sum_norm_lie_coordProj_sq h_range]

/-- The entries of `paramAddRho l - l.lowestKType = 2 ρ_c` (written `twoRho l (ε · = ε ·)`) are at
most `n` in modulus, so the traces of `Z` against the diagonal matrices of the two weights differ
by at most `n ^ 2 ‖Z‖` (Frobenius norm). -/
lemma norm_trace_paramAddRho_sub_trace_lowestKType_le (l : HCParam ε) (Z : Matrix n n ℂ) :
    ‖(intDiagonal (paramAddRho l) * Z).trace - (intDiagonal l.lowestKType * Z).trace‖ ≤
      card n ^ 2 * ‖Z‖ := by
  have h_rho (i : n) : ‖(twoRho l (ε · = ε ·) i : ℂ)‖ ≤ card n :=
    (norm_intCast _).trans_le (mod_cast abs_twoRho_le (ε · = ε ·) i l)
  calc _ = ‖∑ i : n, twoRho l (ε · = ε ·) i * Z i i‖ := by simp [trace, lowestKType, sub_mul]
    _ ≤ ∑ _i : n, card n * ‖Z‖ :=
        norm_sum_le_of_le _ fun i _ ↦ norm_mul_le_of_le (h_rho i) (norm_apply_le Z i i)
    _ = card n ^ 2 * ‖Z‖ := by simp [sq, mul_assoc]

/-- For `k ∈ K = maxCompactU ε` we have `Q_{-λ^ρ} (k) ≤ Q_μ (k) + 2 n ^ 2`. This holds because
`λ^ρ - μ = 2ρ_c` has entries at most `n` in modulus and `‖k‖ ^ 2 = n` (Frobenius norm). Here `2ρ_c`
is the sum of the compact roots (`ε i = ε j`) positive for `l`. -/
lemma gapWeightedNormSq_neg_paramAddRho_le (l : HCParam ε) (k : maxCompactU ε) :
    gapWeightedNormSq (-paramAddRho l) k ≤ gapWeightedNormSq l.lowestKType k + 2 * card n ^ 2 := by
  have h_norm : ‖(k : Matrix n n ℂ)‖ ^ 2 = card n := by
    rw [← ofReal_inj, ← trace_star_mul_self_eq_norm_sq, maxCompactU_conjTranspose_mul_self,
      trace_one, ofReal_natCast]
  have h_diff (i j : n) : |(-paramAddRho l) i - (-paramAddRho l) j| ≤
      |l.lowestKType i - l.lowestKType j| + 2 * card n := by
    simp only [Pi.neg_apply, lowestKType]
    grind [abs_eq_max_neg, abs_twoRho_le (ε · = ε ·) i l, abs_twoRho_le (ε · = ε ·) j l]
  calc gapWeightedNormSq (-paramAddRho l) k
      ≤ ∑ i : n, ∑ j : n, (|l.lowestKType i - l.lowestKType j| + 2 * card n : ℤ) *
          ‖(k : Matrix n n ℂ) i j‖ ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (mod_cast h_diff i j) (sq_nonneg _)
    _ = gapWeightedNormSq l.lowestKType k + 2 * card n * ‖(k : Matrix n n ℂ)‖ ^ 2 := by
        simp [gapWeightedNormSq, frobenius_norm_sq_eq_sum, add_mul, mul_sum, sum_add_distrib]
    _ = gapWeightedNormSq l.lowestKType k + 2 * card n ^ 2 := by rw [h_norm, mul_assoc, ← sq]

/-- Let `l = 2λ` be a parameter of gap `h` (the entries of `λ` are distinct, and those with
different signs `ε` are at least `h` apart), let `Z` lie in the Lie algebra of `U(diag ε)` with
Frobenius norm at most `δ ≤ 1 / 20`, and let `k ∈ K = maxCompactU ε`. Put
`λ^ρ = paramAddRho l = λ + ρ` and `μ = l.lowestKType = λ + ρ - 2ρ_c`, where `ρ` and `ρ_c` are the
half sums of the roots and of the compact roots that are positive for `λ`. Put also
`Q_w (X) = ∑_{i, j} |w i - w j| |X i j| ^ 2`, `q = Q_{-λ^ρ} (Z) / 4` and
`ĝ = reducedExp ε l Z = exp (-u) exp Z exp (-v)`, where `u` and `v` are the strictly lower and the
strictly upper triangular part, in the order of decreasing `l`, of the block diagonal part of `Z`
(the entries `Z i j` with `ε i = ε j`). Then the denominator `weightMinors (-λ^ρ) (kᴴ ĝ k)` of
Flensted-Jensen's integrand at `ĝ`, a product of principal minors, is `exp (q - tr μ Z - r)` with
`|r| ≤ 5 · 10 ^ 5 δ (q + Q_μ (k) + n ^ 2)`. -/
lemma exists_weightMinors_neg_paramAddRho_eq_cexp (hl : l.HasGap h)
    (hZ : Z ∈ unitaryLie (signMatrix ε)) (hδ : δ ≤ 1 / 20) (hZ_le : ‖Z‖ ≤ δ)
    (hq : q = gapWeightedNormSq (-paramAddRho l) Z / 4) (k : maxCompactU ε) :
    ∃ r : ℂ,
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * k) =
        cexp (q - (intDiagonal l.lowestKType * Z).trace - r) ∧
      ‖r‖ ≤ 5 * 10 ^ 5 * δ * (q + gapWeightedNormSq l.lowestKType k + card n ^ 2) := by
  have h_order (i j : n) (hij : (-paramAddRho l) j < (-paramAddRho l) i) : l i < l j :=
    hl.paramAddRho_lt_iff.1 (neg_lt_neg_iff.1 hij)
  obtain ⟨r₀, hr₀_eq, hr₀_le⟩ := exists_weightMinors_conj_reducedExp_eq_cexp hl.injective h_order hZ
    hδ hZ_le k
  refine ⟨(intDiagonal (paramAddRho l) * Z).trace - (intDiagonal l.lowestKType * Z).trace - r₀,
    ?_, ?_⟩
  · have h_neg : (intDiagonal (-paramAddRho l) * Z).trace =
        -(intDiagonal (paramAddRho l) * Z).trace := by simp [trace]
    rw [hr₀_eq, h_neg, ← hq]
    exact congrArg cexp (by ring)
  · have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hZ_le
    have hq_nonneg : 0 ≤ q := by linarith [gapWeightedNormSq_nonneg (-paramAddRho l) Z]
    have h_four_q : gapWeightedNormSq (-paramAddRho l) Z = 4 * q := by linarith
    calc ‖(intDiagonal (paramAddRho l) * Z).trace - (intDiagonal l.lowestKType * Z).trace - r₀‖
        ≤ ‖(intDiagonal (paramAddRho l) * Z).trace - (intDiagonal l.lowestKType * Z).trace‖ +
            ‖r₀‖ := norm_sub_le _ _
      _ ≤ card n ^ 2 * δ +
            10 ^ 5 * δ * (4 * q + (gapWeightedNormSq l.lowestKType k + 2 * card n ^ 2)) := by
          grw [norm_trace_paramAddRho_sub_trace_lowestKType_le, hZ_le, hr₀_le, h_four_q,
            gapWeightedNormSq_neg_paramAddRho_le]
      _ ≤ 5 * 10 ^ 5 * δ * (q + gapWeightedNormSq l.lowestKType k + card n ^ 2) := by
          nlinarith [gapWeightedNormSq_nonneg l.lowestKType k, sq_nonneg (card n : ℝ)]

/-- Let `y` be invertible. Flensted-Jensen's integral `l.flenstedJensen g y` at the identity matrix
`g = 1` is the mean over `k ∈ K = maxCompactU ε` of `|weightMinors μ k| ^ 2 / weightMinors
(-paramAddRho l) (kᴴ y k)`, divided by the mean `μ.kTypeNormSq` of `|weightMinors μ k| ^ 2`. Suppose
that the denominator of the integrand is `exp (q - θ - r k)` for all `k ∈ K`, with `q` real and `θ`,
`r k` complex. Then `l.flenstedJensen 1 y / exp θ` differs from `exp (-q)` by the mean over `K` of
`|weightMinors μ k| ^ 2 exp (-q) (exp (r k) - 1)`, divided by `μ.kTypeNormSq`. -/
lemma flenstedJensen_div_exp_sub {y : Matrix n n ℂ} {θ : ℂ} {r : maxCompactU ε → ℂ} (hy : y.det ≠ 0)
    (h_denom : ∀ k : maxCompactU ε,
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * y * k) = cexp (q - θ - r k)) :
    l.flenstedJensen 1 y / cexp θ - Real.exp (-q) =
      (∫ k : maxCompactU ε,
          (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
  let F (k : maxCompactU ε) : ℂ :=
    weightMinors l.lowestKType (1 * k) * conj (weightMinors l.lowestKType k) /
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * y * k)
  have h_def : l.flenstedJensen 1 y =
      (∫ k : maxCompactU ε, F k ∂haarK ε) / l.lowestKType.kTypeNormSq := rfl
  have hF : Integrable F (haarK ε) := integrable_of_compactSpace <| by
    fun_prop (disch := simp [h_denom, hy, GeneralLinearGroup.det_ne_zero])
  have h_point (k : maxCompactU ε) :
      (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) =
        F k / cexp θ - (‖weightMinors l.lowestKType k‖ ^ 2 : ℝ) * Real.exp (-q) := by
    simp only [F, h_denom, one_mul, mul_conj', exp_sub, ofReal_mul, ofReal_pow, ofReal_exp,
      ofReal_neg, exp_neg]
    field_simp
  have h_sq : Integrable (fun k : maxCompactU ε ↦
      ((‖weightMinors l.lowestKType k‖ ^ 2 : ℝ) * Real.exp (-q) : ℂ)) (haarK ε) :=
    integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  have h_int : ∫ k : maxCompactU ε,
      (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε =
        (∫ k : maxCompactU ε, F k ∂haarK ε) / cexp θ -
          l.lowestKType.kTypeNormSq * Real.exp (-q) := by
    simp only [h_point]
    rw [integral_sub (hF.div_const _) h_sq, integral_div, integral_mul_const,
      integral_complex_ofReal]
  rw [h_int, h_def, sub_div,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (kTypeNormSq_pos l.lowestKType).ne'), div_right_comm]

/-- Let `δ T ≤ 10 ^ (-12)`, `T ≥ 1`, `0 ≤ N ≤ T`, `0 ≤ m ≤ exp (-Q / 2)` and
`|r| ≤ 10 ^ 6 δ (q + Q + N)`, with `δ`, `q`, `Q` nonnegative. Then `m exp (-q) |exp r - 1|` is at
most `exp (-q) m / 10 + exp (-5100 T)`: either `r` is small, or `m exp (-q)` is. -/
lemma mul_norm_exp_sub_one_le {m Q N : ℝ} {r : ℂ} (hT : 1 ≤ T) (hδ_nonneg : 0 ≤ δ)
    (hδT : δ * T ≤ 1e-12) (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hN_nonneg : 0 ≤ N) (hN : N ≤ T)
    (hm_nonneg : 0 ≤ m) (hm : m ≤ Real.exp (-(Q / 2))) (hr : ‖r‖ ≤ 10 ^ 6 * δ * (q + Q + N)) :
    m * Real.exp (-q) * ‖cexp r - 1‖ ≤ Real.exp (-q) / 10 * m + Real.exp (-(5100 * T)) := by
  set s : ℝ := q + Q + N with hs
  rcases le_total s (50000 * T) with h_small | h_large
  · have hr_small : ‖r‖ ≤ 1 / 20 := by linarith [mul_le_mul_of_nonneg_left h_small hδ_nonneg]
    calc m * Real.exp (-q) * ‖cexp r - 1‖ ≤ m * Real.exp (-q) * (2 * (1 / 20)) := by
          grw [Complex.norm_exp_sub_one_le (hr_small.trans (by norm_num)), hr_small]
      _ ≤ _ := by linarith [Real.exp_nonneg (-(5100 * T))]
  · have hδ_le : δ ≤ 1e-12 := (le_mul_of_one_le_right hδ_nonneg hT).trans hδT
    have hr_quarter : ‖r‖ ≤ s / 4 := by
      linarith [mul_le_mul_of_nonneg_right hδ_le (show 0 ≤ s by positivity)]
    have h_exp : ‖cexp r - 1‖ ≤ Real.exp ‖r‖ - 1 := by
      simpa using r.norm_exp_sub_sum_le_exp_norm_sub_sum 1
    calc m * Real.exp (-q) * ‖cexp r - 1‖
        ≤ Real.exp (-(Q / 2)) * Real.exp (-q) * Real.exp (s / 4) := by
          grw [hm, h_exp, hr_quarter, sub_one_lt]
      _ ≤ Real.exp (-(5100 * T)) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith
      _ ≤ Real.exp (-q) / 10 * m + Real.exp (-(5100 * T)) := le_add_of_nonneg_left (by positivity)

/-- **Gaussian shape.** Let the parameter `l = 2λ` have gap `500 n ^ 3 + A` and `|l i| ≤ L`, let `T`
be at least `1`, `n ^ 2` and `n ^ 2 log (n + L + 1)`, and let `δ T ≤ 10 ^ (-12)`. For `g` in the
unitary group `USign ε` of the form `diag ε` with `‖g - 1‖ ≤ δ` (Frobenius norm), the discrete
series coefficient `l.dsCoeff g`, divided by the phase `exp (tr μ log g)`, is within
`ϱ / 10 + exp (-100 T)` of a number `ϱ ∈ [0, 1]`; the proof takes a Gaussian in `log g` for `ϱ`. -/
lemma exists_norm_dsCoeff_div_cexp_sub_le [Nonempty n] (hl : l.HasLargeGap A)
    (hL : ∀ i : n, |l i| ≤ L)
    {g : USign ε} (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ δ) (hT : 1 ≤ T) (hT_card : card n ^ 2 ≤ T)
    (hT_log : card n ^ 2 * Real.log (card n + L + 1) ≤ T) (hδT : δ * T ≤ 1e-12) :
    ∃ ϱ ∈ Set.Icc (0 : ℝ) 1,
      ‖l.dsCoeff g / cexp (intDiagonal l.lowestKType * logOneAdd ((g : Matrix n n ℂ) - 1)).trace -
          ϱ‖ ≤ ϱ / 10 + Real.exp (-100 * T) := by
  -- Take `ϱ = exp (-q)` with `q = gapWeightedNormSq (-λ^ρ) Z / 4`, where `Z = log g` and
  -- `λ^ρ = paramAddRho l`.
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans hg
  have hδ_le : δ ≤ 1e-12 := (le_mul_of_one_le_right hδ_nonneg hT).trans hδT
  have hg_half : ‖(g : Matrix n n ℂ) - 1‖ ≤ 2⁻¹ := by linarith
  set Z : Matrix n n ℂ := logOneAdd ((g : Matrix n n ℂ) - 1)
  have hZ_mem : Z ∈ unitaryLie (signMatrix ε) := logOneAdd_mem_unitaryLie g hg_half
  have hZ_le : ‖Z‖ ≤ 2 * δ := (norm_logOneAdd_le hg_half).trans (by linarith)
  set q : ℝ := gapWeightedNormSq (-paramAddRho l) Z / 4 with hq
  have hq_nonneg : 0 ≤ q := by positivity
  refine ⟨Real.exp (-q), ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
  -- Step 1: a mean over `K`. The unipotent factors of `reducedExp ε l Z` do not change the
  -- integral.
  have h_dsCoeff_eq : l.dsCoeff g = l.flenstedJensen 1 (reducedExp ε l Z) := by
    rw [flenstedJensen_reducedExp hl (by linarith), exp_logOneAdd hg_half, add_sub_cancel,
      dsCoeff_eq_flenstedJensen hl (one_mem _)
        (by simpa using isAccretive_of_norm_sub_one_lt (hg.trans_lt (by linarith))),
      inv_one, one_mul]
  have h_denom (k : maxCompactU ε) : ∃ r : ℂ,
      weightMinors (-paramAddRho l) ((k : Matrix n n ℂ)ᴴ * reducedExp ε l Z * k) =
        cexp (q - (intDiagonal l.lowestKType * Z).trace - r) ∧
      ‖r‖ ≤ 5 * 10 ^ 5 * (2 * δ) * (q + gapWeightedNormSq l.lowestKType k + card n ^ 2) :=
    exists_weightMinors_neg_paramAddRho_eq_cexp hl hZ_mem (by linarith) hZ_le hq k
  choose r hr_eq hr_le using h_denom
  have h_mean : l.dsCoeff g / cexp (intDiagonal l.lowestKType * Z).trace - Real.exp (-q) =
      (∫ k : maxCompactU ε,
          (‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1) ∂haarK ε) /
        l.lowestKType.kTypeNormSq := by
    rw [h_dsCoeff_eq, flenstedJensen_div_exp_sub (det_reducedExp.trans_ne (exp_ne_zero _)) hr_eq]
  -- Step 2: the integrand is small where `r k` is not.
  have h_point (k : maxCompactU ε) :
      ‖(‖weightMinors l.lowestKType k‖ ^ 2 * Real.exp (-q) : ℝ) * (cexp (r k) - 1)‖ ≤
        Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2 + Real.exp (-(5100 * T)) := by
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    exact mul_norm_exp_sub_one_le hT hδ_nonneg hδT hq_nonneg (gapWeightedNormSq_nonneg _ _)
      (sq_nonneg _) hT_card (sq_nonneg _) (norm_weightMinors_sq_le_exp l.lowestKType k)
      ((hr_le k).trans_eq (by ring))
  -- Integrate this bound, and use the lower bound for `l.lowestKType.kTypeNormSq`.
  have h_sq : Integrable (fun k : maxCompactU ε ↦
      Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2) (haarK ε) :=
    integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  have h_pos : 0 < l.lowestKType.kTypeNormSq := kTypeNormSq_pos l.lowestKType
  rw [h_mean, norm_div, Complex.norm_of_nonneg h_pos.le, div_le_iff₀ h_pos]
  calc _ ≤ ∫ k : maxCompactU ε, Real.exp (-q) / 10 * ‖weightMinors l.lowestKType k‖ ^ 2 +
          Real.exp (-(5100 * T)) ∂haarK ε :=
        norm_integral_le_of_norm_le (h_sq.fun_add (integrable_const _)) (.of_forall h_point)
    _ = Real.exp (-q) / 10 * l.lowestKType.kTypeNormSq +
          Real.exp (-100 * T) * Real.exp (-(5000 * T)) := by
        rw [← Real.exp_add, show -100 * T + -(5000 * T) = -(5100 * T) by ring]
        simp [integral_add h_sq (integrable_const _), integral_const_mul]
    _ ≤ (Real.exp (-q) / 10 + Real.exp (-100 * T)) * l.lowestKType.kTypeNormSq := by
        grw [exp_neg_le_kTypeNormSq hl hL hT hT_card hT_log, add_mul]

end New.DiscreteSeries

end GrhPort8

-- New.Appendix.DiscreteSeries.SteepParameters
section GrhPort9

/-!
# Steep parameters and the setting of Laplace's method

This file begins the localization near the compact subgroups. It concerns a group `S` that maps to
`U(ε) × U(η)`, for two vectors of signs `ε` and `η`, together with the parameters of two discrete
series. Let `μ` and `μ'` be the diagonal matrices of the weights of their lowest `K`-types. Among
other properties, the function `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` of the image `(g, g')` of
`s`, the difference of the two phases, is additive and purely imaginary.
The file defines the phase difference `New.HCParam.phase`, steep parameters, the properties
`New.DiscreteSeries.IsLaplaceDatum` and the integrand `New.HCParam.laplaceIntegrand`. It also
proves the polar decomposition of an invertible matrix.

## Main definitions and results

* `New.DiscreteSeries.IsLaplaceDatum`: the properties of `j : S →* U(ε) × U(η)` and `φ` that
  Laplace's method uses; `New.HCParam.laplaceIntegrand` is the function that is integrated.
* `New.DiscreteSeries.IsSteep`: the parameter `l` for the signs `ε` is steep with respect to `B`
  and the splitting `e : X ⊕ Fin M ≃ n` of the coordinates.

Notions from other files:
* `New.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `New.HCParam.lowestKType l`: the highest weight of the lowest `K`-type of the parameter `l`.
* `New.HCParam.dsCoeff l`: the matrix coefficient of that `K`-type, as a function of a matrix.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Localization` for related work.
-/

noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int New.HCParam

namespace New.DiscreteSeries

open MatrixOrder in
/-- Polar decomposition: an invertible matrix is a unitary matrix times a positive semidefinite
matrix. -/
lemma exists_unitary_mul_posSemidef {X : Type} [Fintype X] [DecidableEq X] {a : Matrix X X ℂ}
    (ha : IsUnit a) :
    ∃ k ∈ unitaryGroup X ℂ, ∃ z : Matrix X X ℂ, z.PosSemidef ∧ a = k * z := by
  let z : Matrix X X ℂ := CFC.abs a
  have hz : z.PosSemidef := (CFC.abs_nonneg a).posSemidef
  have hz_sq : z * z = aᴴ * a := CFC.abs_mul_abs a
  have hz_det : IsUnit z.det := (isUnit_iff_isUnit_det z).1
    (isUnit_of_mul_isUnit_left (y := z) (by simpa [hz_sq] using ha.star.mul ha))
  refine ⟨a * z⁻¹, mem_unitaryGroup_iff'.2 ?_, z, hz,
    (nonsing_inv_mul_cancel_right _ _ hz_det).symm⟩
  calc star (a * z⁻¹) * (a * z⁻¹) = z⁻¹ * (z * z) * z⁻¹ := by
        simp [hz_sq, star_eq_conjTranspose, hz.isHermitian.inv.eq, mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul_cancel_left _ _ hz_det, mul_nonsing_inv _ hz_det]

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} (l : HCParam ε) {η : m → ℤˣ} (k : HCParam η)
  (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S → ℂ)

/-! ### The setting of Laplace's method -/

/-- The difference `tr (μ Y) - tr (μ' Y')` of the two phases at `x = (Y, Y')`, where `μ` and `μ'`
are the weights of the lowest `K`-types of `l` and `k`, as diagonal matrices. -/
def _root_.New.HCParam.phase (x : Matrix n n ℂ × Matrix m m ℂ) : ℂ :=
  (intDiagonal l.lowestKType * x.1).trace - (intDiagonal k.lowestKType * x.2).trace

/-- The parameter `l` for the signs `ε` is steep with respect to `B` and the splitting
`e : X ⊕ Fin M ≃ n` of the coordinates: on `X` the sign is `+1` and the weight of the lowest
`K`-type is `0`; on the other `M` coordinates the signs are `+, -, +, …` and the weight decreases
strictly in `[-3 B, -B]`. -/
structure IsSteep : Prop where
  /-- The sign `ε` is `+1` on `X`. -/
  sign_inl (x : X) : ε (e (Sum.inl x)) = 1
  /-- On the other `M` indices the signs alternate, starting with `+1`. -/
  sign_inr (i : Fin M) : ε (e (Sum.inr i)) = (-1) ^ (i : ℕ)
  /-- The weight `l.lowestKType` of the lowest `K`-type is `0` on `X`. -/
  weight_eq_zero (x : X) : l.lowestKType (e (Sum.inl x)) = 0
  /-- On the other `M` indices the weight is strictly decreasing. -/
  weight_strictAnti : StrictAnti fun i : Fin M ↦ l.lowestKType (e (Sum.inr i))
  /-- On the other `M` indices the weight lies between `-3 B` and `-B`. -/
  weight_mem (i : Fin M) : (l.lowestKType (e (Sum.inr i)) : ℝ) ∈ Set.Icc (-3 * B) (-B)

/-- The pair `(g - 1, g' - 1)` for the two components `g`, `g'` of `j s`. -/
abbrev subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

/-- The function to which Laplace's method applies: the coefficient of `l` at the first
component of `j s`, times the conjugate of the coefficient of `k` at the second, times
`exp (-φ s)`, for a function `φ` on `S` (under `IsLaplaceDatum`, the difference of the two phases).
-/
def _root_.New.HCParam.laplaceIntegrand (s : S) : ℂ :=
  l.dsCoeff (j s).1 * conj (k.dsCoeff (j s).2) * cexp (-φ s)

/-- The properties of `j : S →* U(ε) × U(η)` and `φ` that Laplace's method uses: `l` is steep, the
difference of the two phases is an additive and imaginary function `φ`, the two traces agree, the
weights of `k` are nonnegative, at most `3 B` if `η` takes both signs, and zero on the image of
`τ`, where the signs are `+1`, and the image of `j` contains a diagonal copy of `U(X)`. -/
structure IsLaplaceDatum : Prop extends IsSteep l B e where
  /-- `φ s` is the difference of the two phases at `j s - 1`. -/
  phase_eq (s : S) : l.phase k (subOnePair j s) = φ s
  /-- The two components of `j s`, minus `1`, have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The function `φ` is additive. -/
  phase_mul (s t : S) : φ (s * t) = φ s + φ t
  /-- The function `φ` is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).re = 0
  /-- In the second factor the sign is `+1` and the weight `k.lowestKType` is `0` on the image
  of `τ`. -/
  sign_weight_right (x : X) : η (τ x) = 1 ∧ k.lowestKType (τ x) = 0
  /-- The weight `k.lowestKType` is nonnegative, and at most `3 B` at each index whose sign
  differs from that of some other index; if `η` takes both signs, this is every index. -/
  weight_nonneg_and_le (i i' : m) : 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B)
  /-- The image of `j` contains a diagonal copy of `U(X)`, placed by `e` in the first factor and by
  `τ` in the second: `inclMatrix ℂ σ` is the matrix of the map `σ` of indices, whose column `x`
  is the standard basis vector at `σ x`. -/
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
    subOnePair j s =
      (inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ,
        inclMatrix ℂ τ * (u - 1) * (inclMatrix ℂ τ)ᴴ)

end New.DiscreteSeries

end Localization

end

end GrhPort9
