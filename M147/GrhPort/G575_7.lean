module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.General.Analysis.PackingAndSobolev
public import New.Spanning.RemainingTerms.Box
public import New.Spanning.Unfolding.BesselLevelStructure
public import GrhPort.G568_7
public import GrhPort.G213_6
public import GrhPort.G246_9
public import GrhPort.G526_9
public import Lib.Analytic.EntireLFunction
public import GrhPort.G364_8
public import GrhPort.G418_11

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.MainTerm.Frequencies
section GrhPort0

/-!
# Sums over frequencies

The frequencies are the elements `ν` of a totally complex number field `E`. If `E` has `f` infinite
places, the sum of `∏_v [ν]_v ^ (-3)` over any finite subset of `E` is at most `C ^ f` with
`C = 64 * 38 * e ^ 4`. At an infinite place `[ν]_v` is `(max 1 |ν|_v) ^ 2`, with `|ν|_v` the usual
absolute value, and the finite places together give the norm of the denominator of `ν`. The numbers
with a given denominator `𝔟` lie in `N 𝔟` cosets of the ring of integers, each coset is counted by
small squares, and the sum over `𝔟` is at most the value at `2` of the Dedekind zeta function.

Notions from other files:
* `Φ v`: the chosen complex embedding of `E` that induces the infinite place `v`
  (`PlaceEmbedding E`).
-/

open NumberField Finset

noncomputable section

namespace New

variable {E : Type} [Field E] [NumberField E]

/-- The denominator of `ν`: the ideal of the integers `a` such that `a ν` is integral. -/
def denominator (ν : E) : Ideal (𝓞 E) where
  carrier := {a : 𝓞 E | IsIntegral ℤ (algebraMap (𝓞 E) E a * ν)}
  zero_mem' := by simpa using isIntegral_zero
  add_mem' ha hb := by simpa [add_mul] using IsIntegral.add ha hb
  smul_mem' c a ha := by simpa [mul_assoc] using IsIntegral.mul c.isIntegral_coe ha

omit [NumberField E] in
lemma mem_denominator {ν : E} {a : 𝓞 E} :
    a ∈ denominator ν ↔ IsIntegral ℤ (algebraMap (𝓞 E) E a * ν) :=
  Iff.rfl

lemma denominator_ne_bot (ν : E) : denominator ν ≠ ⊥ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) ν
  refine (Submodule.ne_bot_iff _).2 ⟨b, ?_, nonZeroDivisors.ne_zero hb⟩
  simpa [mem_denominator, mul_div_cancel₀, nonZeroDivisors.ne_zero hb] using a.isIntegral_coe

/-- Suppose that `(a) = 𝔟 𝔠` with `𝔟 ≠ 0` and that `r ν` is integral for all `r ∈ 𝔟`, that is,
`𝔟 ≤ denominator ν`. Then `a ν` is an integer in `𝔠`. -/
lemma exists_mem_algebraMap_eq_mul {a : 𝓞 E} {𝔟 𝔠 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥)
    (h𝔠 : Ideal.span {a} = 𝔟 * 𝔠) {ν : E} (hν : 𝔟 ≤ denominator ν) :
    ∃ x : 𝔠, algebraMap (𝓞 E) E (x : 𝓞 E) = algebraMap (𝓞 E) E a * ν := by
  have h_lift (r : 𝓞 E) (hr : r ∈ 𝔟) :
      ∃ y : 𝓞 E, algebraMap (𝓞 E) E y = algebraMap (𝓞 E) E r * ν :=
    ⟨⟨_, mem_denominator.1 (hν hr)⟩, rfl⟩
  have ha : a ∈ 𝔟 := Ideal.dvd_span_singleton.1 ⟨𝔠, h𝔠⟩
  obtain ⟨x, hx⟩ := h_lift a ha
  have h_le : 𝔟 * Ideal.span {x} ≤ 𝔟 * 𝔠 := by
    rw [← h𝔠, mul_comm, Ideal.span_singleton_mul_le_iff]
    intro r hr
    obtain ⟨y, hy⟩ := h_lift r hr
    have h_eq : y * a = x * r := RingOfIntegers.coe_injective <| by
      simp only [map_mul, hx, hy]
      ring
    exact Ideal.mem_span_singleton'.2 ⟨y, h_eq⟩
  have h_dvd : 𝔠 ∣ Ideal.span {x} := (mul_dvd_mul_iff_left h𝔟).1 (Ideal.dvd_iff_le.2 h_le)
  exact ⟨⟨x, Ideal.dvd_span_singleton.1 h_dvd⟩, hx⟩

/-- For a nonzero ideal `𝔟`, the numbers `ν` whose denominator (the ideal of the integers `a`
with `a ν` integral) contains `𝔟` can be given `N 𝔟` labels so that two numbers with the same
label differ by an algebraic integer. -/
lemma exists_coset_label {𝔟 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥) :
    ∃ label : E → Fin (Ideal.absNorm 𝔟), ∀ ν ν' : E,
      𝔟 ≤ denominator ν → 𝔟 ≤ denominator ν' → label ν = label ν' → IsIntegral ℤ (ν - ν') := by
  -- Write `(a) = 𝔟 𝔠` with `a ≠ 0`. Multiplication by `a` maps these numbers into `𝔠` and the
  -- integers onto `(a)`, and `𝔠 / (a)` has `N 𝔟` elements.
  obtain ⟨a, ha, ha_ne⟩ := (Submodule.ne_bot_iff 𝔟).1 h𝔟
  obtain ⟨𝔠, h𝔠⟩ : 𝔟 ∣ Ideal.span {a} := Ideal.dvd_span_singleton.2 ha
  have h_mul (ν : E) (hν : 𝔟 ≤ denominator ν) :
      ∃ x : 𝔠, algebraMap (𝓞 E) E (x : 𝓞 E) = algebraMap (𝓞 E) E a * ν :=
    exists_mem_algebraMap_eq_mul h𝔟 h𝔠 hν
  choose! x hx using h_mul
  let A : AddSubgroup 𝔠 := (Ideal.span {a}).toAddSubgroup.addSubgroupOf 𝔠.toAddSubgroup
  have h_index : A.index = Ideal.absNorm 𝔟 := by
    -- the norm of an ideal is the index of its additive group
    have h_tower : A.index * Ideal.absNorm 𝔠 = Ideal.absNorm (Ideal.span {a}) := by
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      exact AddSubgroup.relIndex_mul_index (h𝔠.trans_le Ideal.mul_le_right)
    have h𝔠_ne : 𝔠 ≠ ⊥ := fun h_bot ↦ ha_ne (by simpa [h_bot] using h𝔠)
    simpa [h𝔠, Ideal.absNorm_eq_zero_iff, h𝔠_ne] using h_tower
  have : Finite (𝔠 ⧸ A) := AddSubgroup.index_ne_zero_iff_finite.1 <| by
    rwa [h_index, Ne, Ideal.absNorm_eq_zero_iff]
  let e : 𝔠 ⧸ A ≃ Fin (Ideal.absNorm 𝔟) := Finite.equivFinOfCardEq h_index
  refine ⟨fun ν : E ↦ e (QuotientAddGroup.mk (x ν)), fun ν ν' hν hν' h_label ↦ ?_⟩
  have h_mem : x ν - x ν' ∈ A := QuotientAddGroup.eq_iff_sub_mem.1 (e.injective h_label)
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 E, t * a = x ν - x ν' :=
    Ideal.mem_span_singleton'.1 (AddSubgroup.mem_addSubgroupOf.1 h_mem)
  have h_eq : algebraMap (𝓞 E) E a * algebraMap (𝓞 E) E t = algebraMap (𝓞 E) E a * (ν - ν') := by
    rw [mul_comm, ← map_mul, ht, map_sub, hx ν hν, hx ν' hν', mul_sub]
  rw [← mul_left_cancel₀ (by simpa using ha_ne) h_eq]
  exact t.isIntegral_coe

/-- The sum of `Ideal.absNorm 𝔟 ^ (-2)` over a finite set `s` of ideals of the ring of integers of
`E` is at most `exp (2 [E : ℚ])`, where `[E : ℚ] = Module.finrank ℚ E`: it is at most the value at
`2` of the Euler product with all coefficients equal to `1`, that is `ζ_E(2)`. -/
lemma sum_absNorm_inv_sq_le (s : Finset (Ideal (𝓞 E))) :
    ∑ 𝔟 ∈ s, (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ 2 ≤ Real.exp (2 * Module.finrank ℚ E) := by
  let ζ : ℂ := eulerProd (fun _ : FinPlace E ↦ 1) 2
  have h_sum : HasSum (fun 𝔟 : Ideal (𝓞 E) ↦ (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ 2) ζ.re := by
    have h_euler : HasSum (fun 𝔟 : Ideal (𝓞 E) ↦ (Ideal.absNorm 𝔟 : ℂ) ^ (-2 : ℂ)) ζ := by
      simpa using hasSum_eulerProd (K := E) (s := 2) 1 (by simp) (by simp)
    refine (Complex.hasSum_re h_euler).congr_fun fun 𝔟 ↦ ?_
    simp [Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  have h_log : Real.log ‖ζ‖ ≤ 2 * Module.finrank ℚ E := by
    obtain ⟨-, h_abs⟩ : ζ ≠ 0 ∧ |Real.log ‖ζ‖| ≤ 2 * Module.finrank ℚ E * 2 ^ (2 - 2 : ℝ) :=
      eulerProd_ne_zero_and_abs_log_norm_le (s := 2) (by simp) le_rfl le_rfl
    simpa using le_of_abs_le h_abs
  calc _ ≤ ζ.re := sum_le_hasSum s (fun _ _ ↦ by positivity) h_sum
    _ ≤ ‖ζ‖ := Complex.re_le_norm ζ
    _ ≤ _ := Real.le_exp_of_log_le h_log

/-- The lower left corner `m.1 / 2 + (m.2 / 2) * I` of the square of side `1 / 2` with index
`m`. -/
def squareCorner (m : ℤ × ℤ) : ℂ := ⟨m.1 / 2, m.2 / 2⟩

/-- The index `(⌊2 * z.re⌋, ⌊2 * z.im⌋)` of the square of side `1 / 2` that contains `z`. The
square with index `(a, b)` is `[a / 2, (a + 1) / 2) × [b / 2, (b + 1) / 2)`. -/
def squareIndex (z : ℂ) : ℤ × ℤ := (⌊2 * z.re⌋, ⌊2 * z.im⌋)

lemma norm_lt_one_of_abs_lt {z : ℂ} (h_re : |z.re| < 1 / 2) (h_im : |z.im| < 1 / 2) : ‖z‖ < 1 := by
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- If `z` and `w` have the same index `squareIndex z = (⌊2 * z.re⌋, ⌊2 * z.im⌋)`, that is, if they
lie in the same half-open square `[a / 2, (a + 1) / 2) × [b / 2, (b + 1) / 2)` with `a` and `b`
integers, then their distance is less than one. -/
lemma norm_sub_lt_one_of_squareIndex_eq {z w : ℂ} (h_index : squareIndex z = squareIndex w) :
    ‖z - w‖ < 1 := by
  obtain ⟨h_re, h_im⟩ : ⌊2 * z.re⌋ = ⌊2 * w.re⌋ ∧ ⌊2 * z.im⌋ = ⌊2 * w.im⌋ := by
    simpa [squareIndex] using h_index
  have h_half {a b : ℝ} (h_floor : ⌊2 * a⌋ = ⌊2 * b⌋) : |a - b| < 1 / 2 := by
    have h_double : |2 * a - 2 * b| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h_floor
    rw [← mul_sub, abs_mul, abs_two] at h_double
    linarith
  exact norm_lt_one_of_abs_lt (by simpa using h_half h_re) (by simpa using h_half h_im)

/-- The corner `squareCorner m = m.1 / 2 + (m.2 / 2) * I` lies in the square with index `m`, where
`squareIndex z = (⌊2 * z.re⌋, ⌊2 * z.im⌋)`. -/
lemma squareIndex_squareCorner (m : ℤ × ℤ) : squareIndex (squareCorner m) = m := by
  simp [squareIndex, squareCorner, mul_div_cancel₀]

/-- The weight `(max 1 ‖z‖)⁻¹ ^ 6` of a complex number `z` is at most `64` times the weight of the
lower left corner of the square of side `1 / 2` that contains `z`. -/
lemma weight_le_weight_corner (z : ℂ) :
    (max 1 ‖z‖)⁻¹ ^ 6 ≤ 64 * (max 1 ‖squareCorner (squareIndex z)‖)⁻¹ ^ 6 := by
  have h_near : ‖squareCorner (squareIndex z) - z‖ < 1 :=
    norm_sub_lt_one_of_squareIndex_eq (squareIndex_squareCorner _)
  have h_le : max 1 ‖squareCorner (squareIndex z)‖ ≤ 2 * max 1 ‖z‖ := by
    have h_sub : ‖squareCorner (squareIndex z)‖ - ‖z‖ ≤ ‖squareCorner (squareIndex z) - z‖ :=
      norm_sub_norm_le _ _
    have h_one : 1 ≤ max 1 ‖z‖ := le_max_left 1 ‖z‖
    have h_norm : ‖z‖ ≤ max 1 ‖z‖ := le_max_right 1 ‖z‖
    exact max_le (by linarith) (by linarith)
  calc _ = 64 * (2 * max 1 ‖z‖)⁻¹ ^ 6 := by ring
    _ ≤ _ := by gcongr

/-- For distinct index pairs `m ≠ m'` in `ℤ × ℤ`, the grid corners
`squareCorner m = m.1 / 2 + (m.2 / 2) * I` and `squareCorner m'` have distance at least `1 / 2`. -/
lemma pairwise_half_le_norm_squareCorner_sub :
    Pairwise fun m m' : ℤ × ℤ ↦ 1 / 2 ≤ ‖squareCorner m - squareCorner m'‖ := by
  intro m m' h_ne
  by_contra! h_lt
  have h_eq {a b : ℤ} (h_half : |(a : ℝ) / 2 - b / 2| < 1 / 2) : a = b := by
    rw [← sub_div, abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos] at h_half
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast h_half))
  refine h_ne (Prod.ext (h_eq ?_) (h_eq ?_))
  · simpa [squareCorner] using (Complex.abs_re_le_norm _).trans_lt h_lt
  · simpa [squareCorner] using (Complex.abs_im_le_norm _).trans_lt h_lt

/-- Over any finitely many indices `m`, the weights `(max 1 ‖z‖)⁻¹ ^ 6` at the grid points
`z = squareCorner m = m.1 / 2 + (m.2 / 2) * I` add up to at most `38`. -/
lemma sum_weight_corner_le (s : Finset (ℤ × ℤ)) :
    ∑ m ∈ s, (max 1 ‖squareCorner m‖)⁻¹ ^ 6 ≤ 38 := by
  -- Distinct corners have distance at least `1 / 2`, so the packing bound for separated points
  -- applies to the sum over all corners.
  let u (m : ℤ × ℤ) : ℝ := max 1 ‖squareCorner m‖
  obtain ⟨h_summable, h_tsum⟩ : Summable (fun m : ℤ × ℤ ↦ u m ^ (-6 : ℝ)) ∧
      ∑' m : ℤ × ℤ, u m ^ (-6 : ℝ) ≤ (1 + 2 * 1 / (1 / 2)) ^ Module.finrank ℝ ℂ * (3 / 2) :=
    tsum_le_of_separated (hf := pairwise_half_le_norm_squareCorner_sub) (hm := one_half_pos)
      (hR := zero_le_one) (hu_one := by simp [u]) (hu := by simp [u]) (hA := by norm_num)
      (hc := by norm_num)
  calc _ = ∑ m ∈ s, u m ^ (-6 : ℝ) := by simp [u, Real.rpow_neg_ofNat]
    _ ≤ ∑' m : ℤ × ℤ, u m ^ (-6 : ℝ) := h_summable.sum_le_tsum s fun _ _ ↦ by positivity
    _ ≤ (1 + 2 * 1 / (1 / 2)) ^ Module.finrank ℝ ℂ * (3 / 2) := h_tsum
    _ ≤ 38 := by norm_num

variable [PlaceEmbedding E]

/-- Let `X` be a finite subset of a totally complex field `E` any two elements of which differ by
an algebraic integer. Then the sum over `ν ∈ X` of the archimedean weights
`∏_v (max 1 ‖Φ v ν‖)⁻¹ ^ 6` is at most `(64 * 38) ^ f`, where `Φ v` is the chosen embedding at `v`
and `f` is the number of infinite places. -/
lemma sum_coset_weight_le [IsTotallyComplex E] {X : Finset E}
    (hX : ∀ ν ∈ X, ∀ ν' ∈ X, IsIntegral ℤ (ν - ν')) :
    ∑ ν ∈ X, ∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6 ≤ (64 * 38) ^ Core.numInfPlaces E := by
  -- A product of squares of side `1 / 2` holds at most one point of `X`, since the product of the
  -- absolute values of a nonzero algebraic integer is at least one. So the sum is at most a
  -- product of sums over squares.
  let cell (ν : E) (v : InfinitePlace E) : ℤ × ℤ := squareIndex (Φ v ν)
  let w (m : ℤ × ℤ) : ℝ := 64 * (max 1 ‖squareCorner m‖)⁻¹ ^ 6
  have h_inj : Set.InjOn cell X := by
    intro ν hν ν' hν' h_cell
    by_contra h_ne
    have h_lt : ∏ v : InfinitePlace E, ‖Φ v (ν - ν')‖ < ∏ _ : InfinitePlace E, 1 :=
      prod_lt_prod_of_nonempty₀ (fun v _ ↦ by simpa [sub_ne_zero] using (Φ v).injective.ne h_ne)
        (fun v _ ↦ by simpa using norm_sub_lt_one_of_squareIndex_eq (congrFun h_cell v))
        univ_nonempty
    exact (one_le_prod_norm_Φ (hX ν hν ν' hν') (sub_ne_zero.2 h_ne)).not_gt (by simpa using h_lt)
  let cells (v : InfinitePlace E) : Finset (ℤ × ℤ) := X.image fun ν : E ↦ cell ν v
  calc
    _ ≤ ∑ ν ∈ X, ∏ v : InfinitePlace E, w (cell ν v) := by grw [weight_le_weight_corner]
    _ = ∑ c ∈ X.image cell, ∏ v : InfinitePlace E, w (c v) := by rw [sum_image h_inj]
    _ ≤ ∑ c ∈ Fintype.piFinset cells, ∏ v : InfinitePlace E, w (c v) := by
      gcongr
      exact image_subset_iff.2 fun ν hν ↦ Fintype.mem_piFinset.2 fun v ↦ mem_image_of_mem _ hν
    _ = ∏ v : InfinitePlace E, ∑ m ∈ cells v, w m := (prod_univ_sum cells fun _ ↦ w).symm
    _ ≤ ∏ _ : InfinitePlace E, (64 * 38 : ℝ) := by
      gcongr with v
      grw [← mul_sum, sum_weight_corner_le]
    _ = _ := by simp

/-- Let `X` be a finite subset of a totally complex field `E`. The archimedean weights
`∏_v (max 1 ‖Φ v ν‖)⁻¹ ^ 6` of those `ν ∈ X` with a given nonzero denominator `𝔟` add up to at most
`Ideal.absNorm 𝔟 * (64 * 38) ^ Core.numInfPlaces E`, as these `ν` lie in at most `Ideal.absNorm 𝔟`
cosets of the integers. -/
lemma sum_weight_filter_denominator_eq_le [IsTotallyComplex E] [DecidableEq (Ideal (𝓞 E))]
    (X : Finset E) {𝔟 : Ideal (𝓞 E)} (h𝔟 : 𝔟 ≠ ⊥) :
    ∑ ν ∈ X with denominator ν = 𝔟, ∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6 ≤
      Ideal.absNorm 𝔟 * (64 * 38) ^ Core.numInfPlaces E := by
  obtain ⟨label, h_label⟩ : ∃ label : E → Fin (Ideal.absNorm 𝔟), ∀ ν ν' : E,
      𝔟 ≤ denominator ν → 𝔟 ≤ denominator ν' → label ν = label ν' → IsIntegral ℤ (ν - ν') :=
    exists_coset_label h𝔟
  calc
    _ = ∑ k : Fin (Ideal.absNorm 𝔟), ∑ ν ∈ {ν ∈ X | denominator ν = 𝔟} with label ν = k,
          ∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6 := by rw [sum_fiberwise]
    _ ≤ ∑ _ : Fin (Ideal.absNorm 𝔟), (64 * 38 : ℝ) ^ Core.numInfPlaces E := by
      -- numbers with denominator `𝔟` and the same label differ by an integer
      refine sum_le_sum fun k _ ↦ sum_coset_weight_le fun ν hν ν' hν' ↦ ?_
      simp only [mem_filter] at hν hν'
      obtain ⟨⟨-, h_den⟩, h_class⟩ := hν
      obtain ⟨⟨-, h_den'⟩, h_class'⟩ := hν'
      exact h_label ν ν' h_den.ge h_den'.ge (h_class.trans h_class'.symm)
    _ = _ := by simp

/-- Let `E` be a totally complex number field with `f = Core.numInfPlaces E` infinite places. For a
finite set `X ⊂ E`, the sum of `∏_v [ν]_v ^ (-3)` over `ν ∈ X` is at most
`(64 * 38 * e ^ 4) ^ f`. -/
theorem sum_height_inv_cube_le [IsTotallyComplex E] (X : Finset E) :
    ∑ ν ∈ X, (∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6) *
      (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ 3 ≤
      (64 * 38 * Real.exp 4) ^ Core.numInfPlaces E := by
  classical
  -- Group the numbers by denominator. Those with denominator `𝔟` give at most `N 𝔟` sums over
  -- cosets, and what remains is the sum of `N 𝔟 ^ (-2)`.
  calc
    _ = ∑ 𝔟 ∈ X.image denominator, (∑ ν ∈ X with denominator ν = 𝔟,
          ∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6) * (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ 3 := by
      rw [← sum_fiberwise_of_maps_to fun ν hν ↦ mem_image_of_mem denominator hν]
      simp_rw [sum_mul]
      exact sum_congr rfl fun 𝔟 _ ↦ sum_congr rfl fun ν hν ↦ by rw [(mem_filter.1 hν).2]
    _ ≤ ∑ 𝔟 ∈ X.image denominator,
          (64 * 38) ^ Core.numInfPlaces E * (Ideal.absNorm 𝔟 : ℝ)⁻¹ ^ 2 := by
      refine sum_le_sum (forall_mem_image.2 fun ν _ ↦ ?_)
      grw [sum_weight_filter_denominator_eq_le X (denominator_ne_bot ν)]
      exact le_of_eq (by field_simp)
    _ ≤ (64 * 38) ^ Core.numInfPlaces E * Real.exp (2 * Module.finrank ℚ E) := by
      grw [← mul_sum, sum_absNorm_inv_sq_le]
    _ = _ := by
      have h_rank : (2 * Module.finrank ℚ E : ℝ) = Core.numInfPlaces E * 4 := by
        rw [finrank_eq_two_mul_card_infinitePlace]
        push_cast
        ring
      rw [h_rank, Real.exp_nat_mul, ← mul_pow]

end New

end

end GrhPort0

-- New.Spanning.MainTerm.GlobalSieve
section GrhPort1

/-!
# One-sided Poisson summation, sums over frequencies, and the sieve over all places

The sieve over the infinite places of the CM field `E` and a finite set `T` of finite places, which
bounds the main term.

* `New.Filling.charOnPlaces`, `New.Filling.globalChar`: the character of the product of the
  completions at `T`, and its product with the characters at the infinite places.
* `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le`: one-sided Poisson summation over the
  infinite places and `T`, at rational points integral off `T`.
* `New.Filling.entryDensity`, `New.Filling.densitySum`: the sum of densities at a common next entry,
  and the sums of densities in which the first `i` entries are summed over `A`.
* `New.Filling.densitySum_succ_le_mul_densitySum_add`: each sum of densities is bounded by the one
  before plus an error, up to the constant of Poisson summation (`New.Filling.poissonConst`).
* `New.Filling.densitySum_le`: the bound after all entries are removed in turn.
* `New.Filling.sieve`: the sieve for the product of one system for each infinite place and one
  system at `T`, read at rational points (`New.Filling.ratPoint`).

Conventions: `𝔰.k` and `𝔰.n = 𝔰.ϱ + 1` are parameters of the shape `𝔰`; in
`New.Filling.frequency_term_le` and `New.Filling.sum_frequencies_le`, `k` is any natural number.
`Φ v` is the chosen embedding of `E` at the infinite place `v`.

Notions from other files:
* `New.Filling`: the data `S`, among them the size parameter `b = S.b`, the level `M = S.M`, the
  prime `N = S.N` and a generator `ϖ = S.deltaE` of the different of `E`.
* `New.Filling.IsAdmissible`: the standing hypotheses on `S`, among them `1 ≤ |S.realM v| ≤ b ^ 23`
  and `N ≤ b ^ (60 n)`.
* `New.ψf E`, written `ψ_f`: the character of the finite adeles with `ψ_f(x) = exp (2πi Tr a)` for
  any `a ∈ E` with `x - a` integral. `New.stdAddChar E` is the standard character of the adeles, and
  `New.Filling.selfDualChar` is `x ↦ ψ_f(-x / ϖ)`.
* `New.LocProd T`: the product of the completions at `T`, with integers `New.SemilocalField.O`;
  `New.evalPlaces T` and `New.ratToPlaces T` map the finite adeles and `E` to it.
* `New.integralOff T`, `New.Filling.ratIntegralOff T`: the finite adeles and the elements of `E`
  (the `T`-integers) that are integral at every finite place outside `T`.
* `New.genIndex a`, `New.denomIndex O a`: the generalised index `[O : a O]` and the denominator
  `[O : O ∩ a⁻¹ O]`.
* `New.SieveSystem`: the axioms of the sieve for a family of forms `J i` on pairs of heads, at a
  place or a product of places.

## Relation to the literature

A system of positive kernels, of one kind at archimedean and finite places, has each kernel the
integral of the next over a common last entry. Systems multiply over places, and one-sided Poisson
summation, entry by entry, bounds the sum over rational points by the mass times a factor near 1, up
to the constants of summation and a small error, as the main term of the second moment requires.
Inductive Fourier transforms of Kloosterman integrals and spectral large sieves losing a constant or
X^ε are known in the literature. Related work: Jacquet, Smooth transfer of Kloosterman integrals,
2003; Jacquet, Kloosterman identities over a quadratic extension, 2004; Blomer–Buttcane, Global
decomposition of GL(3) Kloosterman sums and the spectral large sieve, 2015; Deshouillers–Iwaniec,
Kloosterman sums and Fourier coefficients of cusp forms, 1982.
-/

namespace New.Filling

open NumberField ENNReal Finset Fintype MeasureTheory Measure Real AddSubgroup Matrix ComplexOrder
  SemilocalField Complex

/-- The character `S.selfDualChar` is `x ↦ ψ_f(-x / ϖ)`, where `ψ_f = ψf E` is the standard
character of the finite adeles and `ϖ = S.deltaE` generates the different of `E`. -/
lemma selfDualChar_apply {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (x : 𝔸f E) : S.selfDualChar x = ψf E (algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) * x) := rfl

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} (S : Filling E 𝔰)
  (T : Finset (FinPlace E)) [T.StarStable]

/-- The character `S.selfDualChar` of the finite adeles, `x ↦ ψ_f(-x / ϖ)`, read on the product of
the completions at `T` through extension by zero (`adeleOfLocal`). Here `ψ_f = ψf E` is the standard
character of the finite adeles, and `ϖ = S.deltaE` generates the different of `E`. -/
noncomputable def charOnPlaces : AddChar (LocProd T) ℂ :=
  S.selfDualChar.compAddMonoidHom (adeleOfLocal T)

section

omit [WeilData E] [T.StarStable]

/-- At a finite adele that is integral off `T`, the character `S.selfDualChar` depends only on the
components at `T`: it equals `S.charOnPlaces T` there. -/
lemma charOnPlaces_evalPlaces {x : 𝔸f E} (hx : x ∈ integralOff T) :
    S.charOnPlaces T (evalPlaces T x) = S.selfDualChar x := by
  refine (eq_of_div_eq_one ?_).symm
  rw [charOnPlaces, AddChar.compAddMonoidHom_apply, ← S.selfDualChar.map_sub_eq_div]
  exact S.selfDualChar_eq_one_of_mem _ ((sub_adeleOfLocal_mem_iff T).2 hx)

lemma continuous_charOnPlaces : Continuous (S.charOnPlaces T) :=
  continuous_ψf.subtype_val.comp ((continuous_adeleOfLocal T).const_mul _)

/-- The character of the product of the infinite places and the completions at `T`: the product of
the characters `wave c = exp (c - conj c)` at the infinite places and of `S.charOnPlaces T`. -/
noncomputable def globalChar (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  (∏ v : InfinitePlace E, wave (x.1 v)) * S.charOnPlaces T x.2

lemma continuous_globalChar : Continuous (S.globalChar T) :=
  .mul (by fun_prop [wave]) ((S.continuous_charOnPlaces T).comp continuous_snd)

/-- The decay factor at the places of `T` for a transform at the frequency `ξ`: the number
`[O : ξ O] ^ ((k - n⁷) / 2) / [O : O ∩ ξ⁻¹ O] ^ 3 * b ^ (n⁹ f)`, with `f` the number of infinite
places of `E`. -/
noncomputable def frequencyDecay (ξ : LocProd T) : ℝ :=
  √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O ξ ^ 3 * S.b ^ (𝔰.n ^ 9 * numInfPlaces E)

/-- The number `t`, read at the infinite places with the scales `l v` and at `T`: the point with
components `l v * Φ v t` and the image of `t` in the product of the completions at `T`. -/
noncomputable def ratPoint (l : InfinitePlace E → ℂ) (t : E) : (InfinitePlace E → ℂ) × LocProd T :=
  (fun v : InfinitePlace E ↦ l v * Φ v t, ratToPlaces T t)

/-- For `y` integral off `T`, the norm of the denominator ideal `{a ∈ 𝓞 E | a y ∈ 𝓞 E}` is at most
the index `[O : O ∩ y⁻¹ O]`, where `O` is the ring of integers of the completions at `T`. -/
lemma absNorm_denominator_le {y : E} (hy : y ∈ ratIntegralOff T) :
    Ideal.absNorm (denominator y) ≤ denomIndex O (ratToPlaces T y) := by
  -- The denominator of `y` is the preimage of the local one under `𝓞 E → O`.
  let f : 𝓞 E →+ LocProd T := ((ratToPlaces T).comp (algebraMap (𝓞 E) E)).toAddMonoidHom
  let D : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft (ratToPlaces T y))
  have h_integral (a : 𝓞 E) : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a) ∈ Ô E :=
    algebraMap_mem_Ô.2 a.isIntegral_coe
  have h_comap : (denominator y).toAddSubgroup = D.comap f := by
    ext a
    have h_off : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a * y) ∈ integralOff T := by
      rw [map_mul]
      exact mul_mem ((mem_Ô_iff T).1 (h_integral a)).right hy
    rw [Submodule.mem_toAddSubgroup, mem_denominator, ← algebraMap_mem_Ô, mem_Ô_iff T,
      and_iff_left h_off]
    simp [D, f, mul_comm]
  have h_range : f.range ≤ O.toAddSubgroup := by
    rintro _ ⟨a, rfl⟩
    exact ((mem_Ô_iff T).1 (h_integral a)).left
  calc
    _ = (denominator y).toAddSubgroup.index := by
      rw [Ideal.absNorm_of_ne_bot (denominator_ne_bot y)]
      rfl
    _ = D.relIndex f.range := by rw [h_comap, index_comap]
    _ ≤ _ := relIndex_le_of_le_right h_range (denomIndex_ne_zero T _)

/-- Let `y ≠ 0` be integral off `T`, and let `‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. Take the product of
the decay factors of `y` at the infinite places (`dampedPower k r = r ^ k * min 1 r ^ 6` at
`r = ‖c v * Φ v y‖⁻¹`, `Φ v` the embedding at `v`) and at `T`. It is at most
`∏ v, |x v| ^ k * B ^ 6` times the inverse cube of the height of `y`, whose finite part is the norm
of the denominator ideal. -/
lemma frequency_term_le {B : ℝ} (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ}
    (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) {y : E} (hy₀ : y ≠ 0)
    (hyT : y ∈ ratIntegralOff T) :
    (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      (∏ v : InfinitePlace E, |x v| ^ k * B ^ 6) *
        ((∏ v : InfinitePlace E, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
          (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3) := by
  have h_inf (v : InfinitePlace E) : dampedPower k ‖c v * Φ v y‖⁻¹ * ‖Φ v y‖ ^ k ≤
      |x v| ^ k * B ^ 6 * (max 1 ‖Φ v y‖)⁻¹ ^ 6 := by
    have h_min : min 1 (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ≤ B * (max 1 ‖Φ v y‖)⁻¹ := by
      rcases le_total 1 ‖Φ v y‖ with h_ge | h_le
      · grw [min_le_right, h_lower v, h_upper v, max_eq_right h_ge]
      · grw [min_le_left, max_eq_left h_le, inv_one, mul_one, hB]
    have h_cancel : (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ^ k * ‖Φ v y‖ ^ k = ‖c v‖⁻¹ ^ k := by
      rw [← mul_pow, inv_mul_cancel_right₀ (by simpa using hy₀)]
    rw [dampedPower, norm_mul, mul_inv, mul_right_comm, h_cancel, mul_assoc, ← mul_pow]
    gcongr
    exact h_lower v
  set d : ℝ := (Ideal.absNorm (denominator y) : ℝ)
  have h_one_le : 1 ≤ d := by
    simpa [d, Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using denominator_ne_bot y
  have h_finite : ((denomIndex O (ratToPlaces T y) : ℝ) ^ 3)⁻¹ ≤ d⁻¹ ^ 3 := by
    grw [← absNorm_denominator_le T hyT, inv_pow]
  unfold dampedPower at h_inf ⊢
  calc
    _ ≤ (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6) *
        ((∏ v, ‖Φ v y‖) ^ k * d⁻¹ ^ 3) := by
      grw [div_eq_mul_inv, h_finite, sqrt_genIndex_le_prod_norm T hy₀ hyT]
    _ = (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6 * ‖Φ v y‖ ^ k) * d⁻¹ ^ 3 := by
      rw [← mul_assoc, ← prod_pow, ← prod_mul_distrib]
    _ ≤ _ := by grw [h_inf, prod_mul_distrib, mul_assoc]

/-- Let `X` be a finite set of nonzero elements of `E` that are integral off `T`, and let
`‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. The sum over `y ∈ X` of the product of the decay factors at the
infinite places and at `T` is at most `∏ v, (|x v| ^ k * (b B²)³)`. -/
theorem sum_frequencies_le (B : ℝ) (k : ℕ) (X : Finset E) (c : InfinitePlace E → ℂ)
    (x : InfinitePlace E → ℝ) (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) (hX₀ : ∀ y ∈ X, y ≠ 0)
    (hXT : ∀ y ∈ X, y ∈ ratIntegralOff T) :
    ∑ y ∈ X, (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      ∏ v : InfinitePlace E, |x v| ^ k * (S.b * B ^ 2) ^ 3 := by
  -- The inverse cubes of the heights have sum at most `64 * 38 * exp 4` per infinite place.
  have h_const : 64 * 38 * Real.exp 4 ≤ S.b ^ 3 := by
    have h_exp : Real.exp 4 = Real.exp 1 ^ 4 := by simp [← Real.exp_nat_mul]
    grw [h_exp, Real.exp_one_lt_three.le, ← S.thousand_le_b]
    norm_num
  calc
    _ ≤ ∑ y ∈ X, (∏ v, |x v| ^ k * B ^ 6) *
        ((∏ v, (max 1 ‖Φ v y‖)⁻¹ ^ 6) * (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3) :=
      sum_le_sum fun y hy ↦ frequency_term_le T k hB h_lower h_upper (hX₀ y hy) (hXT y hy)
    _ ≤ (∏ v, |x v| ^ k * B ^ 6) * (64 * 38 * Real.exp 4) ^ numInfPlaces E := by
      grw [← mul_sum, sum_height_inv_cube_le]
    _ ≤ ∏ v, |x v| ^ k * B ^ 6 * S.b ^ 3 := by
      grw [h_const, prod_mul_distrib (g := fun _ ↦ S.b ^ 3), prod_const, card_univ]
    _ = _ := prod_congr rfl fun v _ ↦ by ring

/-- Scaling by `r > 0` at the infinite places and projecting to `T` maps the measure on the adeles
that are integral off `T` to `volÔ E / ∏ v, r v ^ 2` times the product measure, where `volÔ E` is
the volume of the integral finite adeles. -/
lemma measurePreserving_scale_evalPlaces {r : InfinitePlace E → ℝ}
    (hr : ∀ v : InfinitePlace E, 0 < r v) :
    MeasurePreserving (fun z : 𝔸 E ↦ (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2))
      (volume.restrict (Set.univ ×ˢ (integralOff T : Set (𝔸f E))))
      (ENNReal.ofReal (volÔ E / ∏ v : InfinitePlace E, r v ^ 2) • volume) := by
  -- Scaling by `r` has determinant `∏ v, r v ^ 2`.
  let L : (InfinitePlace E → ℂ) →ₗ[ℝ] InfinitePlace E → ℂ :=
    .pi fun v ↦ (r v • (1 : ℂ →ₗ[ℝ] ℂ)).comp (.proj v)
  have h_det : LinearMap.det L = ∏ v, r v ^ 2 := by simp [L, LinearMap.det_pi]
  have h_pos : 0 < ∏ v, r v ^ 2 := prod_pos fun v _ ↦ pow_pos (hr v) 2
  have h_inf : MeasurePreserving L volume (ENNReal.ofReal (∏ v, r v ^ 2)⁻¹ • volume) :=
    ⟨by fun_prop, by rw [map_linearMap_addHaar_eq_smul_addHaar _ (h_det.trans_ne h_pos.ne'), h_det,
      abs_of_pos (inv_pos.2 h_pos)]⟩
  have h_fin : MeasurePreserving (evalPlaces T) (volume.restrict (integralOff T))
      (volÔ E • volume) := ⟨by fun_prop, map_evalPlaces_restrict_volume T⟩
  have h_map : (fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, evalPlaces T z.2)) =
      Prod.map L (evalPlaces T) := by ext <;> simp [L]
  rw [h_map]
  simpa [volume_eq_prod, ← prod_restrict, prod_smul_left, prod_smul_right, div_eq_mul_inv,
    mul_smul] using h_inf.prod h_fin

end

/-- The standard character of the adeles at `x` is `exp (-2πi ∑ v, 2 Re x_v)`, with `x_v = x.1 v`
the components at the infinite places, times the standard character `ψf E` of the finite adeles at
the finite part `x.2`. -/
lemma coe_stdAddChar_apply {E : Type*} [Field E] [NumberField E] (x : 𝔸 E) :
    (New.stdAddChar E x : ℂ) = fourierChar (-∑ v : InfinitePlace E, 2 * (x.1 v).re) * ψf E x.2 :=
  Circle.coe_mul _ _

/-- The character `wave c = exp (c - conj c)` at `c = 2πi w` is `exp (2πi * 2 Re w)`. -/
lemma wave_two_pi_I_mul (w : ℂ) : wave (2 * π * .I * w) = fourierChar (2 * w.re) := by
  have h_im : (2 * π * .I * w : ℂ).im = 2 * π * w.re := by simp
  rw [wave, sub_conj, h_im, fourierChar_apply, mul_left_comm (2 * π)]

omit [WeilData E] [T.StarStable] in
/-- Let `ϖ = S.deltaE` be the generator of the different of `E` in the filling data `S`. For `y ∈ E`
and an adele `z`, both integral off `T`, the standard adelic character at `-y z / ϖ` is the product
of the characters `wave c = exp (c - conj c)` at the infinite places and of `S.charOnPlaces T`, the
character `x ↦ ψ_f(-x / ϖ)` on the product of the completions at `T`. -/
lemma stdAddChar_div_deltaE {y : E} (hy : y ∈ ratIntegralOff T) {z : 𝔸 E}
    (hz : z.2 ∈ integralOff T) :
    (New.stdAddChar E (toAdele (y / S.deltaE) * -z) : ℂ) =
      (∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v)) *
        S.charOnPlaces T (ratToPlaces T y * evalPlaces T z.2) := by
  let w (v : InfinitePlace E) : ℂ := Φ v y / Φ v S.deltaE * z.1 v
  have h_inf : (fourierChar (-∑ v, 2 * ((toAdele (y / S.deltaE) * -z).1 v).re) : ℂ) =
      ∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v) := by
    have h_arg (v : InfinitePlace E) : (toAdele (y / S.deltaE) * -z).1 v = -w v := by simp [w]
    have h_wave (v : InfinitePlace E) :
        2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v = 2 * π * .I * w v := by ring
    calc
      _ = (fourierChar (∑ v, 2 * (w v).re) : ℂ) := by
        simp_rw [h_arg, neg_re, mul_neg, sum_neg_distrib, neg_neg]
      _ = ∏ v, (fourierChar (2 * (w v).re) : ℂ) := by
        simp only [fourierChar_apply, mul_sum, ofReal_sum, sum_mul, Complex.exp_sum]
      _ = _ := by simp only [h_wave, wave_two_pi_I_mul]
  have h_fin : (ψf E (toAdele (y / S.deltaE) * -z).2 : ℂ) =
      S.charOnPlaces T (evalPlaces T (algebraMap E (𝔸f E) y * z.2)) := by
    rw [S.charOnPlaces_evalPlaces T (mul_mem hy hz), selfDualChar_apply]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [coe_stdAddChar_apply, h_inf, h_fin, map_mul (evalPlaces T), ratToPlaces, RingHom.comp_apply]

omit [WeilData E] [T.StarStable] in
/-- Let `G` be a function on the adeles that is invariant under the integral finite adeles that
vanish at `T`, written `a - adeleOfLocal T (evalPlaces T a)` (`a ∈ Ô E` integral, with its
components at `T` removed). If the Fourier transform of `G` at `y / ϖ` is not zero, then `y` is
integral off `T`. -/
lemma mem_ratIntegralOff_of_transform_ne_zero {G : 𝔸 E → ℂ}
    (hG : ∀ a ∈ Ô E, ∀ z : 𝔸 E, G ((0, a - adeleOfLocal T (evalPlaces T a)) + z) = G z) {y : E}
    (hy : ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z ≠ 0) :
    y ∈ ratIntegralOff T := by
  -- Translation multiplies the transform by a value of the character, so these values are `1`;
  -- and `Ô E` is its own dual.
  rw [ratIntegralOff, Subring.mem_comap, ← sub_adeleOfLocal_mem_iff,
    ← S.forall_selfDualChar_mul_eq_one_iff]
  rintro ⟨a, ha⟩
  let a' : 𝔸 E := (0, a - adeleOfLocal T (evalPlaces T a))
  have h_shift : ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z =
      New.stdAddChar E (toAdele (y / S.deltaE) * -a') *
        ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z := by
    have h_pt (z : 𝔸 E) :
        New.stdAddChar E (toAdele (y / S.deltaE) * -(a' + z)) * G (a' + z) =
          New.stdAddChar E (toAdele (y / S.deltaE) * -a') *
            (New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z) := by
      rw [hG a ha, neg_add, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    calc
      _ = ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -(a' + z)) * G (a' + z) :=
        (integral_add_left_eq_self
          (fun z : 𝔸 E ↦ New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z) a').symm
      _ = ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -a') *
            (New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z) :=
        integral_congr_ae (Filter.Eventually.of_forall h_pt)
      _ = _ := integral_const_mul (New.stdAddChar E (toAdele (y / S.deltaE) * -a') : ℂ)
        (fun z : 𝔸 E ↦ New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z)
  -- The factor is a value of the finite character: removing the components at `T` is
  -- multiplication by an idempotent, which can be moved from `a` to `y`.
  have h_arg :
      algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) * (a * (y - adeleOfLocal T (evalPlaces T y))) =
        (toAdele (y / S.deltaE) * -a').2 := by
    simp only [a', adeleOfLocal_evalPlaces, Prod.snd_mul, Prod.snd_neg, toAdele_apply_snd,
      div_eq_mul_inv, map_mul, map_neg]
    ring
  rw [selfDualChar_apply, h_arg, ← (mul_eq_right₀ hy).1 h_shift.symm]
  simp [New.stdAddChar, a']

/-- The function on the adeles that reads `F` after scaling by `r` at the infinite places and
projecting to `T`, on the adeles that are integral off `T`, and is zero elsewhere. -/
noncomputable def extendToAdeles (r : InfinitePlace E → ℝ)
    (F : (InfinitePlace E → ℂ) × LocProd T → ℝ) : 𝔸 E → ℝ :=
  (Set.univ ×ˢ (integralOff T : Set (𝔸f E))).indicator fun z : 𝔸 E ↦
    F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2)

section ExtendToAdeles

variable {r : InfinitePlace E → ℝ} {F : (InfinitePlace E → ℂ) × LocProd T → ℝ}

section

omit [WeilData E] [T.StarStable]

lemma extendToAdeles_of_mem {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
    extendToAdeles T r F z = F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2) := by
  simp [extendToAdeles, hz]

lemma extendToAdeles_of_notMem {z : 𝔸 E} (hz : z.2 ∉ integralOff T) :
    extendToAdeles T r F z = 0 := by simp [extendToAdeles, hz]

/-- At the diagonal image `toAdele y` of a number `y` that is integral off `T`, the extension of `F`
is the value of `F` at the point with components `r v * Φ v y` and the image of `y` at `T`. -/
lemma extendToAdeles_toAdele {y : E} (hy : y ∈ ratIntegralOff T) :
    extendToAdeles T r F (toAdele y) = F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y) :=
  extendToAdeles_of_mem T hy

/-- Let `F` be a real function on the product of the infinite places and the completions at `T`, and
let `r v` be real scales. The extension `extendToAdeles T r F` reads `F` after scaling by `r` at
infinity and projecting to `T`, and is zero at adeles that are not integral off `T`. It is invariant
under the integral finite adeles that vanish at `T`, written `a - adeleOfLocal T (evalPlaces T a)`
with `a ∈ Ô E` integral. -/
lemma extendToAdeles_sub_adeleOfLocal_add {a : 𝔸f E} (ha : a ∈ Ô E) (z : 𝔸 E) :
    extendToAdeles T r F ((0, a - adeleOfLocal T (evalPlaces T a)) + z) =
      extendToAdeles T r F z := by
  obtain ⟨-, ha_off⟩ := (mem_Ô_iff T).1 ha
  have h_int : a - adeleOfLocal T (evalPlaces T a) ∈ Ô E := (sub_adeleOfLocal_mem_iff T).2 ha_off
  have h_off : a - adeleOfLocal T (evalPlaces T a) ∈ integralOff T :=
    ((mem_Ô_iff T).1 h_int).right
  by_cases hz : z.2 ∈ integralOff T
  · rw [extendToAdeles_of_mem T hz, extendToAdeles_of_mem T (add_mem h_off hz)]
    simp
  · rw [extendToAdeles_of_notMem T hz,
      extendToAdeles_of_notMem T (mt (add_mem_cancel_left h_off).1 hz)]

/-- For positive scales `r`, the extension of an integrable function to the adeles is integrable. -/
lemma integrable_extendToAdeles (hr : ∀ v : InfinitePlace E, 0 < r v) (hF : Integrable F) :
    Integrable (extendToAdeles T r F) :=
  (integrable_indicator_iff (isOpen_univ.prod (isOpen_integralOff T)).measurableSet).2
    ((measurePreserving_scale_evalPlaces T hr).integrable_comp_of_integrable
      (hF.smul_measure ofReal_ne_top))

/-- Let `F` be a real function on the product of the infinite places and the completions at `T`, let
`r v` be real scales, and let `y ∈ E` be integral off `T`. Suppose `F` is lower semicontinuous at
the point (`ratPoint`) with components `r v * Φ v y` and the image of `y` at `T`. Then the extension
of `F` to the adeles is lower semicontinuous at the diagonal image `toAdele y`. -/
lemma lowerSemicontinuousAt_extendToAdeles {y : E} (hy : y ∈ ratIntegralOff T)
    (hF : LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y)) :
    LowerSemicontinuousAt (extendToAdeles T r F) (toAdele y) := by
  have h_comp : LowerSemicontinuousAt
      (F ∘ fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, evalPlaces T z.2)) (toAdele y) :=
    .comp hF (by fun_prop)
  intro s hs
  filter_upwards [((isOpen_integralOff T).preimage continuous_snd).mem_nhds hy,
    h_comp s (hs.trans_eq (extendToAdeles_toAdele T hy))] with z hz_mem hz_lt
  rwa [extendToAdeles_of_mem T hz_mem]

/-- Let `T` be a finite set of finite places of `E`, let `r > 0`, let `F` be integrable and let `y`
be integral off `T`. Extend `F` to the adeles. The Fourier transform of the extension at `y / ϖ`,
with `ϖ = S.deltaE` the generator of the different, is `volÔ E / ∏ v, r v ^ 2` times the transform
of `F` at the point `ξ` given by `y` and the scales `2πi / (Φ v ϖ * r v)`. -/
lemma integral_stdAddChar_mul_extendToAdeles (hr : ∀ v : InfinitePlace E, 0 < r v)
    (hF : Integrable F) {y : E} (hy : y ∈ ratIntegralOff T) {ξ : (InfinitePlace E → ℂ) × LocProd T}
    (hξ : ξ = ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) :
    ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (extendToAdeles T r F z : ℂ) =
      (volÔ E / ∏ v : InfinitePlace E, r v ^ 2 : ℝ) •
        ∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x := by
  -- Pull the right side back along `m` to an integral over `U`, and compare the integrands.
  let U : Set (𝔸 E) := Set.univ ×ˢ (integralOff T : Set (𝔸f E))
  let m (z : 𝔸 E) : (InfinitePlace E → ℂ) × LocProd T := (fun v ↦ r v * z.1 v, evalPlaces T z.2)
  let ψ (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ := S.globalChar T (ξ * x)
  set c : ℝ := volÔ E / ∏ v, r v ^ 2
  have hU : MeasurableSet U := (isOpen_univ.prod (isOpen_integralOff T)).measurableSet
  have hm : MeasurePreserving m (volume.restrict U) (ENNReal.ofReal c • volume) :=
    measurePreserving_scale_evalPlaces T hr
  have hψ_cont : Continuous ψ := (S.continuous_globalChar T).comp (continuous_const_mul ξ)
  have h_char {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
      New.stdAddChar E (toAdele (y / S.deltaE) * -z) = ψ (m z) := by
    have h_arg (v : InfinitePlace E) :
        (ξ * m z).1 v = 2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v := by
      have h_ne : (r v : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr v).ne'
      simp [hξ, m, ratPoint, field]
    have h_snd : (ξ * m z).2 = ratToPlaces T y * evalPlaces T z.2 := by simp [hξ, m, ratPoint]
    simp only [ψ, globalChar, h_arg, h_snd, S.stdAddChar_div_deltaE T hy hz]
  calc
    _ = ∫ z in U, ψ (m z) * F (m z) := by
      rw [← integral_indicator hU]
      congr with z
      by_cases hz : z.2 ∈ integralOff T
      · rw [h_char hz, extendToAdeles_of_mem T hz]
        simp [U, m, hz]
      · simp [extendToAdeles_of_notMem T hz, U, hz]
    _ = ∫ x, ψ x * F x ∂(ENNReal.ofReal c • volume) := hm.hasLaw.integral_comp
      ((hψ_cont.aestronglyMeasurable.mul hF.ofReal.aestronglyMeasurable).smul_measure _)
    _ = c • ∫ x, ψ x * F x := by rw [integral_smul_measure, toReal_ofReal (by positivity)]

end

end ExtendToAdeles

omit [WeilData E] [T.StarStable] in
/-- One-sided Poisson summation over the infinite places and a finite set `T` of finite places. Let
the elements of `V` be integral off `T`, read as points (`ratPoint`) scaled by `r > 0` at infinity.
Let `F ≥ 0` be integrable and lower semicontinuous at these points. Let its Fourier transform at
each unit `ξ` have modulus at most `β ξ * M` with `0 ≤ M`. Let `ε` bound the finite sums of `β` over
nonzero `T`-integers, scaled by `2πi / (Φ v ϖ * r v)`. Then the sum of `F` over the points is at
most `volÔ E / ∏ v, r v ^ 2` times `ε * M + ∫ F`, with `volÔ E` the volume of the integral finite
adeles. -/
lemma sum_ratPoint_le_mul_add_integral_of_fourier_le {r : InfinitePlace E → ℝ}
  (hr : ∀ v : InfinitePlace E, 0 < r v)
    {V : Finset Eˣ} (hV : ∀ t ∈ V, (t : E) ∈ ratIntegralOff T)
    {β : (InfinitePlace E → ℂ) × LocProd T → ℝ} {ε M : ℝ}
    (hβ : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) ≤ ε)
    {F : (InfinitePlace E → ℂ) × LocProd T → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (hM_nonneg : 0 ≤ M) (hF_lsc : ∀ t ∈ V,
      LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)))
    (hF_hat : ∀ ξ : (InfinitePlace E → ℂ) × LocProd T, IsUnit ξ →
      ‖∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x‖ ≤ β ξ * M) :
    ∑ t ∈ V, F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)) ≤
      volÔ E / (∏ v : InfinitePlace E, r v ^ 2) *
        (ε * M + ∫ x : (InfinitePlace E → ℂ) × LocProd T, F x) := by
  classical
  -- Apply Poisson summation on the adeles to the extension `G` of `F`. Its transform `FG y` at
  -- `y / ϖ` is zero unless `y` is a `T`-integer, and then it is `c` times the transform `FF y` of
  -- `F` at the matching frequency `f y`.
  set c : ℝ := volÔ E / ∏ v, r v ^ 2
  let G : 𝔸 E → ℝ := extendToAdeles T r F
  let f : E → (InfinitePlace E → ℂ) × LocProd T := ratPoint T fun v ↦
    2 * π * .I / Φ v S.deltaE / r v
  let FG (y : E) : ℂ := ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (G z : ℂ)
  let FF (y : E) : ℂ := ∫ x, S.globalChar T (f y * x) * F x
  have h_supp (y : E) (hy : ‖FG y‖ ≠ 0) : y ∈ ratIntegralOff T :=
    S.mem_ratIntegralOff_of_transform_ne_zero T
      (fun a ha z ↦ congrArg Complex.ofReal (extendToAdeles_sub_adeleOfLocal_add T ha z))
        (norm_ne_zero_iff.1 hy)
  have h_norm (y : E) (hy : y ∈ ratIntegralOff T) : ‖FG y‖ = c * ‖FF y‖ := by
    rw [show FG y = c • FF y from S.integral_stdAddChar_mul_extendToAdeles T hr hF hy rfl,
      norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have h_zero : ‖FF 0‖ = ∫ x, F x := by
    simp [FF, f, ratPoint, globalChar, wave, integral_complex_ofReal, integral_nonneg hF_nonneg]
  have h_unit {y : E} (hy : y ≠ 0) : IsUnit (f y) := by
    simp [f, ratPoint, Prod.isUnit_iff, Pi.isUnit_iff, IsUnit.map, ne_of_gt, hr, hy]
  have h_bound (Y : Finset E) : ∑ y ∈ Y, ‖FG y‖ ≤ c * (ε * M + ∫ x, F x) := by
    let X : Finset E := {y ∈ Y | y ∈ ratIntegralOff T}.erase 0
    have h_freq : ∑ y ∈ X, β (f y) ≤ ε := hβ X (fun y hy ↦ ne_of_mem_erase hy)
      fun y hy ↦ (mem_filter.1 (mem_of_mem_erase hy)).2
    calc
      _ = ∑ y ∈ Y with y ∈ ratIntegralOff T, c * ‖FF y‖ := by
        rw [← sum_filter_of_ne fun y _ ↦ h_supp y]
        exact sum_congr rfl fun y hy ↦ h_norm y (mem_filter.1 hy).2
      _ ≤ ∑ y ∈ insert 0 X, c * ‖FF y‖ := by
        gcongr
        exact insert_erase_subset 0 _
      _ = c * (∫ x, F x) + ∑ y ∈ X, c * ‖FF y‖ := by rw [sum_insert (notMem_erase 0 _), h_zero]
      _ ≤ c * (∫ x, F x) + ∑ y ∈ X, c * (β (f y) * M) := by
        gcongr with y hy
        exact hF_hat (f y) (h_unit (ne_of_mem_erase hy))
      _ ≤ _ := by grw [← mul_sum, ← sum_mul, h_freq, mul_add, add_comm]
  -- The frequencies are reindexed by `y ↦ y / ϖ`.
  have h_all (Y : Finset E) :
      ∑ y ∈ Y, ‖∫ z, New.stdAddChar E (toAdele y * -z) * (G z : ℂ)‖ ≤ c * (ε * M + ∫ x, F x) := by
    simpa [FG, S.deltaE_ne_zero] using
      h_bound (Y.map (Equiv.mulRight₀ _ S.deltaE_ne_zero).toEmbedding)
  let ι : Eˣ ↪ ratAdeles E :=
    ⟨fun t ↦ ⟨toAdele (t : E), t, rfl⟩, fun t ↦ by simp [toAdele, Units.val_inj]⟩
  calc
    _ = ∑ t ∈ V.map ι, G t := by
      rw [sum_map]
      exact sum_congr rfl fun t ht ↦ (extendToAdeles_toAdele T (hV t ht)).symm
    _ ≤ _ := IsDualFamily.sum_le_of_fourier (integrable_extendToAdeles T hr hF)
      (Set.indicator_nonneg fun z _ ↦ hF_nonneg _) (V.map ι) (forall_mem_map.2 fun t ht ↦
        lowerSemicontinuousAt_extendToAdeles T (hV t ht) (hF_lsc t ht)) h_all

/-- A head is a sequence of entries on which the forms of the sieve are evaluated. Here each entry
is a unit at every infinite place together with a unit of the product of the completions at `T`. -/
abbrev GlobalHead : Type := ℕ → (InfinitePlace E → ℂˣ) × (LocProd T)ˣ

/-- A point of the product of the infinite places and `T` as a unit. A component at an infinite
place that is zero is replaced by `1`, and so is the component in `LocProd T` if it is not a
unit. -/
noncomputable abbrev unitOrOneAtPlaces (x : (InfinitePlace E → ℂ) × LocProd T) :
    (InfinitePlace E → ℂˣ) × (LocProd T)ˣ :=
  Prod.map (unitOrOne ∘ ·) unitOrOne x

/-- A sieve system on the product of the infinite places and `T`, for the character
`S.globalChar T`. The density `J i` pairs two heads and, for `i ≤ n`, is the integral of `J (i + 1)`
over a common entry at position `i`. The density at the last entry `J (n + 1)` is continuous, and
positive semidefinite on heads with a common entry at position `n`; the mass `J 0` has modulus at
most `En`. The transform of `J (i + 1)` in the common entry at a unit `ξ` has modulus at most the
decay `β ξ` times the weights `Λ i` of the two heads. For `i < n`, the same bound with weights
`Λ (i + 1)` holds for `J (i + 1)` at two heads with entries `t`, `s` at position `i`, if
`ξ = 1 / t - 1 / s` (divided by the level `M = S.M` at `T`) is a unit. -/
abbrev IsGlobalSieveSystem (n : ℕ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (En : ℝ)
    (Λ : ℕ → GlobalHead T → ℝ) (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) : Prop :=
  SieveSystem (unitOrOneAtPlaces T)
    (Prod.map (fun z : InfinitePlace E → ℂˣ ↦ (fun w : ℂˣ ↦ ((w⁻¹ : ℂˣ) : ℂ)) ∘ z)
      fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
    n J (S.globalChar T) En Λ β

/-- `ε` bounds the sums of the decay `β` over nonzero frequencies that are integral off `T`, at all
scales `c v / frameScaleSq v a` with `‖c v‖⁻¹ ≤ |realM v| / M`. These cover the frequencies of
Poisson summation (`c v = 2πi / Φ v ϖ`) and, when `1 ≤ |realM v|`, of two heads with different last
entries (`c v = M`). Here `M` is the level, `realM v` is the real number `M * Φ v ϖ / (2πi)`, and
`frameScaleSq v a = realM v ^ (2 (ϱ - a)) / N` scales the entry `a`. -/
def BoundsDecay (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) (ε : ℝ) : Prop :=
  ∀ (a : ℕ) (c : InfinitePlace E → ℂ), (∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |S.realM v| / S.M) →
    ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ c v / S.frameScaleSq v a) y) ≤ ε

/-- The number `t` as the entry `a` of a head: scaled at the infinite place `v` by
`S.frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, with `κ_v = S.realM v`, and read at `T`. -/
noncomputable def scaledEntry (a : ℕ) (t : Eˣ) : (InfinitePlace E → ℂ) × LocProd T :=
  ratPoint T (fun v : InfinitePlace E ↦ (S.frameScaleSq v a : ℂ)) (t : E)

/-- The head with first entries `p`, next entry `t` and later entries `1`, read in the scaled frame
at the infinite places and at `T`. -/
noncomputable def scaledHead {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (t : Eˣ) : GlobalHead T :=
  fun a : ℕ ↦ unitOrOneAtPlaces T (S.scaledEntry T a (padTuple (fun j : Fin i ↦ (p j : Eˣ)) t a))

/-- The constant of Poisson summation in the entry `a`: the volume of the integral finite adeles
divided by the Jacobian of the scaling at the infinite places. -/
noncomputable def poissonConst (a : ℕ) : ℝ :=
  volÔ E / ∏ v : InfinitePlace E, S.frameScaleSq v a ^ 2

omit [WeilData E] in
lemma poissonConst_nonneg (a : ℕ) : 0 ≤ S.poissonConst a :=
  div_nonneg (by positivity) (by positivity)

/-- The sum of the densities `J (i + 1)` over the pairs of heads of length `i` with entries in `A`,
at the common next entry `x`. -/
noncomputable def entryDensity (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (i : ℕ)
    (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1)
    (Function.update (S.scaledHead T p 1) i (unitOrOneAtPlaces T x))
    (Function.update (S.scaledHead T q 1) i (unitOrOneAtPlaces T x))

/-- The sum of densities in which `i` entries are still summed over `A`, the last of them common
to the two heads: the real part of the mass for `i = 0`, and of the sum of `entryDensity (i - 1)`
over `A` for `i > 0`. -/
noncomputable def densitySum (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) : ℕ → ℝ
  | 0 => (J 0 (S.scaledHead T (A := A) ![] 1) (S.scaledHead T (A := A) ![] 1)).re
  | i + 1 => ∑ t ∈ A, (S.entryDensity T A J i (S.scaledEntry T i t)).re

section OneEntryFewer

variable {A : Finset Eˣ} {n : ℕ} {J : ℕ → GlobalHead T → GlobalHead T → ℂ} {massBound ε : ℝ}
  {Λ : ℕ → GlobalHead T → ℝ} {β : (InfinitePlace E → ℂ) × LocProd T → ℝ}

omit [WeilData E] [T.StarStable]

/-- At the point `scaledEntry T i t` (the unit `t` as entry `i`, scaled at each infinite place `v`
by `frameScaleSq v i` and read at `T`), the entry density `entryDensity T A J i` is the sum of
`J (i + 1)` over the pairs of heads `scaledHead T p t`, `scaledHead T q t`. These heads have first
entries `p`, `q : Fin i → A`, common next entry `t`, and later entries `1`. -/
lemma entryDensity_scaledEntry (i : ℕ) (t : Eˣ) :
    S.entryDensity T A J i (S.scaledEntry T i t) =
      ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1) (S.scaledHead T p t) (S.scaledHead T q t) := by
  have h_update (p : Fin i → A) : Function.update (S.scaledHead T p 1) i
      (unitOrOneAtPlaces T (S.scaledEntry T i t)) = S.scaledHead T p t := by
    simp +contextual [scaledHead, padTuple, Function.update_eq_iff]
  simp only [entryDensity, h_update]

/-- A head whose first entries are `p` followed by `t`, and whose later entries are `1`, is the head
with first entries `p` and next entry `t`. -/
lemma scaledHead_snoc {i : ℕ} (p : Fin i → A) (t : A) :
    S.scaledHead T (Fin.snoc p t : Fin (i + 1) → A) 1 = S.scaledHead T p t :=
  funext fun a ↦ by grind [scaledHead, padTuple, Fin.snoc, Fin.castLT]

/-- For a sieve system of length `n` with densities `J` and `i ≤ n`, the sum of `J (i + 1)` over the
pairs of heads with a common entry at position `i` is a nonnegative real number. -/
lemma entryDensity_nonneg (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ} (hi : i ≤ n) :
    0 ≤ S.entryDensity T A J i :=
  fun _ ↦ K.sum_nonneg hi _ fun _ ↦ Function.update_self ..

/-- Let `K` be a sieve system of length `n` with densities `J`, let `A` be a finite set of units of
`E`, and let `i ≤ n`. The entry density at `x` (`entryDensity`) is the sum of `J (i + 1)` over the
pairs of heads with first `i` entries in `A` and common entry `x` at position `i`. Its real part is
lower semicontinuous in `x` at each point `scaledEntry T i t`, which is the unit `t` scaled at each
infinite place `v` by `frameScaleSq v i = κ_v ^ (2 (ϱ - i)) / N` and read at `T`. -/
lemma lowerSemicontinuousAt_entryDensity (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ}
    (hi : i ≤ n) (t : Eˣ) :
    LowerSemicontinuousAt
      (fun x : (InfinitePlace E → ℂ) × LocProd T ↦ (S.entryDensity T A J i x).re)
      (S.scaledEntry T i t) := by
  -- The rational point is a unit, where passing to units is continuous.
  have h_cont : ContinuousAt (unitOrOneAtPlaces T) (S.scaledEntry T i t) :=
    .prodMap (.piMap fun v ↦ continuousAt_unitOrOne
        (.mk0 (S.frameScaleSq v i * Φ v t) (by simp [(S.frameScaleSq_pos v i).ne'])))
      (continuousAt_unitOrOne (t.map (ratToPlaces T).toMonoidHom))
  have h_lsc : LowerSemicontinuousAt
      (fun x ↦ ENNReal.ofReal (S.entryDensity T A J i x).re) (S.scaledEntry T i t) :=
    K.lowerSemicontinuousAt_sum hi _ (fun _ _ ↦ Function.update_self ..)
      fun _ ↦ continuousAt_const.update i h_cont
  -- The density is nonnegative, so `ENNReal.ofReal` loses nothing.
  intro y hy
  obtain hy_neg | hy_nonneg := lt_or_ge y 0
  · exact .of_forall fun x ↦ hy_neg.trans_le (S.entryDensity_nonneg T K hi x).1
  · simpa only [ofReal_lt_ofReal_iff_of_nonneg hy_nonneg] using
      h_lsc _ ((ofReal_lt_ofReal_iff_of_nonneg hy_nonneg).2 hy)

/-- Poisson summation in the entry `i ≤ n`. Let `S` satisfy the standing hypotheses
(`IsAdmissible`). Let `J` be the densities of a sieve system of length `n` with weights `Λ` and
decay `β`, summed to at most `ε` over nonzero frequencies (`BoundsDecay`), and let the elements of
`A` be integral off `T`. The head `scaledHead T p 1` has first entries `p` and later entries `1`,
with the entry `a` scaled at the infinite place `v` by `frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`.
The left side is the real part of the sum of `J (i + 1)` over the pairs of heads of length `i + 1`
with entries in `A` and a common last entry. Up to the constant `poissonConst i = volÔ E / ∏ v,
frameScaleSq v i ^ 2`, with `volÔ E` the volume of the integral finite adeles, the frequency `0`
gives the sum of `J i` over all pairs of heads of length `i`, and the other frequencies give at most
`ε` times the squared sum of the weights of these heads. -/
lemma densitySum_succ_le [S.IsAdmissible] (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    (K : S.IsGlobalSieveSystem T n J massBound Λ β) (hβ : S.BoundsDecay T β ε) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 +
        (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re) := by
  set density : (InfinitePlace E → ℂ) × LocProd T → ℂ := S.entryDensity T A J i
  have h_nonneg : 0 ≤ density := S.entryDensity_nonneg T K hi
  have h_int : Integrable density := K.integrable_sum_update hi (S.scaledHead T · 1)
  have h_integral : ∫ x, (density x).re =
      (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re :=
    (integral_re h_int).trans (congrArg re (K.integral_sum_update hi (S.scaledHead T · 1)))
  have h_hat (ξ : (InfinitePlace E → ℂ) × LocProd T) (hξ : IsUnit ξ) :
      ‖∫ x, S.globalChar T (ξ * x) * ((density x).re : ℂ)‖ ≤
        β ξ * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 := by
    -- The density is real.
    simp only [← eq_re_of_ofReal_le (h_nonneg _)]
    exact K.norm_integral_mul_sum_update_le hi (S.scaledHead T · 1) hξ
  have h_scale (v : InfinitePlace E) : ‖2 * π * .I / Φ v S.deltaE‖⁻¹ ≤ |S.realM v| / S.M := by
    simp [abs_realM_eq, div_right_comm _ (2 * π), abs_of_pos pi_pos, Nat.Prime.ne_zero]
  rw [← h_integral]
  exact S.sum_ratPoint_le_mul_add_integral_of_fourier_le T (F := fun x ↦ (density x).re)
    (S.frameScaleSq_pos · i) hA
    (hβ i _ h_scale) h_int.re (fun x ↦ (h_nonneg x).1) (sq_nonneg _)
    (fun t _ ↦ S.lowerSemicontinuousAt_entryDensity T K hi t) h_hat

/-- Let `J`, `Λ ≥ 0`, `β` be the densities, weights and decay of a sieve system of length `n`: for
`i < n`, the modulus of `J (i + 1)` at two heads is at most `β ξ` times their weights `Λ (i + 1)` if
the difference `ξ` of the inverses of their entries at position `i` (divided by the level `M = S.M`
at `T`) is a unit. Let `β` sum to at most `ε` over nonzero frequencies (`BoundsDecay`), and let the
inverses of `M` and of the elements of `A` be integral off `T`. At two heads with different entries
`t`, `s` at position `i < n`, the frequency comes from the nonzero `T`-integer
`(1 / t - 1 / s) / M`, so the real part of `J (i + 1)` is at most `ε` times the two weights. -/
lemma re_le_of_last_entries_ne [S.IsAdmissible]
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ} (hi : i < n)
    {t s : A} (hts : t ≠ s) (p q : Fin i → A) :
    (J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)).re ≤
      ε * (Λ (i + 1) (S.scaledHead T p t) * Λ (i + 1) (S.scaledHead T q s)) := by
  let y : E := (S.M : E)⁻¹ * (t.1⁻¹.1 - s.1⁻¹.1)
  let ξ : (InfinitePlace E → ℂ) × LocProd T := ratPoint T (fun v ↦ S.M / S.frameScaleSq v i) y
  have y_ne : y ≠ 0 := by
    simp [y, sub_eq_zero, Units.val_inj, hts, Nat.Prime.ne_zero]
  have y_mem : y ∈ ratIntegralOff T := mul_mem hM_inv (sub_mem (hA t t.2) (hA s s.2))
  have ξ_unit : IsUnit ξ := by
    simp [ξ, y_ne, ratPoint, Prod.isUnit_iff, Pi.isUnit_iff, IsUnit.map,
      (S.frameScaleSq_pos _ i).ne', Nat.Prime.ne_zero]
  have h_scale (v : InfinitePlace E) : ‖(S.M : ℂ)‖⁻¹ ≤ |S.realM v| / S.M := by
    grw [← one_le_abs_realM, Complex.norm_natCast, one_div]
  have hβ_le : β ξ ≤ ε := by
    simpa [ξ] using hβ i (fun _ ↦ S.M) h_scale {y} (by simpa using y_ne) (by simpa using y_mem)
  have h_off : ‖J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)‖ ≤
      β ξ * (Λ (i + 1) (S.scaledHead T p t) * Λ (i + 1) (S.scaledHead T q s)) := by
    have h_raw := K.norm_le_of_isUnit_sub i (S.scaledHead T p t) (S.scaledHead T q s) hi
    -- The frequency `ξ'` of the sieve system at these two heads is `ξ`.
    extract_lets ξ' at h_raw
    have hξ : ξ' = ξ := by
      simp [ξ', ξ, scaledHead, scaledEntry, ratPoint, padTuple, unitOrOne, y, field, funext_iff,
        IsUnit.map, (S.frameScaleSq_pos _ i).ne', ↓map_sub, ↓map_mul, ↓map_units_inv]
      intro v
      field [Nat.Prime.ne_zero]
    rw [hξ] at h_raw
    exact h_raw ξ_unit
  grw [re_le_norm, h_off, hβ_le]
  exact mul_nonneg (hΛ _ _) (hΛ _ _)

/-- Let `J`, `Λ ≥ 0`, `β` be the densities, weights and decay of a sieve system of length `n`. Let
`β` sum to at most `ε ≥ 0` over nonzero frequencies (`BoundsDecay`), and let the inverses of the
level `M = S.M` and of the elements of `A` be integral off `T`. For `i ≤ n`, sum the real part of
`J i` over the pairs of heads of length `i` with entries in `A`. The pairs with equal last entries
give `densitySum T A J i`, by definition, and the others give at most `ε` times the squared sum of
the weights. -/
lemma re_sum_sum_le_densitySum_add [S.IsAdmissible]
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re ≤
      S.densitySum T A J i + ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 := by
  classical
  obtain _ | i := i
  · -- There is a single pair of empty heads.
    simpa [densitySum, Subsingleton.elim default ![]] using mul_nonneg hε (sq_nonneg _)
  -- Write each head as its first entries and its last entry, and separate equal last entries.
  have h_split (f : (Fin (i + 1) → A) → ℝ) :
      ∑ p, f p = ∑ t : A, ∑ p : Fin i → A, f (Fin.snoc p t) := by
    simp [← (Fin.snocEquiv fun _ ↦ A).sum_comp, sum_prod_type, Fin.snocEquiv]
  let w (t : A) (p : Fin i → A) : ℝ := Λ (i + 1) (S.scaledHead T p t)
  let d (t s : A) (p q : Fin i → A) : ℝ :=
    (J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)).re
  calc
    _ = ∑ t, ∑ p, ∑ s, ∑ q, d t s p q := by simp only [d, re_sum, h_split, scaledHead_snoc]
    _ ≤ ∑ t, ∑ p, (∑ q, d t t p q + ∑ s ∈ univ.erase t, ∑ q, ε * (w t p * w s q)) := by
      gcongr with t _ p
      rw [← add_sum_erase _ _ (mem_univ t)]
      gcongr with s hs q
      exact S.re_le_of_last_entries_ne T hA hM_inv K hβ hΛ hi (ne_of_mem_erase hs).symm p q
    _ ≤ ∑ t, ∑ p, (∑ q, d t t p q + ∑ s, ∑ q, ε * (w t p * w s q)) := by
      gcongr
      · exact fun s _ _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg hε (mul_nonneg (hΛ _ _) (hΛ _ _))
      · exact erase_subset _ _
    _ = _ := by
      simp only [d, w, densitySum, entryDensity_scaledEntry, re_sum, h_split, scaledHead_snoc,
        sum_add_distrib, ← mul_sum, ← sum_mul, sq, ← A.sum_coe_sort]

/-- Let `J` be the densities of a sieve system with weights `Λ` and decay `β`, summed to at most
`ε`, and let `1 / M` and both `t` and `1 / t` for `t ∈ A` be integral off `T`. Up to the constant of
Poisson summation, each sum of densities is at most the one before plus an error from the nonzero
frequencies and from the pairs of heads with different last entries; each part of the error is at
most `ε` times the squared sum of the weights. -/
lemma densitySum_succ_le_mul_densitySum_add [S.IsAdmissible]
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (S.densitySum T A J i + 2 * (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2)) := by
  have hc : 0 ≤ S.poissonConst i := S.poissonConst_nonneg i
  grw [S.densitySum_succ_le T (fun t ht ↦ (hA t ht).1) K hβ hi,
    S.re_sum_sum_le_densitySum_add T (fun t ht ↦ (hA t ht).2) hM_inv K hβ hε hΛ hi, two_mul,
      add_left_comm]

/-- Let `J` be the densities of a sieve system `K` (`IsGlobalSieveSystem`, so `massBound` bounds the
mass `J 0`) with weights `Λ` and decay `β` summed to at most `ε` (`BoundsDecay`), and let `1 / M`
and `t`, `1 / t` for `t ∈ A` be integral off `T`. Let `Γ` bound the squared sums of the weights,
relative to the constants of Poisson summation. Then the `i`-th sum of densities is at most the
product of the first `i` constants times `massBound + 2 i Γ ε`. -/
lemma densitySum_le [S.IsAdmissible]
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {Γ : ℝ}
    (hΓ : ∀ i ≤ n, (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 ≤
      Γ * ∏ a ∈ range i, S.poissonConst a) {i : ℕ} (hi : i ≤ n + 1) :
    S.densitySum T A J i ≤ (∏ a ∈ range i, S.poissonConst a) * (massBound + 2 * i * Γ * ε) := by
  induction i with
  | zero => simpa [densitySum] using (re_le_norm _).trans (K.norm_bot_le _ _)
  | succ i ih =>
    have hc : 0 ≤ S.poissonConst i := S.poissonConst_nonneg i
    have hi_le : i ≤ n := Nat.le_of_succ_le_succ hi
    grw [S.densitySum_succ_le_mul_densitySum_add T hA hM_inv K hβ hε hΛ hi_le,
      ih (Nat.le_succ_of_le hi_le), hΓ i hi_le, prod_range_succ, Nat.cast_succ]
    exact le_of_eq (by ring)

end OneEntryFewer

section

omit [WeilData E]

/-- Under the standing hypotheses `IsAdmissible`, each scale
`frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, where κ_v is the real number `realM v`, is at most
`|realM v| ^ (2 ϱ) / N`. -/
lemma frameScaleSq_le_realM_pow [S.IsAdmissible] (v : InfinitePlace E) (a : ℕ) :
    S.frameScaleSq v a ≤ |S.realM v| ^ (2 * 𝔰.ϱ) / S.N := by
  rw [frameScaleSq, ← pow_abs_two_mul]
  gcongr
  exacts [S.one_le_abs_realM v, Nat.sub_le _ _]

/-- The product of the absolute values of the numbers `κ_v = M Φ v ϖ / (2πi)` over the infinite
places is `(M rd / (2π)) ^ f`, because `ϖ` generates the different. Here `rd` is the root
discriminant of `E`, and `f` is the number of infinite places. -/
lemma prod_abs_realM : ∏ v : InfinitePlace E, |S.realM v| =
    (S.M * rootDiscr E / (2 * π)) ^ numInfPlaces E := by
  -- The square of `∏ ‖Φ v ϖ‖` is the norm of the different, that is `|discr E| = rd ^ (2 f)`.
  have h_absNorm : Ideal.absNorm (Ideal.span {S.deltaE}) = (discr E).natAbs := by
    rw [← S.span_deltaE, absNorm_differentIdeal E]
  have h_norm : |(Algebra.norm ℚ S.deltaE.val : ℝ)| = |(discr E : ℝ)| := by
    simpa [← Algebra.coe_norm_int] using congrArg (Nat.cast : ℕ → ℝ) h_absNorm
  have h_varpi : ∏ v : InfinitePlace E, v S.deltaE.val = rootDiscr E ^ numInfPlaces E := by
    rw [← sq_eq_sq₀ (by positivity) (pow_pos (rootDiscr_pos E) _).le,
      ← abs_discr_eq_rootDiscr_pow, ← h_norm]
    simpa [prod_pow] using InfinitePlace.prod_eq_abs_norm S.deltaE.val
  simp only [abs_realM_eq, ← InfinitePlace.apply, mk_Φ, Finset.prod_div_distrib,
    prod_mul_distrib, prod_const, card_univ, h_varpi, div_pow, mul_pow]

/-- The product over the infinite places of the constants in the decay: `scaledVolumeRatio`, a
constant of the shape, times the power `k - n⁷` of `|κ_v| ^ (2 ϱ + 1) / (M N)`, where
`κ_v = S.realM v` is the real number `M * Φ v ϖ / (2πi)`. For admissible `S`, the base of this power
bounds the inverses of the scales of the frequencies in `BoundsDecay`. -/
noncomputable def decayConst : ℝ :=
  ∏ v : InfinitePlace E,
    𝔰.scaledVolumeRatio * (|S.realM v| ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)

lemma decayConst_nonneg : 0 ≤ S.decayConst := by
  have ratio_pos : 0 < 𝔰.scaledVolumeRatio := by simp [Shape.scaledVolumeRatio, pi_pos]
  unfold decayConst
  positivity

omit [T.StarStable] in
/-- Let `κ_v = S.realM v` be the real number `M Φ v ϖ / (2πi)`, with `ϖ` the generator of the
different. Let `S` satisfy the standing hypotheses (`IsAdmissible`), among them
`1 ≤ |κ_v| ≤ b ^ 23`. For a frequency `ξ`, with components `ξ.1 v` at the infinite places `v` and
`ξ.2` in `LocProd T`, the product of the completions at `T`, let the decay at `ξ` be the product
over `v` of `scaledVolumeRatio * b ^ (2000 n⁹) * dampedPower (k - n⁷) ‖ξ.1 v‖⁻¹`, times
`frequencyDecay T ξ.2`. Its sum over any finite set of nonzero `T`-integers, read with the scales
`c v / frameScaleSq v a` for any entry `a` and any `c` with `‖c v‖⁻¹ ≤ |κ_v| / M` (`BoundsDecay`),
is at most `decayConst` times `b ^ (2002 n⁹ f)`, with `f` the number of infinite places. -/
lemma boundsDecay_prod [S.IsAdmissible] :
    S.BoundsDecay T
      (fun ξ : (InfinitePlace E → ℂ) × LocProd T ↦
        (∏ v : InfinitePlace E, 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) *
          dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ.1 v‖⁻¹) * S.frequencyDecay T ξ.2)
      (S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)) := by
  -- Sum the frequencies with `x v = realM v ^ (2 * ϱ + 1) / (M * N)`, where `|x v| ≤ B`.
  intro a c hc X hX₀ hXT
  have hb : 1 ≤ S.b := S.one_le_b
  have MN_pos : 0 < S.M * S.N := by simp [Nat.pos_iff_ne_zero, Nat.Prime.ne_zero, S.N_prime.ne_zero]
  have ratio_pos : 0 < 𝔰.scaledVolumeRatio := by simp [Shape.scaledVolumeRatio, pi_pos]
  let x (v : InfinitePlace E) : ℝ := S.realM v ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)
  let B : ℝ := (S.b ^ 23) ^ (2 * 𝔰.ϱ + 1)
  have abs_x (v : InfinitePlace E) : |x v| = |S.realM v| ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N) := by
    simp [x, abs_div]
  have lower (v : InfinitePlace E) : ‖c v / S.frameScaleSq v a‖⁻¹ ≤ |x v| := by
    have h_pos : 0 < S.frameScaleSq v a := S.frameScaleSq_pos v a
    calc
      _ = ‖c v‖⁻¹ * S.frameScaleSq v a := by simp [div_eq_inv_mul, abs_of_pos h_pos]
      _ ≤ |S.realM v| / S.M * (|S.realM v| ^ (2 * 𝔰.ϱ) / S.N) := by
        grw [hc v, S.frameScaleSq_le_realM_pow v a]
      _ = |x v| := by rw [abs_x, pow_succ', div_mul_div_comm]
  have upper (v : InfinitePlace E) : |x v| ≤ B := by
    grw [abs_x, div_le_self (by positivity) (mod_cast MN_pos), S.abs_realM_le]
  have hB : (S.b * B ^ 2) ^ 3 ≤ S.b ^ 𝔰.n ^ 9 := by
    -- Compare the exponents of `b`, using `n² ≤ n⁹` and that `ϱ` is large.
    simp only [B, ← pow_mul, ← pow_succ']
    gcongr
    grw [← Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num : 2 ≤ 9)]
    nlinarith [S.ten_pow_five_le_varrho]
  have h_sum : ∑ y ∈ X,
      (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O (ratToPlaces T y) ^ 3) ≤
      ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * S.b ^ 𝔰.n ^ 9 := by
    grw [S.sum_frequencies_le T B _ X _ x (by bound) lower upper hX₀ hXT, hB]
  -- Take the constants out of the sum; after the bound for it the two sides are equal.
  simp_rw [ratPoint, frequencyDecay, prod_mul_distrib, mul_assoc, ← mul_sum, ← mul_assoc, ← sum_mul]
  grw [h_sum]
  simp only [decayConst, abs_x, prod_mul_distrib, prod_const, card_univ]
  exact le_of_eq (by ring)

end

/-- The product of the first `j` entries of a head `p` with entries in `A`. -/
noncomputable def headProduct {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : E :=
  ∏ a ∈ range j, (padTuple (fun l : Fin i ↦ (p l : Eˣ)) 1 a : Eˣ)

omit [CMType E] [WeilData E] in
lemma headProduct_ne_zero {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ Units.ne_zero _

omit [WeilData E] [T.StarStable] in
lemma headProduct_mem_ratIntegralOff {A : Finset Eˣ} (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ∈ ratIntegralOff T := by
  simp [headProduct, hA, padTuple, prod_mem, apply_dite, -Subring.mem_comap]

omit [CMType E] [WeilData E] in
/-- A head `p : Fin i → A` (a tuple of `i` units from `A`) is determined by the products
`headProduct p (j + 1)` of its first `j + 1` entries, for `j < i`. -/
lemma headProduct_injective {A : Finset Eˣ} {i : ℕ} :
    Function.Injective fun (p : Fin i → A) (j : Fin i) ↦ headProduct p (j + 1) := by
  intro p q h_eq
  have h_all : ∀ k ≤ i, headProduct p k = headProduct q k
    | 0, _ => by simp [headProduct]
    | k + 1, hk => congrFun h_eq ⟨k, hk⟩
  -- `p j` is the quotient of two consecutive products.
  funext j
  have h_quot : headProduct p (j + 1) / headProduct p j =
      headProduct q (j + 1) / headProduct q j := by rw [h_all (j + 1) j.2, h_all j j.2.le]
  simpa [headProduct, prod_range_succ, padTuple, prod_eq_zero_iff, Units.val_inj] using h_quot

omit [WeilData E] [T.StarStable] in
/-- The product formula for the weights. Let `δ ≠ 0` be integral off `T`, and let `r` bound
`‖Φ v δ‖` and `‖c v‖⁻¹` at all infinite places. Then the product of the numbers
`max 1 ‖c v * Φ v δ‖⁻¹` and of the square root of the index `[O : δ O]` at `T` is at most `r ^ f`,
with `f` the number of infinite places. -/
lemma prod_max_inv_norm_mul_sqrt_genIndex_le {δ : E} (hδ₀ : δ ≠ 0) (hδT : δ ∈ ratIntegralOff T)
    {c : InfinitePlace E → ℂ} {r : ℝ} (hc : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ r)
    (hδ : ∀ v : InfinitePlace E, ‖Φ v δ‖ ≤ r) :
    (∏ v : InfinitePlace E, max 1 ‖c v * Φ v δ‖⁻¹) * √(genIndex (ratToPlaces T δ)) ≤
      r ^ numInfPlaces E := by
  have h_place (v : InfinitePlace E) : max 1 ‖c v * Φ v δ‖⁻¹ * ‖Φ v δ‖ ≤ r := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul, norm_mul, mul_inv,
      inv_mul_cancel_right₀ (by simpa using hδ₀)]
    exact max_le (hδ v) (hc v)
  grw [sqrt_genIndex_le_prod_norm T hδ₀ hδT, ← prod_mul_distrib, h_place, prod_const, card_univ]

section

omit [WeilData E]

/-- Let `S` satisfy the standing hypotheses (`IsAdmissible`), among them `1 ≤ |κ_v|` and
`N ≤ b ^ (60 n)` for the prime `N = S.N`, the size parameter `b = S.b` and `n = ϱ + 1`. For `j ≤ ϱ`,
the inverse of the product of the scales `frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, `a < j`, is at
most `b ^ (60 n²)`. -/
lemma inv_norm_prod_frameScaleSq_le [S.IsAdmissible] (v : InfinitePlace E) {j : ℕ} (hj : j ≤ 𝔰.ϱ) :
    ‖(∏ a ∈ range j, S.frameScaleSq v a : ℂ)‖⁻¹ ≤ S.b ^ (60 * 𝔰.n ^ 2) :=
  calc
    _ = (S.N : ℝ) ^ j / ∏ a ∈ range j, |S.realM v| ^ (2 * (𝔰.ϱ - a)) := by simp [frameScaleSq]
    _ ≤ (S.N : ℝ) ^ j := div_le_self (by positivity)
      (Finset.one_le_prod₀ fun a _ ↦ one_le_pow₀ (S.one_le_abs_realM v))
    _ ≤ (S.b ^ (60 * 𝔰.n)) ^ 𝔰.n := by
      grw [N_le, pow_le_pow_right₀ (one_le_pow₀ S.one_le_b) (hj.trans 𝔰.ϱ.le_succ)]
    _ = _ := by ring

/-- The weight of a head `p` of length `i`, read at the infinite places and at `T`: a product over
the partial products `δ = p 0 * ⋯ * p l`, `l < i`. At an infinite place the factor (`headWeight`) is
`max 1 ‖δ‖⁻¹ ^ n⁶` if `‖δ‖ ≤ b ^ (60 n²)` and `0` otherwise. At `T` the factor (`finHeadWeight`) is
`[O : δ O] ^ (n⁶ / 2)` if `δ` lies in `O` and `0` otherwise. -/
noncomputable def globalWeight (i : ℕ) (p : GlobalHead T) : ℝ :=
  (∏ v : InfinitePlace E, headWeight (S.b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i ((·.1 v) ∘ p)) *
    finHeadWeight (𝔰.n ^ 6) i ((·.2) ∘ p)

omit [T.StarStable] in
lemma globalWeight_nonneg (i : ℕ) (p : GlobalHead T) : 0 ≤ S.globalWeight T i p := by
  unfold globalWeight headWeight finHeadWeight
  positivity

open scoped Classical in
omit [T.StarStable] in
/-- Let `S` satisfy the standing hypotheses (`IsAdmissible`), with size parameter `b = S.b` and
`n = ϱ + 1`. The head `scaledHead T p 1` has first entries `p` and later entries `1`. The entry `a`
is scaled at the infinite place `v` by `frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, where
`κ_v = S.realM v` and `N = S.N`. Its weight (`globalWeight`) is a product over the products
`δ = headProduct p (j + 1)` of the first entries of `p`. At an infinite place `v`, let `Φ v` be the
chosen complex embedding inducing `v`, and let `c j v` be the product of the scales of these
entries. There the factor is `max 1 ‖c j v * Φ v δ‖⁻¹ ^ n⁶` if `‖c j v * Φ v δ‖ ≤ b ^ (60 n²)`, and
`0` otherwise. At `T` the factor is `[O : δ O] ^ (n⁶ / 2)` if `ratToPlaces T δ` lies in `O`, and `0`
otherwise. Here `O` is the ring of integers of the product of the completions at `T`. -/
lemma globalWeight_scaledHead [S.IsAdmissible] {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) :
    let c (j : Fin i) (v : InfinitePlace E) : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
    S.globalWeight T i (S.scaledHead T p 1) = ∏ j : Fin i,
      (∏ v : InfinitePlace E,
        if ‖c j v * Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (60 * 𝔰.n ^ 2) then
          max 1 ‖c j v * Φ v (headProduct p (j + 1))‖⁻¹ ^ 𝔰.n ^ 6 else 0) *
      if ratToPlaces T (headProduct p (j + 1)) ∈ O then
        √(genIndex (ratToPlaces T (headProduct p (j + 1)))) ^ 𝔰.n ^ 6 else 0 := by
  intro c
  have h_inf (j : Fin i) (v : InfinitePlace E) :
      ∏ a ∈ range (j + 1), ((S.scaledHead T p 1 a).1 v : ℂ) =
        c j v * Φ v (headProduct p (j + 1)) := by
    simp [c, headProduct, scaledHead, scaledEntry, ratPoint, unitOrOne,
      (S.frameScaleSq_pos _ _).ne', prod_mul_distrib]
  have h_fin (j : Fin i) : ∏ a ∈ range (j + 1), ((S.scaledHead T p 1 a).2 : LocProd T) =
      ratToPlaces T (headProduct p (j + 1)) := by
    simp [headProduct, scaledHead, scaledEntry, ratPoint, unitOrOne, IsUnit.map]
  simp only [globalWeight, headWeight, finHeadWeight, prod_range (n := i), Function.comp_apply,
    h_inf, h_fin]
  rw [Finset.prod_comm, ← prod_mul_distrib]

omit [T.StarStable] in
/-- Let `S` satisfy the standing hypotheses (`IsAdmissible`), and let `p` be a head of length
`i ≤ ϱ` with entries in a finite set `A` of numbers integral off `T`. Suppose the weight
(`globalWeight`) of `scaledHead T p 1`, the head with first entries `p` and later entries `1` read
in the scaled frame, is not zero. Then the products of the first entries of `p` are integers of `E`
of modulus at most `b ^ (120 n²)` at all infinite places. -/
lemma isIntegral_headProduct_and_norm_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) {p : Fin i → A}
    (hp : S.globalWeight T i (S.scaledHead T p 1) ≠ 0) (j : Fin i) :
    IsIntegral ℤ (headProduct p (j + 1)) ∧
      ∀ v : InfinitePlace E, ‖Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (120 * 𝔰.n ^ 2) := by
  classical
  rw [globalWeight_scaledHead] at hp
  obtain ⟨h_inf, h_fin⟩ := mul_ne_zero_iff.1 (prod_ne_zero_iff.1 hp j (mem_univ j))
  refine ⟨?_, fun v ↦ ?_⟩
  · -- integral at `T` and off `T`
    rw [← algebraMap_mem_Ô, mem_Ô_iff T]
    exact ⟨(ite_ne_right_iff.1 h_fin).1, headProduct_mem_ratIntegralOff T hA p (j + 1)⟩
  · have hb : 1 ≤ S.b := S.one_le_b
    let c : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
    have h_small : ‖c * Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (60 * 𝔰.n ^ 2) :=
      (ite_ne_right_iff.1 (prod_ne_zero_iff.1 h_inf v (mem_univ v))).1
    calc
      _ = ‖c‖⁻¹ * ‖c * Φ v (headProduct p (j + 1))‖ := by
        simp [c, prod_ne_zero_iff, (S.frameScaleSq_pos v _).ne']
      _ ≤ S.b ^ (60 * 𝔰.n ^ 2) * S.b ^ (60 * 𝔰.n ^ 2) := by
        grw [h_small, S.inv_norm_prod_frameScaleSq_le v (j.2.trans_le hi)]
      _ = _ := by ring

omit [T.StarStable] in
/-- The largest weight. Let `S` satisfy the standing hypotheses (`IsAdmissible`), and let `p` be a
tuple of length `i ≤ ϱ` with entries integral off `T`. The head `scaledHead T p 1` has first entries
`p` and later entries `1`, with the entry `a` scaled at the infinite place `v` by
`frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N` (`κ_v = S.realM v`, `N = S.N`). Its weight
(`globalWeight`) is a product over the partial products `δ` of its first `i` entries, of
`max 1 ‖δ‖⁻¹ ^ n⁶` or `0` at each infinite place and of `[O : δ O] ^ (n⁶ / 2)` or `0` at `T`, with
`O` the integers at `T`. This weight is at most `b ^ (120 n⁸ f i)`. Here `b = S.b` is the size
parameter, `n = ϱ + 1`, and `f` is the number of infinite places. -/
lemma globalWeight_scaledHead_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) (p : Fin i → A) :
    S.globalWeight T i (S.scaledHead T p 1) ≤ S.b ^ (120 * 𝔰.n ^ 8 * numInfPlaces E * i) := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  by_cases hp : S.globalWeight T i (S.scaledHead T p 1) = 0
  · exact hp.trans_le (by positivity)
  -- Each product `δ j` is small, so it contributes at most `(b ^ (120 n²)) ^ (f n⁶)`.
  let c (j : Fin i) (v : InfinitePlace E) : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
  let δ (j : Fin i) : E := headProduct p (j + 1)
  have h_factor (j : Fin i) : (∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹) *
      √(genIndex (ratToPlaces T (δ j))) ≤ (S.b ^ (120 * 𝔰.n ^ 2)) ^ numInfPlaces E :=
    prod_max_inv_norm_mul_sqrt_genIndex_le T (headProduct_ne_zero p _)
      (headProduct_mem_ratIntegralOff T hA p _)
      (fun v ↦ (S.inv_norm_prod_frameScaleSq_le v (j.2.trans_le hi)).trans
        (pow_le_pow_right₀ hb (by lia)))
      (S.isIntegral_headProduct_and_norm_le T hA hi hp j).2
  rw [globalWeight_scaledHead]
  calc
    _ ≤ ∏ j : Fin i, (∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹ ^ 𝔰.n ^ 6) *
        √(genIndex (ratToPlaces T (δ j))) ^ 𝔰.n ^ 6 := by
      gcongr ∏ j, (∏ v, ?_) * ?_ with j _ v
      all_goals
        split_ifs
        exacts [le_rfl, by positivity]
    _ ≤ ∏ _j : Fin i, ((S.b ^ (120 * 𝔰.n ^ 2)) ^ numInfPlaces E) ^ 𝔰.n ^ 6 := by
      simp only [prod_pow (univ : Finset (InfinitePlace E)), ← mul_pow]
      grw [h_factor]
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin]
      ring

omit [T.StarStable] in
/-- The sum of the weights of the heads of length `i ≤ ϱ` with entries in a finite set `A` of
numbers integral off `T` is at most `b ^ (130 n⁹ f)`: the number of heads whose products are small
integers, times the largest weight. Here `b = S.b` is the size parameter of the admissible filling
data `S`, `n = ϱ + 1`, and `f` is the number of infinite places. -/
lemma sum_globalWeight_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    ∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1) ≤
      S.b ^ (130 * 𝔰.n ^ 9 * numInfPlaces E) := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  let P : Finset (Fin i → A) := {p | S.globalWeight T i (S.scaledHead T p 1) ≠ 0}
  have h_card : (#P : ℝ) ≤ (1 + 2 * S.b ^ (120 * 𝔰.n ^ 2)) ^ (i * numInfPlaces E * 2) := by
    rw [← ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_natCast]
    simpa using encard_le_of_isIntegral_norm_le (A := (P : Set (Fin i → A)))
      (fun p (j : Fin i) ↦ headProduct p (j + 1)) (by positivity)
      (fun p hp ↦ S.isIntegral_headProduct_and_norm_le T hA hi (mem_filter.1 hp).2)
      headProduct_injective.injOn
  have h_base : 1 + 2 * S.b ^ (120 * 𝔰.n ^ 2) ≤ S.b ^ (120 * 𝔰.n ^ 2 + 1) := by
    rw [pow_succ S.b]
    nlinarith only [S.thousand_le_b, one_le_pow₀ hb (n := 120 * 𝔰.n ^ 2)]
  calc
    _ = ∑ p ∈ P, S.globalWeight T i (S.scaledHead T p 1) := (sum_filter_ne_zero univ).symm
    _ ≤ #P * S.b ^ (120 * 𝔰.n ^ 8 * numInfPlaces E * i) := by
      grw [S.globalWeight_scaledHead_le T hA hi, sum_const, nsmul_eq_mul]
    _ ≤ (S.b ^ (120 * 𝔰.n ^ 2 + 1)) ^ (𝔰.n * numInfPlaces E * 2) *
        S.b ^ (120 * 𝔰.n ^ 8 * numInfPlaces E * 𝔰.n) := by
      grw [h_card, h_base, hi.trans 𝔰.ϱ.le_succ, hi.trans 𝔰.ϱ.le_succ]
      exact one_le_pow₀ hb
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ hb ?_
      obtain ⟨m, hm⟩ : ∃ m : ℕ, 𝔰.ϱ = 10 ^ 5 + m := exists_add_of_le S.ten_pow_five_le_varrho
      simp only [Shape.n, hm]
      lia

/-- For `i ≤ ϱ`, the product of the first `i` constants of Poisson summation is at least
`b ^ (-100 n² f)`, with `f` the number of infinite places. -/
lemma one_le_pow_mul_prod_poissonConst [S.IsAdmissible] {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    1 ≤ S.b ^ (100 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by
  -- Use `frameScaleSq v a ≤ b ^ (46 * ϱ)` and the value `(2 / rd) ^ f` of `volÔ E`.
  have hb : 1 ≤ S.b := S.one_le_b
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have scale_le (v : InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≤ (S.b ^ 23) ^ (2 * 𝔰.ϱ) := by
    grw [S.frameScaleSq_le_realM_pow, div_le_self (by positivity) (mod_cast S.N_prime.pos),
      S.abs_realM_le]
  calc
    _ ≤ S.b ^ (100 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ _a ∈ range i,
          (S.b ^ numInfPlaces E)⁻¹ / ∏ _v : InfinitePlace E, ((S.b ^ 23) ^ (2 * 𝔰.ϱ)) ^ 2 := by
      simp [field, ← pow_mul, ← pow_add]
      gcongr
      grw [hi]
      lia
    _ ≤ _ := by
      simp only [poissonConst]
      grw [volÔ_eq, scale_le, half_le_self (by bound), S.rootDiscr_le_b]
      exacts [(S.frameScaleSq_pos _ _).le, prod_pos fun v _ ↦ pow_pos (S.frameScaleSq_pos v _) 2]

omit [T.StarStable] in
/-- Let `S` satisfy the standing hypotheses `IsAdmissible`. Let `b = S.b`, `ϱ = 𝔰.ϱ`, `n = ϱ + 1`,
and let `f` be the number of infinite places. Let `A` be a finite set of units of `E` integral off
`T`, and let `i ≤ ϱ`. Sum, over heads `p` of length `i` with entries in `A`, the weight
`globalWeight T i` of the head `scaledHead T p 1`. The square of this sum is at most
`b ^ (400 n⁹ f)` times the product of the first `i` constants `poissonConst a` of Poisson
summation. -/
lemma sq_sum_globalWeight_le [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    (∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1)) ^ 2 ≤
      S.b ^ (400 * 𝔰.n ^ 9 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_prod : 0 ≤ ∏ a ∈ range i, S.poissonConst a :=
    prod_nonneg fun a _ ↦ S.poissonConst_nonneg a
  have h_exp : 130 * 𝔰.n ^ 9 * numInfPlaces E * 2 + 100 * 𝔰.n ^ 2 * numInfPlaces E ≤
      400 * 𝔰.n ^ 9 * numInfPlaces E := by
    grw [Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num : 2 ≤ 9)]
    lia
  calc
    _ ≤ (S.b ^ (130 * 𝔰.n ^ 9 * numInfPlaces E)) ^ 2 *
        (S.b ^ (100 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a) := by
      grw [← S.one_le_pow_mul_prod_poissonConst hi, mul_one, S.sum_globalWeight_le T hA hi]
      exact Finset.sum_nonneg fun p _ ↦ S.globalWeight_nonneg T i _
    _ ≤ _ := by grw [← mul_assoc, ← pow_mul, ← pow_add, h_exp]

end

omit [WeilData E] [T.StarStable] in
/-- The sieve. Let `b = S.b`, `M = S.M` and `N = S.N` be the size parameter, the level and the prime
of the admissible filling data `S`, let `k`, `ϱ`, `n = ϱ + 1` be the parameters of its shape `𝔰`,
and let `f` be the number of infinite places. Let `U ⊆ A`, and let `1 / M` and `t`, `1 / t` for
`t ∈ A` be integral off `T`. Let the forms `J_T i` on pairs of heads (sequences of units) at `T`
satisfy the axioms of the sieve (`SieveSystem`) in length `ϱ`: for `i ≤ ϱ`, `J_T i` is the integral
of `J_T (i + 1)` over a common entry at position `i`, read as a unit (`unitOrOne`); the top form
`J_T n` is continuous, and positive semidefinite on heads with a common entry at position `ϱ`; the
mass `J_T 0` has modulus at most `mass_T`; and the decay `frequencyDecay` times the weights
`finHeadWeight` bounds the transforms for `S.charOnPlaces T` and the forms at heads with entries
`w`, `w'` whose frequency `(1 / w - 1 / w') / M` is a unit. Multiply `J_T` by the forms `bandLimit`
that are part of the Bessel systems `S.besselSystem v` at the infinite places: they satisfy the same
axioms over `ℂ`, with mass at most `(1 + b ^ (-10)) / deg`.

The real part of the sum of the products of the top forms `bandLimit n` and `J_T n` over all pairs
of heads with entries in `A` and a common last entry in `U` is at most the product of the constants
of Poisson summation times the sum of the product of the bounds for the masses and of the error
`b ^ (2403 n⁹ f) * decayConst`. The heads have first entries `p`, then `t`, then `1` (`padTuple`).
At `T` they are `y p t`; at the infinite place `v` they are `x v p t`, with the entry `i` scaled by
`frameScaleSq v i = κ_v ^ (2 (ϱ - i)) / N`, where `κ_v = S.realM v`. The constants are `poissonConst
i = volÔ E / ∏ v, frameScaleSq v i ^ 2`, with `volÔ E` the volume of the integral finite adeles, and
`decayConst = ∏ v, scaledVolumeRatio * (|κ_v| ^ (2 ϱ + 1) / (M N)) ^ (k - n⁷)`. -/
theorem sieve [S.IsAdmissible] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T)
    {J_T : ℕ → (ℕ → (LocProd T)ˣ) → (ℕ → (LocProd T)ˣ) → ℂ} {mass_T : ℝ} {U : Finset Eˣ}
    (hJ_T : SieveSystem unitOrOne
      (fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
      𝔰.ϱ J_T (S.charOnPlaces T) mass_T (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T))
    (hU : U ⊆ A) :
    -- the heads at the infinite place `v`
    let x (v : InfinitePlace E) (p : Fin 𝔰.ϱ → A) (t : Eˣ) (i : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v i * Φ v (padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t i : Eˣ))
    -- the heads at `T`
    let y (p : Fin 𝔰.ϱ → A) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
      Units.map (ratToPlaces T) ∘ padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t
    (∑ t ∈ U, ∑ p : Fin 𝔰.ϱ → A, ∑ q : Fin 𝔰.ϱ → A,
        (∏ v : InfinitePlace E, (S.besselSystem v).bandLimit 𝔰.n (x v p t) (x v q t)) *
          J_T 𝔰.n (y p t) (y q t)).re ≤
      (∏ i ∈ range 𝔰.n, S.poissonConst i) *
        ((∏ v : InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) * mass_T +
          S.b ^ (2403 * 𝔰.n ^ 9 * numInfPlaces E) * S.decayConst) := by
  -- Remove all entries in the product system. The error is `2 n Γ ε`: here `ε` bounds the decay
  -- summed over the nonzero frequencies, and `Γ` times the product of the first `i` constants of
  -- Poisson summation bounds the squared sum of the weights of the heads of length `i`.
  have hb : 1 ≤ S.b := S.one_le_b
  have h_decay : 0 ≤ S.decayConst := S.decayConst_nonneg
  intro x y
  let J (i : ℕ) (p q : GlobalHead T) : ℂ :=
    (∏ v, (S.besselSystem v).bandLimit i ((·.1 v) ∘ p) ((·.1 v) ∘ q)) *
      J_T i ((·.2) ∘ p) ((·.2) ∘ q)
  let massBound : ℝ := (∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) * mass_T
  let Γ : ℝ := S.b ^ (400 * 𝔰.n ^ 9 * numInfPlaces E)
  let ε : ℝ := S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)
  have K : S.IsGlobalSieveSystem T 𝔰.ϱ J massBound (S.globalWeight T) fun ξ ↦
      (∏ v, 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ.1 v‖⁻¹) *
        S.frequencyDecay T ξ.2 :=
    hJ_T.pi (ι' := fun z : ℂˣ ↦ ((z⁻¹ : ℂˣ) : ℂ))
      (J' := fun v ↦ (S.besselSystem v).bandLimit)
      (B₀' := fun v ↦ (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg)
      (Λ' := headWeight (S.b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6))
      (γ := fun v ξ ↦ 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) *
        dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ‖⁻¹)
      fun v ↦ (S.besselSystem v).hasLocalBounds.1
  have hx (v : InfinitePlace E) (p : Fin 𝔰.ϱ → A) (t : Eˣ) :
      (·.1 v) ∘ S.scaledHead T p t = x v p t := rfl
  have hy (p : Fin 𝔰.ϱ → A) (t : Eˣ) : (·.2) ∘ S.scaledHead T p t = y p t := by
    ext
    simp [y, scaledHead, scaledEntry, ratPoint, unitOrOne, IsUnit.map]
  have len_le : 2 * (𝔰.ϱ + 1 : ℕ) ≤ S.b ^ (𝔰.n ^ 9 * numInfPlaces E) := by
    have h_nat : 2 * (𝔰.ϱ + 1) ≤ 𝔰.k := by linarith [S.thousand_mul_le_k]
    calc
      _ ≤ (𝔰.k : ℝ) := mod_cast h_nat
      _ ≤ S.b := S.k_le_b
      _ ≤ _ := le_self_pow₀ hb (by simp [Fintype.card_ne_zero])
  calc
    _ = ∑ t ∈ U, (S.entryDensity T A J 𝔰.ϱ (S.scaledEntry T 𝔰.ϱ t)).re := by
      simp only [re_sum, entryDensity_scaledEntry, J, hx, hy]
    _ ≤ S.densitySum T A J 𝔰.n :=
      sum_le_sum_of_subset_of_nonneg hU fun t _ _ ↦ (S.entryDensity_nonneg T K le_rfl _).1
    _ ≤ (∏ a ∈ range 𝔰.n, S.poissonConst a) * (massBound + 2 * (𝔰.ϱ + 1 : ℕ) * Γ * ε) :=
      S.densitySum_le T hA hM_inv K (S.boundsDecay_prod T) (by positivity) (S.globalWeight_nonneg T)
        (fun i ↦ S.sq_sum_globalWeight_le T fun t ht ↦ (hA t ht).1) le_rfl
    _ ≤ (∏ a ∈ range 𝔰.n, S.poissonConst a) *
        (massBound + S.b ^ (𝔰.n ^ 9 * numInfPlaces E) * Γ * ε) := by
      grw [len_le]
      exact prod_nonneg fun a _ ↦ S.poissonConst_nonneg a
    _ = _ := by ring

end New.Filling

end GrhPort1

-- New.Spanning.MainTerm.FillingLevel
section GrhPort2

/-!
# The place and level of a set of primes, orbit sums and the set of entries

This file sets up the local theory at a finite set `T` of finite places, stable under conjugation.
It defines the projection `New.Filling.toPlaces` of the finite adelic unitary group to `T` and the
condition `New.Filling.IsIntegralOff` of being integral off `T`. It also defines the orbit sums
`New.Filling.cosetAmplitude`, the finite set `New.Filling.entrySet` of entries and the condition
`New.Filling.IsFillingData`. It shows that the product `New.LocProd T` of the completions at `T` is
a finite place that carries such a datum.

## Main definitions and results

* `New.Filling.exists_isIntegralOff_toPlaces_eq`: every point of the unitary group at `T` is the
  projection of a finite adelic point that is integral off `T`.
* `New.Filling.exists_isFillingData`: `New.LocProd T` is a finite place (`New.Floors.IntegralPlace`)
  with a place datum satisfying `New.Filling.IsFillingData`.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open NumberField MeasureTheory Matrix ENNReal Fintype Floors FloorGroups Function
  ComplexOrder SemilocalField Measure Filter Complex Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums, the set of entries and the projection to `T` -/

section

variable (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

/-- The element `x` of the finite adelic unitary group and its inverse have entries integral at
every place outside `T`. -/
abbrev IsIntegralOff (x : S.GFin) : Prop := x.val ∈ intGL 𝔰.BesselIndex (integralOff T)

/-- The sum of the amplitudes of `u γ u'⁻¹`, for the Bessel function named by `side` (full or cut),
over the pairs `(u, u')` of rational points of the unipotent group 𝖴 for which `u γ u'⁻¹` lies over
the block `(c, s, c')`. -/
noncomputable def cosetAmplitude (side : FullOrCut) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (γ : S.G E) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  ∑' x : (S.ratMiddle E).besselU × (S.ratMiddle E).besselU,
    (S.termsOver c s c').indicator (S.amplitude side c c') (x.1.val * γ * x.2.val⁻¹)

/-- The nonzero integers `δ` of `E` with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place. The
nonzero leading minors of a term with nonzero cut amplitude are such integers
(`New.Filling.leadingMinor_mem_boundedNonzeroIntegers`). -/
def boundedNonzeroIntegers : Set E :=
  {δ : E | δ ≠ 0 ∧ IsIntegral ℤ δ ∧ ∀ v : InfinitePlace E, ‖Φ v δ‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2)}

/-- The set `S.boundedNonzeroIntegers` is finite. It consists of the nonzero integers `δ` of `E`
with `‖δ‖ ^ 2 ≤ b ^ (270 n ^ 2)` at every infinite place of `E`. -/
lemma finite_boundedNonzeroIntegers : S.boundedNonzeroIntegers.Finite := by
  refine (Embeddings.finite_of_norm_le E ℂ √(S.b ^ (270 * 𝔰.n ^ 2))).subset ?_
  rintro δ ⟨-, h_int, h_le⟩
  refine ⟨h_int, fun φ ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [← InfinitePlace.apply, ← mk_Φ (InfinitePlace.mk φ), InfinitePlace.apply]
  exact h_le _

/-- There are finitely many quotients of two elements of `boundedNonzeroIntegers`. -/
lemma finite_quotient_boundedNonzeroIntegers :
    {t : Eˣ | ∃ δ ∈ S.boundedNonzeroIntegers, ∃ δ' ∈ S.boundedNonzeroIntegers, δ / δ' = t}.Finite :=
  Finite.preimage (f := Units.val) Units.val_injective.injOn
    (S.finite_boundedNonzeroIntegers.image2 (fun δ δ' : E ↦ δ / δ') S.finite_boundedNonzeroIntegers)

/-- The finite set 𝒯 of entries: the quotients of two elements of `boundedNonzeroIntegers`. -/
noncomputable def entrySet : Finset Eˣ := S.finite_quotient_boundedNonzeroIntegers.toFinset

/-- The homomorphism from the finite adelic unitary group (lattice basis) to the unitary group
over the product of the completions at T, taking components at T. -/
noncomputable def toPlaces :
    U (S.latticeMiddle (𝔸f E)).splitGram →* U (S.latticeMiddle (LocProd T)).splitGram :=
  U.map (evalPlaces T) (fun x ↦ (star_evalPlaces T x).symm)
    (S.map_splitGram_latticeMiddle (evalPlaces T))

/-- The place datum `F` on the product of the completions at `T` is built on the Gram matrix
`New.Filling.latticeMiddle`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size
`k - (6ϱ + 13)`. It is a large lattice datum for the chosen place structure, its modulus is the
component of `M` at `T`, and the character of the place is `New.Filling.charOnPlaces`. -/
class IsFillingData [P : IntegralPlace (LocProd T)]
    (F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
      (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)) :
    Prop extends P.IsLargeLatticeData F where
  /-- The character of the place is the character of `S` at `T`. -/
  psi_eq : P.ψ = S.charOnPlaces T
  /-- The modulus of `F` is the component of `M` at `T`. -/
  levelUnit_eq : F.levelUnit = S.ideleM.map (evalPlaces T)

/-- A finite adele is integral off T for all sufficiently large finite sets T of finite places. -/
lemma eventually_mem_integralOff (a : 𝔸f E) :
    ∀ᶠ T : Finset (FinPlace E) in Filter.atTop, a ∈ integralOff T := by
  -- It suffices that `T` contain the finitely many places where `a` is not integral.
  have h_fin : {w : FinPlace E | a w ∉ LocInt w}.Finite := a.2
  filter_upwards [eventually_ge_atTop h_fin.toFinset] with T hT
  have h_int (w : FinPlace E) (hw : w ∉ T) : a w ∈ LocInt w :=
    by_contra fun h_not ↦ hw (hT (h_fin.mem_toFinset.2 h_not))
  simpa [integralOff] using h_int

/-- For a finite set `T₀` of nonzero elements of `E` there is a finite set `T` of places, stable
under conjugation, off which the elements of `T₀` are units and the following are integral: the
inverse of the modulus `M`, the lattice basis with its inverse, and the inverse of the natural
number `S.N`. Here `ratIntegralOff T` is the ring of `T`-integers of `E`. -/
theorem exists_places_integralOff (T₀ : Finset Eˣ) :
    ∃ T : Finset (FinPlace E),
      T.StarStable ∧
      (∀ t ∈ T₀, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T) ∧
      Fact (S.ideleM⁻¹.val ∈ integralOff T) ∧
      S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T) ∧
      (S.N : E)⁻¹ ∈ ratIntegralOff T := by
  classical
  -- Every `T` lies in the stable set `T ∪ star T`.
  have h_star : ∃ᶠ T : Finset (FinPlace E) in .atTop, T.StarStable := by
    refine frequently_atTop.2 fun T ↦ ⟨T ∪ T.image star, Finset.subset_union_left, ⟨?_⟩⟩
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem star hw)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      rw [star_star]
      exact Finset.mem_union_left _ hv
  -- The other conditions ask finitely many adeles to be integral off `T`.
  refine (h_star.and_eventually ?_).exists
  simp [mem_intGL, eventually_mem_integralOff, fact_iff, -eventually_atTop, -Sum.forall]

end

variable [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

section

omit [WeilData E]

/-- Let `w_p = weylElem 𝔰.ϱ p` be the Weyl element with `e_a ↦ p_a e*_a` and `e*_a ↦ e_a / p̄_a` on
the `𝔰.ϱ` hyperbolic pairs of the hermitian space of `S`. At an infinite place `v` with chosen
embedding `Φ v`, its rescaled image `ratToInf` is `w_q`, where `q i` is `Φ v (p i)` times the square
`frameScaleSq v i` of the scale of the `i`-th frame vector, read as a unit by `unitOrOne`. -/
lemma ratToInf_weylElem (p : ℕ → Eˣ) (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) := by
  -- Compare entries column by column; each column has one nonzero entry. Conjugating by the scales
  -- `basisScale` multiplies the entries on the pair of floor `a` by `S.frameScaleSq v a` or by its
  -- inverse, and keeps the others.
  ext i j
  rcases j with a | (a | a) | a
  all_goals
    simp [weylElem, weylOn, BesselIndex.level, basisScale, frameScaleSq, unitOrOne, two_mul,
      pow_add, Nat.add_sub_assoc, Nat.Prime.ne_zero]
    split_ifs with hi
    · simp [field, ← Complex.ofReal_pow, hi, Nat.Prime.ne_zero]
    · simp

/-- At an infinite place `v`, the rescaled image of `w_p σ` is `w_q` times the rescaled image of
`σ`, where `q i` is `Φ v (p i)` times the squared scale `frameScaleSq v i`. -/
lemma ratToInf_weylElem_mul {σ : S.G E} {p : ℕ → Eˣ} (v : InfinitePlace E) :
    S.ratToInf (weylElem 𝔰.ϱ p * σ) v =
      weylElem 𝔰.ϱ (fun i : ℕ ↦ unitOrOne (S.frameScaleSq v i * Φ v (p i))) * S.ratToInf σ v := by
  rw [map_mul, Pi.mul_apply, ratToInf_weylElem]

/-- Every element `y` of the unitary group over the completions at `T` is the projection of a finite
adelic element `x` that is integral off `T`. Moreover, `x` lies in the unipotent group
`New.Shape.Form.besselU` if `y` does. It lies in `New.Shape.Form.besselH` if `y` does. -/
theorem exists_isIntegralOff_toPlaces_eq (y : U (S.latticeMiddle (LocProd T)).splitGram) :
    ∃ x : U (S.latticeMiddle (𝔸f E)).splitGram,
      S.toPlaces T x = y ∧ S.IsIntegralOff T x ∧
      (y ∈ besselU → x ∈ besselU) ∧
      (y ∈ besselH → x ∈ besselH) := by
  -- The lift of `y` is `1 + φ (y - 1)`, where `φ` extends each entry by zero.
  let φ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) →ₙ+*
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) :=
    { toFun M := M.map (adeleOfLocal T)
      map_mul' := by simp
      map_zero' := by simp
      map_add' := Matrix.map_add _ (map_add _) }
  have hφ (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) (i j : 𝔰.BesselIndex) :
      φ M i j = adeleOfLocal T (M i j) := rfl
  let f : GL 𝔰.BesselIndex (LocProd T) →* GL 𝔰.BesselIndex (𝔸f E) := unitsMapNonUnital φ
  have hf (g : GL 𝔰.BesselIndex (LocProd T)) (i j : 𝔰.BesselIndex) :
      (f g).val i j = (1 : Matrix _ _ (𝔸f E)) i j +
        adeleOfLocal T (g.val i j - (1 : Matrix _ _ (LocProd T)) i j) := rfl
  have h_unitary : f y ∈ S.GFin := by
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
    have h_left (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) :
        φ (J.map (evalPlaces T) * M) = J * φ M := by
      ext i j : 1
      simp only [hφ, Matrix.mul_apply, _root_.map_sum, Matrix.map_apply,
        adeleOfLocal_evalPlaces_mul]
    have h_right (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) :
        φ (M * J.map (evalPlaces T)) = φ M * J := by
      ext i j : 1
      simp only [hφ, Matrix.mul_apply, _root_.map_sum, Matrix.map_apply, mul_comm (M _ _),
        mul_comm (adeleOfLocal T _), adeleOfLocal_evalPlaces_mul]
    have h_star (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) : φ Mᴴ = (φ M)ᴴ := by
      ext i j : 1
      simp only [hφ, conjTranspose_apply, adeleOfLocal_star]
    -- For `y = 1 + z` the condition on `y` reads `zᴴ J z + zᴴ J + J z = 0`; apply `φ` to it.
    obtain ⟨z, hz⟩ : ∃ z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T), 1 + z = y.val.val :=
      add_left_surjective 1 y.val.val
    have hy : (1 + z)ᴴ * J.map (evalPlaces T) * (1 + z) = J.map (evalPlaces T) := by
      rw [hz, S.map_splitGram_latticeMiddle (evalPlaces T)]
      exact mem_U.1 y.prop
    have h_zero : zᴴ * (J.map (evalPlaces T) * z) + zᴴ * J.map (evalPlaces T) +
        J.map (evalPlaces T) * z = 0 := by
      rw [conjTranspose_add, conjTranspose_one] at hy
      linear_combination (norm := noncomm_ring) hy
    have h_map : (φ z)ᴴ * (J * φ z) + (φ z)ᴴ * J + J * φ z = 0 := by
      rw [← h_star, ← h_left, ← h_right, ← map_mul, ← map_add, ← map_add, h_zero, map_zero]
    have hfy : (f y).val = 1 + φ z := by simp [f, ← hz]
    change (f y).valᴴ * J * (f y).val = J
    rw [hfy, conjTranspose_add, conjTranspose_one]
    linear_combination (norm := noncomm_ring) h_map
  have h_int (g : GL 𝔰.BesselIndex (LocProd T)) : IsIntMatrix (integralOff T) (f g).val :=
    IsIntMatrix.one.add fun _ _ ↦ adeleOfLocal_mem_integralOff T _
  refine ⟨⟨f y, h_unitary⟩, ?_, mem_intGL.2 ⟨h_int y, h_int y⁻¹⟩, ?_⟩
  · ext i j : 3
    change evalPlaces T ((f y).val i j) = y.val.val i j
    simp [hf, Matrix.one_apply]
  · -- Both subgroups ask certain entries to be those of `1`, and `f` keeps this.
    have h_entry (i j : 𝔰.BesselIndex) (h : y.val.val i j = (1 : Matrix _ _ (LocProd T)) i j) :
        (f y).val i j = (1 : Matrix _ _ (𝔸f E)) i j := by
      rw [hf, h, sub_self, map_zero, add_zero]
    exact ⟨fun hy ↦ mem_besselU.2 fun i j h ↦ h_entry i j (mem_besselU.1 hy i j h),
      fun hy ↦ mem_floorGroup.2 fun i j h ↦ h_entry i j (mem_floorGroup.1 hy i j h)⟩

/-- Let `u` be a finite idele with `u⁻¹` integral off `T`. A finite adelic point `x` is integral and
congruent to `1` modulo `u` if and only if it is integral off `T` and its projection to `T` is
integral and congruent to `1` modulo the projection of `u`. -/
theorem mem_unitaryLevel_iff {u : (𝔸f E)ˣ} (hu : u⁻¹.val ∈ integralOff T) :
    x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
  have h_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val.val i j = evalPlaces T (x.val.val i j) := rfl
  have h_inv_entry (i j : 𝔰.BesselIndex) :
      (S.toPlaces T x).val⁻¹.val i j = evalPlaces T (x.val⁻¹.val i j) := rfl
  -- By `mem_Ô_iff` each condition splits into one at `T` and one off `T`.
  have h_split : x ∈ unitaryLevel (Ô E) u (S.latticeMiddle (𝔸f E)).splitGram ↔
      (S.IsIntegralOff T x ∧ IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1))) ∧
      S.toPlaces T x ∈
        unitaryLevel O (u.map (evalPlaces T)) (S.latticeMiddle (LocProd T)).splitGram := by
    simp [unitaryLevel, mem_intGL, IsIntMatrix, mem_Ô_iff T, Units.smul_def, forall_and,
      Matrix.one_apply, Subgroup.copy, h_entry, h_inv_entry, -Sum.forall, -coe_units_inv]
    -- The two sides are now the same conditions on entries, in another order.
    tauto
  -- Off `T` the congruence modulo `u` follows from integrality, as `u⁻¹` is integral there.
  have h_cong (hx : S.IsIntegralOff T x) :
      IsIntMatrix (integralOff T) (u⁻¹.val • (x.val.val - 1)) :=
    (hx.isIntMatrix.sub .one).smul hu
  rw [h_split, and_iff_left_of_imp h_cong]

/-- A finite adelic point `x` lies in the group `K` of integral points if and only if it is integral
off `T` and its projection to `T` is integral. -/
lemma mem_latticeStabilizer_iff :
    x ∈ S.latticeStabilizer ↔
      S.IsIntegralOff T x ∧
      S.toPlaces T x ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram := by
  simp [latticeStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

end

/-! ### The product of the completions at `T` as a finite place -/

/-- Let `i` and `τ` be integral at `T`, with `i² = -1`, `star i = -i` and `τ + star τ = 1`. There is
a Haar measure `ν` on the skew elements, of mass one on the integral ones, such that
`(a, b) ↦ τ i a + b` takes `ν.prod ν` to the volume. -/
lemma exists_isAddHaarMeasure_skewAdjoint {i τ : LocProd T} (hi : i ∈ O) (hτ : τ ∈ O)
    (h_sq : -i * i = 1) (h_skew : star i = -i) (h_tr : τ + star τ = 1) :
    ∃ ν : Measure (skewAdjoint (LocProd T)),
      ν.IsAddHaarMeasure ∧
      ν {b : skewAdjoint (LocProd T) | b.val ∈ O} = 1 ∧
      MeasurePreserving
        (fun p : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) ↦ τ * i * p.1.val + p.2.val)
        (ν.prod ν) := by
  -- The map `π` is onto and `π ⁻¹' O = B ×ˢ B`, for `B` the set of integral skew elements. So it
  -- takes `ν.prod ν` to the Haar measure that gives `O` mass one.
  let B : Set (skewAdjoint (LocProd T)) := {b : skewAdjoint (LocProd T) | b.val ∈ O}
  let ν : Measure (skewAdjoint (LocProd T)) :=
    addHaarMeasure ⟨⟨B, isCompact_O.preimage_val isClosed_skewAdjoint⟩, 0,
      isOpen_O.preimage_val.interior_eq.ge (by simp)⟩
  have hν : ν B = 1 := addHaarMeasure_self
  let π : skewAdjoint (LocProd T) × skewAdjoint (LocProd T) →+ LocProd T :=
    .mk' (fun p ↦ τ * i * p.1.val + p.2.val) fun p q ↦ by simp [mul_add, add_add_add_comm]
  have h_lift : HasAddStableLifts π univ := by
    refine fun x ↦ ⟨(skewPart (-i * x), skewPart (star τ * x)), ?_, by simp⟩
    change τ * i * (-i * x - star (-i * x)) + (star τ * x - star (star τ * x)) = x
    simp only [star_mul', star_neg, star_star, h_skew]
    linear_combination τ * (x + star x) * h_sq + x * h_tr
  have h_pre : π ⁻¹' (O : Subring (LocProd T)) = B ×ˢ B := by
    ext ⟨a, b⟩
    let x : LocProd T := τ * i * a + b
    change x ∈ O ↔ a.val ∈ O ∧ b.val ∈ O
    refine ⟨fun hx ↦ ?_, fun ⟨ha, hb⟩ ↦ add_mem (mul_mem (mul_mem hτ hi) ha) hb⟩
    -- The trace of `x = π (a, b)` gives back `a`, so `x ∈ O` forces `a ∈ O`, then `b ∈ O`.
    have h_trace : a = -i * (x + star x) := by
      simp only [x, star_add, star_mul', h_skew, skewAdjoint.star_val_eq]
      linear_combination -(τ + star τ) * a.val * h_sq - a.val * h_tr
    have ha : a.val ∈ O :=
      mem_of_eq_of_mem h_trace (mul_mem (neg_mem hi) (add_mem hx (IsStarStable.star_mem hx)))
    exact ⟨ha, (add_mem_cancel_left (mul_mem (mul_mem hτ hi) ha)).1 hx⟩
  have h_map : (ν.prod ν).map π = volume := by
    have h_prod : (ν.prod ν) (B ×ˢ B ∩ univ) = 1 := by
      rw [Set.inter_univ, Measure.prod_prod B B, hν, one_mul]
    have h_eq := measure_smul_map_restrict_eq_smul_neg
      (ν.prod ν) volume (by measurability) .univ h_lift isCompact_O.measurableSet
    simp only [h_pre] at h_eq
    rw [h_prod] at h_eq
    simpa [SemilocalField.volume_O] using h_eq
  exact ⟨ν, inferInstance, hν, by fun_prop, h_map⟩

/-- If the integers at `T` are self-dual for the character `ψ`, then there is a kernel `G` for
Plancherel's inequality. It is continuous, integrable and nonnegative, with `G 0 = 1`, and its
transform has mass at most one. -/
lemma exists_plancherel_kernel {ψ : AddChar (LocProd T) ℂ}
    (h_dual : ∀ a : LocProd T, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) :
    ∃ G : LocProd T → ℝ,
      Continuous G ∧ Integrable G ∧ 0 ≤ G ∧ G 0 = 1 ∧
      ∫⁻ z : LocProd T, ‖∫ v : LocProd T, G v * ψ (star v * z)‖ₑ ≤ 1 := by
  classical
  let G : LocProd T → ℝ := (O : Subring (LocProd T)).carrier.indicator 1
  -- Orthogonality of characters and self-duality: `G` is its own transform.
  have h_transform (z : LocProd T) : ∫ v : LocProd T, G v * ψ (star v * z) = G z := by
    have h_star : (∀ v ∈ O, ψ (star v * z) = 1) ↔ z ∈ O :=
      ⟨fun h ↦ (h_dual z).1 fun r hr ↦ by simpa using h _ (IsStarStable.star_mem hr),
        fun h v hv ↦ (h_dual z).2 h _ (IsStarStable.star_mem hv)⟩
    calc
      _ = ∫ v in (O : Subring (LocProd T)), ψ (star v * z) := by
        simp [G, ← integral_indicator isCompact_O.measurableSet, indicator_apply,
          apply_ite Complex.ofReal]
      _ = if ∀ v ∈ O, ψ (star v * z) = 1 then 1 else 0 := by
        simpa [real_def, volume_O] using setIntegral_char (ν := volume) (M := O.toAddSubgroup)
          isOpen_O (χ := fun v ↦ ψ (star v * z)) (by simp [add_mul, AddChar.map_add_eq_mul])
      _ = G z := by simp [G, h_star, indicator_apply, apply_ite Complex.ofReal]
  refine ⟨G, IsClopen.continuous_indicator ⟨isCompact_O.isClosed, isOpen_O⟩ continuous_one, ?_,
    fun _ ↦ indicator_nonneg (by simp) _, by simp [G], ?_⟩
  · simp [G, integrable_indicator_iff, isCompact_O.measurableSet, Pi.one_def, volume_O]
  · calc
      _ = ∫⁻ z : LocProd T, (O : Subring (LocProd T)).carrier.indicator 1 z := by
        simp_rw [h_transform]
        simp [G, indicator_apply, apply_ite eNorm, apply_ite Complex.ofReal]
      _ ≤ 1 := (lintegral_indicator_one_le _).trans_eq volume_O

section

omit [WeilData E] [T.StarStable]

/-- The integers at `T` are self-dual for the character `charOnPlaces`: `a` is integral if and only
if the character is trivial on the integral multiples of `a`. -/
lemma forall_charOnPlaces_mul_eq_one_iff (a : LocProd T) :
    (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O :=
  -- Extension by zero reduces this to the self-duality of `Ô E`.
  calc
    _ ↔ ∀ r : Ô E, S.selfDualChar (r * adeleOfLocal T a) = 1 := by
      simp [locProd_O_eq_map_evalPlaces, charOnPlaces, adeleOfLocal_evalPlaces_mul, -map_mul]
    _ ↔ adeleOfLocal T a ∈ Ô E := S.forall_selfDualChar_mul_eq_one_iff _
    _ ↔ a ∈ O := by simp [mem_Ô_iff T]

open Valued in
/-- The product over the places `w` of `T` of the functions `1 + √(‖x w‖⁻¹ - 1)` is locally
integrable. -/
lemma locallyIntegrable_prod_one_add_sqrt :
    LocallyIntegrable fun x : LocProd T ↦ ∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) := fun x ↦ by
  have h_loc (w : T) :
      ∃ C ∈ nhds (x w), IntegrableOn (fun y : LocField w.val ↦ 1 + √(‖y‖⁻¹ - 1)) C :=
    locallyIntegrable_one_add_sqrt_inv_norm_sub_one w.val (x w)
  choose C hC hC_int using h_loc
  exact ⟨Set.univ.pi C, set_pi_mem_nhds finite_univ fun w _ ↦ hC w,
    (Integrable.fintype_prod_dep hC_int).mono_measure (restrict_pi_pi _ C).le⟩

open Valued in
/-- Let `x` lie in the product `LocProd T` of the completions of `E` at the places `w` of `T`. The
generalized index of `x`, the inverse of `∏ w, ‖x w‖`, is at most the square of the product over
`w ∈ T` of the numbers `1 + √(‖x w‖⁻¹ - 1)`. -/
lemma ofReal_genIndex_le_enorm_prod_sq (x : LocProd T) :
    ENNReal.ofReal (genIndex x) ≤ ‖∏ w : T, (1 + √(‖x w‖⁻¹ - 1))‖ₑ ^ 2 := by
  have h_real (r : ℝ) : r ≤ (1 + √(r - 1)) ^ 2 := by grind [Real.sqrt_nonneg]
  calc
    _ = ENNReal.ofReal (∏ w : T, ‖x w‖⁻¹) := by
      rw [genIndex_eq_inv_prod_norm, Finset.prod_inv_distrib]
    _ ≤ ENNReal.ofReal (∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) ^ 2) := by
      gcongr with w
      exact h_real _
    _ ≤ ‖∏ w : T, (1 + √(‖x w‖⁻¹ - 1)) ^ 2‖ₑ := Real.ofReal_le_eNorm _
    _ = _ := by rw [Finset.prod_pow, eNorm_pow]

end

variable (S T) in
open Valued Finset in
/-- The product of the completions of `E` at `T` carries the structure of a finite place whose
additive character is `S.charOnPlaces T`. This is `x ↦ ψ_f(-x / ϖ)` read at `T` through extension by
zero, where `ψ_f = ψf E` is the standard character of the finite adeles and `ϖ = S.deltaE` is the
generator of the different of `E` in the data `S`. -/
theorem exists_integralPlace : ∃ P : IntegralPlace (LocProd T), P.ψ = S.charOnPlaces T := by
  obtain ⟨i, hi, τ, hτ, h_sq, h_skew, h_tr⟩ :
      ∃ i ∈ O, ∃ τ ∈ O, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1 :=
    IsAdelic.exists_skew_unit (A := LocProd T)
  obtain ⟨ν, _, hν, h_split⟩ := exists_isAddHaarMeasure_skewAdjoint hi hτ h_sq h_skew h_tr
  let : TraceOne (LocProd T) := TraceOne.mk τ h_tr
  have h_dual (a : LocProd T) : (∀ r ∈ O, S.charOnPlaces T (r * a) = 1) ↔ a ∈ O :=
    forall_charOnPlaces_mul_eq_one_iff a
  -- The modulus is the inverse of the index, that is `∏ w, ‖x w‖` for a unit `x`.
  let modulus : LocProd T →* ℝ≥0∞ :=
    { toFun x := (ENNReal.ofReal (genIndex x))⁻¹
      map_one' := by simp
      map_mul' x y := by
        rw [map_mul]
        simp [ENNReal.mul_inv, genIndex_eq_inv_prod_norm, prod_nonneg] }
  have h_det (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n (LocProd T))
      (hM : IsUnit M.det) :
      volume.map (M *ᵥ ·) = (modulus M.det)⁻¹ • volume := by
    refine (map_smul_eq_inv_distribHaarChar_smul (GeneralLinearGroup.mk'' M hM)).trans ?_
    simp [modulus, inv_distribHaarChar_GL_eq_genIndex_det isOpen_O isCompact_O
      SemilocalField.isValuationPair]
  -- A locally integrable majorant of `modulus⁻¹ᐟ²`, as a product over the places.
  have h_le (u : (LocProd T)ˣ) : (modulus u)⁻¹ ≤ ‖∏ w : T, (1 + √(‖u.val w‖⁻¹ - 1))‖ₑ ^ 2 :=
    (inv_inv _).trans_le (ofReal_genIndex_le_enorm_prod_sq u.val)
  let P₀ : Floors.Place (LocProd T) :=
    { skewUnit := .mkOfMulEqOne _ _ h_sq
      skewMeasure := ν
      modulus := modulus
      ψ := S.charOnPlaces T
      kernelBound := 1
      continuous_psi := continuous_ψf.subtype_val.comp ((continuous_adeleOfLocal T).const_mul _)
      measurable_modulus := by
        simp [modulus, genIndex_eq_inv_prod_norm]
        fun_prop
      star_skewUnit := by simp [h_skew]
      measurePreserving_split := h_split
      modulus_star_and_neg := by
        simp [modulus]
        simp [genIndex_eq_inv_prod_norm]
      map_mulVec_volume := h_det
      ae_isUnit := by simpa [Pi.isUnit_iff, -Subtype.forall] using! fun w ↦ ae_eval_ne _ w 0
      exists_locallyIntegrable_bound := ⟨_, locallyIntegrable_prod_one_add_sqrt, h_le⟩
      norm_psi := by simp [charOnPlaces]
      exists_plancherel_kernel := exists_plancherel_kernel h_dual }
  exact ⟨{
      toPlace := P₀
      element_mem := hτ
      skewUnit_mem := neg_mem hi
      skewUnit_inv_mem := hi
      kernelBound_eq_one := rfl
      skewMeasure_setOf_mem := hν
      self_dual := h_dual
      modulus_eq_inv_genIndex := fun _ ↦ rfl }, rfl⟩

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
variable (S T) in
/-- Let `(S.latticeMiddle (LocProd T)).G` be the unitary group, over the product of the completions
at `T`, of `ϱ` hyperbolic planes plus the space `X₀ ⊕ E z` with its Gram matrix `S.latticeMiddle` in
the lattice basis. This group is unimodular: the inverse of a left Haar measure is left invariant.
Here `P` is any structure of a finite place on that product; its character plays no part. -/
theorem isMulLeftInvariant_haar_inv [P : IntegralPlace (LocProd T)] :
    (haar (G := (S.latticeMiddle (LocProd T)).G)).inv.IsMulLeftInvariant := by
  -- An orthonormal basis `k` over `Ô E` identifies the adelic group with `Gf E _`, whose measure is
  -- bi-invariant; push this measure forward from the points integral off `T`
  -- (`isMulLeftInvariant_measure_smul_inv`).
  obtain ⟨k, hk, hkJ⟩ :
      ∃ k ∈ intGL 𝔰.BesselIndex (Ô E), k.valᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k.val = 1 :=
    exists_orthonormal_Ô (E := E) S.isUnimodular_latticeMiddle.splitGram
  let c : Gf E 𝔰.BesselIndex ≃* S.GFin := U.conj k hkJ
  have hc : Continuous c := .subtype_mk (by fun_prop) _
  have h_pr : Continuous (S.toPlaces T) := U.continuous_map
  let π : Gf E 𝔰.BesselIndex →* (S.latticeMiddle (LocProd T)).G := (S.toPlaces T).comp c.toMonoidHom
  let X : Set (Gf E 𝔰.BesselIndex) := {g | S.IsIntegralOff T (c g)}
  have hX : IsOpen X := (isOpen_intGL (isOpen_integralOff T)).preimage_val.preimage hc
  -- Each point at `T` has a lift that is integral off `T`.
  have h_lift : HasStableLifts π X := by
    intro y
    obtain ⟨x, hx, hx_off, -⟩ := exists_isIntegralOff_toPlaces_eq y
    refine ⟨c.symm x, ?_⟩
    simp [X, π, IsIntegralOff, mul_mem_cancel_left, mul_mem_cancel_right, hx, hx_off]
  -- Integral at `T` and off `T` means integral, and `k` normalizes the integral points.
  have h_int : π ⁻¹' unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram ∩ X =
      stdLevel E 𝔰.BesselIndex := by
    ext g
    -- Spell out the membership of the preimage and of `X`, then use `mem_latticeStabilizer_iff`.
    have h_mem : c g ∈ S.latticeStabilizer ↔
        S.IsIntegralOff T (c g) ∧
          S.toPlaces T (c g) ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram :=
      mem_latticeStabilizer_iff
    change S.toPlaces T (c g) ∈ unitaryLevel O 1 (S.latticeMiddle (LocProd T)).splitGram ∧
        S.IsIntegralOff T (c g) ↔ g ∈ stdLevel E 𝔰.BesselIndex
    rw [and_comm, ← h_mem]
    -- The matrix `k` normalizes the integral points, so conjugating by `k` preserves them.
    have h_norm : ∀ n : GL 𝔰.BesselIndex (𝔸f E),
        n ∈ (intGL 𝔰.BesselIndex (Ô E) : Set (GL 𝔰.BesselIndex (𝔸f E))) ↔
          k * n * k⁻¹ ∈ (intGL 𝔰.BesselIndex (Ô E) : Set (GL 𝔰.BesselIndex (𝔸f E))) :=
      Subgroup.le_normalizer hk
    have h_norm_inv : ∀ n : GL 𝔰.BesselIndex (𝔸f E),
        n ∈ (intGL 𝔰.BesselIndex (Ô E) : Set (GL 𝔰.BesselIndex (𝔸f E))) ↔
          k⁻¹ * n * k⁻¹⁻¹ ∈ (intGL 𝔰.BesselIndex (Ô E) : Set (GL 𝔰.BesselIndex (𝔸f E))) :=
      Subgroup.le_normalizer (inv_mem hk)
    constructor
    · intro hg
      have hg' : k * (g : GL 𝔰.BesselIndex (𝔸f E)) * k⁻¹ ∈ intGL 𝔰.BesselIndex (Ô E) :=
        Subgroup.mem_subgroupOf.mp hg
      refine Subgroup.mem_subgroupOf.mpr ?_
      simpa [mul_assoc] using
        (h_norm_inv (k * (g : GL 𝔰.BesselIndex (𝔸f E)) * k⁻¹)).mp hg'
    · intro hg
      refine Subgroup.mem_subgroupOf.mpr ?_
      exact (h_norm (g : GL 𝔰.BesselIndex (𝔸f E))).mp (Subgroup.mem_subgroupOf.mp hg)
  -- The measure `volume (stdLevel E _) • haar.inv` is left invariant, and `stdLevel E _` has volume
  -- one.
  have h_inv :
      (volume (stdLevel E 𝔰.BesselIndex : Set (Gf E 𝔰.BesselIndex)) •
        (haar (G := (S.latticeMiddle (LocProd T)).G)).inv).IsMulLeftInvariant := by
    rw [← h_int]
    exact isMulLeftInvariant_measure_smul_inv volume haar (h_pr.comp hc).measurable
      hX.measurableSet h_lift P.measurableSet_unitaryLevel
  simpa using h_inv

section

omit [WeilData E]

/-- The image in the finite adeles `𝔸f E` of `-ϖ⁻¹`, where `ϖ = S.deltaE`, is skew: its conjugate
under `star` is its negative. -/
lemma star_neg_inv_deltaE :
    star ((-S.deltaE.val⁻¹ : E) : 𝔸f E) = -((-S.deltaE.val⁻¹ : E) : 𝔸f E) := by
  simp [← coe_star_ringOfIntegers, S.star_deltaE]

omit [T.StarStable] in
/-- The character `S.charOnPlaces T` at `x` is `ψf E`, the standard character of the finite adeles,
at `-ϖ⁻¹` times `adeleOfLocal T x`, the extension of `x` by zero. Here `ϖ = S.deltaE`. -/
lemma charOnPlaces_apply_eq_ψf (x : LocProd T) :
    S.charOnPlaces T x = (ψf E ((-S.deltaE.val⁻¹ : E) * adeleOfLocal T x) : ℂ) := rfl

/-- The character `S.charOnPlaces T` is trivial on the traces `x + star x` for `x` in `LocProd T`.
This is because it reads a fixed character of the finite adeles through multiplication by the skew
element -ϖ⁻¹. -/
lemma charOnPlaces_add_star (x : LocProd T) : S.charOnPlaces T (x + star x) = 1 := by
  -- ϖ is skew and `ψf` takes the same value at conjugate adeles.
  have h_neg : ψf E ((-S.deltaE.val⁻¹ : E) * star (adeleOfLocal T x)) =
      ψf E (-((-S.deltaE.val⁻¹ : E) * adeleOfLocal T x)) := by
    rw [← ψf_star, star_mul', star_star, star_neg_inv_deltaE, neg_mul]
  rw [charOnPlaces_apply_eq_ψf, map_add, adeleOfLocal_star, mul_add, AddChar.map_add_eq_mul, h_neg,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one]

end

variable (T) in
open Valued Finset in
/-- Let `ϱ = 𝔰.ϱ` be the number of hyperbolic planes, `k = 𝔰.k` the dimension of the definite
summand `X₀`, and `S.latticeMiddle` the Gram matrix of `X₀ ⊕ E z` in the lattice basis. The product
of the completions at a conjugation-stable finite set `T` is a finite place `P` with a place datum
`F`, with 3ϱ + 6 further hyperbolic pairs and an orthonormal part of size `k - (6ϱ + 13)`, that
satisfies `New.Filling.IsFillingData`. -/
theorem exists_isFillingData :
    ∃ _ : IntegralPlace (LocProd T),
      ∃ F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
      S.IsFillingData T F := by
  obtain ⟨P, hψ⟩ := S.exists_integralPlace T
  -- The lower bound on `𝔰.k` makes the subtraction of natural numbers exact.
  have h_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
  have h_card : 𝔰.k =
      Fintype.card (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) + 2 * (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5) + 1 := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨F, hF, hg⟩ :
      ∃ F : PlaceData _ (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5),
        P.IsLatticeData F ∧ F.levelUnit = S.ideleM.map (evalPlaces T) :=
    P.exists_isLatticeData (by simp) (by simp [ideleM_val, -Nat.cast_mul]) h_card
  -- The zeta value at `T` is at most the global one.
  have h_zeta : idealZeta P.integers (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 4) ^ 𝔰.n ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) := by
    grw [idealZeta_locProd_le, idealZeta_intAdeles_pow_le _ S.mul_finrank_le_pow]
  have : P.IsLargeLatticeData F := by
    refine ⟨hF, ⟨h_zeta, ?_⟩, hψ ▸ charOnPlaces_add_star, haar.inv, ?_, inferInstance⟩
    · simp
      lia
    · exact { toIsMulLeftInvariant := S.isMulLeftInvariant_haar_inv T }
  exact ⟨P, F, { psi_eq := hψ, levelUnit_eq := hg }⟩

end New.Filling

end GrhPort2

-- New.Spanning.Frames.FixedLines
section GrhPort3

/-!
# Groups that fix given vectors at chosen places have a small mass integral

Let `S` be an admissible filling with base `b = S.b`, and `T` a finite set of finite places of `E`
stable under conjugation. The product `LocProd T` of the completions at `T` is read as one ring,
with integers `R` (`New.Floors.IntegralPlace`), and `F` is a filling datum on it, of modulus
`g = F.levelUnit`. An `F.IntermediateGroup` is a group `Z` with `K(g) ≤ Z ≤ K`, for the integral
unitary group `K` and its congruence subgroup `K(g)` (both `New.unitaryLevel`). `F.groupMeasure` is
a Haar measure on the unitary group, and `F.massIntegral Z` is the mass integral, the number ∫ |∫_Z
χ_g(y x y⁻¹) dy|² dx, where χ_g is `New.Floors.IntegralPlace.extendedBesselChar g`.

* `New.Filling.volume_integers_diff_intUnits_le`: at the chosen places and their conjugates
  (`New.Filling.chosenPlacesAndConj`), few integers are not units.
* `New.Filling.IsFillingData.exists_intermediateGroup_one_place`: for one place `w`, some group `Z`
  contains the elements that fix the given vectors, and `F.massIntegral Z / F.groupMeasure Z` is
  smaller than `F.massIntegral K / F.groupMeasure K` by at least the factor `b ^ (6 * 𝔰.k)` (for no
  place, the factor is `1`). Here `𝔰.k` is the rank of the block `X₀` of the shape `𝔰`. The proof
  takes the stabiliser of the vector at `w`, which has large index in `K`.
* `New.Filling.IsFillingData.exists_intermediateGroup_places`: for several places, take the product;
  the factors multiply. The places of `T` are cut into the fibres `New.Filling.placeFiber` of a map
  `blk`; `New.Filling.evalFiber` and `New.Filling.toFibers` restrict elements of `LocProd T` and
  unitary matrices to the fibres.

Notions from other files:
* `New.Filling`: `S.levelPrime 0` and `S.levelPrime 1` are the level primes `p₀` and `p₁`,
  `S.chosenPlaces i` is the finite set of chosen places of norm `pᵢ`, and `S.ideleM` is the level
  `M = p₀ p₁` as a finite idele.
* `New.Filling.IsFillingData`: `F` is a large lattice datum on `LocProd T` whose modulus is the
  component of `M` at `T` and whose character is `S.charOnPlaces T`.
* `New.Filling.latticeStabilizer`: the integral elements of the finite adelic unitary group;
  `S.reduction` reduces them modulo the chosen places, `S.toPlaces T` takes components at `T`.
* `New.Filling.vectorFixer`: for a chosen place `w` and `d = (ε, v)`, the elements of `S.ResidueGL`
  (the product of the general linear groups over the residue fields) that fix the vector of the span
  of the frame with coordinates `v ≠ 0`, modulo `w` if `ε` is false and modulo its conjugate if `ε`
  is true; `S.fixer Sg d` is the intersection of these groups over `w ∈ Sg`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open NumberField Matrix Finset Fintype MeasureTheory Valued Floors ENNReal Subgroup Pi
  IntegralPlace

section OnePlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-! ### Few integers are not units -/

open scoped Classical in
/-- The chosen places of the filling `S`, above both level primes, and their conjugates. -/
noncomputable def chosenPlacesAndConj (S : Filling E 𝔰) : Finset (FinPlace E) :=
  univ.biUnion fun p : Σ i : Fin 2, S.chosenPlaces i ↦
    {(p.2 : FinPlace E), star (p.2 : FinPlace E)}

theorem mem_chosenPlacesAndConj {S : Filling E 𝔰} {w : FinPlace E} :
    w ∈ S.chosenPlacesAndConj ↔
      ∃ (i : Fin 2) (s : FinPlace E), s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) := by
  simp [chosenPlacesAndConj]

/-- Let `S` be a filling over `E` (the data of the filling theorem), whose chosen places
`S.chosenPlaces` lie above its two level primes. Suppose every place of `T` is a chosen place of `S`
or the conjugate of one. Then for each `w ∈ T` the residue field order `w.q` is at least
`S.b ^ 10`. -/
theorem b_pow_ten_le_q {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) {w : FinPlace E} (hw : w ∈ T) :
    S.b ^ 10 ≤ w.q := by
  obtain ⟨i, s, hs, hws⟩ : ∃ (i : Fin 2) (s : FinPlace E),
      s ∈ S.chosenPlaces i ∧ (w = s ∨ w = star s) :=
    mem_chosenPlacesAndConj.1 (hT hw)
  have h_conj : w.q = s.q := by
    obtain rfl | rfl := hws
    · rfl
    · exact q_star s
  rw [h_conj, S.chosenPlaces_q i s hs]
  exact S.le_levelPrime i

/-- If every place of `T` is a chosen place of the filling `S` or the conjugate of one, then `T` has
at most `S.b` elements. -/
theorem card_le_b_of_subset_chosenPlacesAndConj {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    (hT : T ⊆ S.chosenPlacesAndConj) :
    (#T : ℝ) ≤ S.b := by
  classical
  have h_chosen : card (Σ i : Fin 2, S.chosenPlaces i) = 2 * numInfPlaces E := by
    simp [S.card_chosenPlaces]
  have h_pairs : #T ≤ 2 * numInfPlaces E * 2 := by
    grw [hT, chosenPlacesAndConj, card_biUnion_le_card_mul _ _ 2 fun _ _ ↦ card_le_two, card_univ,
      h_chosen]
  have h_real : (#T : ℝ) ≤ 2 * numInfPlaces E * 2 := mod_cast h_pairs
  linarith [S.numInfPlaces_le_div, S.one_le_b]

/-- Let `S` be an admissible filling with base `b = S.b`, let every place of `T` be a chosen place
of `S` or the conjugate of one, and let `P.integers` be the ring of integers of the product
`LocProd T` of the completions at `T`, with units `P.intUnits`. Then (a) `2 ≤ b ^ 9`, and (b) the
integers that are not units have volume at most `(b ^ 9)⁻¹`. -/
theorem volume_integers_diff_intUnits_le [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
    {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
    (hT : T ⊆ S.chosenPlacesAndConj) :
    2 ≤ ENNReal.ofReal (S.b ^ 9) ∧
    volume (P.integers \ P.intUnits : Set (LocProd T)) ≤ (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
  -- Almost every element of `LocProd T` is a unit (`P.ae_isUnit`), and an integer that is a unit of
  -- `LocProd T` but not of `P.integers` is divisible by the uniformiser `c w` at some `w`. Each
  -- such set of multiples has volume `1 / q ≤ b⁻¹⁰`, and `T` has at most `4 * numInfPlaces E ≤ b`
  -- places.
  classical
  let c (w : T) : (LocProd T)ˣ :=
    MulEquiv.piUnits.symm (mulSingle w (uniformizer (w : FinPlace E)))
  have hb : 1000 ≤ S.b := S.thousand_le_b
  constructor
  · grw [← hb]
    bound
  have h_sub : (P.integers \ P.intUnits : Set (LocProd T)) ≤ᵐ[volume]
      ⋃ w : T, {x : LocProd T | (c w)⁻¹.val * x ∈ integers} := by
    filter_upwards [P.ae_isUnit]
    rintro _ ⟨y, rfl⟩ ⟨hy_int, hy_nonunit⟩
    -- Some component of `y` lies in the maximal ideal, or `y⁻¹` would be integral.
    obtain ⟨j, hj⟩ : ∃ j : T, v (y.val j) < 1 := by
      by_contra! h_one_le
      refine hy_nonunit ⟨hy_int, y, mem_O_locProd.2 fun j ↦ ?_, rfl⟩
      have h_inv : y⁻¹.val j = (y.val j)⁻¹ := by simp
      rw [h_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ (h_one_le j)
    refine Set.mem_iUnion.2 ⟨j, mem_O_locProd.2 fun i ↦ ?_⟩
    obtain rfl | hij : i = j ∨ i ≠ j := eq_or_ne i j
    · have h_comp : ((c i)⁻¹.val * y.val) i = (uniformizer (i : FinPlace E)).val⁻¹ * y.val i := by
        simp [c]
      rw [h_comp]
      exact v_uniformizer_inv_mul_le_one_iff.2 hj
    · have h_comp : ((c j)⁻¹.val * y.val) i = y.val i := by simp [c, hij]
      rw [h_comp]
      exact mem_O_locProd.1 hy_int i
  have h_vol (w : T) :
      volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} ≤ ENNReal.ofReal (S.b ^ 10)⁻¹ := by
    have h_q : S.b ^ 10 ≤ (w : FinPlace E).q := b_pow_ten_le_q hT w.prop
    have h_eq : volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} =
        ENNReal.ofReal ((w : FinPlace E).q : ℝ)⁻¹ := by
      rw [volume_setOf_mul_mem, modulus_eq_inv_genIndex, genIndex_eq_inv_prod_norm,
        Fintype.prod_eq_single w]
      · simp [c, norm_locField_eq_q_zpow]
      · intro i hi
        simp [c, hi]
    rw [h_eq]
    gcongr
  have h_card : (#T : ℝ) ≤ S.b := card_le_b_of_subset_chosenPlacesAndConj hT
  calc volume (P.integers \ P.intUnits : Set (LocProd T))
    _ ≤ ∑ w : T, volume {x : LocProd T | (c w)⁻¹.val * x ∈ integers} :=
      (measure_mono_ae h_sub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : T, ENNReal.ofReal (S.b ^ 10)⁻¹ := sum_le_sum fun w _ ↦ h_vol w
    _ = ENNReal.ofReal (#T * (S.b ^ 10)⁻¹) := by
      rw [sum_const, card_univ, card_coe, ← ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (S.b * (S.b ^ 10)⁻¹) := by gcongr
    _ = (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
      rw [← ofReal_inv_of_pos (by positivity)]
      congr 1
      field_simp

/-! ### One place -/

/-- If `2 ≤ B` and `B ^ (t + 1) * z ≤ k` in `ℝ≥0∞`, then `(z + B⁻¹ ^ (t + 1) * k) * B ^ t ≤ k`. -/
theorem add_inv_pow_mul_mul_pow_le {B z k : ℝ≥0∞} {t : ℕ} (hB : 2 ≤ B) (hz : B ^ (t + 1) * z ≤ k) :
    (z + B⁻¹ ^ (t + 1) * k) * B ^ t ≤ k := by
  -- Both terms times `B ^ (t + 1)` are at most `k`; the spare factor `B ≥ 2` pays for the sum.
  rw [← ENNReal.mul_le_mul_iff_left two_ne_zero ofNat_ne_top]
  calc (z + B⁻¹ ^ (t + 1) * k) * B ^ t * 2
    _ ≤ (z + B⁻¹ ^ (t + 1) * k) * B ^ t * B := by gcongr
    _ = B ^ (t + 1) * z + (B⁻¹ * B) ^ (t + 1) * k := by ring
    _ ≤ k * 2 := by grw [hz, ENNReal.inv_mul_le_one, one_pow, one_mul, mul_two]

/-- Let `S` be a filling of shape `𝔰` over `E` (the data of the filling theorem, with `𝔰.ϱ`
hyperbolic planes, a definite space X₀ and a vector z). Let `T` be a finite set of places stable
under conjugation, and `P.integers` the ring of integers of the product `LocProd T` of the
completions at `T`. The form `(S.latticeMiddle A).splitGram` over a ring `A` consists of `𝔰.ϱ`
hyperbolic planes and the Gram matrix `S.latticeMiddle A` of X₀ ⊕ Ez in the lattice basis. Taking
components at `T` (`S.toPlaces T`) maps the integral elements `S.latticeStabilizer` of the finite
adelic unitary group of `S` onto `unitaryLevel P.integers 1`. -/
theorem range_toPlaces_latticeStabilizer [WeilData E] {S : Filling E 𝔰} {T : Finset (FinPlace E)}
    [fT : T.StarStable] [P : IntegralPlace (LocProd T)] :
    ((S.toPlaces T).comp S.latticeStabilizer.subtype).range =
      unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨-, hk_int⟩ : S.IsIntegralOff T k ∧
        S.toPlaces T k ∈ unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram :=
      S.mem_latticeStabilizer_iff.1 k.prop
    exact hk_int
  · intro hy
    obtain ⟨x, rfl, hx_off, -⟩ := exists_isIntegralOff_toPlaces_eq y
    have hx_int : x ∈ S.latticeStabilizer := S.mem_latticeStabilizer_iff.2 ⟨hx_off, hy⟩
    exact ⟨⟨x, hx_int⟩, rfl⟩

section Reduction

variable {S : Filling E 𝔰}

/-- The level `M = S.ideleM`, the product of the two level primes as a finite idele, lies in the
maximal ideal at every chosen place `w`. -/
theorem v_ideleM_lt_one {i : Fin 2} (w : S.chosenPlaces i) : v (S.ideleM.val w) < 1 := by
  obtain ⟨h_zero, -⟩ : New.reduceAt w (S.M : Ô E) = 0 ∧ New.reduceAt w (star (S.M : Ô E)) = 0 :=
    (S.M_dvd_iff S.M).1 dvd_rfl ⟨i, w⟩
  rw [reduceAt_eq_zero, SubringClass.coe_natCast] at h_zero
  rwa [ideleM_val]

/-- Let `w` be a chosen place and `r` an integral finite adele. If `M⁻¹ r` is integral at `w`, for
the level `M = S.ideleM`, then `r` vanishes modulo `w`. -/
theorem reduceAt_eq_zero_of_inv_ideleM_smul {i : Fin 2} (w : S.chosenPlaces i) {r : Ô E}
    (hr : v ((S.ideleM⁻¹ • (r : 𝔸f E)) w) ≤ 1) :
    New.reduceAt w r = 0 := by
  have h_adele : (r : 𝔸f E) = S.ideleM.val * S.ideleM⁻¹ • (r : 𝔸f E) := by simp [Units.smul_def]
  have h_factor : (r : 𝔸f E) w = S.ideleM.val w * (S.ideleM⁻¹ • (r : 𝔸f E)) w := by
    simpa only [map_mul, evalAt_apply] using congrArg (evalAt (w : FinPlace E)) h_adele
  rw [reduceAt_eq_zero, h_factor, map_mul]
  exact (mul_le_of_le_one_right' hr).trans_lt (v_ideleM_lt_one w)

/-- If the inverse of the level `M = S.ideleM` is integral at all places outside `T₀`, then `T₀`
contains every chosen place. -/
theorem mem_of_inv_ideleM_mem_integralOff {T₀ : Finset (FinPlace E)}
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T₀) {i : Fin 2} (w : S.chosenPlaces i) :
    (w : FinPlace E) ∈ T₀ := by
  -- Otherwise `M⁻¹` is integral at `w`, and `1` vanishes modulo `w`.
  by_contra hw
  have h_int : v ((S.ideleM⁻¹ • ((1 : Ô E) : 𝔸f E)) w) ≤ 1 := by
    simpa [Units.smul_def] using (mem_integralOff T₀).1 hT w hw
  have h_zero : New.reduceAt w (1 : Ô E) = 0 := reduceAt_eq_zero_of_inv_ideleM_smul w h_int
  simp at h_zero

/-- Let `F` be a filling datum at `T`: a large lattice datum on the product of the completions at
`T` whose modulus `g` is the component of the level `S.ideleM = p₀ p₁`. Let `w ∈ T` be a chosen
place. An integral element `k` of the adelic unitary group whose component at `T` lies in the
congruence subgroup `K(g) = F.congruenceSubgroup` has reduction `S.reduction k i w = 1` modulo
`w`. -/
theorem IsFillingData.reduction_eq_one {T : Finset (FinPlace E)} [fT : T.StarStable]
    [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (h : S.IsFillingData T F) {i : Fin 2}
    {w : S.chosenPlaces i} (hw : (w : FinPlace E) ∈ T) {k : S.latticeStabilizer}
    (hk : S.toPlaces T k ∈ F.congruenceSubgroup) :
    S.reduction k i w = 1 := by
  -- Each entry of `M⁻¹ (k - 1)` is integral at `w`, so each entry of `k - 1` vanishes modulo `w`.
  let x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (k : S.GFin).val
  let y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) := (S.toPlaces T k).val
  have hy : y = x.map (evalPlaces T) := rfl
  have h_map : F.levelUnit⁻¹ • (y - 1) = (S.ideleM⁻¹ • (x - 1)).map (evalPlaces T) := by
    ext1 a b
    simp [h.levelUnit_eq, hy, Units.smul_def, Matrix.one_apply, apply_ite (evalPlaces T)]
  have h_cong : IsIntMatrix integers (F.levelUnit⁻¹ • (y - 1)) := (mem_unitaryLevel_def.1 hk).right
  rw [h_map] at h_cong
  refine intGL.map_eq_one.2 fun a b ↦ reduceAt_eq_zero_of_inv_ideleM_smul w ?_
  change v (evalPlaces T ((S.ideleM⁻¹ • (x - 1)) a b) ⟨w, hw⟩) ≤ 1
  exact mem_O_locProd.1 (h_cong a b) ⟨w, hw⟩

/-- Let `S` be an admissible filling, `w` a chosen place above the level prime
`p = S.levelPrime i`, and `d` a nonzero vector modulo `w` or its conjugate. The integral elements
whose reduction fixes `d` (lies in `S.vectorFixer w d`) have index `p ^ r - 1` in the integral group
`S.latticeStabilizer`, where `r = 𝔰.r` is the size of the matrices. -/
theorem index_comap_vectorFixer [S.IsAdmissible] {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.FrameVector w) :
    ((S.vectorFixer w d).comap S.reduction).index = S.levelPrime i ^ 𝔰.r - 1 := by
  classical
  -- `S.reduction` and the component at `w` are onto, and the stabiliser of a nonzero vector has as
  -- index the number of nonzero vectors.
  obtain ⟨ε, u, hu⟩ := d
  have h_inj :
      Function.Injective (inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame).mulVecLin :=
    inclMatrix_mulVecLin_injective ⟨𝔰.besselFrame, besselFrame_injective⟩ _
  have h_ne : inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame *ᵥ u ≠ 0 := by
    simpa using h_inj.ne hu
  have h_surj : Function.Surjective fun s : S.ResidueGL ↦ S.idOrInvAdjoint ε (s i w) :=
    fun g ↦ ⟨mulSingle i (mulSingle w ((S.idOrInvAdjoint ε).symm g)), by simp⟩
  rw [index_comap_of_surjective _ IsAdmissible.reduction_surjective, vectorFixer,
    index_comap_of_surjective _ h_surj, index_stabilizer_GL_vector h_ne,
    card_resField_eq_levelPrime]

/-- Let `𝔰` be the shape of a filling, with the numbers `k = 𝔰.k`, `n = 𝔰.n` and the matrix size
`r = 𝔰.r`. Some `t` has `t + 1 + n + 2 · 10⁹ n⁴ ≤ k`, `6 k ≤ 9 t` and `t + 1 < r`. -/
theorem exists_exponent_le_k (S : Filling E 𝔰) :
    ∃ t : ℕ, t + 1 + 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k ∧ 6 * 𝔰.k ≤ 9 * t ∧ t + 1 < 𝔰.r := by
  have h_pow : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k :=
    S.pow_chain
  have h_size : 𝔰.r = 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ) := by simp
  have h_pos : 0 < 𝔰.n ^ 4 := by positivity
  have h_le : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow (by norm_num) _
  exact ⟨𝔰.k - 10 ^ 10 * 𝔰.n ^ 4, by omega⟩

end Reduction

variable [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
  {T T₀ : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

/-- Let `S` be an admissible filling with base `b = S.b`, and `F` a filling datum at `T`, where
every place of `T` is a chosen place or the conjugate of one. Let `K = unitaryLevel P.integers 1 _`
be the integral unitary group over the completions at `T` and `K(g) = F.congruenceSubgroup` its
subgroup of elements congruent to `1` modulo `g`. Let `Z` with `K(g) ≤ Z ≤ K` have index
`p₀ ^ r - 1` in `K`, for the first level prime `p₀` and the size `r = 𝔰.r` of the matrices. Then
`ϰ(Z) vol(K) b ^ (6 k) ≤ ϰ(K) vol(Z)`. Here `vol = F.groupMeasure` is a Haar measure,
`ϰ(Z) = F.massIntegral Z` is ∫ |∫_Z χ_g(y x y⁻¹) dy|² dx for the function
χ_g = `extendedBesselChar g`, and `k = 𝔰.k` is the rank of the block `X₀` of the shape `𝔰`. -/
theorem IsFillingData.massIntegral_mul_le_of_relIndex_eq (h : S.IsFillingData T F)
    (hT : T ⊆ S.chosenPlacesAndConj) (Z : F.IntermediateGroup)
    (h_index : Z.val.relIndex (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) =
      S.levelPrime 0 ^ 𝔰.r - 1) :
    F.massIntegral Z *
          F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ≤
      F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        F.groupMeasure Z := by
  -- The large index makes the volume of `Z` small; then
  -- `IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error` bounds the mass integral of
  -- `Z` from above, `IntegralPlace.IsLargeLatticeData.setLIntegral_congruenceSubgroup_integral_sq`
  -- that of `K` from below.
  set μ : Measure (U (S.latticeMiddle (LocProd T)).splitGram) := F.groupMeasure
  set K : Subgroup (U (S.latticeMiddle (LocProd T)).splitGram) :=
    unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram with hK
  -- With `B = b ^ 9` the non-units have volume at most `B⁻¹`; the gain is `B ^ t`, `6 k ≤ 9 t`.
  set B : ℝ≥0∞ := ENNReal.ofReal (S.b ^ 9) with hB
  obtain ⟨hB_two, h_vol⟩ : 2 ≤ B ∧ volume (P.integers \ P.intUnits : Set (LocProd T)) ≤ B⁻¹ :=
    S.volume_integers_diff_intUnits_le hT
  have hb : 1 ≤ S.b := S.one_le_b
  obtain ⟨t, ht_le, ht_gain, ht_lt⟩ :
      ∃ t : ℕ, t + 1 + 𝔰.n + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k ∧ 6 * 𝔰.k ≤ 9 * t ∧ t + 1 < 𝔰.r :=
    S.exists_exponent_le_k
  have h_rare : B ^ (t + 1) * μ Z ≤ μ K := by
    have hB_le : B ≤ S.levelPrime 0 := by
      grw [hB, pow_le_pow_right₀ hb (Nat.le_succ 9), S.le_levelPrime 0, ofReal_natCast]
    have h_prime : (S.levelPrime 0).Prime := (S.levelPrime_prime_and_ne 0).left
    have h_pow_le : S.levelPrime 0 ^ (t + 1) ≤ Z.val.relIndex K := by
      rw [h_index]
      exact Nat.le_sub_one_of_lt (pow_lt_pow_right₀ h_prime.one_lt ht_lt)
    calc B ^ (t + 1) * μ Z
      _ ≤ (S.levelPrime 0 ^ (t + 1) : ℕ) * μ Z := by grw [hB_le, Nat.cast_pow]
      _ ≤ Z.val.relIndex K * μ Z := by gcongr
      _ = μ K := by
        rw [hK, ← relIndex_mul_measure_inf unitaryLevel_open_compact.right Z.isOpen,
          inf_of_le_left Z.prop.right]
  have h_K : 2⁻¹ ^ 𝔰.n ≤ μ K := by
    rw [hK]
    exact h.inv_two_pow_le_groupMeasure ⟨hB_two, h_vol⟩
  have h_upper : F.massIntegral Z ≤ μ Z * μ F.congruenceSubgroup * (μ Z + B⁻¹ ^ (t + 1) * μ K) := by
    have h_modulus (c : (LocProd T)ˣ) (hc : c.val ∈ integers) (hc_inv : c⁻¹.val ∉ integers) :
        P.modulus c ≤ B⁻¹ := (IsLargeLatticeData.modulus_le_volume_nonunits c hc hc_inv).trans h_vol
    have h_half : B⁻¹ ^ 𝔰.n ≤ 2⁻¹ ^ 𝔰.n := by gcongr
    calc F.massIntegral Z
      _ ≤ μ Z * μ F.congruenceSubgroup * (μ Z + B⁻¹ ^ (t + 1 + 𝔰.n)) :=
        h.massIntegral_le_main_add_error Z hB_two h_modulus ht_le
      _ ≤ μ Z * μ F.congruenceSubgroup * (μ Z + B⁻¹ ^ (t + 1) * μ K) := by
        grw [pow_add B⁻¹ (t + 1), h_half, h_K]
  have h_lower : μ K ^ 2 * μ F.congruenceSubgroup ≤ F.massIntegral K := by
    have hK_mem : K ∈ Set.Icc F.congruenceSubgroup K := ⟨unitaryLevel_le_unitaryLevel_one, le_rfl⟩
    -- The left side is the part of the outer integral over `K(g)`.
    rw [← h.setLIntegral_congruenceSubgroup_integral_sq ⟨K, hK_mem⟩]
    exact setLIntegral_le_lintegral _ _
  have h_gain : ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ≤ B ^ t := by
    grw [pow_le_pow_right₀ hb ht_gain, pow_mul, ofReal_pow (by positivity)]
  calc F.massIntegral Z * μ K * ENNReal.ofReal (S.b ^ (6 * 𝔰.k))
    _ ≤ μ Z * μ F.congruenceSubgroup * (μ Z + B⁻¹ ^ (t + 1) * μ K) * μ K * B ^ t := by
      grw [h_upper, h_gain]
    _ = μ Z * μ F.congruenceSubgroup * μ K * ((μ Z + B⁻¹ ^ (t + 1) * μ K) * B ^ t) := by ring
    _ ≤ μ Z * μ F.congruenceSubgroup * μ K * μ K := by
      grw [add_inv_pow_mul_mul_pow_le hB_two h_rare]
    _ = μ K ^ 2 * μ F.congruenceSubgroup * μ Z := by ring
    _ ≤ F.massIntegral K * μ Z := by grw [h_lower]

/-- Let `S` be an admissible filling and `F` a filling datum at `T`, of modulus `g`. Let `Sg` be a
set of chosen places above the first level prime, `d w` a nonzero vector modulo `w` or its
conjugate, and let the inverse of the level `S.ideleM` be integral off `T₀`. Let `o` be `none`, or a
place `w` of `Sg` such that `T` consists of the places of `T₀` equal to `w` or `w̄`. Then some group
`Z` with `K(g) ≤ Z ≤ K`, for the integral unitary group `K = unitaryLevel P.integers 1 _` and its
congruence subgroup `K(g) = F.congruenceSubgroup`, has two properties. (a) `Z` contains the
`T`-component of every integral element whose reduction fixes `d w` for all `w ∈ Sg`. (b) With the
mass integral `ϰ = F.massIntegral` and `vol = F.groupMeasure`, `ϰ(Z) vol(K) B ≤ ϰ(K) vol(Z)`, where
`B` is `S.b ^ (6 * 𝔰.k)` if `o` is a place, and `1` otherwise. -/
theorem IsFillingData.exists_intermediateGroup_one_place (h : S.IsFillingData T F)
    (Sg : Finset (S.chosenPlaces 0)) (o : Option Sg)
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T₀)
    (h_places : ∀ w ∈ o, ∀ j : FinPlace E, j ∈ T ↔ j ∈ T₀ ∧ (j = w ∨ star j = w)) :
    ∃ Z : F.IntermediateGroup,
      -- (a)
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      -- (b)
      F.massIntegral Z *
            F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          o.elim 1 (fun _ : Sg ↦ ENNReal.ofReal (S.b ^ (6 * 𝔰.k))) ≤
        F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          F.groupMeasure Z := by
  classical
  -- Without a place take `Z = K`. At a place `w` take for `Z` the image of the group `H` of those
  -- `k` whose reduction at `w` fixes the vector; its index in `K` is that of `H`.
  let p : S.latticeStabilizer →* U (S.latticeMiddle (LocProd T)).splitGram :=
    (S.toPlaces T).comp S.latticeStabilizer.subtype
  have h_range : p.range = unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram :=
    range_toPlaces_latticeStabilizer
  obtain _ | ⟨w, hw⟩ := o
  · let K : F.IntermediateGroup := ⟨unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram,
      unitaryLevel_le_unitaryLevel_one, le_rfl⟩
    exact ⟨K, fun k _ ↦ h_range.le ⟨k, rfl⟩, by simp [K]⟩
  replace h_places (j : FinPlace E) : j ∈ T ↔ j ∈ T₀ ∧ (j = w ∨ star j = w) :=
    h_places ⟨w, hw⟩ rfl j
  have hwT : (w : FinPlace E) ∈ T :=
    (h_places w).2 ⟨mem_of_inv_ideleM_mem_integralOff hT w, .inl rfl⟩
  have hT_sub : T ⊆ S.chosenPlacesAndConj := by
    intro j hj
    have hjw : j = w ∨ star j = w := ((h_places j).1 hj).right
    exact mem_chosenPlacesAndConj.2 ⟨0, w, w.prop, hjw.imp_right fun h_star ↦ by simp [← h_star]⟩
  let H : Subgroup S.latticeStabilizer := (S.vectorFixer w (d w)).comap S.reduction
  have h_cong : F.congruenceSubgroup.comap p ≤ H := by
    intro k hk
    have h_one : S.reduction k 0 w = 1 := h.reduction_eq_one hwT hk
    simp [H, vectorFixer, h_one]
  have h_lower : F.congruenceSubgroup ≤ H.map p := by
    have h_le_range : F.congruenceSubgroup ≤ p.range :=
      unitaryLevel_le_unitaryLevel_one.trans h_range.ge
    rw [← map_comap_eq_self h_le_range]
    exact map_mono h_cong
  have h_upper : H.map p ≤ unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram :=
    (H.map_le_range p).trans h_range.le
  have h_index :
      (H.map p).relIndex (unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram) =
        S.levelPrime 0 ^ 𝔰.r - 1 := by
    have h_ker : p.ker ≤ H := (p.ker_le_comap F.congruenceSubgroup).trans h_cong
    rw [← h_range, ← index_comap, comap_map_eq_self h_ker]
    exact index_comap_vectorFixer w (d w)
  let Z : F.IntermediateGroup := ⟨H.map p, h_lower, h_upper⟩
  refine ⟨Z, fun k hk ↦ ⟨k, mem_fixer.1 hk w hw, rfl⟩, ?_⟩
  simpa only [Option.elim_some] using h.massIntegral_mul_le_of_relIndex_eq hT_sub Z h_index

end OnePlace

/-! ### Restriction to the fibres of a map on places -/

section Rings

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- The places of `T` that the map `blk` sends to `i`. -/
abbrev placeFiber (T : Finset (FinPlace E)) {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι)
    (i : ι) : Finset (FinPlace E) :=
  {w ∈ T | blk w = i}

/-- The projection from the product of the completions at `T` to the product of the completions at
the places of `T` that `blk` sends to `i`. -/
noncomputable def evalFiber (T : Finset (FinPlace E)) {ι : Type} [DecidableEq ι]
    (blk : FinPlace E → ι) (i : ι) : LocProd T →+* LocProd (placeFiber T blk i) :=
  RingHom.pi fun w : placeFiber T blk i ↦
    evalRingHom _ (⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ : T)

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} {ι : Type} [DecidableEq ι]
  (blk : FinPlace E → ι)

/-- The projection to a fibre of `blk` keeps the component at each place `w` of the fibre. -/
lemma evalFiber_apply (i : ι) (x : LocProd T) (w : placeFiber T blk i) :
    evalFiber T blk i x w = x ⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ :=
  rfl

/-- A property holds at all places of `T` if and only if it holds on each fibre
`placeFiber T blk i` of the map `blk`. -/
lemma forall_placeFiber {E : Type} [Field E] {T : Finset (FinPlace E)} {ι : Type} [DecidableEq ι]
    (blk : FinPlace E → ι) {p : T → Prop} :
    (∀ w : T, p w) ↔
      ∀ (i : ι) (w : placeFiber T blk i), p ⟨w, mem_of_mem_filter (w : FinPlace E) w.prop⟩ :=
  ⟨fun hp _ _ ↦ hp _, fun hp w ↦ hp (blk w) ⟨w, mem_filter.2 ⟨w.prop, rfl⟩⟩⟩

/-- Two elements of the product of the completions at `T` are equal if and only if their
projections to each fibre of `blk` are equal. -/
lemma eq_iff_evalFiber_eq {x y : LocProd T} :
    x = y ↔ ∀ i : ι, evalFiber T blk i x = evalFiber T blk i y := by
  simp only [funext_iff, evalFiber_apply]
  exact forall_placeFiber blk

/-- An element of the product of the completions at `T` is integral if and only if its projection
to each fibre of `blk` is integral. -/
lemma mem_O_iff_evalFiber_mem {x : LocProd T} :
    x ∈ SemilocalField.O ↔ ∀ i : ι, evalFiber T blk i x ∈ SemilocalField.O := by
  simp only [mem_O_locProd, evalFiber_apply]
  exact forall_placeFiber blk

/-- When `T` is cut into the fibres of a map `blk`, the additive character `S.charOnPlaces T` of the
product of the completions at `T`, which is the character of the finite adeles of `S` after
extension by zero, is the product of the characters of the fibres. -/
theorem charOnPlaces_eq_prod_fibers [Fintype ι] (x : LocProd T) :
    S.charOnPlaces T x = ∏ i : ι, S.charOnPlaces (placeFiber T blk i) (evalFiber T blk i x) := by
  classical
  -- An adele supported on `T` is the sum of its parts on the fibres.
  have h_sum :
      adeleOfLocal T x = ∑ i : ι, adeleOfLocal (placeFiber T blk i) (evalFiber T blk i x) := by
    ext1 w
    rw [← evalAt_apply, ← evalAt_apply, map_sum]
    simp only [evalAt_apply, adeleOfLocal_apply, evalFiber_apply]
    -- A place of `T` lies in exactly one fibre; both sides vanish at the other places.
    by_cases hw : w ∈ T <;> simp [hw]
  simp only [charOnPlaces, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_ofClass, h_sum,
    AddChar.map_sum_eq_prod]

end Rings

section Groups

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- The map from the unitary group over the completions at `T` to the product of the unitary groups
over the fibres of `blk`, given by the projections `evalFiber T blk i` on matrix entries. -/
noncomputable def toFibers (S : Filling E 𝔰) (T : Finset (FinPlace E)) [fT : T.StarStable]
    {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι)
    [∀ i : ι, (placeFiber T blk i).StarStable] :
    U (S.latticeMiddle (LocProd T)).splitGram →*
      ∀ i : ι, U (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram :=
  MonoidHom.pi fun i : ι ↦
    U.map (evalFiber T blk i) (fun _ ↦ rfl) (S.map_splitGram_latticeMiddle (evalFiber T blk i))

variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [fT : T.StarStable]
  {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι) [∀ i : ι, (placeFiber T blk i).StarStable]

/-- For a unitary matrix `x` over the completions at `T`, the entries of its component
`S.toFibers T blk x i` at the fibre of `blk` over `i` are the projections of the entries of `x`. -/
lemma toFibers_apply (x : U (S.latticeMiddle (LocProd T)).splitGram) (i : ι) (a b : 𝔰.BesselIndex) :
    (S.toFibers T blk x i).val a b = evalFiber T blk i (x.val a b) :=
  rfl

/-- For an adelic unitary matrix `x`, restricting its components at `T` to a fibre of `blk` gives
the components of `x` at that fibre. -/
lemma toFibers_toPlaces (x : U (S.latticeMiddle (𝔸f E)).splitGram) (i : ι) :
    S.toFibers T blk (S.toPlaces T x) i = S.toPlaces (placeFiber T blk i) x :=
  rfl

/-- Unitary matrices over the fibres of `blk` glue to a unitary matrix over `T`, that is, the map
`S.toFibers T blk` to the product of the unitary groups over the fibres is onto. -/
lemma toFibers_surjective : Function.Surjective (S.toFibers T blk) := by
  intro y
  let M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) :=
    of fun (a b : 𝔰.BesselIndex) (w : T) ↦ (y (blk w)).val a b ⟨w, mem_filter.2 ⟨w.prop, rfl⟩⟩
  have hM (i : ι) : M.map (evalFiber T blk i) = (y i).val := by
    ext a b ⟨w, hw⟩
    obtain rfl : blk w = i := (mem_filter.1 hw).2
    rfl
  have h_fiber (i : ι) :
      (Mᴴ * (S.latticeMiddle (LocProd T)).splitGram * M).map (evalFiber T blk i) =
        (S.latticeMiddle (LocProd T)).splitGram.map (evalFiber T blk i) := by
    rw [map_conjTranspose_mul_mul _ fun _ ↦ rfl, hM, S.map_splitGram_latticeMiddle]
    exact mem_U.1 (y i).prop
  have h_unitary : Mᴴ * (S.latticeMiddle (LocProd T)).splitGram * M =
      (S.latticeMiddle (LocProd T)).splitGram := by
    ext a b : 1
    exact (eq_iff_evalFiber_eq blk).2 fun i ↦ congr_fun₂ (h_fiber i) a b
  refine ⟨U.of IsHermitianUnit.isUnit M h_unitary, ?_⟩
  ext i : 3
  exact hM i

/-- A unitary matrix over the completions at `T` is integral with integral inverse and congruent to
`1` modulo `u`, that is, lies in `unitaryLevel SemilocalField.O u`, if and only if its components
at all fibres of `blk` satisfy the same for the projections of `u`. -/
lemma mem_unitaryLevel_iff_toFibers {u : (LocProd T)ˣ}
    {x : U (S.latticeMiddle (LocProd T)).splitGram} :
    x ∈ unitaryLevel SemilocalField.O u (S.latticeMiddle (LocProd T)).splitGram ↔
      ∀ i : ι, S.toFibers T blk x i ∈ unitaryLevel SemilocalField.O (u.map (evalFiber T blk i))
        (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram := by
  -- Each of the three conditions asks for a matrix to be integral, which is read fibre by fibre.
  have h_int (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) :
      IsIntMatrix SemilocalField.O M ↔
        ∀ i : ι, IsIntMatrix SemilocalField.O (M.map (evalFiber T blk i)) :=
    ⟨fun hM i a b ↦ (mem_O_iff_evalFiber_mem blk).1 (hM a b) i,
      fun hM a b ↦ (mem_O_iff_evalFiber_mem blk).2 fun i ↦ hM i a b⟩
  have h_cong (i : ι) : (u⁻¹ • (x.val.val - 1)).map (evalFiber T blk i) =
      (u.map (evalFiber T blk i) : (LocProd (placeFiber T blk i))ˣ)⁻¹ •
        ((S.toFibers T blk x i).val.val - 1) := by
    ext a b : 1
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Units.smul_def, smul_eq_mul,
      map_mul, map_sub, Units.coe_map_inv, MonoidHom.coe_ofClass, toFibers_apply, Matrix.one_apply,
      apply_ite (evalFiber T blk i), map_one, map_zero]
  have h_map (y : U (S.latticeMiddle (LocProd T)).splitGram) (i : ι) :
      (S.toFibers T blk y i).val.val = y.val.val.map (evalFiber T blk i) := rfl
  have h_map_inv (i : ι) :
      (S.toFibers T blk x i).val⁻¹.val = x.val⁻¹.val.map (evalFiber T blk i) := h_map x⁻¹ i
  simp only [mem_unitaryLevel_def, mem_intGL, forall_and, ← h_cong, ← h_int]
  simp only [h_map, h_map_inv]
  -- The congruences agree; `x` and `x⁻¹` are integral when they are so on every fibre.
  exact and_congr_left' (and_congr (h_int x.val.val) (h_int x⁻¹.val.val))

/-- The group `unitaryLevel SemilocalField.O u` for the Gram matrix `splitGram` over the completions
at `T` is the preimage under `S.toFibers T blk` of the product, over all `i`, of the same groups
over the fibres of `blk`. For each `i`, the modulus there is `u` projected by
`evalFiber T blk i`. -/
lemma unitaryLevel_eq_comap_toFibers {u : (LocProd T)ˣ} :
    unitaryLevel SemilocalField.O u (S.latticeMiddle (LocProd T)).splitGram =
      (Subgroup.pi Set.univ fun i : ι ↦ unitaryLevel SemilocalField.O (u.map (evalFiber T blk i))
        (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram).comap (S.toFibers T blk) := by
  ext x
  simp [Subgroup.mem_pi, mem_unitaryLevel_iff_toFibers blk]

/-- A unitary matrix over the completions at `T` lies in `besselU`, the group of unitary matrices
that are unitriangular for the levels of the indices, if and only if this holds on each fibre of
`blk`. -/
lemma mem_besselU_iff_toFibers {x : U (S.latticeMiddle (LocProd T)).splitGram} :
    x ∈ besselU ↔ ∀ i : ι, S.toFibers T blk x i ∈ besselU := by
  have h_entry (a b : 𝔰.BesselIndex) :
      x.val a b = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T)) a b ↔
        ∀ i : ι, (S.toFibers T blk x i).val a b =
          (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd (placeFiber T blk i))) a b := by
    rw [eq_iff_evalFiber_eq blk]
    simp [toFibers_apply, Matrix.one_apply, apply_ite (evalFiber T blk _)]
  simp only [mem_besselU, h_entry]
  exact ⟨fun hx i a b hab ↦ hx a b hab i, fun hx a b hab i ↦ hx i a b hab⟩

end Groups

section Measures

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}
  {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι) [∀ i : ι, (placeFiber T blk i).StarStable]
  [Fintype ι] [P' : ∀ i : ι, IntegralPlace (LocProd (placeFiber T blk i))]

/-- The map `S.toFibers T blk` from the unitary group over the completions at `T` to the product of
the unitary groups over the fibres of `blk` is a measurable embedding. -/
lemma measurableEmbedding_toFibers : MeasurableEmbedding (S.toFibers T blk) := by
  -- The projection to each fibre is continuous entry by entry, and the map is injective.
  have h_cont : Continuous (S.toFibers T blk) :=
    continuous_pi fun i : ι ↦ U.continuous_map (continuous_pi fun _ ↦ continuous_apply _)
      (hf_star := fun _ ↦ rfl) (hJ_map := S.map_splitGram_latticeMiddle (evalFiber T blk i))
  refine h_cont.measurableEmbedding fun x y hxy ↦ ?_
  ext a b : 3
  refine (eq_iff_evalFiber_eq blk).2 fun i ↦ ?_
  rw [← toFibers_apply, ← toFibers_apply, hxy]

/-- Let `blk` send the places to indices in a finite type `ι`, and let the additive characters of
the integral places `P` at `T` and `P' i` at the fibres of `blk` be those of `S`. The function
`extendedBesselChar a` is the product of the same functions of the fibres. -/
lemma extendedBesselChar_eq_prod_toFibers (hψ : P.ψ = S.charOnPlaces T)
    (hψ' : ∀ i : ι, (P' i).ψ = S.charOnPlaces (placeFiber T blk i))
    (a : (LocProd T)ˣ) (x : U (S.latticeMiddle (LocProd T)).splitGram) :
    extendedBesselChar a x = ∏ i : ι, extendedBesselChar (a.map (evalFiber T blk i))
      (S.toFibers T blk x i) := by
  -- On `besselU` times the congruence subgroup `extendedBesselChar` is a value of the character,
  -- which is a product.
  by_cases hx : ∃ u ∈ besselU,
      u⁻¹ * x ∈ unitaryLevel integers a (S.latticeMiddle (LocProd T)).splitGram
  · obtain ⟨(u : (S.latticeMiddle (LocProd T)).G), hu, hux⟩ := hx
    have h_fiber (i : ι) : extendedBesselChar (a.map (evalFiber T blk i)) (S.toFibers T blk x i) =
        S.charOnPlaces (placeFiber T blk i) (evalFiber T blk i (a⁻¹.val * simpleRootSum u)) := by
      have h_level : (S.toFibers T blk u i)⁻¹ * S.toFibers T blk x i ∈
          unitaryLevel integers (a.map (evalFiber T blk i))
            (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram := by
        simpa using (mem_unitaryLevel_iff_toFibers blk).1 hux i
      rw [extendedBesselChar_eq ((mem_besselU_iff_toFibers blk).1 hu i) h_level, hψ']
      simp only [simpleRootSum, map_mul, map_sum, toFibers_apply, Units.coe_map_inv,
        MonoidHom.coe_ofClass]
    rw [extendedBesselChar_eq hu hux, hψ, charOnPlaces_eq_prod_fibers blk]
    simp only [h_fiber]
  · -- If no factor vanished, the unipotent elements of the fibres would glue to one over `T`.
    have h_zero : extendedBesselChar a x = 0 := by
      by_contra h_ne
      exact hx (exists_besselU_of_extendedBesselChar_ne_zero h_ne)
    rw [h_zero, eq_comm, prod_eq_zero_iff]
    contrapose! hx
    have h_fiber (i : ι) : ∃ u ∈ besselU, u⁻¹ * S.toFibers T blk x i ∈
        unitaryLevel integers (a.map (evalFiber T blk i))
          (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram :=
      exists_besselU_of_extendedBesselChar_ne_zero (hx i (mem_univ i))
    choose u hu hux using h_fiber
    -- The elements `u i` of the fibres are the components of one element `v` over `T`.
    obtain ⟨(v : (S.latticeMiddle (LocProd T)).G), rfl⟩ := toFibers_surjective blk u
    have h_level : v⁻¹ * x ∈ unitaryLevel integers a (S.latticeMiddle (LocProd T)).splitGram :=
      (mem_unitaryLevel_iff_toFibers blk).2 fun i ↦ by simpa using hux i
    exact ⟨v, (mem_besselU_iff_toFibers blk).2 hu, h_level⟩

variable {F' : ∀ i : ι, PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latticeMiddle (LocProd (placeFiber T blk i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

omit [Fintype ι] in
/-- Let `F` be a filling datum at `T` and `F' i` a filling datum at each fibre of a map `blk` on
places. Then the modulus `(F' i).levelUnit` is the projection of the modulus `F.levelUnit` to the
fibre. -/
lemma IsFillingData.levelUnit_eq_map_evalFiber (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i)) (i : ι) :
    (F' i).levelUnit = F.levelUnit.map (evalFiber T blk i) := by
  rw [h.levelUnit_eq, (h' i).levelUnit_eq]
  rfl

/-- Let `F` be a filling datum at `T` and `F' i` a filling datum at each fibre `placeFiber T blk i`
of a map `blk` from the places to a finite type `ι`. Then there is a constant `t` with the following
property. For all subgroups `Y i` of the unitary groups over the fibres, let `Z` be their product,
read in the group over `T` through `S.toFibers`. Then the volume `F.groupMeasure Z` is `t` times the
product of the volumes `(F' i).groupMeasure (Y i)`. The mass integral, `F.massIntegral Z` = ∫
|∫_Z χ_g(y x y⁻¹) dy|² dx, is `‖t.toReal‖ₑ ^ 2 * t` times the product of the mass integrals of the
`Y i`.

This factor is `t ^ 3` for finite `t`. -/
lemma IsFillingData.exists_massIntegral_pi_eq (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i)) :
    ∃ t : ℝ≥0∞, ∀ Y : ∀ i : ι, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G,
      F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) =
        ‖t.toReal‖ₑ ^ 2 * t * ∏ i : ι, (F' i).massIntegral (Y i) ∧
      F.groupMeasure ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) =
        t * ∏ i : ι, (F' i).groupMeasure (Y i) := by
  have h_emb : MeasurableEmbedding (S.toFibers T blk) := measurableEmbedding_toFibers blk
  -- The image of `F.groupMeasure` is right invariant, so a multiple of the product Haar measure.
  have _ (i : ι) : SigmaFinite (F' i).groupMeasure :=
    (h' i).isHaarMeasure_groupMeasure.sigmaFinite
  have _ : LocallyCompactSpace (∀ i : ι, (S.latticeMiddle (LocProd (placeFiber T blk i))).G) :=
    Pi.locallyCompactSpace_of_finite
  have _ (i : ι) : Nonempty (S.latticeMiddle (LocProd (placeFiber T blk i))).G := ⟨1⟩
  have h_inv : (F.groupMeasure.map (S.toFibers T blk)).IsMulRightInvariant := by
    refine ⟨(toFibers_surjective blk).forall.2 fun x ↦ ?_⟩
    have h_right : MeasurePreserving (· * x) F.groupMeasure F.groupMeasure :=
      measurePreserving_mul_right _ x
    exact ((h_emb.measurable.measurePreserving _).of_semiconj h_right
      (fun y ↦ map_mul (S.toFibers T blk) y x) (by fun_prop)).map_eq
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0∞,
      F.groupMeasure.map (S.toFibers T blk) = t • .pi fun i : ι ↦ (F' i).groupMeasure :=
    exists_eq_smul_haar _ h_inv
  refine ⟨t, fun Y ↦ ⟨?_, ?_⟩⟩
  · -- The inner integral gives the factor `t`: transport along `S.toFibers T blk`, then Fubini.
    have h_phase (y : (S.latticeMiddle (LocProd T)).G) :
        extendedBesselChar F.levelUnit y = ∏ i : ι,
          extendedBesselChar (F' i).levelUnit (S.toFibers T blk y i) := by
      rw [extendedBesselChar_eq_prod_toFibers blk h.psi_eq fun i ↦ (h' i).psi_eq]
      simp only [h.levelUnit_eq_map_evalFiber blk h']
    have h_inner (x : (S.latticeMiddle (LocProd T)).G) :
        ∫ y in (Subgroup.pi .univ Y).comap (S.toFibers T blk),
            extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure =
          t.toReal • ∏ i : ι, ∫ y in Y i,
            extendedBesselChar (F' i).levelUnit (y * S.toFibers T blk x i * y⁻¹)
              ∂(F' i).groupMeasure := by
      rw [← integral_fintype_prod_eq_prod, ← integral_smul_measure, ← Measure.restrict_pi_pi,
        ← Measure.restrict_smul, ← ht, h_emb.setIntegral_map]
      simp [coe_pi, h_phase]
    let f (i : ι) (z : (S.latticeMiddle (LocProd (placeFiber T blk i))).G) : ℝ≥0∞ :=
      ‖∫ y in Y i, extendedBesselChar (F' i).levelUnit (y * z * y⁻¹) ∂(F' i).groupMeasure‖ₑ ^ 2
    -- The outer integral gives one more factor `t`: transport, then Tonelli.
    calc F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk))
      _ = ∫⁻ x : (S.latticeMiddle (LocProd T)).G,
          ‖t.toReal‖ₑ ^ 2 * ∏ i : ι, f i (S.toFibers T blk x i) ∂F.groupMeasure := by
        simp only [PlaceData.massIntegral, h_inner, f, mul_pow, prod_pow, eNorm_eq_nnNorm,
          nnNorm_smul, nnNorm_prod, ENNReal.coe_mul, ofNNReal_finsetProd]
      _ = ‖t.toReal‖ₑ ^ 2 * ∫⁻ z, ∏ i : ι, f i (z i) ∂F.groupMeasure.map (S.toFibers T blk) := by
        rw [lintegral_const_mul' _ _ (by simp), h_emb.lintegral_map]
      _ = ‖t.toReal‖ₑ ^ 2 * t * ∏ i : ι, (F' i).massIntegral (Y i) := by
        rw [ht, lintegral_smul_measure, lintegral_pi_prod _ (by fun_prop), smul_eq_mul, mul_assoc]
        simp only [PlaceData.massIntegral, f]
  · rw [coe_comap, coe_pi, ← h_emb.map_apply, ht, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]

/-- Let `F` be a filling datum at `T` and `F' i` a filling datum at each fibre of a map `blk` from
the places to a finite type, and let `ϰ` be the mass integral and `vol` the Haar volume. If on each
fibre `ϰ(Y i) vol(W i) c i ≤ ϰ(W i) vol(Y i)`, then the products of the groups, read in the group
over `T` through `S.toFibers`, satisfy `ϰ(∏ Y i) vol(∏ W i) (∏ c i) ≤ ϰ(∏ W i) vol(∏ Y i)`. -/
lemma IsFillingData.massIntegral_pi_mul_le (h : S.IsFillingData T F)
    (h' : ∀ i : ι, S.IsFillingData (placeFiber T blk i) (F' i))
    {Y W : ∀ i : ι, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G} {c : ι → ℝ≥0∞}
    (h_le : ∀ i : ι, (F' i).massIntegral (Y i) * (F' i).groupMeasure (W i) * c i ≤
      (F' i).massIntegral (W i) * (F' i).groupMeasure (Y i)) :
    F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) *
          F.groupMeasure ((Subgroup.pi .univ W).comap (S.toFibers T blk)) * ∏ i : ι, c i ≤
      F.massIntegral ((Subgroup.pi .univ W).comap (S.toFibers T blk)) *
        F.groupMeasure ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) := by
  -- Mass integral and volume of a product are products, up to constants that agree on both sides.
  obtain ⟨t, h_prod⟩ : ∃ t : ℝ≥0∞,
      ∀ Z : ∀ i : ι, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G,
        F.massIntegral ((Subgroup.pi .univ Z).comap (S.toFibers T blk)) =
          ‖t.toReal‖ₑ ^ 2 * t * ∏ i : ι, (F' i).massIntegral (Z i) ∧
        F.groupMeasure ((Subgroup.pi .univ Z).comap (S.toFibers T blk)) =
          t * ∏ i : ι, (F' i).groupMeasure (Z i) :=
    h.exists_massIntegral_pi_eq blk h'
  calc F.massIntegral ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) *
        F.groupMeasure ((Subgroup.pi .univ W).comap (S.toFibers T blk)) * ∏ i : ι, c i
    _ = ‖t.toReal‖ₑ ^ 2 * t * t * ∏ i : ι,
        (F' i).massIntegral (Y i) * (F' i).groupMeasure (W i) * c i := by
      simp only [h_prod, prod_mul_distrib]
      ring
    _ ≤ ‖t.toReal‖ₑ ^ 2 * t * t * ∏ i : ι,
        (F' i).massIntegral (W i) * (F' i).groupMeasure (Y i) := by
      grw [prod_le_prod fun i _ ↦ h_le i]
    _ = F.massIntegral ((Subgroup.pi .univ W).comap (S.toFibers T blk)) *
        F.groupMeasure ((Subgroup.pi .univ Y).comap (S.toFibers T blk)) := by
      simp only [h_prod, prod_mul_distrib]
      ring

end Measures

/-! ### Several places -/

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- Let `Sg` be a set of chosen places of the filling `S` above the first level prime. A place `w`
lies in the pair `{s, star s}` for at most one `s` of `Sg`; the index `o` is this `s`, or `none` if
there is none. -/
theorem exists_option_eq_some_iff {S : Filling E 𝔰} (Sg : Finset (S.chosenPlaces 0))
    (w : FinPlace E) :
    ∃ o : Option Sg, ∀ s : Sg, o = some s ↔ w = s ∨ star w = s := by
  by_cases hw : ∃ s : Sg, w = s ∨ star w = s
  · -- The conjugate of a chosen place is not chosen, so `s` is unique.
    obtain ⟨(s : Sg), hs⟩ := hw
    have h_not_conj (a b : S.chosenPlaces 0) : (b : FinPlace E) ≠ star (a : FinPlace E) :=
      ne_of_mem_of_not_mem b.prop (S.star_notMem_chosenPlaces a.prop)
    have h_unique (s' : Sg) (hs' : w = s' ∨ star w = s') : s = s' := by
      have h_place : (s : FinPlace E) = s' := by
        obtain rfl | hs := hs
        · exact hs'.resolve_right (h_not_conj s s').symm
        · obtain rfl | hs' := hs'
          · exact absurd hs.symm (h_not_conj s' s)
          · exact hs.symm.trans hs'
      exact Subtype.ext (Subtype.ext h_place)
    refine ⟨some s, fun s' ↦ ⟨fun h_eq ↦ ?_, fun hs' ↦ congrArg some (h_unique s' hs')⟩⟩
    rwa [← Option.some_injective Sg h_eq]
  · exact ⟨none, by simpa using hw⟩

/-- Let `S` be an admissible filling, `F` a filling datum at `T`, and let the inverse of the level
`S.ideleM` be integral off `T`. Let `Sg` be a set of chosen places above the first level prime
(index `0`) and let `d w = (ε, v)` prescribe, for each such place `w`, the frame vector with nonzero
coordinates `v` modulo `w` if `ε` is false and modulo its conjugate if `ε` is true; `S.fixer Sg d`
is the group that fixes these vectors for all `w` in `Sg`. Then some group `Z` between the
congruence subgroup `F.congruenceSubgroup` and the integral unitary group
`K = unitaryLevel P.integers 1 _` has two properties. (a) `Z` contains the `T`-component of every
integral element `k` whose reduction modulo the chosen places lies in `S.fixer Sg d`. (b) With
`ϰ = F.massIntegral` (the mass integral), `vol = F.groupMeasure` (a Haar measure) and `b = S.b`,
`ϰ(Z) vol(K) (b ^ (6 * 𝔰.k)) ^ #Sg ≤ ϰ(K) vol(Z)`. -/
theorem IsFillingData.exists_intermediateGroup_places [WeilData E] {S : Filling E 𝔰}
    [S.IsAdmissible] {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ +
      5)}
    (h : S.IsFillingData T F)
    (Sg : Finset (S.chosenPlaces 0)) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T) :
    ∃ Z : F.IntermediateGroup,
      -- (a)
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d → S.toPlaces T k ∈ Z.val) ∧
      -- (b)
      F.massIntegral Z *
            F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg ≤
        F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
          F.groupMeasure Z := by
  classical
  -- Split `T` into the blocks `T ∩ {w, star w}`, `w ∈ Sg`, and the rest;
  -- `IsFillingData.exists_intermediateGroup_one_place` gives a group on each block. The unitary
  -- group over `T` is the product of those over the blocks; take the product group.
  obtain ⟨blk, hblk⟩ : ∃ blk : FinPlace E → Option Sg,
      ∀ (w : FinPlace E) (s : Sg), blk w = some s ↔ w = s ∨ star w = s :=
    Classical.skolem.1 (exists_option_eq_some_iff Sg)
  have h_star (w : FinPlace E) : blk (star w) = blk w :=
    Option.ext fun s ↦ by simp [hblk, or_comm]
  have _ (i : Option Sg) : (placeFiber T blk i).StarStable :=
    ⟨by simp +contextual [fT.out, h_star]⟩
  have h_places (i : Option Sg) :
      ∀ w ∈ i, ∀ j : FinPlace E, j ∈ placeFiber T blk i ↔ j ∈ T ∧ (j = w ∨ star j = w) := by
    rintro w rfl j
    simp [hblk]
  -- A filling datum `F' i` and a group `Z i` on each block.
  have h_levels (i : Option Sg) : ∃ (P' : IntegralPlace (LocProd (placeFiber T blk i)))
      (F' : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd (placeFiber T blk i)))
        (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)), S.IsFillingData (placeFiber T blk i) F' :=
    S.exists_isFillingData (placeFiber T blk i)
  choose P' F' h' using h_levels
  let K' (i : Option Sg) : Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G :=
    unitaryLevel integers 1 (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram
  let B : ℝ≥0∞ := ENNReal.ofReal (S.b ^ (6 * 𝔰.k))
  have h_groups (i : Option Sg) : ∃ Z : (F' i).IntermediateGroup,
      (∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer Sg d →
        S.toPlaces (placeFiber T blk i) k ∈ Z.val) ∧
      (F' i).massIntegral Z * (F' i).groupMeasure (K' i) * i.elim 1 (fun _ ↦ B) ≤
        (F' i).massIntegral (K' i) * (F' i).groupMeasure Z :=
    (h' i).exists_intermediateGroup_one_place Sg i d hT (h_places i)
  choose Z hZ_mem hZ_le using h_groups
  -- `Q Y` is the product of the groups `Y i`, read in the group over `T`.
  let Q (Y : ∀ i : Option Sg, Subgroup (S.latticeMiddle (LocProd (placeFiber T blk i))).G) :
      Subgroup (S.latticeMiddle (LocProd T)).G :=
    (Subgroup.pi .univ Y).comap (S.toFibers T blk)
  have hK : unitaryLevel integers 1 (S.latticeMiddle (LocProd T)).splitGram = Q K' := by
    simp only [Q, K', unitaryLevel_eq_comap_toFibers blk, map_one]
  have h_cong : F.congruenceSubgroup = Q fun i : Option Sg ↦ (F' i).congruenceSubgroup := by
    simp only [Q, PlaceData.congruenceSubgroup, unitaryLevel_eq_comap_toFibers blk,
      h.levelUnit_eq_map_evalFiber blk h']
  have h_between : Q (fun i : Option Sg ↦ Z i) ∈
      Set.Icc F.congruenceSubgroup (unitaryLevel integers 1
        (S.latticeMiddle (LocProd T)).splitGram) := by
    rw [hK, h_cong]
    exact ⟨fun x hx i hi ↦ (Z i).prop.left (hx i hi), fun x hx i hi ↦ (Z i).prop.right (hx i hi)⟩
  refine ⟨⟨Q fun i ↦ Z i, h_between⟩, fun k hk i _ ↦ ?_, ?_⟩
  · rw [toFibers_toPlaces]
    exact hZ_mem i k hk
  -- Multiply the inequalities of the blocks: those of `Sg` give one factor `B` each, the rest `1`.
  have h_gain : ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ^ #Sg =
      ∏ i : Option Sg, i.elim 1 fun _ ↦ B := by simp [B]
  simp only [hK, h_gain]
  exact h.massIntegral_pi_mul_le blk h' hZ_le

end New.Filling

end GrhPort3

-- Lib.SiegelWeil.OneVector.SiegelClassSum
section GrhPort4

/-!
# Siegel–Weil for one vector, Siegel's class sum formula and the ratio of masses

This file derives Siegel's formula for representation numbers from the Siegel–Weil formula
`New.SiegelWeil.siegel_weil`. It applies that formula to the hyperbolic plane and to the positive
definite space `stdSpace E κ` with form x*x, of rank at least 3. Laplace's integral for 1/Γ supplies
the archimedean factor.

## Main definitions and results

* `New.SiegelWeil.siegel_weil_one_vector`: the mean of `∑_ξ Ψ(h⁻¹ ξ)` is `Ψ(0)` plus the sum over
  β in E⁺ of the integrals `∫ Ψ(x) ψ(β x* x / 2) dx`.
* `New.SiegelWeil.siegel_weil_fourierCoeff`: the part of this formula that counts the vectors of
  one norm α ≠ 0, detected by a phase.
* `New.normDensity`: the density at α of a function Φ₀ of finite adelic vectors, a Fourier integral
  over the self-adjoint finite adeles.
* `New.classSum_eq_mul_normDensity`: for totally positive α, the class sum (`New.classSum`) of the
  numbers of representations of α by x*x, weighted by Φ₀, is the class sum of 1 times |D_E|^(1/4),
  the factors at the infinite places and the density of Φ₀ at α.
* One step of the mass formula, with an error term: `New.abs_log_mass_ratio_sub_le` estimates the
  ratio of the masses `New.mass E (j + 1)` and `New.mass E j` of the genera of standard lattices. It
  applies Siegel's formula `New.classSum_eq_mul_normDensity` to the vectors of norm `1` in the
  standard lattice, whose class sum is `New.mass E j` by `New.classSum_card_norm_one_eq_mass`, and
  bounds the density by a Gauss sum estimate.

Notions from other files:
* `New.SiegelWeil.mixedValue`: the slice f[x], the value of a test function f at a point x in the
  Schrödinger model. The function x ↦ f[x] is called the Schrödinger function of f.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the functional ev_L attached to a Lagrangian L, the value
  at 0 in a Schrödinger model along L.
* `New.classSum`: the sum of a function over the classes of a level, weighted by 1/#Aut.
* `New.mass`: the mass of the genus of O_E^l, the sum of 1/#Aut over its classes.

## Relation to the literature

Known result: Siegel's formula for representing a number by a hermitian form. Here it is stated for
the representations of a totally positive number by a sum of at least three norms over a CM field
with enough roots of unity, a splitting character and a self-dual lattice, at any level and for any
nonnegative invariant test function. The singular series is left as one adelic Fourier integral, and
the formula is read off from the Siegel–Weil formula. The local densities are not evaluated: for the
standard lattice the integral is estimated by Gauss sums and a zeta value. Source: A. Weil, Acta
Math. 113 (1965), Thm 5 for one vector; classically, C. L. Siegel, Ann. of Math. 36 (1935), and
H. Braun, Zur Theorie der hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

Known result: Mass formula for unimodular hermitian lattices, as the ratio of consecutive masses.
Only this ratio in large rank is obtained, up to an explicit error that depends on the field only
through its degree, for CM fields with enough roots of unity (so unramified over the real subfield),
a splitting character and a self-dual rank-one lattice. It is derived from Siegel's formula for
vectors of norm one and a Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass
formula of Shimura, Duke Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms
with small class number (2016), 4.2.7, 4.2.9.
-/

section OneVector

open NumberField Real Matrix MeasureTheory Complex Finset Function New SiegelWeil WeilData Space Int
  AddChar GaussianFourier FractionalIdeal CompleteSplitting Splitting Prod Fintype Lagrangian Nat
  FourierTransform

/-! ### The Siegel–Weil formula for the hyperbolic plane -/

/-- The splitting of the hyperbolic plane with basis `l`, `k` in which the first frame is
`l + j⁻¹ a k`, which spans an isotropic line for `a` in `E⁺`, and the second is `k`. The complement
of the two frames is `stdSpace E Empty`, of rank 0, so its embedding `i` is `0`. Here `j` is the
purely imaginary element of the Weil data. -/
noncomputable def New.SiegelWeil.shearSplitting {E : Type} [Field E] [CMType E] [WeilData E]
    (a : maximalRealSubfield E) : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit where
  k := (hyperbolicSplitting E Unit).l + (j⁻¹ * a : E) • (hyperbolicSplitting E Unit).k
  l := (hyperbolicSplitting E Unit).k
  i := 0
  gram_kk := by
    simp [mem_maximalRealSubfield_iff_star_eq.1, hyperbolicSplitting,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.add_mul, fromCols_mul_fromBlocks,
      Matrix.mul_add, fromCols_mul_fromRows]
  gram_ll := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  gram_lk := by
    simp [hyperbolicSplitting, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, Matrix.mul_add, fromCols_mul_fromRows]
  gram_ii := by simp [← ext_iff]
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp

/-- A Lagrangian of the hyperbolic plane, that is, an isotropic line, that is none of the lines of
the `l + j⁻¹ a k` with `a ∈ E⁺` (the first frames of the `shearSplitting a`) is the line of `k`. -/
lemma New.SiegelWeil.eq_lagrangian_of_notMem_range_shear {E : Type} [Field E] [CMType E]
    [WeilData E] {L : Lagrangian (hyperbolicSpace E Unit)}
    (hL : L ∉ Set.range (lagrangian ∘ shearSplitting)) :
    L = lagrangian (hyperbolicSplitting E Unit) := by
  refine eq_of_le fun y hy ↦ ?_
  suffices hy0 : y (Sum.inl ()) = 0 by
    refine ⟨y ∘ Sum.inr, funext fun i ↦ ?_⟩
    cases i <;> simp [hy0, hyperbolicSplitting]
  -- Otherwise `L` is the line of `y`, and isotropy of `y` says that `j` times its slope is real.
  by_contra hy0
  apply hL
  have h_real : j * y (Sum.inr ()) / y (Sum.inl ()) ∈ maximalRealSubfield E :=
    mem_maximalRealSubfield_iff_star_eq.mpr <| by simpa [mulVec, hy0, dotProduct, field,
      add_eq_zero_iff_neg_eq, j_ne_zero, mul_add, sum_add_distrib] using (L.prop y).mp hy y hy
  refine ⟨⟨_, h_real⟩, eq_of_le fun w hw ↦ ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : Unit → E, (shearSplitting ⟨_, h_real⟩).k.mulVecLin t = w := hw
  have h_smul : w = (t () / y (Sum.inl ())) • y := by
    have hj : (j : E) ≠ 0 := j_ne_zero
    simp [← ht, shearSplitting, field, hyperbolicSplitting, funext_iff]
  rw [h_smul]
  exact L.val.smul_mem _ hy

/-- Let `f` be a test function for the hyperbolic plane and `stdSpace E κ` with Schrödinger function
`Ψ`. Its zero term (the value at `0` in the Schrödinger model) along the isotropic line of
`l + j⁻¹ β k`, the frame of `shearSplitting β`, is `∫ Ψ(x) ψ(β x* x / 2) dx`, with `ψ` the standard
character `stdAddChar E`. -/
lemma New.SiegelWeil.zeroTerm_shearSplitting {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] {f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ))}
    {Ψ : (κ → 𝔸 E) → ℂ}
    (hf : ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x)
    (β : maximalRealSubfield E) :
    (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * ((β : E) * (star x ⬝ᵥ x))) := by
  -- It is the integral of the Schrödinger values for the opposite splitting, which differ from
  -- those for `D` by the character.
  set D : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit := hyperbolicSplitting E Unit
  have h_kCoord :
      kCoord (shearSplitting β).symm = D.kCoord + star (toAdele (j⁻¹ * β.1)) • D.lCoord := by
    simp [kCoord, lCoord, lAdelic, kAdelic, shearSplitting, D, Splitting.symm, Matrix.add_mul,
      (hyperbolicSplitting E Unit).l.map_add, Matrix.map_smulₛₗ _ toAdele]
  -- The opposite splitting has the first frame `k` of `D`, so the two have the same zero term.
  have h_frame : ((shearSplitting β).symm.homSource (stdSpace E κ)).zeroTerm =
      D.homSlice (stdSpace E κ) 0 := by
    rw [homSlice_zero]
    exact (zeroTerm_homSource_congr _ _ D.gram_kk rfl).symm
  -- Write the zero term as an integral of source terms over `x : κ → 𝔸 E`.
  have h_integral : (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f =
      ∫ x : κ → 𝔸 E, θ ((stdSpace E Empty).hom (stdSpace E κ))
        ((shearSplitting β).symm.homSlice (stdSpace E κ) (replicateCol Unit x) f) := by
    have h_mixed : ((shearSplitting β).homSource (stdSpace E κ)).zeroTerm f =
        ∫ y : κ × Unit → 𝔸 E, ((shearSplitting β).symm.homSource (stdSpace E κ)).slice y f :=
      (shearSplitting β).symm.symm_homSource_zeroTerm_eq_integral (stdSpace E κ) f
    have h_source (x : Matrix κ Unit (𝔸 E)) : (shearSplitting β).symm.homSlice (stdSpace E κ) x =
        ((shearSplitting β).symm.homSource (stdSpace E κ)).slice (matrixToVec x) := by
      conv_lhs => rw [← x.one_mul]
      exact (shearSplitting β).symm.homSlice_eq_slice (stdSpace E κ) x
    rw [zeroTerm_lagrangian_eq_theta, h_mixed, ← (θ _).integral_comp_comm (by fun_prop),
      ← (volume_measurePreserving_piCongrLeft _ (.symm (.prodPUnit _))).integral_comp']
    simp only [h_source]
    rfl
  rw [h_integral]
  congr with x
  -- The source term is the character times the value at `0` of the source term for `D`.
  have h_value : D.homSlice (stdSpace E κ) (replicateCol Unit x) f 0 = Ψ x := hf x
  rw [homSlice, h_frame, ContinuousLinearMap.comp_apply, homSlice_rho, h_kCoord]
  simp [trace, Matrix.add_mul, Matrix.mul_assoc, h_value, ← map_mul, ← mul_assoc, mul_comm (Ψ x),
    div_eq_inv_mul, j_ne_zero]

/-- **The Siegel–Weil formula for one vector**, for `stdSpace E κ` of rank at least 3. Let `l`, `k`
be the standard basis of the hyperbolic plane and `j` the purely imaginary element of the Weil data.
The zero terms along the isotropic lines of `l + j⁻¹ β k` (the splittings `shearSplitting β`), for
`β` in the maximal real subfield `E⁺`, are summable in operator norm. For a test function `f` with
Schrödinger function `Ψ` (slices for `hyperbolicSplitting`), the integral over the unitary quotient
(for `quotMeasure`) of the theta value of `ω(1, h) f`, which is `splitWeil (1, h) f`, equals the
total measure times the sum of `Ψ(0)` and these zero terms, which are computed in
`zeroTerm_shearSplitting`. -/
lemma New.SiegelWeil.siegel_weil_one_vector {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] (h_card : 3 ≤ card κ) :
    (Summable fun β : maximalRealSubfield E ↦
      ‖(lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ)‖) ∧
    ∀ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)),
      ∫ h : G E (1 : κ → ℤˣ), ((hyperbolicSpace E Unit).hom (stdSpace E κ)).θ
          (splitWeil (hyperbolicSpace E Unit) (stdSpace E κ) (1, h) f) ∂(stdSpace E κ).quotMeasure =
        (stdSpace E κ).quotMeasure.real Set.univ *
          (mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) 0 f +
            ∑' β : maximalRealSubfield E,
              (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) f) := by
  -- The Siegel–Weil formula sums over all isotropic lines: the line of `k` and the sheared lines.
  set D : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit := hyperbolicSplitting E Unit
  obtain ⟨h_summable, hSW⟩ := siegel_weil (stdSpace E κ) D (by simpa)
  -- The line determines the slope `a` of its frame.
  have h_inj : Injective (lagrangian ∘ shearSplitting (E := E)) := fun a b hab ↦ by
    obtain ⟨t, ht⟩ : ∃ t : Unit → E,
        (shearSplitting a).k.mulVecLin t = (shearSplitting b).k.mulVecLin 1 :=
      hab.ge (LinearMap.mem_range_self _ 1)
    revert ht
    simp +contextual [shearSplitting, hyperbolicSplitting, funext_iff, j_ne_zero]
  have h_ne (β : maximalRealSubfield E) : lagrangian (shearSplitting β) ≠ lagrangian D := fun h ↦ by
    obtain ⟨t, ht⟩ : ∃ t : Unit → E, D.k.mulVecLin t = (shearSplitting β).k.mulVecLin 1 :=
      h.le (LinearMap.mem_range_self _ 1)
    simp [shearSplitting, D, hyperbolicSplitting, funext_iff] at ht
  refine ⟨h_summable.comp_injective h_inj, fun f ↦ ?_⟩
  have h_terms : Summable fun L : Lagrangian (hyperbolicSpace E Unit) ↦
    L.zeroTerm (stdSpace E κ) f :=
    .of_norm_bounded (h_summable.mul_right ‖f‖) fun L ↦ (L.zeroTerm _).le_opNorm f
  have h_support : support (fun L ↦ if L = lagrangian D then 0 else L.zeroTerm (stdSpace E κ) f) ⊆
      Set.range (lagrangian ∘ shearSplitting) :=
    support_subset_iff'.2 fun L hL ↦ ite_eq_left (eq_lagrangian_of_notMem_range_shear hL)
  have h_zero : (lagrangian D).zeroTerm (stdSpace E κ) f = mixedValue (stdSpace E κ) D 0 f := by
    simp [zeroTerm_lagrangian_eq_theta, homSlice, mixedValue]
  -- Split off the line of `k`.
  rw [(hSW f).2, h_terms.tsum_eq_add_tsum_ite (lagrangian D), h_zero, ← h_inj.tsum_eq h_support]
  simp only [Function.comp_apply, h_ne, ite_false]

/-! ### The vectors of one norm, detected by a phase -/

/-- With `R = E⁺` the maximal real subfield of `E`, let `ι` be the diagonal map from `R` to the
product of the real functions on the places and the self-adjoint finite adeles (`Φ v` is the
embedding at the place `v`). Then there is a bounded measurable `Ω` of volume `|D_E|^(-1/4)` such
that every point has exactly one translate by `R` in `Ω ×ˢ selfAdjointCodifferent E 1`, where
`selfAdjointCodifferent E 1` is the group of self-adjoint finite adeles in the inverse different. -/
lemma New.exists_fundamentalDomain_real {E : Type} [Field E] [CMType E] [WeilData E]
    (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
    (ι_fst : ∀ (a : maximalRealSubfield E) (v : InfinitePlace E), (ι a).1 v = (Φ v a).re)
    (ι_snd : ∀ a : maximalRealSubfield E, ((ι a).2 : 𝔸f E) = (a : E)) :
    ∃ Ω : Set (InfinitePlace E → ℝ),
      MeasurableSet Ω ∧
      Bornology.IsBounded Ω ∧
      √√|NumberField.discr E| * volume.real Ω = 1 ∧
      ∀ x : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E),
        ∃! a : maximalRealSubfield E, ι a + x ∈ Ω ×ˢ selfAdjointCodifferent E 1 := by
  let R : Subfield E := maximalRealSubfield E
  -- `selfAdjointCodifferent E 1` meets `R` in its inverse different `J`: as `E / R` is unramified,
  -- the different of `E` is the extension of that of `R`.
  let J : (FractionalIdeal (nonZeroDivisors (𝓞 R)) R)ˣ :=
    .mk0 (differentIdeal ℤ (𝓞 R))⁻¹ (by simp [differentIdeal_ne_bot])
  have h_meet (a : R) : (ι a).2 ∈ selfAdjointCodifferent E 1 ↔ a ∈ J.val := by
    -- Both sides say that `d a` is integral, for `d` in the different of `E`, resp. of `R`.
    suffices (∀ d ∈ Ideal.map (algebraMap (𝓞 R) (𝓞 E)) (differentIdeal ℤ (𝓞 R)),
        ((d : E) : 𝔸f E) * (a : E) ∈ Ô E) ↔
        ∀ d ∈ differentIdeal ℤ (𝓞 R), (((d : R) : E) : 𝔸f E) * (a : E) ∈ Ô E by
      simp [J, mem_inv_iff, ← algebraMap_mem_Ô, forall_ψf_mul_eq_one_iff, mul_comm a,
        ← IsIntegralClosure.isIntegral_iff (R := ℤ),
        ← isIntegral_algebraMap_iff (A := R) (B := E), R, mul_comm (ι a).2.val,
          selfAdjointCodifferent,
        differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 R) (𝓞 E), differentIdeal_ne_bot]
      rwa [ι_snd]
    -- The condition is linear, so it may be checked on generators of the extended ideal.
    let M : Ideal (𝓞 E) := (Subalgebra.toSubmodule ⟨_, coe_mem_Ô (E := E)⟩).comap
      (.toSpanSingleton (𝓞 E) (𝔸f E) ((a : E) : 𝔸f E))
    exact Ideal.map_le_iff_le_comap (K := M)
  -- `R + selfAdjointCodifferent E 1` is everything: with `c = stdLattice.traceOneAdele`, if
  -- `c z - a` is integral, then so is `z - (a + star a)`, because `c + star c = 1`.
  have h_span (z : selfAdjoint (𝔸f E)) : ∃ a : R, z - (ι a).2 ∈ selfAdjointCodifferent E 1 := by
    obtain ⟨a, ha⟩ := exists_sub_mem_Ô (stdLattice.traceOneAdele * z.val)
    refine ⟨Algebra.trace R E a, fun x hx ↦ ψf_eq_one_of_mem (mul_mem ?_ hx)⟩
    simpa [← add_mul, ← map_add, sub_add_sub_comm, ← trace_maximalRealSubfield_eq_add_star, ι_snd,
      R,
      z.2.star_eq] using add_mem ha (star_mem_Ô ha)
  obtain ⟨e, he, h_re⟩ := exists_mixedEquiv_maximalRealSubfield (E := E)
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ :=
    exists_fundDomain_prod ι (selfAdjointCodifferent E 1) J h_meet
    h_span e he fun a ↦ (h_re a).trans (funext fun v ↦ (ι_fst a v).symm)
  refine ⟨Ω, hΩ, h_bdd, ?_, h_unique⟩
  -- The volume of `Ω` is `N(J) √|D_R| = |D_R|^{-1/2}`, and `|D_E| = D_R²`.
  simp [h_vol, J, Int.norm_eq_abs, ← cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq, field, R,
    sqrt_sq_eq_abs,
    coeIdeal_absNorm, absNorm_differentIdeal R, measureReal_def, discr_ne_zero]

/-- An adele of the real subfield `E⁺`, given by its real components and its finite part, as a
self-adjoint adele of `E`. -/
noncomputable def New.realAdele {E : Type} [Field E] [CMType E]
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : 𝔸 E :=
  (fun v ↦ z.1 v, z.2)

open scoped Classical in
/-- There are an injective additive map `ι` from `E⁺` to pairs of real components and self-adjoint
finite adeles, compatible with the diagonal embedding through `realAdele`, and a bounded set `Ω` of
real components such that `Ω ×ˢ selfAdjointCodifferent E 1` (the second factor is the inverse
different) is a fundamental domain for the image of `ι`. For self-adjoint `β`, the integral over it
of `z ↦ ψ(z β / 2)`, times `|D_E|^(1/4)`, is `1` if `β = 0` and `0` otherwise. -/
lemma New.exists_isAddFundamentalDomain_realAdele (E : Type) [Field E] [CMType E] [WeilData E] :
    ∃ (ι : maximalRealSubfield E →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E))
      (Ω : Set (InfinitePlace E → ℝ)),
      Injective ι ∧
      (∀ (a : maximalRealSubfield E) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)),
        realAdele (ι a + z) = toAdele (a : E) + realAdele z) ∧
      Bornology.IsBounded Ω ∧
      IsAddFundamentalDomain ι.range (Ω ×ˢ selfAdjointCodifferent E 1) (volume.prod volume) ∧
      ∀ β : E, star β = β → (√√|discr E| : ℂ) * ∫ z in Ω ×ˢ selfAdjointCodifferent E 1,
        (stdAddChar E ((2⁻¹ : E) * (realAdele z * β)) : ℂ) ∂volume.prod volume =
        if β = 0 then 1 else 0 := by
  -- `r` passes from the self-adjoint adeles of `E` to pairs.
  let R : Subfield E := maximalRealSubfield E
  let r (x : selfAdjoint (𝔸 E)) : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) :=
    (fun v ↦ ((x : 𝔸 E).1 v).re, ⟨(x : 𝔸 E).2, congrArg Prod.snd x.2.star_eq⟩)
  have realAdele_add (x : selfAdjoint (𝔸 E))
      (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      realAdele (r x + z) = x + realAdele z := by
    ext v
    · simp [realAdele, r, conj_eq_iff_re.1 (congrFun (congrArg Prod.fst x.2.star_eq) v)]
    · simp [realAdele, r]
  let ι : R →+ (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) :=
    .mk' (fun a ↦ r ⟨toAdele a, (star_toAdele _).trans (by simp [star])⟩) (by simp [r, funext_iff])
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ :=
    exists_fundamentalDomain_real ι (fun _ _ ↦ rfl) fun _ ↦ rfl
  have h_inj : Injective ι := by simp [Injective, ι, r]
  let s : R ≃+ ι.range := ι.ofInjective h_inj
  have : Countable ι.range := s.surjective.countable
  let μ : Measure ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) := volume.prod volume
  have h_fund : IsAddFundamentalDomain ι.range (Ω ×ˢ selfAdjointCodifferent E 1) μ :=
    .mk' (hΩ.prod (isOpen_selfAdjointCodifferent ..).measurableSet).nullMeasurableSet
      fun x ↦ s.existsUnique_congr_right.1 (h_unique x)
  refine ⟨ι, Ω, h_inj, fun a z ↦ realAdele_add _ z, h_bdd, h_fund, fun β hβ ↦ ?_⟩
  split_ifs with hβ0
  · simpa [hβ0, μ, measureReal_def, Set.univ_inter] using congrArg ((↑) : ℝ → ℂ) h_vol
  -- Translating `z` by `t + star t` multiplies the integral by `stdAddChar(βt)`. If the integral
  -- is not zero, then `stdAddChar(βt) = 1` for all adeles `t`, so `β = 0`.
  contrapose hβ0
  refine IsDualFamily.eq_zero_of_forall_eq_one (B₀ := ratAdeles E) β fun t ↦
    (right_eq_mul₀ (right_ne_zero_of_mul hβ0)).1 ?_
  let χ (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : ℂ :=
    stdAddChar E ((2⁻¹ : E) * (realAdele z * β))
  let w : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) := r ⟨t + star t, .add_star_self t⟩
  have h_periodic (a : ι.range) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      χ (a +ᵥ z) = χ z := by
    obtain ⟨_, b, rfl⟩ := a
    simp [χ, ι, realAdele_add, AddSubgroup.vadd_def, add_mul, mul_add, ← toAdele.map_mul,
      -map_mul, map_add_eq_mul]
  have h_shift (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      χ (w + z) = stdAddChar E (β * t) * χ z := by
    rw [← stdAddChar_inv_two_mul_add_star]
    simp [χ, w, realAdele_add, hβ, -map_mul, add_mul, mul_add, mul_comm _ t, map_add_eq_mul]
  open scoped Pointwise in
  calc ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ z ∂μ
      = ∫ z in w +ᵥ Ω ×ˢ (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))), χ z ∂μ :=
        h_fund.setIntegral_eq (h_fund.vadd_of_comm w) h_periodic
    _ = ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ (w + z) ∂μ :=
        (measurePreserving_vadd w μ).setIntegral_image_emb (measurableEmbedding_addLeft w) _ _
    _ = stdAddChar E (β * t) * ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, χ z ∂μ := by
        simp_rw [h_shift, integral_const_mul]

/-- An adelic isometry keeps the norm of a rational vector: for `h` in the adelic unitary group and
a rational `ξ`, the vector `h⁻¹ ξ` has the norm `ξ* ξ`, read as a principal adele. -/
lemma New.star_adeleMatrix_mulVec_dotProduct {E κ : Type} [Field E] [CMType E] [Fintype κ]
    [DecidableEq κ] (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) :
    star (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) ⬝ᵥ h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ =
      toAdele (star ξ ⬝ᵥ ξ) := by
  -- These are the coordinates of `ξ` at the point of the space moved by `h`.
  have h_move : star (((stdSpace E κ).move h).vecAtPoint ξ) ⬝ᵥ
      ((stdSpace E κ).move h).vecAtPoint ξ = toAdele (star ξ ⬝ᵥ ξ) := by
    simpa using ((stdSpace E κ).move h).stdForm_vecAtPoint ξ ξ
  rw [vecAtPoint_move] at h_move
  simpa [vecAtPoint] using h_move

/-- Unfolding over a fundamental domain `D` of a countable group `Γ` of translations, enumerated by
`e`: if `P (e i +ᵥ z) = T i (F z)` for continuous linear functionals `T i` with summable norms and
`F` is integrable on `D`, then `P` is integrable and `∫ P = ∑' i, T i (∫_D F)`. -/
lemma New.integrable_and_integral_eq_tsum_of_fundamentalDomain {A X I : Type*} [AddCommGroup A]
    [MeasurableSpace A] {μ : Measure A} {Γ : AddSubgroup A} [Countable Γ] [MeasurableConstVAdd Γ A]
    [VAddInvariantMeasure Γ A μ] {D : Set A} (hD : IsAddFundamentalDomain Γ D μ)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (e : I ≃ Γ) {T : I → X →L[ℂ] ℂ}
    (hT : Summable fun i : I ↦ ‖T i‖) {F : A → X} (hF : IntegrableOn F D μ) {P : A → ℂ}
    (hP_meas : AEStronglyMeasurable P μ) (hPF : ∀ (i : I) (z : A), P (e i +ᵥ z) = T i (F z)) :
    Integrable P μ ∧ ∫ z, P z ∂μ = ∑' i : I, T i (∫ z in D, F z ∂μ) := by
  have h_int : Integrable P μ := by
    refine ⟨hP_meas, ?_⟩
    calc ∫⁻ z, ‖P z‖ₑ ∂μ = ∑' i : I, ∫⁻ z in D, ‖T i (F z)‖ₑ ∂μ := by
          simp [hD.lintegral_eq_tsum'', ← e.tsum_eq, hPF]
      _ ≤ ∑' i : I, ∫⁻ z in D, ‖T i‖ₑ * ‖F z‖ₑ ∂μ := by
          gcongr with i z
          exact (T i).le_opENorm _
      _ < ⊤ := by
          simpa [lintegral_const_mul', ENNReal.tsum_mul_right] using
            ENNReal.mul_lt_top hT.tsum_ofReal_lt_top hF.2
  refine ⟨h_int, ?_⟩
  simp [hD.integral_eq_tsum'' P h_int, ← e.tsum_eq, hPF, (T _).integral_comp_comm hF]

open scoped Classical in
/-- **The Fourier coefficient at `α` of the Siegel–Weil formula for one vector.** Let `κ` have at
least 3 elements. Let `Ψ` be the Schrödinger function of a datum `f` on `Hom` from the hyperbolic
plane to the standard definite space `stdSpace E κ` (J = 1, the form being the sum of the norms of
the coordinates). Let `α ≠ 0` lie in `E⁺`, and for an adele `z` of `E⁺` let
`P z = ∫ Ψ(x) ψ(z (x* x - α) / 2) dx`. Then `P` is integrable. The sum of `Ψ(h⁻¹ ξ)` over the
rational `ξ` with `ξ* ξ = α` converges and is a function on the unitary quotient of `stdSpace E κ`,
and its mean is `|D_E|^(1/4) ∫ P`. The measure of `z` is Lebesgue measure at the infinite places and
gives the codifferent the volume `1`; the factor `|D_E|^(1/4)` makes the covolume of `E⁺` equal to
`1`. -/
lemma New.SiegelWeil.siegel_weil_fourierCoeff {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] [DecidableEq κ] (h_card : 3 ≤ card κ)
    (f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ))) {Ψ : (κ → 𝔸 E) → ℂ}
    (hf : ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x)
    {α : E} (hα : star α = α) (hα_ne : α ≠ 0)
    {P : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E) → ℂ}
    (hP : ∀ z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E), P z =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α)))) :
    let σ (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) : ℂ :=
      if star ξ ⬝ᵥ ξ = α then Ψ (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) else 0
    Integrable P (volume.prod volume) ∧
    (∀ h : G E (1 : κ → ℤˣ), Summable (σ h)) ∧
    ((stdSpace E κ).Γ.FixesLeft fun h : G E (1 : κ → ℤˣ) ↦ ∑' ξ : κ → E, σ h ξ) ∧
    ∫ h : G E (1 : κ → ℤˣ), ∑' ξ : κ → E, σ h ξ ∂(stdSpace E κ).quotMeasure =
      (stdSpace E κ).quotMeasure.real Set.univ * (√√|discr E| *
        ∫ z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E), P z ∂volume.prod volume) := by
  -- Apply the Siegel–Weil formula for one vector to `g`, the integral over a fundamental domain of
  -- `E⁺` in its adeles of the twists of `f` by the unipotent elements `n(z)`.
  intro σ
  set D : (hyperbolicSpace E Unit).Splitting (stdSpace E Empty) Unit := hyperbolicSplitting E Unit
  let R : Subfield E := maximalRealSubfield E
  obtain ⟨ι, Ω, ι_inj, realAdele_add, h_bdd, h_fund, h_orth⟩ :=
    exists_isAddFundamentalDomain_realAdele E
  set μ : Measure ((InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) := volume.prod volume
  let s : R ≃+ ι.range := ι.ofInjective ι_inj
  have : Countable ι.range := s.surjective.countable
  -- `twist z = stdAddChar(-zα/2) ω(n(z)) f` multiplies the Schrödinger function by
  -- `stdAddChar(z(x*x - α)/2)`.
  let twist (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)) :=
    (stdAddChar E ((2⁻¹ : E) * (realAdele z * α)))⁻¹ •
      splitWeil (hyperbolicSpace E Unit) (stdSpace E κ) (D.radicalElement 0 (realAdele z • 1), 1) f
  have h_twist (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) (x : κ → 𝔸 E) :
      mixedValue (stdSpace E κ) D (replicateCol Unit x) (twist z) =
        Ψ x * stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α))) := by
    rw [← hf]
    simp [twist, homSlice_radicalElement, mul_sub, mixedValue, Circle.smul_def, trace,
      map_sub_eq_div,
      div_eq_inv_mul]
    ring
  -- The zero term of `twist z` along the line of `β` is `P (β + z)`, as `stdAddChar(βα/2) = 1`.
  have h_term (β : R) (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
      P (s β +ᵥ z) = (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) (twist z) := by
    have h_shift : realAdele (s β +ᵥ z) = toAdele (β : E) + realAdele z := realAdele_add β z
    rw [hP, zeroTerm_shearSplitting (h_twist z), h_shift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_sub, ← map_mul, ← mul_assoc, div_eq_inv_mul, add_mul, mul_add, map_sub_eq_div,
      map_add_eq_mul]
    ring
  have h_twist_int : IntegrableOn twist (Ω ×ˢ selfAdjointCodifferent E 1) μ := by
    refine IntegrableOn.mono_set ?_ (Set.prod_mono subset_closure subset_rfl)
    exact (Continuous.continuousOn (by fun_prop [realAdele])).integrableOn_compact
      (h_bdd.isCompact_closure.prod (isCompact_selfAdjointCodifferent E isUnit_one))
  obtain ⟨h_summable, hSW⟩ := siegel_weil_one_vector (E := E) h_card
  -- Unfold the integral of `P` over `R`.
  have P_meas : AEStronglyMeasurable P μ := by
    have P_eq : P = fun z ↦ (lagrangian (shearSplitting 0)).zeroTerm (stdSpace E κ) (twist z) :=
      funext fun z ↦ by simpa only [s.map_zero, zero_vadd] using h_term 0 z
    rw [P_eq]
    exact Continuous.aestronglyMeasurable (by fun_prop [realAdele])
  obtain ⟨P_int, P_unfold⟩ : Integrable P μ ∧ ∫ z, P z ∂μ =
      ∑' β : R, (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ)
        (∫ z in Ω ×ˢ selfAdjointCodifferent E 1, twist z ∂μ) :=
    integrable_and_integral_eq_tsum_of_fundamentalDomain h_fund s.toEquiv h_summable h_twist_int
      P_meas h_term
  -- By orthogonality only the rational vectors of norm `α` survive the integral over `z`.
  let g : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)) :=
    (√√|discr E| : ℂ) • ∫ z in Ω ×ˢ selfAdjointCodifferent E 1, twist z ∂μ
  have hg (ξ : κ → E) (h : G E (1 : κ → ℤˣ)) :
      mixedValue (stdSpace E κ) D (replicateCol Unit (1 *ᵥ toAdele ∘ ξ))
        (splitWeil (hyperbolicSpace E Unit) (stdSpace E κ) (1, h) g) = σ h ξ := by
    have h_selfAdjoint : star (star ξ ⬝ᵥ ξ - α) = star ξ ⬝ᵥ ξ - α := by
      simp [hα, ← star_dotProduct]
    simp_rw [one_mulVec, mixedValue_splitWeil, ← replicateCol_mulVec, g, map_smul,
      ← (mixedValue (stdSpace E κ) D _).integral_comp_comm h_twist_int, h_twist, σ,
      star_adeleMatrix_mulVec_dotProduct, ← map_sub, integral_const_mul]
    rw [smul_eq_mul, mul_left_comm, h_orth (star ξ ⬝ᵥ ξ - α) h_selfAdjoint]
    simp [sub_eq_zero]
  -- So the sum of `σ h` over the rational vectors is the theta value of `ω(1, h) g`.
  have hasSum_σ (h : G E (1 : κ → ℤˣ)) : HasSum (σ h)
      (((hyperbolicSpace E Unit).hom (stdSpace E κ)).θ
        (splitWeil (hyperbolicSpace E Unit) (stdSpace E κ) (1, h) g)) := by
    let col : (κ → E) ≃ Matrix κ Unit E :=
      ⟨replicateCol Unit, fun x ↦ xᵀ (), fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (col.hasSum_iff.2 (D.hasSum_theta_homSlice (stdSpace E κ) _)).congr_fun
      fun ξ ↦ (hg ξ h).symm
  -- The value of `g` at `0` vanishes as `α ≠ 0`, and its zero terms unfold the integral of `P`.
  have h_zero : mixedValue (stdSpace E κ) D 0 g = 0 := by
    simpa [σ, hα_ne.symm, mk_one_one] using hg 0 1
  have zero_terms : ∑' β : R, (lagrangian (shearSplitting β)).zeroTerm (stdSpace E κ) g =
      √√|discr E| * ∫ z, P z ∂μ := by simp [g, P_unfold, tsum_mul_left, R]
  simp only [(hasSum_σ _).tsum_eq]
  refine ⟨P_int, fun h ↦ (hasSum_σ h).summable, fun γ hγ h ↦ ?_, ?_⟩
  · exact (pairThetaKer (hyperbolicSpace E Unit) (stdSpace E κ) _ 1).swap.theta_rat_mul γ hγ h
  · rw [hSW g, h_zero, zero_add, zero_terms]

/-! ### The factors at the infinite places and the class sum -/

/-- The density of `Φ₀` at `α`: the condition `x* x = α` is detected by the phase
`ψ_f(z (x* x - α) / 2)`, integrated over the self-adjoint finite adeles `z`. The measure of `z`
gives the codifferent the volume `1`, and that of each coordinate of `x` gives `Ô` the volume
`volÔ E`. -/
noncomputable def New.normDensity {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    (Φ₀ : (κ → 𝔸f E) → NNReal) (α : 𝔸f E) : ℂ :=
  ∫ z : selfAdjoint (𝔸f E), ∫ x : κ → 𝔸f E,
    (ψf E ((2⁻¹ : E) * (z.1 * (star x ⬝ᵥ x - α))) : ℂ) ∂volume.withDensity fun x ↦ Φ₀ x

/-- For every Schwartz–Bruhat function `Φ₀` on the finite vectors there is a test function `f` on
`Hom` from the hyperbolic plane to `stdSpace E κ` (the space with form x*x) with the following
property. Its value `mixedValue` at the column `x`, in the Schrödinger model attached to
`hyperbolicSplitting` (the splitting with `l` the first and `k` the second basis vector), is
`exp (-∑ᵥ (x*x)ᵥ) Φ₀(x_f)`. This is a Gaussian at infinity times `Φ₀` at the finite places. -/
lemma New.SiegelWeil.exists_mixedValue_eq_gaussian_mul {E κ : Type} [Field E] [CMType E]
    [WeilData E]
    [Fintype κ] [DecidableEq κ] {Φ₀ : (κ → 𝔸f E) → ℂ} (hΦ₀ : IsSchwartzBruhat Set.univ Φ₀) :
    ∃ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)), ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f =
        cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) * Φ₀ fun i : κ ↦ (x i).2 := by
  classical
  let γ (x : κ → 𝔸 E) : ℂ := cexp (-∑ v, ((star x ⬝ᵥ x).1 v).re)
  -- `S`: the functions `φ` of finite vectors such that `γ φ` is the model of some datum.
  let S : Submodule ℂ ((κ → 𝔸f E) → ℂ) :=
    .comap (.pi fun x ↦ γ (xᵀ ()) • .proj fun i ↦ (x i ()).2)
      (LinearMap.pi fun x ↦
        (mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) x).toLinearMap).range
  -- `Φ₀` is a combination of cosets, so it is enough to treat these.
  suffices coset_mem : ∀ (u : (𝔸f E)ˣ) (z : κ → 𝔸f E), cosetIndicator Set.univ u z ∈ S by
    obtain ⟨f, hf⟩ : Φ₀ ∈ S :=
      hΦ₀.mem_of_cosets S fun _ _ ↦ ⟨⊤, by simp, fun u z _ _ ↦ coset_mem u z⟩
    exact ⟨f, fun x ↦ congrFun hf (replicateCol _ x)⟩
  intro u z
  -- A coset comes from a translate of `ω g vacElem` with `g` adapted to `star t` for a scalar `t`,
  -- which is `u⁻¹` up to `WeilData.α` at the finite places and scales the vacuum to `γ` at
  -- infinity.
  obtain ⟨t, ht⟩ : IsUnit ((fun w ↦ √(2 * π * (Φ w j).im)⁻¹, (WeilData.α * u⁻¹).1) : 𝔸 E) := by
    simp [Prod.isUnit_iff, Pi.isUnit_iff, ne_of_gt, im_pos, pi_pos]
  let D := (hyperbolicSplitting E Unit).homSource (stdSpace E κ)
  obtain ⟨g, hg, -⟩ := D.exists_isAdapted_and_frame_eq (star t • 1)
  let V := (hyperbolicSpace E Unit).hom (stdSpace E κ)
  obtain ⟨c, hc, h_vac⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ x : κ × Unit → 𝔸 E,
    Splitting.slice x (V.ω g V.vacElem) =
      (c * (‖vacuumFn ((star t • 1)ᴴ *ᵥ x)‖ : ℂ) ^ 2) •
        ((stdSpace E Empty).hom (stdSpace E κ)).vacElem :=
    hg.slice_omega_vacElem
  refine ⟨c⁻¹ • ϱ _ (D.lAdelic *ᵥ fun i ↦ (0, -z i.1)) (ω _ g (vacElem _)), funext fun x ↦ ?_⟩
  -- The source term is the mixed term at `x` read as a vector, which `h_vac` evaluates.
  have h_source : (hyperbolicSplitting E Unit).homSlice (stdSpace E κ) x =
      D.slice (matrixToVec x) := by
    simpa using (hyperbolicSplitting E Unit).homSlice_eq_slice (stdSpace E κ) x
  suffices h_norm : (‖vacuumFn (t • (matrixToVec x + fun i ↦ (0, -z i.1)))‖ : ℂ) ^ 2 *
        ((stdSpace E Empty).hom (stdSpace E κ)).vacElem 0 =
      γ (xᵀ ()) * cosetIndicator Set.univ u z fun i ↦ (x i ()).2 by
    simpa [h_source, D, V, h_vac, mixedValue, smul_mulVec, hc, mul_assoc] using h_norm
  -- The vacuum is the indicator of `Ô` at the finite places and a Gaussian at infinity.
  simp [ht, vacElem_apply_eq_prod_lineTheta, γ, vacuumFn, mem_integralBox, matrixToVec,
    apply_ite norm,
    mul_assoc, sub_eq_add_neg, mul_pow, ne_of_gt, ← ofReal_pow, ← Real.exp_nat_mul, dotProduct,
    sum_comm (γ := κ), sum_prod_type, Unique.forall_iff, Units.smul_def, im_pos, le_of_lt, pi_pos,
    Complex.exp_neg, mul_add, mul_sum, norm_exp, Circle.norm_coe, funext_iff, fst_sum,
    conj_mul']
  split_ifs
  · simp [univ_eq_empty]
  · simp

/-- Laplace's integral for 1/Γ: for an integer k ≥ 1 and real x ≥ 0, the integral over real z of
e^{2πixz} (1 + 2πiz)^{−(k+1)} equals x^k e^{−x} / k!. -/
lemma New.integral_fourierChar_mul_inv_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    ∫ z : ℝ, 𝐞 (x * z) * ((1 + 2 * π * Complex.I * z : ℂ) ^ (k + 1))⁻¹ =
      x ^ k * cexp (-x) / k ! := by
  -- The function `g` is the Fourier transform of the density `p` (`laplace_pow`); invert.
  let g (z : ℝ) : ℂ := ((1 + 2 * π * .I * z) ^ (k + 1))⁻¹
  let p (t : ℝ) : ℂ := toNNReal t ^ k * cexp (-t) / k.factorial
  have hg : g = 𝓕 p := by
    ext z
    calc g z = (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ k * cexp (-(1 + 2 * π * .I * z) * t)) / k ! := by
          rw [laplace_pow (by simp) k, div_div_cancel_left' (mod_cast k.factorial_ne_zero)]
      _ = 𝓕 p z := by
          rw [fourier_eq', ← integral_div, ← integral_indicator measurableSet_Ioi]
          congr with t
          rcases lt_or_ge 0 t with ht | ht
          · simp [p, ht, ht.le, Complex.exp_add, add_mul, Complex.exp_neg]
            ring_nf
          · simp [p, ht, Nat.one_le_iff_ne_zero.mp hk]
  -- The density is integrable because its integral `g 0 = 1` is not zero.
  have h_ne : 𝓕 p 0 ≠ 0 := by simp [← hg, g]
  have p_int : Integrable p := .of_integral_ne_zero (by simpa [fourier_eq] using h_ne)
  -- As `k + 1 ≥ 2`, we have `‖g z‖ ≤ (1 + (2 π z) ^ 2)⁻¹`.
  have h_norm (z : ℝ) : ‖g z‖ ≤ (1 + (2 * π * z) ^ 2)⁻¹ := calc
    ‖g z‖ = (√(1 + (2 * π * z) ^ 2) ^ (k + 1))⁻¹ := by simp [g, norm_eq_sqrt_sq_add_sq]
    _ ≤ (√(1 + (2 * π * z) ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by simp [sq_nonneg]) (Nat.succ_le_succ hk))
    _ = (1 + (2 * π * z) ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have g_int : Integrable g := (integrable_inv_one_add_sq.comp_mul_left' two_pi_pos.ne').mono'
    (by fun_prop) (.of_forall h_norm)
  have h_inv : 𝓕⁻ g x = p x := by
    rw [hg, p_int.fourierInv_fourier_eq (by rwa [← hg]) (by fun_prop)]
  simpa [fourierInv_eq, hx, g, p, Circle.smul_def] using h_inv

/-- For `n ≥ 2` and `a ≥ 0`, the integral over real `t` of `𝐞 (a t)` times the `n`-th power of the
Gaussian integral `∫_ℂ exp (-(1 + 2πit) |w|²) dw` is `πⁿ aⁿ⁻¹ e^(-a) / (n-1)!`, by Laplace's
integral for 1/Γ. This is Fourier inversion for the fiber integrals of `exp (-x* x)` on `ℂⁿ`: the
sphere `x* x = a` has the mass `πⁿ aⁿ⁻¹ / (n-1)!` for the measure `dx / d(x* x)`. -/
lemma New.integral_fourierChar_mul_gaussian_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, 𝐞 (a * t) * (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * t) * ‖w‖ ^ 2)) ^ n =
      π ^ n / (n - 1)! * a ^ (n - 1) * cexp (-a) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have h_gauss (t : ℝ) : ∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * t) * ‖w‖ ^ 2) =
      π * (1 + 2 * π * Complex.I * t)⁻¹ := by
    rw [integral_cexp_neg_mul_sq_norm (by simp)]
    simp [division_def]
  simp_rw [h_gauss, mul_pow, inv_pow, mul_left_comm _ ((π : ℂ) ^ (k + 1)), integral_const_mul,
    integral_fourierChar_mul_inv_pow (show 1 ≤ k by omega) ha, Nat.add_sub_cancel]
  ring

/-- By Fubini, the integral over the adelic vectors `x` of the Gaussian times `Φ₀`, twisted by the
phase `ψ (z (x* x - α) / 2)`, with `ψ = stdAddChar E` and `z` read as an adele by `realAdele` (real
components at the infinite places, `z.2` at the finite ones), is the product over the real
components `t` of `z` of `𝐞 (α t)` times a Gaussian integral over `ℂⁿ`, times the integral over the
finite adelic vectors. Here `α` at an infinite place `v` is read as the real part of its embedding
`Φ v α` of the CM type. -/
lemma New.integral_gaussian_mul_stdAddChar {E κ : Type} [Field E] [CMType E] [WeilData E]
    [Fintype κ] (Φ₀ : LocallyConstant (κ → 𝔸f E) NNReal) (α : E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) :
    ∫ x : κ → 𝔸 E, cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) *
        Φ₀ (fun i : κ ↦ (x i).2) *
        stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α))) =
      (∏ v : InfinitePlace E, 𝐞 ((Φ v α).re * z.1 v) *
          (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖w‖ ^ 2)) ^ card κ) *
        ∫ x : κ → 𝔸f E, (ψf E ((2⁻¹ : E) * (z.2.1 * (star x ⬝ᵥ x - α))) : ℂ)
          ∂volume.withDensity fun x : κ → 𝔸f E ↦ Φ₀ x := by
  -- Both sides are one integral over the vectors of pairs (infinite part, finite part).
  have h_infinite : ∏ v : InfinitePlace E, 𝐞 ((Φ v α).re * z.1 v) *
        (∫ w : ℂ, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖w‖ ^ 2)) ^ card κ =
      ∫ y : κ → InfinitePlace E → ℂ, (∏ v, (𝐞 ((Φ v α).re * z.1 v) : ℂ)) *
        ∏ i, ∏ v, cexp (-(1 + 2 * π * Complex.I * z.1 v) * ‖y i v‖ ^ 2) := by
    rw [prod_mul_distrib, prod_pow, ← integral_fintype_prod_volume_eq_prod,
      ← integral_fintype_prod_volume_eq_pow, ← integral_const_mul]
  rw [h_infinite, integral_withDensity_eq_integral_smul Φ₀.continuous.measurable,
    ← integral_prod_mul, ← Measure.volume_eq_prod,
    ← (volume_measurePreserving_arrowProdEquivProdArrow ..).integral_comp']
  congr with x
  simp [MeasurableEquiv.arrowProdEquivProdArrow, dotProduct, stdAddChar, realAdele, map_ofNat,
    fourierChar, ← Complex.exp_add, ← Complex.exp_sum, mul_mul_mul_comm _ (Φ₀ _ : ℂ),
    sum_comm (γ := κ), ← ofReal_pow, sum_mul, ← sum_neg_distrib, ← sum_add_distrib,
    NNReal.smul_def, fst_sum, conj_mul', mul_sum, snd_sum]
  -- It remains to compare the exponents at each infinite place.
  refine .inl (congrArg cexp ?_)
  simp only [ofReal_pow]
  congr with v
  simp [← mul_sum]
  ring

/-- Let `c` be a function on the finite unitary group `Gf E κ` of x*x that is right invariant under
a level `K` (an open subgroup of the stabilizer `K₀` of the standard lattice) and, read on the
adelic group, left invariant under the rational points `Γ`. Its class sum is the index
`stdLevelIndex K = [K₀ : K]` times its integral over the adelic quotient, for the measure
`quotMeasure`. -/
lemma New.classSum_eq_mul_integral {E κ : Type} [Field E] [CMType E] [Fintype κ] [DecidableEq κ]
    (K : Subgroup (Gf E κ)) [hK : IsLevel K] {c : Gf E κ → ℝ}
    (left : (stdSpace E κ).Γ.FixesLeft fun h : G E 1 ↦ c h.2)
    (right : ∀ k ∈ K, ∀ x : Gf E κ, c (x * k) = c x) :
    classSum stdRatPoints K c =
      stdLevelIndex K * ∫ x : G E 1, c x.2 ∂(stdSpace E κ).quotMeasure := by
  have h_level : K ≤ rightStabilizer c := right
  have h_left : (stdSpace E κ).Γf.FixesLeft c := by
    rintro _ ⟨γ, rfl⟩ g
    exact left _ ⟨γ, rfl⟩ (1, g)
  rw [← classIntegral_eq_classSum h_level]
  exact Space.classIntegral_eq_integral ⟨h_left, Subgroup.isOpen_mono h_level hK.isOpen⟩ K

open scoped Classical in
/-- **Vectors of one norm.** Let `n = card κ ≥ 3`, let `K` be a level (an open subgroup of the
stabilizer of `Ôⁿ` in the finite adelic unitary group), `Φ₀ ≥ 0` locally constant, `K`-invariant and
of compact support, and `α ∈ E⁺` totally positive. The sum of `Φ₀(h⁻¹ x)` over the `x ∈ Eⁿ` with
`x* x = α` converges. Its class sum of level `K` (the sum over the classes, weighted by the inverse
orders of their automorphism groups) is the class sum of `1` times `|D_E|^(1/4)`, times the factors
`πⁿ τ(α)^(n-1) / (n-1)!` over the infinite places (where `τ = Φ v` is the embedding of the CM type
at the place `v`), times the density `New.normDensity` of `Φ₀` at `α`. That density is the integral
of `Φ₀(x) ψ_f(z (x* x - α) / 2)` over the finite vectors `x` and the self-adjoint finite adeles `z`,
with the codifferent of volume `1` and `Ô` of volume `volÔ E`.

This is Siegel's formula for the mean number of vectors of given norm (Weil's Siegel–Weil formula
for one vector, value by value), for the definite form `x* x` of rank at least 3 over a CM field. -/
lemma New.classSum_eq_mul_normDensity {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    [DecidableEq κ] (h_card : 3 ≤ card κ) (K : Subgroup (Gf E κ)) [hK : IsLevel K]
    (Φ₀ : LocallyConstant (κ → 𝔸f E) NNReal)
    (hΦ₀_inv : ∀ k ∈ K, ∀ x : κ → 𝔸f E, Φ₀ ((k : Matrix κ κ (𝔸f E)) *ᵥ x) = Φ₀ x)
    (hΦ₀ : HasCompactSupport Φ₀) {α : E} (hα : star α = α)
    (hα_pos : ∀ v : InfinitePlace E, 0 < (Φ v α).re) :
    let σ (h : Gf E κ) (x : κ → E) : NNReal :=
      if star x ⬝ᵥ x = α then
        Φ₀ (((h⁻¹ : Gf E κ) : Matrix κ κ (𝔸f E)) *ᵥ fun i : κ ↦ (x i : 𝔸f E))
      else 0
    (∀ h : Gf E κ, Summable (σ h)) ∧
    ((classSum stdRatPoints K fun h : Gf E κ ↦ (∑' x : κ → E, σ h x : NNReal) : ℝ) : ℂ) =
      (classSum stdRatPoints K 1 * √√|NumberField.discr E| *
        ∏ v : InfinitePlace E,
          π ^ card κ / (card κ - 1)! * (Φ v α).re ^ (card κ - 1) : ℝ) *
        normDensity Φ₀ α := by
  -- Take the Fourier coefficient at `α` of the Siegel–Weil formula for one vector, applied to `Φ₀`
  -- times the Gaussian, and compute the integrals at the real places.
  intro σ
  have hΦ₀_sb : IsSchwartzBruhat Set.univ fun x : κ → 𝔸f E ↦ ((Φ₀ x : NNReal) : ℂ) :=
    { idem_smul := by simp
      locally_constant := Φ₀.isLocallyConstant.comp fun t : NNReal ↦ (t : ℂ)
      compact_support := ⟨tsupport Φ₀, hΦ₀, fun x hx ↦ subset_tsupport Φ₀ (by simpa using hx)⟩ }
  let Ψ (x : κ → 𝔸 E) : ℂ :=
    cexp (-∑ v : InfinitePlace E, ((star x ⬝ᵥ x).1 v).re) * Φ₀ fun i : κ ↦ (x i).2
  -- `Ψ` is the Schrödinger function of a datum `f`.
  obtain ⟨f, hf⟩ : ∃ f : 𝒮 ((hyperbolicSpace E Unit).hom (stdSpace E κ)), ∀ x : κ → 𝔸 E,
      mixedValue (stdSpace E κ) (hyperbolicSplitting E Unit) (replicateCol Unit x) f = Ψ x :=
    exists_mixedValue_eq_gaussian_mul hΦ₀_sb
  -- The integral over `x` is the product `P` of real factors `gauss v` and of `F`.
  let F (z : selfAdjoint (𝔸f E)) : ℂ := ∫ x : κ → 𝔸f E,
    (ψf E ((2⁻¹ : E) * (z.1 * (star x ⬝ᵥ x - α))) : ℂ) ∂volume.withDensity fun x ↦ Φ₀ x
  let gauss (v : InfinitePlace E) (t : ℝ) : ℂ :=
    𝐞 ((Φ v α).re * t) * (∫ w : ℂ, cexp (-(1 + 2 * π * .I * t) * ‖w‖ ^ 2)) ^ card κ
  let P (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : ℂ := (∏ v, gauss v (z.1 v)) * F z.2
  have hP (z : (InfinitePlace E → ℝ) × selfAdjoint (𝔸f E)) : P z =
      ∫ x : κ → 𝔸 E, Ψ x * stdAddChar E ((2⁻¹ : E) * (realAdele z * (star x ⬝ᵥ x - α))) :=
    (integral_gaussian_mul_stdAddChar Φ₀ α z).symm
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα_pos
  obtain ⟨-, h_summable, h_left, h_mean⟩ := siegel_weil_fourierCoeff h_card f hf hα hα_ne hP
  -- On the vectors of norm `α` the Gaussian is the constant `c`.
  let c : ℂ := cexp (-∑ v : InfinitePlace E, (Φ v α).re)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have h_value (h : G E (1 : κ → ℤˣ)) (ξ : κ → E) :
      (if star ξ ⬝ᵥ ξ = α then Ψ (h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) else 0) = c * σ h.2 ξ := by
    have h_finite : (fun i : κ ↦ ((h⁻¹.adeleMatrix *ᵥ toAdele ∘ ξ) i).2) =
        ↑(h.2⁻¹ : Gf E κ) *ᵥ fun i : κ ↦ (ξ i : 𝔸f E) :=
      funext fun i ↦ by simp [mulVec, dotProduct, snd_sum]
    by_cases hξ : star ξ ⬝ᵥ ξ = α
    · simp only [Ψ, star_adeleMatrix_mulVec_dotProduct, h_finite]
      simp [hξ, c, σ]
    · simp [hξ, σ]
  have σ_summable (h : G E (1 : κ → ℤˣ)) : Summable fun ξ : κ → E ↦ (σ h.2 ξ : ℂ) := by
    simpa only [h_value, summable_mul_left_iff hc] using h_summable h
  refine ⟨fun h ↦ mod_cast σ_summable (1, h), ?_⟩
  let C : ℝ := ∏ v : InfinitePlace E, π ^ card κ / (card κ - 1)! * (Φ v α).re ^ (card κ - 1)
  -- `∫ gauss v` is `πⁿ` times Laplace's integral with `k = n - 1` at `(Φ v α).re`.
  have h_real : ∫ z, P z ∂volume.prod volume = c * (C * normDensity Φ₀ α) := by
    have h_gauss (v : InfinitePlace E) : ∫ t, gauss v t =
        π ^ card κ / (card κ - 1)! * (Φ v α).re ^ (card κ - 1) * cexp (-(Φ v α).re) :=
      integral_fourierChar_mul_gaussian_pow (by omega) (hα_pos v).le
    rw [normDensity, integral_prod_mul (fun z : InfinitePlace E → ℝ ↦ ∏ v, gauss v (z v)) F,
      integral_fintype_prod_volume_eq_prod]
    simp [h_gauss, c, C, prod_mul_distrib, ← Complex.exp_sum]
    ring
  have h_int : ∫ h : G E (1 : κ → ℤˣ), ∑' ξ : κ → E, (σ h.2 ξ : ℂ) ∂(stdSpace E κ).quotMeasure =
      (stdSpace E κ).quotMeasure.real Set.univ * (√√|discr E| * (C * normDensity Φ₀ α)) := by
    simp only [h_value, tsum_mul_left, integral_const_mul] at h_mean
    rwa [h_real, mul_left_comm _ c, mul_left_comm _ c, mul_right_inj' hc] at h_mean
  -- Class sums are integrals over the quotient, up to the index of `K`.
  have h_coe (h : Gf E κ) : ((∑' ξ : κ → E, σ h ξ : NNReal) : ℂ) = ∑' ξ : κ → E, (σ h ξ : ℂ) := by
    norm_cast
  have sum_left : (stdSpace E κ).Γ.FixesLeft fun h : G E (1 : κ → ℤˣ) ↦
      ((∑' ξ : κ → E, σ h.2 ξ : NNReal) : ℝ) := fun γ₀ hγ₀ h ↦ by
    simpa only [← ofReal_inj, h_coe, h_value, tsum_mul_left, mul_right_inj' hc]
      using h_left γ₀ hγ₀ h
  have σ_right (k : Gf E κ) (h_mem : k ∈ K) (h : Gf E κ) : σ (h * k) = σ h := by
    have h_inv (x : κ → 𝔸f E) : Φ₀ ((k : Matrix κ κ (𝔸f E))⁻¹ *ᵥ x) = Φ₀ x := by
      simpa using hΦ₀_inv k⁻¹ (K.inv_mem h_mem) x
    simp [← mulVec_mulVec, σ, h_inv, Matrix.mul_inv_rev]
  have sum_right (k : Gf E κ) (h_mem : k ∈ K) (h : Gf E κ) :
      ((∑' ξ : κ → E, σ (h * k) ξ : NNReal) : ℝ) = (∑' ξ : κ → E, σ h ξ : NNReal) := by
    rw [σ_right k h_mem h]
  rw [classSum_eq_mul_integral K sum_left sum_right,
    classSum_eq_mul_integral K (c := 1) (by simp) (by simp)]
  simp [← integral_complex_ofReal, h_coe, h_int, C, mul_assoc]

end OneVector

/-! ## Estimate for the ratio of consecutive masses -/

section MassRatio

open NumberField Real MeasureTheory Set New stdLattice Matrix

/-- Siegel's formula for the vectors of norm `1` in `L = Ô^(j+1)`, `j ≥ 2`: `mass_j` is `mass_{j+1}`
times `|D_E|^(1/4) (π^(j+1) / j!)^f` times the density of the indicator of `L` at `1` (see
`New.normDensity`). Here `mass_j` is the mass of the genus of `O_E^j`, `f` is the number of
infinite places and `rd_E` the root discriminant, so `|D_E| = (rd_E^f)²`. -/
lemma New.mass_eq_mass_succ_mul_normDensity (E : Type) [Field E] [CMType E] [WeilData E] {j : ℕ}
    (hj : 2 ≤ j) :
    (mass E j : ℂ) = mass E (j + 1) * √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
      (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
      normDensity ((stdLattice E (Fin j ⊕ Unit) : Set (Fin j ⊕ Unit → 𝔸f E)).indicator 1) 1 := by
  classical
  let L : Set (Fin j ⊕ Unit → 𝔸f E) := stdLattice E (Fin j ⊕ Unit)
  let χ : LocallyConstant (Fin j ⊕ Unit → 𝔸f E) NNReal :=
    LocallyConstant.indicator 1 (U := L) ⟨isCompact_stdLattice.isClosed, isOpen_stdLattice⟩
  have h_inv : ∀ k ∈ stdLevel E (Fin j ⊕ Unit), ∀ y : Fin j ⊕ Unit → 𝔸f E, χ (↑k *ᵥ y) = χ y :=
    fun _ hk _ ↦ if_congr (mulVec_mem_intVectors_iff hk) rfl rfl
  have h_card : 3 ≤ Fintype.card (Fin j ⊕ Unit) := by simpa using Nat.succ_le_succ hj
  have h_compact : HasCompactSupport χ := .intro isCompact_stdLattice fun _ h ↦ ite_eq_right h
  obtain ⟨-, formula⟩ := classSum_eq_mul_normDensity h_card (stdLevel E (Fin j ⊕ Unit)) χ h_inv
    h_compact
    (star_one E) (by simp)
  -- The two class sums are `mass E j` and `mass E (j + 1)`; write the number of vectors of norm
  -- `1` as a sum to match the left side.
  have count (s : Set (Fin j ⊕ Unit → E)) : (s.ncard : ℝ) = ∑' x, s.indicator 1 x :=
    .trans (by simp) (tsum_subtype s 1)
  have h_classSum : classSum stdRatPoints (stdLevel E (Fin j ⊕ Unit))
    (fun h ↦ ↑(∑' x : Fin j ⊕ Unit → E,
      if star x ⬝ᵥ x = 1 then χ (↑(h⁻¹ : Gf E (Fin j ⊕ Unit)) *ᵥ fun i ↦ x i) else 0)) =
      mass E j := by
    simpa [χ, L, normOneLatticeVectors, Function.comp_def, count, indicator, apply_ite,
      NNReal.coe_tsum, coe_stdLattice, ← ite_and] using classSum_card_norm_one_eq_mass E j
  rw [h_classSum, show ⇑χ = L.indicator 1 from rfl] at formula
  simpa [L, classSum_stdRatPoints_eq_mass, abs_discr_eq_rootDiscr_pow, div_pow] using formula

/-- The density of the indicator of `L = Ôⁿ` at `1` (`New.normDensity`) is close to
`vol L = volÔ E ^ n`, with `volÔ E` the measure of `Ô`: if it is `x · vol L ≠ 0`, then
`|x - 1| ≤ 2^(-u-1)`, for `n ≥ 4 u + 12` and `8 f ≤ 2^u`, with `f` the number of infinite
places. -/
lemma New.norm_sub_one_le_of_normDensity_eq {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {u : ℕ} (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hn : 4 * u + 12 ≤ Fintype.card n)
    {x : ℂ} (x_ne : x ≠ 0)
    (hx : normDensity ((stdLattice E n : Set (n → 𝔸f E)).indicator 1) 1 =
      x * volÔ E ^ Fintype.card n) :
    ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ := by
  -- The density is `∫ F`, where `F z` is the Gauss sum of `L` at `z`.
  let F (z : selfAdjoint (𝔸f E)) : ℂ := ∫ y in (stdLattice E n : Set (n → 𝔸f E)),
    (ψf E ((2⁻¹ : E) * (z.1 * (star y ⬝ᵥ y - 1))) : ℂ)
  have h_integral : ∫ z, F z = x * volÔ E ^ Fintype.card n := by
    rw [← hx, normDensity]
    have h_density : (fun y : n → 𝔸f E ↦
        (((stdLattice E n : Set (n → 𝔸f E)).indicator 1 y : NNReal) : ENNReal)) =
        (stdLattice E n : Set (n → 𝔸f E)).indicator 1 :=
      funext (ENNReal.coe_indicator _ _)
    rw [h_density, withDensity_indicator_one isOpen_stdLattice.measurableSet]
  have F_int : Integrable F := .of_integral_ne_zero (by simp [h_integral, x_ne])
  let C : Set (selfAdjoint (𝔸f E)) := selfAdjointCodifferent E 1
  have meas : MeasurableSet C := (isOpen_selfAdjointCodifferent E 1).measurableSet
  -- The Gauss sum bound `∫ ‖F‖ ≤ ζ(2u + 5) vol L`, where `ζ(2u + 5) ≤ 1 + 2⁻¹ ^ (u + 1)` by `hu`.
  have zeta : idealZeta (Ô E) (u + 1 + u + 4) ^ 1 ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) :=
    idealZeta_intAdeles_pow_le (u + 1) (by grind [finrank_eq_two_mul_card_infinitePlace])
  have gauss : ∫⁻ z, ‖F z‖ₑ ≤ idealZeta (Ô E) (u + 1 + u + 4) * volÔ E ^ Fintype.card n :=
    lintegral_gauss_sum_le_idealZeta (le_two_of_pow_le_ofReal zeta) (by omega) 1
  -- On `C`, of measure `1`, the character is trivial on `L`, so `F = vol L` there:
  -- `y* y - 1 = t + t̄` with `t = (y* y - 1) * traceOneAdele` integral, and
  -- `ψf E ((w + w̄) / 2) = ψf E w` (`ψf_inv_two_mul_add_star`) for `w = z t`.
  have main : ∫ z in C, F z = volÔ E ^ Fintype.card n := by
    have F_eq (z : selfAdjoint (𝔸f E)) (hz : z ∈ C) :
        F z = ∫ _ in (stdLattice E n : Set (n → 𝔸f E)), ((1 : Circle) : ℂ) := by
      refine setIntegral_congr_fun isOpen_stdLattice.measurableSet fun y hy ↦ congrArg _ ?_
      have ht : (star y ⬝ᵥ y - 1) * traceOneAdele ∈ Ô E :=
        mul_mem (sub_mem (star_dotProduct_mem hy hy) (one_mem _)) traceOneAdele_mem
      simpa [← mul_add, ← star_dotProduct] using (ψf_inv_two_mul_add_star _).trans (hz _ ht)
    simpa [C, coe_stdLattice, volume_pi_pi, Measure.real, Set.univ_inter] using
      setIntegral_congr_fun (μ := volume) meas F_eq
  -- The part of `∫ F` off `C` is `(x - 1) vol L`; in `gauss` the part on `C` uses up `vol L`.
  have h_compl : ∫ z in Cᶜ, F z = (x - 1) * volÔ E ^ Fintype.card n := by
    rw [setIntegral_compl meas F_int, h_integral, main, sub_one_mul]
  have h_bound : ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤
      .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n :=
    calc ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤ (∫⁻ z in C, ‖F z‖ₑ) + ∫⁻ z in Cᶜ, ‖F z‖ₑ :=
        add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _)
      _ = ∫⁻ z, ‖F z‖ₑ := lintegral_add_compl _ meas
      _ ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n := by
        grw [gauss, ← zeta, pow_one]
  rw [main, h_compl] at h_bound
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  simpa (disch := finiteness) [rd_pos, abs_of_pos, volÔ_eq, ← ENNReal.toReal_le_toReal,
    ENNReal.toReal_add, add_mul] using h_bound

/-- **Masses.** The logarithm of `mass_{j+1} / mass_j`, the ratio of the masses of the genera of
`O_E^(j+1)` and `O_E^j`, is `f log (rd_E^(j+1/2) j! / (2π)^(j+1))` up to `2 / 2^u`, for
`j ≥ 4 u + 12` and `8 f ≤ 2^u`. Here `f` is the number of infinite places and `rd_E` the root
discriminant. This is an approximate form of the mass formula for unitary groups (Shimura 1997). -/
lemma New.abs_log_mass_ratio_sub_le (E : Type) [Field E] [CMType E] [WeilData E] (j u : ℕ)
    (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) :
    |log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤
      2 / 2 ^ u := by
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have mass_succ : 0 < mass E (j + 1) := mass_pos E (j + 1)
  -- Write the density as `x · vol L`; it is not zero, as `mass E j ≠ 0`.
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x * volÔ E ^ Fintype.card (Fin j ⊕ Unit) =
      normDensity ((stdLattice E (Fin j ⊕ Unit) : Set (Fin j ⊕ Unit → 𝔸f E)).indicator 1) 1 :=
    mul_right_surjective₀ (by simp) _
  have siegel : (mass E j : ℂ) = mass E (j + 1) * √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
      (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
      (x * volÔ E ^ Fintype.card (Fin j ⊕ Unit)) := by
    rw [hx, mass_eq_mass_succ_mul_normDensity E (by omega : 2 ≤ j)]
  have x_ne : x ≠ 0 := fun h ↦ (mass_pos E j).ne' (by simpa [h] using siegel)
  have near : ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ :=
    norm_sub_one_le_of_normDensity_eq hu (by simpa using hj.trans j.le_succ) x_ne hx.symm
  -- Take logarithms in Siegel's formula, with `vol L = ((rootDiscr E / 2) ^ f)⁻¹ ^ (j + 1)`: the
  -- difference in the claim is `-log ‖x‖`.
  have h_diff : log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π)) = -log ‖x‖ := by
    have h_log : log ‖(mass E j : ℂ)‖ = log ‖(mass E (j + 1) : ℂ) *
        √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
        (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
        (x * volÔ E ^ Fintype.card (Fin j ⊕ Unit))‖ := by
      rw [← siegel]
    simp (disch := positivity) [volÔ_eq, abs_of_pos, log_mul, log_div, log_sqrt] at h_log ⊢
    linarith
  -- Finally `|log ‖x‖| ≤ 3 / 2 * ‖x - 1‖`, as `‖x - 1‖ ≤ 1 / 2`.
  have half : ‖x - 1‖ ≤ 1 / 2 := near.trans (by simp [field, pow_succ, one_le_pow₀])
  rw [h_diff, abs_neg]
  calc |log ‖x‖| = |(Complex.log (1 + (x - 1))).re| := by rw [add_sub_cancel, Complex.log_re]
    _ ≤ 3 / 2 * ‖x - 1‖ :=
      (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_half_le_self half)
    _ ≤ 4 * (2 ^ (u + 1))⁻¹ := mul_le_mul (by norm_num) near (norm_nonneg _) (by norm_num)
    _ = 2 / 2 ^ u := by ring

end MassRatio

end GrhPort4

-- New.Spanning.Frames.FiberMeasures
section GrhPort5

/-!
# Fiber measures of the standard form, and the top quadric by its last entry

At a finite place and in rank at least two, the volume of `κ → A` disintegrates along `ω ↦ ω* ω`
into the fiber measures `Place.normFiberMeasure`. The main result,
`HyperbolicBasis.integral_floorQuadricMeasure_top`, writes the measure of the quadric of vectors of
norm `-N` in `X₀ ⊕ A z` as an integral, over the last entry `t = ⟨z, y⟩` of a vector `y`, of the
fiber measures of the spheres `ω* ω = t t̄ / N - N` in `X₀`.

Notions from other files:

* `Place A`: a locally compact star ring with Haar volume, a multiplicative `modulus`, skew unit
  `δ = skewUnit` and Haar measure `skewMeasure` on the skew elements; `IntegralPlace A` is a finite
  place, or a finite set of finite places read as one ring.
* `P.IsDisintegration μ J l`: the measures `l b`, for skew `b`, are the fiber measures of `μ` on the
  quadrics `x* J x = δ⁻¹ b` and depend continuously on `b`.
* `flatChart S b`, `P.quadricMeasure S b`: coordinates and measure on the quadric of norm `δ⁻¹ b`
  for `planeSumGram S`, the Gram matrix of a hyperbolic plane plus `S`.
* `latticeMiddleGram 𝔰 N`: the Gram matrix of `X₀ ⊕ A z`, where `X₀` has an orthonormal basis `x_i`
  indexed by `𝔰.κ` and `z` has norm `-N`, `N = π π̄`, in the lattice basis `x_i` (`i ≠ k₀`),
  `v = x_{k₀} / π̄ + z / N`, `z`. For such a Gram matrix `T : 𝔰.Form A`, the matrix `T.splitGram`
  is that of the whole space, with hyperbolic planes added.
* `vectorOfLastEntry π t x`: the vector `y = x - (π π̄)⁻¹ t z` of `X₀ ⊕ A z`, in the lattice basis
  of the whole space. Its pairing `⟨z, y⟩` with the last frame vector `z`, called its last entry, is
  `t`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section
namespace New.Floors
open Matrix MeasureTheory Measure ENNReal NNReal Sum Fintype FloorGroups Place SemilocalField
  Function Filter Topology

section Place
variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [Fintype κ] {𝔰 : Shape} {π : Aˣ} {t : A}

/-- Let the measures `l b`, indexed by the skew elements `b` of the place `A`, disintegrate `μ`
along the form `J`. For a continuous complex function `f` of compact support, the integral of `f`
against `l b` depends continuously on `b`. -/
lemma Place.IsDisintegration.continuous_integral {μ : Measure (ι → A)} {J : Matrix ι ι A}
    {l : skewAdjoint A → Measure (ι → A)} (h : P.IsDisintegration μ J l) {f : (ι → A) → ℂ}
    (hf : Continuous f) (h_supp : HasCompactSupport f) :
    Continuous fun b : skewAdjoint A ↦ ∫ x : ι → A, f x ∂l b := by
  -- Split `f` into real and imaginary parts, and these into positive and negative parts.
  have f_int (b : skewAdjoint A) : Integrable f (l b) :=
    have : IsFiniteMeasureOnCompacts (l b) := h.isFiniteMeasureOnCompacts b
    hf.integrable_of_hasCompactSupport h_supp
  have pos_part (φ : ℂ →L[ℝ] ℝ) :
      Continuous fun b : skewAdjoint A ↦ (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂l b).toReal := by
    have h_supp_pos : HasCompactSupport fun x ↦ (φ (f x)).toNNReal :=
      h_supp.comp_left (g := fun w : ℂ ↦ (φ w).toNNReal) (by simp)
    obtain ⟨h_cont, h_fin⟩ : (Continuous fun b ↦ ∫⁻ x, (φ (f x)).toNNReal ∂l b) ∧
        ∀ b, ∫⁻ x, (φ (f x)).toNNReal ∂l b < ∞ :=
      h.continuous_and_lt_top (by fun_prop) h_supp_pos
    exact continuousOn_toReal.comp_continuous h_cont fun b ↦ (h_fin b).ne
  have real_part (φ : ℂ →L[ℝ] ℝ) : Continuous fun b : skewAdjoint A ↦ ∫ x, φ (f x) ∂l b := by
    have neg_part : Continuous fun b ↦ (∫⁻ x, ENNReal.ofReal (-φ (f x)) ∂l b).toReal := by
      simpa using pos_part (-φ)
    have h_split (b : skewAdjoint A) : ∫ x, φ (f x) ∂l b =
        (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂l b).toReal -
          (∫⁻ x, ENNReal.ofReal (-φ (f x)) ∂l b).toReal :=
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp (f_int b))
    exact ((pos_part φ).sub neg_part).congr fun b ↦ (h_split b).symm
  have h_re : Continuous fun b ↦ ((∫ x, (f x).re ∂l b : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (real_part Complex.reCLM)
  have h_im : Continuous fun b ↦ ((∫ x, (f x).im ∂l b : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (real_part Complex.imCLM)
  exact (h_re.add (h_im.mul_const Complex.I)).congr fun b ↦ integral_re_add_im (f_int b)

variable (κ) in
/-- The fiber measures `dω / d⟨ω, ω⟩` of the standard hermitian form on `κ → A`: the disintegration
of the volume along `ω ↦ ω* ω`, if there is one (it is unique by `IsDisintegration.unique`), and an
arbitrary family otherwise. At a finite place and in rank at least two the disintegration exists
(`IntegralPlace.isDisintegration_normFiberMeasure`), and the measure at `b` lives on the quadric
`ω* ω = δ⁻¹ b`, where `δ = P.skewUnit` (`IntegralPlace.ae_normFiberMeasure_dotProduct_eq`). -/
def Place.normFiberMeasure [DecidableEq κ] : skewAdjoint A → Measure (κ → A) :=
  Classical.epsilon fun l : skewAdjoint A → Measure (κ → A) ↦
    P.IsDisintegration volume (1 : Matrix κ κ A) l

/-- The skew element `δ α`, where `δ = P.skewUnit`, `α = t t̄ / N - N` and `N = π π̄`; it is the
index in `Place.normFiberMeasure` of the sphere `ω* ω = α`. With `z` the last frame vector, of norm
`-N` and orthogonal to `X₀`, the vector `y = ω - N⁻¹ t z` has `⟨z, y⟩ = t`, and it has norm `-N` if
and only if `ω` lies on this sphere. -/
def lastEntrySphereIndex (π : Aˣ) (t : A) : skewAdjoint A :=
  P.skewUnitMul (↑(π * star π)⁻¹ * t * star t - π * star (π : A)) <| by
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- The skew element `lastEntrySphereIndex π t = δ (t t̄ / N - N)`, where `δ = P.skewUnit` and
`N = π π̄`, depends continuously on `t`. -/
@[fun_prop] lemma continuous_lastEntrySphereIndex :
    Continuous (lastEntrySphereIndex π : A → skewAdjoint A) := by
  unfold lastEntrySphereIndex skewUnitMul
  fun_prop

/-- For a unit `u` and an s-finite measure `ζ`, the map
`(t, (s, w), z) ↦ ((s, (w, u t)), z)`, which appends `u t` to the vector `w`, carries
`modulus u • dt` times `ds dw dζ` to the volume of `A × (κ ⊕ Unit → A)` times `ζ`. -/
lemma measurePreserving_append_last {Z : Type} [MeasurableSpace Z] (ζ : Measure Z) [SFinite ζ]
    (u : Aˣ) :
    MeasurePreserving
      (fun ((t, (s, w), z) : A × (A × (κ → A)) × Z) ↦ ((s, w ⊕ᵥ fun _ : Unit ↦ u * t), z))
      ((P.modulus u • volume).prod (volume.prod ζ)) (volume.prod ζ) := by
  classical
  let ν : Measure A := P.modulus u • volume
  have h_scale : MeasurePreserving (fun t : A ↦ u * t) ν volume := by
    refine ⟨by fun_prop, ?_⟩
    calc
      ν.map (fun t : A ↦ u * t) = P.modulus u • (P.modulus u)⁻¹ • volume := by
        simp [ν, (measurable_const_mul (u : A)).aemeasurable, P.map_mul_volume]
      _ = volume := by simp [smul_smul, ENNReal.mul_inv_cancel]
  have h_last : MeasurePreserving (fun (t : A) (_ : Unit) ↦ u * t) ν volume :=
    (volume_preserving_funUnique Unit A).symm.comp h_scale
  have h_join : MeasurePreserving (fun p : (κ → A) × A ↦ p.1 ⊕ᵥ fun _ : Unit ↦ u * p.2)
      (volume.prod ν) volume :=
    measurePreserving_sumElim.comp ((MeasurePreserving.id volume).prod h_last)
  have h_rotate : MeasurePreserving
      (fun (t, s, w) ↦ (s, w, t) : A × A × (κ → A) → A × (κ → A) × A)
      (ν.prod volume) (volume.prod (volume.prod ν)) :=
    (measurePreserving_prodAssoc volume volume ν).comp measurePreserving_swap
  have h_vec : MeasurePreserving
      (fun (t, s, w) ↦ (s, w ⊕ᵥ fun _ ↦ u * t) : A × A × (κ → A) → A × (κ ⊕ Unit → A))
      (ν.prod volume) volume :=
    ((MeasurePreserving.id volume).prod h_join).comp h_rotate
  exact (h_vec.prod (.id ζ)).comp (measurePreserving_prodAssoc ν volume ζ).symm

/-- The top quadric of the form `T.splitGram`: the vectors of `X₀ ⊕ A z`, that is with no component
along the hyperbolic pairs (the indices of floor less than `𝔰.ϱ`), that have the norm of the last
frame vector `z`. -/
def lastVectorQuadric (T : 𝔰.Form A) : Set (𝔰.BesselIndex → A) :=
  {e | (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
    star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z}

/-- For fixed `t`, the map `vectorOfLastEntry π t` is a closed embedding. It sends `x` in
`X₀ = (𝔰.κ → A)` to `x - (π π̄)⁻¹ t z`. -/
lemma isClosedEmbedding_vectorOfLastEntry :
    IsClosedEmbedding (vectorOfLastEntry π t : (𝔰.κ → A) → 𝔰.BesselIndex → A) := by
  -- The coordinates along `X₀` in the standard basis give a continuous left inverse.
  let proj (e : 𝔰.BesselIndex → A) (i : 𝔰.κ) : A :=
    ((besselLatticeBasis 𝔰 π : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ e) (𝔰.indexX₀ i)
  have h_left : LeftInverse proj (vectorOfLastEntry π t) := fun x ↦ by
    have h_std : (besselLatticeBasis 𝔰 π : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ
        vectorOfLastEntry π t x =
          (0 : Fin 𝔰.ϱ → A) ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0) := by
      simp [vectorOfLastEntry]
    ext i
    simp [proj, h_std]
  have h_cont : Continuous proj := by fun_prop
  exact h_left.isClosedEmbedding h_cont (by fun_prop)

end Place

section TailBasis
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {π : Aˣ} {t : A}

variable (𝔰 π) in
/-- The orthonormal basis of `X₀` followed by `π⁻¹ z`, in the coordinates of the lattice basis. -/
def middleBasisMatrix : Matrix 𝔰.MiddleIndex (𝔰.κ ⊕ Unit) A :=
  (middleInclusionMatrix 𝔰 π).fromCols (fromRows 0 (scalar Unit (↑π⁻¹ : A)))

/-- Let `X₀`, of index set `𝔰.κ`, have the orthonormal basis `x_i`, let `z` be orthogonal to `X₀` of
norm `-N`, where `π π̄ = N`, and let `k₀ = 𝔰.k₀` be the marked index. The form
`latticeMiddleGram 𝔰 N` of `X₀ ⊕ A z` is written in the lattice basis `x_i` (`i ≠ k₀`),
`v = x_{k₀} / π̄ + z / N`, `z`. In the basis `middleBasisMatrix`, made of the `x_i` and `π⁻¹ z`,
its Gram matrix is `diag(1, …, 1, -1)`. -/
lemma gram_middleBasisMatrix {N : A} (hN : π * star (π : A) = N) :
    (middleBasisMatrix 𝔰 π)ᴴ * latticeMiddleGram 𝔰 N * middleBasisMatrix 𝔰 π = fromBlocks 1 0 0
      (-1) := by
  have h_inv : star (↑π⁻¹ : A) * star (π : A) = 1 := by rw [← star_mul, π.mul_inv, star_one]
  have h_cancel : star (↑π⁻¹ : A) * N = π := by rw [← hN, mul_left_comm, h_inv, mul_one]
  -- The pairings of the new basis with the lattice basis: only `x_{k₀} = π̄ v - π⁻¹ z` and `π⁻¹ z`
  -- pair with `v` (at the index `k₀`), and only `π⁻¹ z` pairs with `z`.
  have h_pairing : (middleBasisMatrix 𝔰 π)ᴴ * latticeMiddleGram 𝔰 N =
      fromBlocks (Filling.scaleAt (star (↑π⁻¹ : A)) 𝔰.k₀) 0
        (of fun _ j ↦ if j = 𝔰.k₀ then -star (↑π⁻¹ : A) else 0) (of fun _ _ ↦ -(π : A)) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hi : i = 𝔰.k₀ <;> by_cases hj : j = 𝔰.k₀ <;>
        simp [middleBasisMatrix, middleInclusionMatrix, latticeMiddleGram, Matrix.mul_apply, diagonal,
          apply_ite star,
          hi, hj, eq_comm]
    · by_cases hi : i = 𝔰.k₀ <;>
        simp [middleBasisMatrix, middleInclusionMatrix, latticeMiddleGram, Matrix.mul_apply, diagonal,
          apply_ite star,
          h_cancel, hi, eq_comm]
    · simp [middleBasisMatrix, latticeMiddleGram, Matrix.mul_apply]
    · simp [middleBasisMatrix, latticeMiddleGram, Matrix.mul_apply, h_cancel]
  -- Multiply by the new basis: the `x_i` are orthonormal and orthogonal to `π⁻¹ z`, whose norm
  -- is `-π π⁻¹ = -1`.
  rw [h_pairing]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · by_cases hi : i = 𝔰.k₀ <;> by_cases hj : j = 𝔰.k₀ <;>
      simp [middleBasisMatrix, middleInclusionMatrix, Matrix.mul_apply, diagonal, Matrix.one_apply, h_inv, hi, hj,
        eq_comm]
  · simp [middleBasisMatrix, Matrix.mul_apply]
  · by_cases hj : j = 𝔰.k₀ <;>
      simp [middleBasisMatrix, middleInclusionMatrix, Matrix.mul_apply, diagonal, h_inv, hj]
  · simp [middleBasisMatrix, Matrix.mul_apply]

/-- In the basis `middleBasisMatrix`, the orthonormal basis of `X₀` followed by `π⁻¹ z`, the vector
`vectorOfLastEntry π t x = x - (π π̄)⁻¹ t z` has the coordinates `x` on `X₀` and `-π̄⁻¹ t` at
`π⁻¹ z`. The matrix `inclMatrix A (inr ∘ inl)` includes `X₀ ⊕ A z`, the middle block of indices, in
the whole space. -/
lemma vectorOfLastEntry_eq_mulVec (x : 𝔰.κ → A) :
    vectorOfLastEntry π t x =
      inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ middleBasisMatrix 𝔰 π *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ (-(star π)⁻¹ : Aˣ) * t) := by
  -- One case for each kind of index: the `e_a`, the basis of `X₀`, the vector `z`, the `e*_a`.
  ext (a | (k | ⟨⟩) | a)
  · simp [vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct, Matrix.one_apply]
  · simp [middleBasisMatrix, vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct,
    Matrix.one_apply]
  · simp [middleBasisMatrix, vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct,
    Matrix.one_apply,
      mul_assoc, mul_left_comm]
  · simp [vectorOfLastEntry, besselLatticeBasis, inclMatrix, mulVec, dotProduct, Matrix.one_apply]

end TailBasis

variable {A ι κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {𝔰 : Shape} {π : Aˣ} {N : A} {m : ℕ}

/-- At a finite place and in rank at least two, the fiber measures `P.normFiberMeasure κ`
disintegrate the volume of `κ → A` along the standard form `x ↦ x* x`. -/
lemma IntegralPlace.isDisintegration_normFiberMeasure (h_rank : 2 ≤ card κ) :
    P.IsDisintegration volume (1 : Matrix κ κ A) (P.normFiberMeasure κ) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_rank
  have h_exists : ∃ l : skewAdjoint A → Measure (κ → A),
      P.IsDisintegration volume (1 : Matrix κ κ A) l :=
    ⟨fun b ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·), P.isDisintegration_of_hyperbolic_basis h_rank hB⟩
  unfold Place.normFiberMeasure
  exact Classical.epsilon_spec h_exists

/-- For a basis `B` of the standard form with Gram matrix `planeSumGram 1`, the fiber measure
`P.normFiberMeasure κ b` of `x ↦ x* x` is the image under `B` of the measure `P.quadricMeasure 1 b`
of the flat chart. -/
lemma IntegralPlace.normFiberMeasure_eq_map (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  (P.isDisintegration_normFiberMeasure h_rank).unique
    (P.isDisintegration_of_hyperbolic_basis h_rank hB)

/-- At a finite place and in rank at least two, let the columns of `B` have Gram matrix
`planeSumGram 1` for the standard form `x ↦ x* x`: a hyperbolic pair, then orthonormal vectors. In
this basis `flatChart 1 b` sends coordinates `p = ((t, w), a)`, with `a` skew, to a point of the
quadric of norm `δ⁻¹ b` whenever `t` is a unit. The fiber measure `P.normFiberMeasure κ b` of
`x ↦ x* x` is the image under `p ↦ B (flatChart 1 b p)` of the volume in `(t, w)` times
`P.skewMeasure`, the Haar measure of the place on the skew elements. -/
lemma IntegralPlace.normFiberMeasure_eq_map_flatChart (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) (b : skewAdjoint A) :
    P.normFiberMeasure κ b = (volume.prod P.skewMeasure).map
      fun p : (A × (Fin (card κ - 2) → A)) × skewAdjoint A ↦ B *ᵥ flatChart 1 b p := by
  have hB_meas : Measurable (B *ᵥ ·) := by fun_prop
  have h_chart_meas : Measurable (flatChart (1 : Matrix (Fin (card κ - 2)) _ A) b) := by fun_prop
  rw [P.normFiberMeasure_eq_map h_rank hB, quadricMeasure, Measure.map_map hB_meas h_chart_meas]
  rfl

/-- At the finite place `P`, if `κ` has at least two elements, the fiber measure
`P.normFiberMeasure κ b` of `x ↦ x* x` on `κ → A` lives on the quadric `x* x = δ⁻¹ b`, where
`δ = P.skewUnit`: almost every `x` satisfies this equation. -/
lemma IntegralPlace.ae_normFiberMeasure_dotProduct_eq (h_rank : 2 ≤ card κ) (b : skewAdjoint A) :
    ∀ᵐ x : κ → A ∂P.normFiberMeasure κ b, star x ⬝ᵥ x = (↑P.skewUnit⁻¹ : A) * b := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_rank
  have h_closed : IsClosed {x : κ → A | star x ⬝ᵥ x = (↑P.skewUnit⁻¹ : A) * b} :=
    isClosed_eq (by fun_prop) continuous_const
  -- The chart takes values on the quadric where the parameter `p.1.1` is a unit, so almost surely.
  have h_unit_pair : ∀ᵐ sw : A × (Fin (card κ - 2) → A), IsUnit sw.1 :=
    quasiMeasurePreserving_fst.ae P.ae_isUnit
  have h_unit : ∀ᵐ p : (A × (Fin (card κ - 2) → A)) × skewAdjoint A ∂volume.prod P.skewMeasure,
      IsUnit p.1.1 :=
    quasiMeasurePreserving_fst.ae h_unit_pair
  rw [P.normFiberMeasure_eq_map_flatChart h_rank hB,
    ae_map_iff (by fun_prop) h_closed.measurableSet]
  filter_upwards [h_unit] with p hp
  calc
    star (B *ᵥ flatChart 1 b p) ⬝ᵥ B *ᵥ flatChart 1 b p
      = star (flatChart 1 b p) ⬝ᵥ planeSumGram 1 *ᵥ flatChart 1 b p := by
        rw [← hB, ← mulVec_mulVec, ← star_mulVec_dotProduct]
    _ = (↑P.skewUnit⁻¹ : A) * b := form_flatChart conjTranspose_one hp

/-- Let `π π̄ = N`, let `X₀ = 𝔰.κ → A` have an orthonormal basis of at least two vectors and let `z`
be orthogonal to it, of norm `-N`; `latticeMiddleGram 𝔰 N` is the form of `X₀ ⊕ A z`. For almost
every `x` for the fiber measure `P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)` of `x ↦ x* x`,
which lives on the sphere `x* x = t t̄ / N - N`, the vector `vectorOfLastEntry π t x = x - N⁻¹ t z`
lies on the top quadric `lastVectorQuadric (latticeMiddleGram 𝔰 N)`, that of the vectors of norm
`-N` in `X₀ ⊕ A z`. -/
lemma IntegralPlace.ae_vectorOfLastEntry_mem_lastVectorQuadric (hN : π * star (π : A) = N)
    (h_rank : 2 ≤ card 𝔰.κ) (t : A) :
    ∀ᵐ x : 𝔰.κ → A ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t),
      vectorOfLastEntry π t x ∈ lastVectorQuadric (latticeMiddleGram 𝔰 N) := by
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
  filter_upwards [P.ae_normFiberMeasure_dotProduct_eq h_rank (lastEntrySphereIndex π t)] with x hx
  have h_vanish (i : 𝔰.BesselIndex) (hi : floorOf i < 𝔰.ϱ) : vectorOfLastEntry π t x i = 0 := by
    -- The indices of `X₀ ⊕ A z` have floor at least `𝔰.ϱ`.
    have h_ne (a : 𝔰.MiddleIndex) : i ≠ inr (inl a) := by
      rintro rfl
      cases a <;> simp [floorOf] at hi
    simp [vectorOfLastEntry_eq_mulVec, inclMatrix, mulVec, dotProduct, Matrix.one_apply, h_ne]
  have h_sphere : star x ⬝ᵥ x = ↑(π * star π)⁻¹ * t * star t - N := by
    rw [hx, ← hN]
    simp [lastEntrySphereIndex]
  obtain ⟨h_form, -⟩ : star (vectorOfLastEntry π t x) ⬝ᵥ J *ᵥ vectorOfLastEntry π t x =
      star x ⬝ᵥ x - ↑(π * star π)⁻¹ * t * star t ∧ (J *ᵥ vectorOfLastEntry π t x) 𝔰.z = t :=
    form_vectorOfLastEntry hN
  have h_norm : star (vectorOfLastEntry π t x) ⬝ᵥ J *ᵥ vectorOfLastEntry π t x = J 𝔰.z 𝔰.z :=
    calc
      _ = star x ⬝ᵥ x - ↑(π * star π)⁻¹ * t * star t := h_form
      _ = -N := by rw [h_sphere, sub_sub_cancel_left]
      _ = J 𝔰.z 𝔰.z := by simp [J, splitGram, latticeMiddleGram]
  exact ⟨h_vanish, h_norm⟩

/-- Let `E` be a basis of `X₀ ⊕ A z` that begins with a hyperbolic pair: its Gram matrix for `T` is
`planeSumGram S`, with `S` hermitian and `S * S = 1`. Then the flat chart of `E`, included in the
whole space by the matrix `inclMatrix A (inr ∘ inl)`, carries the product of the volume and of
`P.skewMeasure`, the Haar measure of the skew elements, to the measure
`F.floorQuadricMeasure 𝔰.top b` of the quadric of norm `δ⁻¹ b` in `X₀ ⊕ A z`, `δ = P.skewUnit`.
Here `F` is any basis of `X₀ ⊕ A z` made of `m + 1` hyperbolic pairs and orthonormal vectors
indexed by `ι`, and `T.splitGram`, the form of the whole space, is hermitian and invertible. -/
lemma HyperbolicBasis.measurePreserving_inclMatrix_flatChart {T : 𝔰.Form A}
    [IsHermitianUnit T.splitGram] (F : HyperbolicBasis ι T m) {S : Matrix κ κ A}
    {E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ κ) A} (hE : Eᴴ * T * E = planeSumGram S)
    (h_card : card 𝔰.MiddleIndex = card (Fin 2 ⊕ κ)) (hS : Sᴴ = S) (hS_sq : S * S = 1)
    (b : skewAdjoint A) :
    MeasurePreserving
      (fun p : (A × (κ → A)) × skewAdjoint A ↦ inclMatrix A (inr ∘ inl) *ᵥ E *ᵥ flatChart S b p)
      (volume.prod P.skewMeasure) (F.floorQuadricMeasure 𝔰.top b) := by
  -- Both families of measures disintegrate the volume of `X₀ ⊕ A z`, so they agree.
  let ι₀ : Matrix 𝔰.BesselIndex 𝔰.MiddleIndex A := inclMatrix A (inr ∘ inl)
  have h_form : ι₀ᴴ * T.splitGram * ι₀ = T := gram_inclMatrix (inr ∘ inl) T.splitGram
  have h_left : ι₀ᴴ * ι₀ = 1 := by
    simpa [ι₀, ← ext_iff, Matrix.one_apply] using
      gram_inclMatrix (inr ∘ inl) (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
  have h_chart : P.IsDisintegration (volume.map (ι₀ *ᵥ ·)) T.splitGram
      fun b' : skewAdjoint A ↦ ((P.quadricMeasure S b').map (E *ᵥ ·)).map (ι₀ *ᵥ ·) :=
    (isDisintegration_map_quadricMeasure hE h_card F.modulus_det hS hS_sq).map h_form h_left
  have h_vol : volume.map (ι₀ *ᵥ ·) = floorVolume 𝔰.top :=
    map_inclMatrix_eq_floorVolume (inr ∘ inl)
  have h_floor : P.IsDisintegration (volume.map (ι₀ *ᵥ ·)) T.splitGram
      fun b' : skewAdjoint A ↦ F.floorQuadricMeasure 𝔰.top b' :=
    F.isDisintegration_floorVolume 𝔰.top h_vol
  have h_chart_meas : Measurable (flatChart S b) := by fun_prop
  have h_pres : MeasurePreserving (flatChart S b) (volume.prod P.skewMeasure)
      (P.quadricMeasure S b) :=
    h_chart_meas.measurePreserving _
  have hE_meas : Measurable (E *ᵥ ·) := by fun_prop
  have hι_meas : Measurable (ι₀ *ᵥ ·) := by fun_prop
  rw [h_floor.unique h_chart]
  exact (hι_meas.measurePreserving _).comp ((hE_meas.measurePreserving _).comp h_pres)

/-- Let `π π̄ = N` and `b = -δ N`, where `δ = P.skewUnit`. The form `fromBlocks 1 0 0 (-1)` is an
orthonormal part on `κ` plus a vector of norm `-1`, and its `flatChart` parametrises the quadric of
norm `δ⁻¹ b = -N` of a hyperbolic plane plus this form. At `((s, w ⊕ -π̄⁻¹ t), a)`, this chart,
reindexed by `Equiv.sumAssoc`, equals `flatChart 1 (lastEntrySphereIndex π t) ((s, w), a)`, the
chart of the sphere of norm `t t̄ / N - N`, followed by the last coordinate `-π̄⁻¹ t`. -/
lemma flatChart_comp_sumAssoc (hN : π * star (π : A) = N) {b : skewAdjoint A}
    (hb : (b : A) = P.skewUnit * -N) (t s : A) (w : κ → A) (a : skewAdjoint A) :
    flatChart (fromBlocks 1 0 0 (-1)) b ((s, w ⊕ᵥ fun _ : Unit ↦ (-(star π)⁻¹ : Aˣ) * t), a) ∘
        Equiv.sumAssoc (Fin 2) κ Unit =
      flatChart 1 (lastEntrySphereIndex π t) ((s, w), a) ⊕ᵥ fun _ : Unit ↦
        (-(star π)⁻¹ : Aˣ) * t := by
  set u : Aˣ := -(star π)⁻¹
  let v : κ ⊕ Unit → A := w ⊕ᵥ fun _ : Unit ↦ u * t
  let S : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A := fromBlocks 1 0 0 (-1)
  have h_form : star v ⬝ᵥ S *ᵥ v = star w ⬝ᵥ w - ↑(π * star π)⁻¹ * t * star t :=
    calc
      star v ⬝ᵥ S *ᵥ v = star w ⬝ᵥ w - star (u * t) * (u * t) := by
        simp [v, S, fromBlocks_mulVec, neg_mulVec, dotProduct, sub_eq_add_neg]
      _ = star w ⬝ᵥ w - ↑(π * star π)⁻¹ * t * star t := by
        simp [u, mul_comm, mul_left_comm, mul_assoc]
  -- The two charts solve for the coordinate along the first vector from the same remaining norm.
  have h_norm : (↑P.skewUnit⁻¹ : A) * b - star v ⬝ᵥ S *ᵥ v =
      (↑P.skewUnit⁻¹ : A) * lastEntrySphereIndex π t - star w ⬝ᵥ w := by
    simp only [h_form, hb, lastEntrySphereIndex, skewUnitMul_coe, Units.inv_mul_cancel_left, hN]
    ring
  simp [flatChart, v, S, h_norm, funext_iff]

/-- Let `π π̄ = N`, let `X₀` have rank at least two and let `B` be a basis of `X₀` with Gram matrix
`planeSumGram 1`. Send a pair `(t, p)` to the vector `vectorOfLastEntry π t x = x - N⁻¹ t z`, where
`x` is the point with coordinates `p` in the flat chart of the sphere `x* x = t t̄ / N - N`. This
map carries `(modulus π)⁻¹ dt` times the measure of the chart to `F.floorQuadricMeasure 𝔰.top`, the
measure, defined by a hyperbolic basis `F` of `X₀ ⊕ A z`, of the quadric of vectors of norm
`⟨z, z⟩ = -N`. -/
lemma HyperbolicBasis.measurePreserving_vectorOfLastEntry_flatChart
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    (F : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m)
    (hN : π * star (π : A) = N) (h_rank : 2 ≤ card 𝔰.κ)
    {B : Matrix 𝔰.κ (Fin 2 ⊕ Fin (card 𝔰.κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    MeasurePreserving
      (fun p : A × (A × (Fin (card 𝔰.κ - 2) → A)) × skewAdjoint A ↦
        vectorOfLastEntry π p.1 (B *ᵥ flatChart 1 (lastEntrySphereIndex π p.1) p.2))
      (((P.modulus π)⁻¹ • volume).prod (volume.prod P.skewMeasure))
        (F.floorQuadricMeasure 𝔰.top) := by
  -- The basis `B` of `X₀` and the vector `π⁻¹ z` of norm `-1` form a basis of `X₀ ⊕ A z` that
  -- begins with a hyperbolic pair, so its flat chart gives the quadric measure.
  let extendB : Matrix (𝔰.κ ⊕ Unit) ((Fin 2 ⊕ Fin (card 𝔰.κ - 2)) ⊕ Unit) A := B.fromBlocks 0 0 1
  let fullBasis : Matrix 𝔰.MiddleIndex ((Fin 2 ⊕ Fin (card 𝔰.κ - 2)) ⊕ Unit) A :=
    middleBasisMatrix 𝔰 π * extendB
  have gram_fullBasis : fullBasisᴴ * latticeMiddleGram 𝔰 N * fullBasis =
      fromBlocks (planeSumGram 1) 0 0 (-1) := by
    rw [gram_mul, gram_middleBasisMatrix hN]
    simp [extendB, fromBlocks_conjTranspose, fromBlocks_multiply, hB]
  -- Regroup the indices as the hyperbolic pair and the rest, whose Gram matrix is `restGram`.
  let regroup : (Fin 2 ⊕ Fin (card 𝔰.κ - 2)) ⊕ Unit ≃ Fin 2 ⊕ Fin (card 𝔰.κ - 2) ⊕ Unit :=
    Equiv.sumAssoc (Fin 2) (Fin (card 𝔰.κ - 2)) Unit
  let chartBasis : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ Fin (card 𝔰.κ - 2) ⊕ Unit) A :=
    fullBasis.submatrix id regroup.symm
  let restGram : Matrix (Fin (card 𝔰.κ - 2) ⊕ Unit) (Fin (card 𝔰.κ - 2) ⊕ Unit) A :=
    fromBlocks 1 0 0 (-1)
  have gram_chartBasis :
      chartBasisᴴ * latticeMiddleGram 𝔰 N * chartBasis = planeSumGram restGram :=
    calc
      _ = (fullBasisᴴ * latticeMiddleGram 𝔰 N * fullBasis).submatrix regroup.symm regroup.symm :=
        rfl
      _ = planeSumGram restGram := by simp [gram_fullBasis, restGram, regroup, ← ext_iff, Matrix.one_apply]
  have restGram_herm : restGramᴴ = restGram := by simp [restGram, fromBlocks_conjTranspose]
  have restGram_sq : restGram * restGram = 1 := by simp [restGram, fromBlocks_multiply]
  have h_card : card 𝔰.MiddleIndex = card (Fin 2 ⊕ Fin (card 𝔰.κ - 2) ⊕ Unit) := by
    simp only [card_sum, card_fin, card_unique]
    omega
  have hN_star : star (-N) = -N := by simp [← hN, mul_comm]
  let level : skewAdjoint A := P.skewUnitMul (-N) hN_star
  -- The default index of the quadric measure is `δ ⟨z, z⟩`, and `⟨z, z⟩ = -N`.
  have norm_z : (latticeMiddleGram 𝔰 N).splitGram (𝔰.besselFrame 𝔰.top) (𝔰.besselFrame 𝔰.top) =
      -N := by
    simp [splitGram, latticeMiddleGram]
  have h_level : F.floorQuadricMeasure 𝔰.top = F.floorQuadricMeasure 𝔰.top level := by
    simp only [level, norm_z]
  have h_chart : MeasurePreserving
      (fun p : (A × (Fin (card 𝔰.κ - 2) ⊕ Unit → A)) × skewAdjoint A ↦
        inclMatrix A (inr ∘ inl) *ᵥ chartBasis *ᵥ flatChart restGram level p)
      (volume.prod P.skewMeasure) (F.floorQuadricMeasure 𝔰.top) := by
    rw [h_level]
    exact F.measurePreserving_inclMatrix_flatChart gram_chartBasis h_card restGram_herm
      restGram_sq level
  -- The last coordinate of this chart is `-π̄⁻¹ t`; the others are those of the sphere's chart.
  let scale : Aˣ := -(star π)⁻¹
  have modulus_scale : P.modulus scale = (P.modulus π)⁻¹ :=
    calc
      P.modulus scale = P.modulus ((star π)⁻¹ : Aˣ) := by
        rw [Units.val_neg, (P.modulus_star_and_neg _).2]
      _ = (P.modulus (star (π : A)))⁻¹ := by rw [modulus_inv, Units.coe_star]
      _ = (P.modulus π)⁻¹ := by rw [(P.modulus_star_and_neg _).1]
  have chart_eq_tailVector (t s : A) (w : Fin (card 𝔰.κ - 2) → A) (a : skewAdjoint A) :
      inclMatrix A (inr ∘ inl) *ᵥ chartBasis *ᵥ
          flatChart restGram level ((s, w ⊕ᵥ fun _ : Unit ↦ scale * t), a) =
        vectorOfLastEntry π t (B *ᵥ flatChart 1 (lastEntrySphereIndex π t) ((s, w), a)) := by
    have h_coord : chartBasis *ᵥ flatChart restGram level ((s, w ⊕ᵥ fun _ : Unit ↦ scale * t), a) =
        fullBasis *ᵥ (flatChart 1 (lastEntrySphereIndex π t) ((s, w), a) ⊕ᵥ fun _ : Unit ↦
          scale * t) := by
      rw [submatrix_mulVec_equiv, Equiv.symm_symm, flatChart_comp_sumAssoc hN rfl, comp_id]
    rw [h_coord, vectorOfLastEntry_eq_mulVec, ← mulVec_mulVec]
    simp [extendB, scale, fromBlocks_mulVec]
  rw [← modulus_scale]
  exact (h_chart.comp (measurePreserving_append_last P.skewMeasure scale)).congr (by fun_prop)
    (.of_forall fun ⟨t, ⟨s, w⟩, a⟩ ↦ chart_eq_tailVector t s w a)

/-- Let `A` be a semilocal field with involution, `P` a finite place on it and `π` a unit of `A`
with `π π̄ = N`; multiplication by `π` scales the volume of `A` by `P.modulus π`. The matrix
`latticeMiddleGram 𝔰 N` is the form of `X₀ ⊕ A z` in the lattice basis, where `X₀ = (𝔰.κ → A)` is
the standard hermitian space, of rank at least two, and `z` is orthogonal to it of norm `-N`. The
whole space `𝔰.BesselIndex → A` adds `𝔰.ϱ` hyperbolic planes, and its form is hermitian and
invertible. Let `f` be continuous of compact support on the whole space.
For `t` in `A`, take `(P.modulus π)⁻¹` times the integral of
`f (vectorOfLastEntry π t x) = f (x - N⁻¹ t z)` against the fiber measure
`P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π t)` of the sphere `x* x = t t̄ / N - N` in `X₀`.
This function of `t` is integrable, and its integral is that of `f` against
`F.floorQuadricMeasure 𝔰.top`. The latter has its default index `δ ⟨z, z⟩`, where `δ = P.skewUnit`:
it is the measure on the quadric of vectors of norm `-N` in `X₀ ⊕ A z` defined by a basis `F` made
of `m + 1` hyperbolic pairs and orthonormal vectors indexed by `ι`. -/
theorem HyperbolicBasis.integral_floorQuadricMeasure_top
    [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    (F : HyperbolicBasis ι (latticeMiddleGram 𝔰 N) m) (hN : π * star (π : A) = N)
    (h_rank : 2 ≤ card 𝔰.κ) {f : (𝔰.BesselIndex → A) → ℂ} (hf : Continuous f)
    (h_supp : HasCompactSupport f) :
    Integrable (fun t : A ↦ (P.modulus π)⁻¹.toReal *
        ∫ x : 𝔰.κ → A, f (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
          (lastEntrySphereIndex π t)) ∧
      ∫ t : A, (P.modulus π)⁻¹.toReal *
          ∫ x : 𝔰.κ → A, f (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
            (lastEntrySphereIndex π t) =
        ∫ e : 𝔰.BesselIndex → A, f e ∂F.floorQuadricMeasure 𝔰.top := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix 𝔰.κ (Fin 2 ⊕ Fin (card 𝔰.κ - 2)) A, Bᴴ * B = planeSumGram 1 :=
    P.exists_hyperbolic_basis h_rank
  let K (p : A × (A × (Fin (card 𝔰.κ - 2) → A)) × skewAdjoint A) : 𝔰.BesselIndex → A :=
    vectorOfLastEntry π p.1 (B *ᵥ flatChart 1 (lastEntrySphereIndex π p.1) p.2)
  have h_pres : MeasurePreserving K (((P.modulus π)⁻¹ • volume).prod (volume.prod P.skewMeasure))
      (F.floorQuadricMeasure 𝔰.top) := F.measurePreserving_vectorOfLastEntry_flatChart hN h_rank hB
  have : IsFiniteMeasureOnCompacts (F.floorQuadricMeasure 𝔰.top) :=
    (F.isDisintegration_floorVolume 𝔰.top rfl).isFiniteMeasureOnCompacts _
  have h_int : Integrable (fun p ↦ f (K p))
      (((P.modulus π)⁻¹ • volume).prod (volume.prod P.skewMeasure)) :=
    h_pres.integrable_comp_of_integrable (hf.integrable_of_hasCompactSupport h_supp)
  -- Fubini in the coordinates `(t, p)`; the inner integral is the one over the sphere.
  let G (t : A) : ℂ := ∫ p, f (K (t, p)) ∂volume.prod P.skewMeasure
  have h_sphere (t : A) : ∫ x, f (vectorOfLastEntry π t x) ∂P.normFiberMeasure 𝔰.κ
    (lastEntrySphereIndex π t) = G t := by
    have h_chart_meas : AEMeasurable (fun p ↦ B *ᵥ flatChart 1 (lastEntrySphereIndex π t) p)
        (volume.prod P.skewMeasure) := by fun_prop
    rw [P.normFiberMeasure_eq_map_flatChart h_rank hB]
    exact integral_map h_chart_meas (by fun_prop)
  have G_int : Integrable G := by
    have h_smul : Integrable G ((P.modulus π)⁻¹ • volume) := h_int.integral_prod_left
    have h_ne_zero : (P.modulus π)⁻¹ ≠ 0 := by simp
    have h_ne_top : (P.modulus π)⁻¹ ≠ ∞ := by simp
    exact (integrable_smul_measure h_ne_zero h_ne_top).1 h_smul
  simp only [h_sphere]
  refine ⟨G_int.const_mul _, ?_⟩
  calc
    ∫ t, (P.modulus π)⁻¹.toReal * G t = ∫ t, G t ∂(P.modulus π)⁻¹ • volume := by
      rw [integral_const_mul, integral_smul_measure, Complex.real_smul]
    _ = ∫ p, f (K p) ∂((P.modulus π)⁻¹ • volume).prod (volume.prod P.skewMeasure) :=
      (integral_prod _ h_int).symm
    _ = ∫ e, f e ∂F.floorQuadricMeasure 𝔰.top := by
      rw [← h_pres.map_eq, integral_map h_pres.aemeasurable hf.aestronglyMeasurable]

end New.Floors

end

end GrhPort5

-- New.Spanning.Frames.TopCorrelation
section GrhPort6

/-!
# Scaled orbital integrals of the finite Bessel vector on the floor group

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the scaled orbital integrals `PlaceData.scaledOrbitalIntegral`. These are
normalized orbital integrals of the finite Bessel vector at the elements `w_p l⁻¹` with head `p` and
link `l⁻¹`. It also defines the integrand `PlaceData.unfoldedPairing` of their pairing. At a large
lattice datum it shows three things. The scaled orbital integrals are locally constant in the head
and on the floor group G^(ϱ). They vanish off a compact set. Their pairings are integrable over
`besselH`. It also writes the form `F.floorForm 𝔰.ϱ`, with a weight on the last diagonal entry of
`T.frameGram`, as an integral of these pairings. General lemmas give compactly supported step
extensions of locally constant functions and the nonnegativity of sums of integrals against a
matrix.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_isCompact_scaledOrbitalIntegral_support`: Let
  `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`, a density
  times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the finite Bessel vector of `Z`
  and `w_p` the Weyl element of the head `p`, vanishes for the `l` in the floor group G^(ϱ) outside
  some compact set.
* `New.Floors.IntegralPlace.IsLargeLatticeData.inner_scaledOrbitalIntegral`: At a large lattice
  datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled orbital integrals with
  heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads times the integral
  of the integrand `unfoldedPairing Z p q l` over two copies of the group.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` gives measures on these groups (`F.measureH` on `besselH`) and a congruence
  subgroup `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that it is large lattice data at a
  finite place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
-/

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Set ENNReal SemilocalField FloorGroups InnerProductSpace
  ComplexOrder Function PlaceData Filter Finset

lemma sum_sum_mul_integral {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    (R : Matrix j j ℂ) {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ) :
    ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ =
      ∫ x : X, ∑ a : j, ∑ b : j, R a b * f a b x ∂μ := by
  simp (disch := fun_prop) only [← integral_const_mul, ← integral_finsetSum]

/-- Let `R` be a complex matrix and `f a b` integrable functions. If `∑ a b, R a b * f a b x` is a
nonnegative real for every `x`, then `∑ a b, R a b * ∫ f a b` is a nonnegative real. -/
lemma sum_sum_mul_integral_nonneg {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    {R : Matrix j j ℂ} {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
    (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ := by
  rw [sum_sum_mul_integral R hf]
  exact integral_nonneg h_nonneg

/-- Let `R` be a complex matrix and `f a b` integrable functions. If `∑ a b, R a b * f a b x` is a
nonnegative real for every `x`, then the lower Lebesgue integral of these values is the real part
of `∑ a b, R a b * ∫ f a b`. -/
lemma lintegral_ofReal_re_sum_sum_mul {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X}
    {R : Matrix j j ℂ} {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
    (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x) :
    ∫⁻ x : X, ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * f a b x).re ∂μ =
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ).re := by
  have h_int : Integrable (fun x : X ↦ ∑ a : j, ∑ b : j, R a b * f a b x) μ := by fun_prop
  have h_re : (∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ).re =
      ∫ x : X, (∑ a : j, ∑ b : j, R a b * f a b x).re ∂μ := by
    rw [sum_sum_mul_integral R hf]
    exact (integral_re h_int).symm
  have h_re_nonneg (x : X) : 0 ≤ (∑ a : j, ∑ b : j, R a b * f a b x).re :=
    (Complex.nonneg_iff.1 (h_nonneg x)).1
  rw [h_re]
  exact (ofReal_integral_eq_lintegral_ofReal h_int.re (.of_forall h_re_nonneg)).symm

/-- Let `C` and `L` be compact sets of vectors over `A`, and let `φ` be locally constant along `Q`
at the points of `C`. Then for all scalars `b` near `0` one has `φ (x + b • v) = φ x` whenever
`x ∈ C`, `v ∈ L`, and both `x` and `x + b • v` lie in `Q`. -/
lemma eventually_forall_apply_add_smul_eq {A n : Type} [SemilocalField A] [Fintype n]
    {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L) {φ : (n → A) → ℂ}
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∀ᶠ b : A in nhds 0, ∀ z ∈ C ×ˢ L,
      z.1 ∈ Q → z.1 + b • z.2 ∈ Q → φ (z.1 + b • z.2) = φ z.1 := by
  refine (hC.prod hL).eventually_forall_of_forall_eventually fun (x, v) ⟨hx, _⟩ ↦ ?_
  -- For `(b, x', v')` near `(0, x, v)`, both `x'` and `x' + b • v'` are close to `x`.
  have h_fst : Tendsto (fun ((_, x', _) : A × (n → A) × (n → A)) ↦ x') (nhds (0, x, v)) (nhds x) :=
    continuousAt_snd.fst
  have h_shift : Tendsto (fun ((b, x', v') : A × (n → A) × (n → A)) ↦ x' + b • v')
      (nhds (0, x, v)) (nhds x) :=
    Continuous.tendsto' (by fun_prop) (0, x, v) x (by simp)
  filter_upwards [h_fst (h_loc x hx), h_shift (h_loc x hx)]
    with ⟨b, x', v'⟩ h_at_fst h_at_shift hQ_fst hQ_shift
  exact (h_at_shift hQ_shift).trans (h_at_fst hQ_fst).symm

/-- Let `C` and `L` be compact sets of vectors over a finite place `A`, and let `φ` be locally
constant along `Q` at the points of `C`. Then for some unit `u` one has `φ x = φ y` whenever
`x ∈ Q`, `y ∈ C ∩ Q` and `x - y` lies in `u • L`. -/
lemma exists_unit_forall_apply_eq_of_inv_smul_sub_mem {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] {Q C L : Set (n → A)} (hC : IsCompact C) (hL : IsCompact L)
    {φ : (n → A) → ℂ} (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ u : Aˣ, ∀ x ∈ Q, ∀ y ∈ C ∩ Q, u⁻¹ • (x - y) ∈ L → φ x = φ y := by
  -- Units are dense, since almost every element is a unit.
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ : ∃ b : A, IsUnit b ∧ ∀ z ∈ C ×ˢ L,
      z.1 ∈ Q → z.1 + b • z.2 ∈ Q → φ (z.1 + b • z.2) = φ z.1 :=
    (dense_of_ae P.ae_isUnit).inter_nhds_nonempty
      (eventually_forall_apply_add_smul_eq hC hL h_loc)
  refine ⟨u, fun x hx y ⟨hyC, hyQ⟩ hxy ↦ ?_⟩
  have h_point : y + (u : A) • (u⁻¹ • (x - y)) = x := by simp [← Units.smul_def]
  have h_step : y + (u : A) • (u⁻¹ • (x - y)) ∈ Q → φ (y + (u : A) • (u⁻¹ • (x - y))) = φ y :=
    hu (y, u⁻¹ • (x - y)) ⟨hyC, hxy⟩ hyQ
  rw [h_point] at h_step
  exact h_step hx

/-- Let `φ` be a function on vectors over a finite place `A`, supported in `C ∩ Q` with `C` compact,
locally constant along `Q` at the points of `C`, and invariant on its support under a group `H` of
matrices in `GL n R`, where `R = P.integers` is the ring of integers. Then `φ` agrees on `Q` with a
compactly supported function `Φ` that is invariant under small translations and under `H`. -/
theorem exists_step_function_extension {A n : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] [Fintype n] [DecidableEq n] {G : Subgroup (GL n A)} {H : Subgroup G}
    (hH : H ≤ (intGL n P.integers).subgroupOf G) {Q C : Set (n → A)} (hC : IsCompact C)
    {φ : (n → A) → ℂ} (h_supp : ∀ x : n → A, φ x ≠ 0 → x ∈ C ∩ Q)
    (h_inv : ∀ k ∈ H, ∀ x : n → A, φ x ≠ 0 → φ ((k : GL n A).val *ᵥ x) = φ x)
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ Φ : (n → A) → ℂ,
      HasCompactSupport Φ ∧
      (∀ᶠ v : n → A in nhds 0, ∀ x : n → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ H, ∀ x : n → A, Φ ((k : GL n A).val *ᵥ x) = Φ x) ∧
      ∀ x ∈ Q, Φ x = φ x := by
  classical
  -- Let `L = R ^ n`. For a small unit `u`, `φ` is constant on `(y + u • L) ∩ Q` for `y` in `C ∩ Q`.
  -- Give `Φ` this value on the class `y + u • L` if `φ y ≠ 0`, and `0` on the other classes.
  obtain ⟨hL_open, hL_compact, -⟩ : IsOpen (intVectors P.integers n : Set (n → A)) ∧
      IsCompact (intVectors P.integers n : Set (n → A)) ∧ volume
        (intVectors P.integers n : Set (n → A)) = 1 :=
    P.isOpen_isCompact_volume_intVectors
  obtain ⟨u, hu⟩ : ∃ u : Aˣ, ∀ x ∈ Q, ∀ y ∈ C ∩ Q,
    u⁻¹ • (x - y) ∈ intVectors P.integers n → φ x = φ y :=
    exists_unit_forall_apply_eq_of_inv_smul_sub_mem hC hL_compact h_loc
  let Near (x y : n → A) : Prop := φ y ≠ 0 ∧ u⁻¹ • (x - y) ∈ intVectors P.integers n
  have const (x y : n → A) (hx : x ∈ Q) (hy : Near x y) : φ x = φ y :=
    hu x hx y (h_supp y hy.1) hy.2
  let Φ (x : n → A) : ℂ := if hx : ∃ y : n → A, Near x y then φ hx.choose else 0
  have Φ_eq (x y : n → A) (hy : Near x y) : Φ x = φ y := by
    have hx : ∃ y : n → A, Near x y := ⟨y, hy⟩
    obtain ⟨h_ne, h_int⟩ : Near x hx.choose := hx.choose_spec
    obtain ⟨hy_ne, hy_int⟩ := hy
    have h_diff : u⁻¹ • (hx.choose - y) ∈ intVectors P.integers n := by
      simpa [smul_sub] using sub_mem hy_int h_int
    exact (dite_eq_left hx).trans (const hx.choose y (h_supp hx.choose h_ne).2 ⟨hy_ne, h_diff⟩)
  have Φ_zero (x : n → A) (hx : ¬∃ y : n → A, Near x y) : Φ x = 0 := dite_eq_right hx
  -- `Φ x'` equals `Φ x` as soon as the near points of `x` and `x'` correspond with equal values.
  have Φ_congr (x x' : n → A) (h : ∀ y : n → A, Near x y → ∃ y' : n → A, Near x' y' ∧ φ y' = φ y)
      (h' : ∀ y' : n → A, Near x' y' → ∃ y : n → A, Near x y) : Φ x' = Φ x := by
    by_cases hx : ∃ y : n → A, Near x y
    · obtain ⟨y, hy⟩ : ∃ y : n → A, Near x y := hx
      obtain ⟨y', hy', h_eq⟩ : ∃ y' : n → A, Near x' y' ∧ φ y' = φ y := h y hy
      rw [Φ_eq x y hy, Φ_eq x' y' hy', h_eq]
    · rw [Φ_zero x hx, Φ_zero x' fun ⟨y', hy'⟩ ↦ hx (h' y' hy')]
  have move (k : G) (hk : k ∈ H) (x y : n → A) (hy : Near x y) :
      Near ((k : GL n A).val *ᵥ x) ((k : GL n A).val *ᵥ y) ∧
        φ ((k : GL n A).val *ᵥ y) = φ y := by
    obtain ⟨hy_ne, hy_int⟩ := hy
    have h_value : φ ((k : GL n A).val *ᵥ y) = φ y := h_inv k hk y hy_ne
    refine ⟨⟨h_value.trans_ne hy_ne, ?_⟩, h_value⟩
    rw [← mulVec_sub, ← mulVec_smul]
    exact (mulVec_mem_intVectors_iff (hH hk)).2 hy_int
  refine ⟨Φ, ?_, ?_, fun k hk x ↦ ?_, fun x hx ↦ ?_⟩
  · -- The support lies in `C + u • L`.
    refine HasCompactSupport.intro (hC.add (hL_compact.smul u)) fun x hx ↦
      Φ_zero x fun ⟨y, hy_ne, hy_int⟩ ↦ hx ?_
    have h_diff : u • (u⁻¹ • (x - y)) = x - y := smul_inv_smul u _
    exact ⟨y, (h_supp y hy_ne).1, x - y, ⟨u⁻¹ • (x - y), hy_int, h_diff⟩, add_sub_cancel y x⟩
  · -- Translation by `u • L` keeps the classes.
    have h_small : ∀ᶠ v : n → A in nhds 0, u⁻¹ • v ∈ intVectors P.integers n :=
      (hL_open.preimage (continuous_const_smul u⁻¹)).mem_nhds (by simp)
    filter_upwards [h_small] with v hv x
    have h_iff (y : n → A) : Near (x + v) y ↔ Near x y := by
      simp [Near, add_sub_right_comm, add_mem_cancel_right hv]
    exact Φ_congr x (x + v) (fun y hy ↦ ⟨y, (h_iff y).2 hy, rfl⟩) fun y hy ↦ ⟨y, (h_iff y).1 hy⟩
  · -- The matrices `k` and `k⁻¹` exchange the near points of `x` and of `k *ᵥ x`.
    refine Φ_congr x ((k : GL n A).val *ᵥ x)
      (fun y hy ↦ ⟨(k : GL n A).val *ᵥ y, move k hk x y hy⟩) fun y hy ↦ ?_
    have h_back : Near (((k⁻¹ : G) : GL n A).val *ᵥ (k : GL n A).val *ᵥ x)
        (((k⁻¹ : G) : GL n A).val *ᵥ y) :=
      (move k⁻¹ (inv_mem hk) ((k : GL n A).val *ᵥ x) y hy).1
    exact ⟨((k⁻¹ : G) : GL n A).val *ᵥ y, by simpa using h_back⟩
  · by_cases h_near : ∃ y : n → A, Near x y
    · obtain ⟨y, hy⟩ : ∃ y : n → A, Near x y := h_near
      rw [Φ_eq x y hy, const x y hx hy]
    · have h_zero : φ x = 0 := by_contra fun h_ne ↦ h_near ⟨x, h_ne, by simp⟩
      rw [Φ_zero x h_near, h_zero]

/-- The coordinate `(i, j)` of the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ`. -/
lemma besselOrbitalIntegral_apply {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) (i j : I) :
    besselOrbitalIntegral μ W γ (i, j) = ∫ y : G, W y i * starRingEnd ℂ (W (γ⁻¹ * y) j) ∂μ :=
  rfl

/-- The orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` depends only on the values
`W (γ⁻¹ * y)` at the points `y` with `W y ≠ 0`. -/
lemma besselOrbitalIntegral_congr {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    {W : G → EuclideanSpace ℂ I} {γ γ' : G}
    (h_eq : ∀ y : G, W y ≠ 0 → W (γ⁻¹ * y) = W (γ'⁻¹ * y)) :
    besselOrbitalIntegral μ W γ = besselOrbitalIntegral μ W γ' := by
  ext ⟨i, j⟩
  rw [besselOrbitalIntegral_apply, besselOrbitalIntegral_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp only [h_eq y hy]

/-- If the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` is not zero, then `W y` and
`W (γ⁻¹ * y)` are both nonzero for some `y`. -/
lemma exists_ne_zero_of_besselOrbitalIntegral_ne_zero {G I : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} {W : G → EuclideanSpace ℂ I} {γ : G} (h_ne : besselOrbitalIntegral μ W γ ≠ 0) :
    ∃ y : G, W y ≠ 0 ∧ W (γ⁻¹ * y) ≠ 0 := by
  by_contra! h_zero
  refine h_ne (PiLp.ext fun (i, j) ↦ ?_)
  rw [besselOrbitalIntegral_apply]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp [h_zero y hy]

/-- Two units of a finite place whose quotient is a unit of the ring of integers `O` (also written
`P.integers`) have the same modulus. -/
lemma IntegralPlace.modulus_eq_of_inv_mul_mem_units {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] {a b : Aˣ} (hab : a⁻¹ * b ∈ (O : Subring A).units) :
    P.modulus b = P.modulus a := by
  obtain ⟨h_int, h_inv_int⟩ : (a⁻¹ * b).val ∈ O ∧ (a⁻¹ * b)⁻¹.val ∈ O :=
    (Submonoid.mem_units_iff _ _).1 hab
  have h_inv_le : (P.modulus (a⁻¹ * b : Aˣ))⁻¹ ≤ 1 :=
    (P.modulus_inv (a⁻¹ * b)).symm.trans_le (modulus_le_one _ h_inv_int)
  have h_one : P.modulus (a⁻¹ * b : Aˣ) = 1 :=
    (modulus_le_one _ h_int).antisymm (ENNReal.inv_le_one.1 h_inv_le)
  calc P.modulus b
    _ = P.modulus a * P.modulus (a⁻¹ * b : Aˣ) := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left]
    _ = P.modulus a := by rw [h_one, mul_one]

section Correlation


variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

/-- The normalized orbital integral at the element `w_p l⁻¹` with head `p` and link `l⁻¹`, where
`w_p` is the Weyl element `weylElem 𝔰.ϱ p`: the density `F.headDensity 𝔰.ϱ p 1` times the
correlations of the finite Bessel vector of `Z` with its translate by `w_p l⁻¹`, indexed by pairs of
cosets. Functions of the link are written below as functions of its inverse `l`. -/
def PlaceData.scaledOrbitalIntegral (l : T.G) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) :=
  (F.headDensity 𝔰.ϱ p 1).toReal •
    besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹)

/-- The coordinate of the finite Bessel vector of `Z` at a coset `c` of `F.congruenceSubgroup` in
`Z`, in terms of the chosen representative `c.out`. -/
lemma PlaceData.besselVector_apply (x : T.G) (c : Z.Cosets) :
    Z.besselVector x c = P.extendedBesselChar F.levelUnit (x * (c.out : T.G)⁻¹) :=
  rfl

/-- Let `F` be a place datum of the form `T`, whose Gram matrix `T.splitGram` is hermitian and
invertible, and let `Z` be a group between `F.congruenceSubgroup` and the integral unitary group.
The finite Bessel vector of `Z`, whose coordinates are right translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is left invariant under the elements of `F.congruenceSubgroup`
in `besselH`, the fixer of the hyperbolic pairs and the last frame vector. -/
lemma PlaceData.besselVector_mul_left {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup) (x : T.G) :
    Z.besselVector (k * x) = Z.besselVector x := by
  obtain ⟨hk_fix, hk_cong⟩ : k ∈ besselH ∧ k ∈ F.congruenceSubgroup := Subgroup.mem_inf.1 hk
  have h_phase (y : T.G) : P.extendedBesselChar F.levelUnit (k * y) = P.extendedBesselChar
    F.levelUnit y := by
    -- `k` lies in the coset `1 * F.congruenceSubgroup`, and the character of `1` is trivial.
    have h_mul : P.extendedBesselChar F.levelUnit (k * y) =
        P.ψ (F.levelUnit⁻¹.val * simpleRootSum (1 : T.G)) * P.extendedBesselChar F.levelUnit y :=
      P.extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_floorGroup hk_fix)
        (one_mem besselU)
        (by simpa using hk_cong)
    simpa [simpleRootSum_eq_zero_of_mem_besselH (one_mem T.besselH)] using h_mul
  ext c
  rw [besselVector_apply, besselVector_apply, mul_assoc, h_phase]

/-- The finite Bessel vector of `Z`, whose coordinates are translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is right invariant under the congruence group
`F.congruenceSubgroup`, which `Z` normalises. -/
lemma PlaceData.besselVector_mul_right (x : T.G) {k : T.G} (hk : k ∈ F.congruenceSubgroup) :
    Z.besselVector (x * k) = Z.besselVector x := by
  ext c
  rw [besselVector_apply, besselVector_apply]
  set z : T.G := (c.out : T.G)
  have hZ : (Z : Subgroup T.G) ≤ unitaryLevel P.integers 1 T.splitGram :=
    (Set.mem_Icc.1 Z.property).2
  have h_conj : z * k * z⁻¹ ∈ F.congruenceSubgroup := conj_mem_unitaryLevel (hZ c.out.property) hk
  calc P.extendedBesselChar F.levelUnit (x * k * z⁻¹)
    _ = P.extendedBesselChar F.levelUnit (x * z⁻¹ * (z * k * z⁻¹)) := by simp [mul_assoc]
    _ = P.extendedBesselChar F.levelUnit (x * z⁻¹) :=
      P.extendedBesselChar_mul_of_mem_unitaryLevel h_conj

/-- The finite Bessel vector of `Z` is a continuous function on the unitary group `T.G`. -/
@[fun_prop] lemma PlaceData.continuous_besselVector : Continuous Z.besselVector := by
  fun_prop [IntermediateGroup.besselVector]

/-- The integrand of the pairing of the scaled orbital integrals with heads `p`, `q` at the inverse
link `l`, on two copies of the group: with `W` the finite Bessel vector of `Z`, its value at
`(y₁, y₂)` is `⟪W y₁, W y₂⟫ * ⟪W ((w_q l⁻¹)⁻¹ y₂), W ((w_p l⁻¹)⁻¹ y₁)⟫`. -/
def PlaceData.unfoldedPairing (l : T.G) (y : T.G × T.G) : ℂ :=
  ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ *
    ⟪Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y.2),
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y.1)⟫_ℂ

/-- The integrand `unfoldedPairing Z p q l y` is continuous in the inverse link `l` and the pair
`y` of group variables together. -/
@[fun_prop] lemma PlaceData.continuous_unfoldedPairing :
    Continuous fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2 := by
  fun_prop [unfoldedPairing]

omit [IntegralPlace A] [IsHermitianUnit T.splitGram] in
/-- Factors in `besselH`, the fixer of the hyperbolic pairs and the last frame vector, do not change
the last diagonal entry of `T.frameGram x`, the matrix of products of the frame with its image under
`x`: for `g`, `k` in `besselH` the entries at `g x k` and at `x` agree. -/
lemma frameGram_top_eq_of_mem_besselH {g k : T.G} (hg : g ∈ T.besselH) (hk : k ∈ T.besselH)
    (x : T.G) :
    T.frameGram (g * x * k : T.G) 𝔰.top 𝔰.top = T.frameGram x 𝔰.top 𝔰.top := by
  have h_le : T.besselH ≤ T.partialUnitriangularGroup (𝔰.top + 1) ⊓ T.floorGroup 𝔰.top :=
    partialUnitriangularGroup_inf_floorGroup_last.ge
  have h_left (y : T.G) : T.frameGram (g * y : T.G) 𝔰.top 𝔰.top = T.frameGram y 𝔰.top 𝔰.top :=
    (frameGram_diag_mul (h_le hg) y).1
  have h_right (y : T.G) : T.frameGram (y * k : T.G) 𝔰.top 𝔰.top = T.frameGram y 𝔰.top 𝔰.top :=
    (frameGram_diag_mul (h_le hk) y).2
  rw [h_right, h_left]

/-- For `s` in the floor group `T.floorGroup 𝔰.ϱ`, which commutes with the Weyl element
`weylElem 𝔰.ϱ r` (written `w_r`), one has `(w_r * (a * s⁻¹)⁻¹)⁻¹ * (s * x) = a * w_r⁻¹ * x` for all
`a`, `x`. -/
lemma inv_weylElem_mul_inv_mul {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {s : T.G} (hs : s ∈ T.floorGroup 𝔰.ϱ) (a x : T.G)
    (r : ℕ → Aˣ) :
    (weylElem 𝔰.ϱ r * (a * s⁻¹)⁻¹)⁻¹ * (s * x) = a * (weylElem 𝔰.ϱ r)⁻¹ * x :=
  calc (weylElem 𝔰.ϱ r * (a * s⁻¹)⁻¹)⁻¹ * (s * x)
    _ = a * s⁻¹ * ((weylElem 𝔰.ϱ r)⁻¹ * (s * x)) := by group
    _ = a * s⁻¹ * (s * ((weylElem 𝔰.ϱ r)⁻¹ * x)) := by rw [(weylElem_mul_left_comm hs).2]
    _ = a * (weylElem 𝔰.ϱ r)⁻¹ * x := by group

namespace IntegralPlace.IsLargeLatticeData

/-- At a large lattice datum `F`, some `Γ : Gauge F` (a scale: a notion of size with a loss
Λ = `Γ.loss`) makes every sequence of units `r` near `p`, and every one near `q`, a head of length
`𝔰.ϱ` (`Γ.IsHead 𝔰.ϱ r`). This means that the inverses of the products `r 0 * ⋯ * r (l-1)`,
`l ≤ 𝔰.ϱ`, have size 1. -/
lemma exists_gauge_isHead {F : PlaceData ι T (m + 1)} (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ Γ : Gauge F,
      (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := by
  -- Take the gauge of scale `star α * α` for a unit `α` close to `0`: as `O` is open, this scale
  -- absorbs the finitely many inverse products, locally uniformly in the head.
  -- `Bounded a r` says that these products have size `1` for the scale `star a * a`.
  let Bounded (a : A) (r : ℕ → Aˣ) : Prop :=
    ∀ i ≤ 𝔰.ϱ, (star a * a) ^ 1 * (∏ l ∈ range i, r l)⁻¹.val ∈ O
  have near (r₀ : ℕ → Aˣ) : ∀ᶠ a : A in nhds 0, ∀ᶠ r : ℕ → Aˣ in nhds r₀, Bounded a r := by
    refine Eventually.curry_nhds (p := fun z : A × (ℕ → Aˣ) ↦ Bounded z.1 z.2) ?_
    refine (finite_le_nat 𝔰.ϱ).eventually_all.2 fun i _ ↦ ?_
    have h_cont : Continuous fun z : A × (ℕ → Aˣ) ↦
        (star z.1 * z.1) ^ 1 * (∏ l ∈ range i, z.2 l)⁻¹.val := by fun_prop
    -- At `a = 0` the value is `0`, which lies in the open set `O`.
    exact h_cont.continuousAt.eventually_mem (isOpen_O.mem_nhds (by simp))
  -- Units are dense, since almost every element is a unit.
  obtain ⟨_, ⟨α, rfl⟩, hp, hq⟩ : ∃ a : A, IsUnit a ∧
      (∀ᶠ r : ℕ → Aˣ in nhds p, Bounded a r) ∧ ∀ᶠ r : ℕ → Aˣ in nhds q, Bounded a r :=
    (dense_of_ae P.ae_isUnit).inter_nhds_nonempty ((near p).and (near q))
  have hp_zero : (star α.val * α.val) ^ 1 * (∏ l ∈ range 0, p l)⁻¹.val ∈ O :=
    hp.self_of_nhds 0 (Nat.zero_le _)
  have α_int : (star α * α).val ∈ P.integers := by simpa using hp_zero
  have α_star : star (star α * α).val = (star α * α).val := by simp [mul_comm]
  let Γ : Gauge F := gauge (star α * α) α_int α_star
  have isHead_iff (r : ℕ → Aˣ) : Γ.IsHead 𝔰.ϱ r ↔ Bounded α r := Iff.rfl
  exact ⟨Γ, by simpa only [isHead_iff] using hp, by simpa only [isHead_iff] using hq⟩

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l` is a
density depending on `p` times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the
finite Bessel vector of `Z` and `w_p` the Weyl element of the head `p`. For `z = (r, s)` near
`(p, 1)` with `s` in the floor group G^(ϱ), it does not change when `p` is replaced by `r` and `l`
by `l * s`, for all `l` in G^(ϱ) at once. -/
lemma eventually_scaledOrbitalIntegral_mul_eq_self {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), z.2 ∈ T.floorGroup 𝔰.ϱ →
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z z.1 (l * z.2) = scaledOrbitalIntegral Z p
        l := by
  -- For heads of a gauge, the integrand defining `scaledOrbitalIntegral` vanishes off the compact
  -- set `C` (`Gauge.hasMatrixSize_of_ne_zero`). For `z` near `(p, 1)` the argument changes, for all
  -- `y` in `C`, by a right translation from `F.congruenceSubgroup`.
  obtain ⟨Γ, head_p, -⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p p
  let C : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have cong_open : IsOpen (F.congruenceSubgroup : Set T.G) := unitaryLevel_open_compact.1
  have near_cong : ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), ∀ y ∈ C,
      y⁻¹ * weylElem 𝔰.ϱ p * z.2 * (weylElem 𝔰.ϱ z.1)⁻¹ * y ∈ F.congruenceSubgroup :=
    Γ.isCompact_hasMatrixSize.eventually_forall_of_forall_eventually fun y _ ↦
      -- At `(p, 1)` the product is `1`, which lies in the open group `F.congruenceSubgroup`.
      (cong_open.preimage (by fun_prop)).mem_nhds (by simp)
  have near_unit : ∀ᶠ r : ℕ → Aˣ in nhds p, ∀ j ∈ range 𝔰.ϱ, (p j)⁻¹ * r j ∈ O.units := by
    refine (range 𝔰.ϱ).eventually_all.2 fun j _ ↦ ?_
    have h_cont : Continuous fun r : ℕ → Aˣ ↦ (p j)⁻¹ * r j := by fun_prop
    exact h_cont.continuousAt.eventually_mem ((O.isOpen_units isOpen_O).mem_nhds (by simp))
  filter_upwards [near_cong, continuousAt_fst (head_p.and near_unit)]
    with ⟨r, s⟩ h_cong ⟨head_r, h_unit⟩ hs l hl
  have modulus_eq (j : ℕ) (hj : j ∈ range 𝔰.ϱ) : P.modulus (r j) = P.modulus (p j) :=
    modulus_eq_of_inv_mul_mem_units (h_unit j hj)
  have density_eq : F.headDensity 𝔰.ϱ r 1 = F.headDensity 𝔰.ϱ p 1 := by
    unfold headDensity
    exact prod_congr rfl fun j hj ↦ by simp [modulus_eq j hj]
  have W_eq (y : T.G) (hy : Z.besselVector y ≠ 0) :
      Z.besselVector ((weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y) =
        Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) := by
    by_contra h_ne
    -- One of the two values is nonzero; with `Z.besselVector y ≠ 0` this puts `y` in `C`.
    have hC : y ∈ C := by
      obtain h_r | h_p : Z.besselVector ((weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y) ≠ 0 ∨
          Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) ≠ 0 := Ne.ne_or_ne 0 h_ne
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_r (inv_mem (mul_mem hl hs)) hy
          h_r
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_p.self_of_nhds (inv_mem hl) hy
          h_p
    have h_arg : (weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y =
        (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y *
          (y⁻¹ * weylElem 𝔰.ϱ p * s * (weylElem 𝔰.ϱ r)⁻¹ * y) := by
      group
    exact h_ne (by rw [h_arg, besselVector_mul_right Z _ (h_cong y hC)])
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, density_eq,
    besselOrbitalIntegral_congr F.groupMeasure W_eq]

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`
vanishes for `l` in the floor group `T.floorGroup 𝔰.ϱ` outside some compact set. -/
lemma exists_isCompact_scaledOrbitalIntegral_support {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p : ℕ → Aˣ) [h : P.IsLargeLatticeData F] :
    ∃ C : Set T.G, IsCompact C ∧ ∀ l ∈ T.floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C := by
  -- If the integral at `l` is not zero, some `y` and `y' = l w⁻¹ y` lie in the compact set `S`,
  -- where `w` is the Weyl element of `p`, and `l = y' y⁻¹ w`.
  obtain ⟨Γ, hp⟩ : ∃ Γ : Gauge F, Γ.IsHead 𝔰.ϱ p :=
    (h.exists_gauge_isHead p p).imp fun Γ ⟨h_near, _⟩ ↦ h_near.self_of_nhds
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  let S : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have hS : IsCompact S := Γ.isCompact_hasMatrixSize
  refine ⟨(fun (y, y') ↦ y' * y⁻¹ * weylElem 𝔰.ϱ p) '' S ×ˢ S,
    (hS.prod hS).image (by fun_prop), fun l hl h_ne ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y : T.G, Z.besselVector y ≠ 0 ∧
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) ≠ 0 :=
    exists_ne_zero_of_besselOrbitalIntegral_ne_zero (right_ne_zero_of_smul h_ne)
  have y_mem : y ∈ S := Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) hy hy'
  set y' : T.G := (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y
  -- The two points change roles for the head `star p` and the link `l`.
  have h_back : (weylElem 𝔰.ϱ (star p) * l)⁻¹ * y' = y := by
    simp [y', mul_assoc, (weylElem_mul_left_comm hl).1]
  have y'_mem : y' ∈ S := Γ.hasMatrixSize_of_ne_zero h_cut hp.star_head hl hy' (by rwa [h_back])
  exact ⟨(y, y'), ⟨y_mem, y'_mem⟩, by simp [y', mul_assoc]⟩

/-- At a large lattice datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled
orbital integrals with heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads
times the integral of the integrand `unfoldedPairing Z p q l` over two copies of the group. -/
lemma inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ = (F.headDensity 𝔰.ϱ p q).toReal *
      ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
  obtain ⟨Γ, hp, hq⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p q
  have h_density : ((F.headDensity 𝔰.ϱ p q).toReal : ℂ) =
      (F.headDensity 𝔰.ϱ p 1).toReal * (F.headDensity 𝔰.ϱ q 1).toReal := by
    simp [headDensity, mul_rpow_of_nonneg, mul_pow, prod_mul_distrib]
  have h_inner : ⟪besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹),
      besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ q * l⁻¹)⟫_ℂ =
        ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
    simpa only [unfoldedPairing, inner_conj_symm] using
      Γ.inner_besselOrbitalIntegral (μ := F.groupMeasure) (isCut_besselVector Z)
        (continuous_besselVector Z) hp.self_of_nhds hq.self_of_nhds (inv_mem hl)
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, h_inner,
    h_density]
  simp [mul_assoc]

/-- Let `p` and `q` be heads for a gauge `Γ` of a large lattice datum, and let `l` lie in the floor
group G^(ϱ). If the integrand `unfoldedPairing Z p q l` of the pairing of the scaled orbital
integrals is nonzero at `(y₁, y₂)`, then the entries of `y₁` and `y₂` have size `60 * 𝔰.n ^ 2` for
`Γ`. -/
lemma hasMatrixSize_of_unfoldedPairing_ne_zero {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    {p q : ℕ → Aˣ} [h : P.IsLargeLatticeData F] {Γ : Gauge F} (hp : Γ.IsHead 𝔰.ϱ p)
      (hq : Γ.IsHead 𝔰.ϱ q)
    {l y₁ y₂ : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) (h_ne : unfoldedPairing Z p q l (y₁, y₂) ≠ 0) :
    Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₁ : GL 𝔰.BesselIndex A).val ∧
      Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y₂ : GL 𝔰.BesselIndex A).val := by
  -- Both inner products in the integrand are nonzero, hence so are all four vectors.
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  have h₁ : Z.besselVector y₁ ≠ 0 := fun h_zero ↦ h_ne (by simp [unfoldedPairing, h_zero])
  have h₂ : Z.besselVector y₂ ≠ 0 := fun h_zero ↦ h_ne (by simp [unfoldedPairing, h_zero])
  have h₁' : Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y₁) ≠ 0 := fun h_zero ↦
    h_ne (by simp only [unfoldedPairing, h_zero, inner_zero_right, mul_zero])
  have h₂' : Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y₂) ≠ 0 := fun h_zero ↦
    h_ne (by simp only [unfoldedPairing, h_zero, inner_zero_left, mul_zero])
  exact ⟨Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) h₁ h₁',
    Γ.hasMatrixSize_of_ne_zero h_cut hq (inv_mem hl) h₂ h₂'⟩

/-- At a large lattice datum `F` there is a finite constant `C` such that the integral over `k` of
the norm of the integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` is at most `C` times the norm of
`⟪W y₁, W y₂⟫`, with `W` the finite Bessel vector of `Z`. Here `k` is integrated against
`F.quotientMeasureFrom i`, the convolution of the measures of the floors from `i` on. -/
lemma exists_lintegral_enorm_unfoldedPairing_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] (i : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ l y₁ y₂ : T.G,
      ∫⁻ k : T.G, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i ≤
        ‖⟪Z.besselVector y₁, Z.besselVector y₂⟫_ℂ‖ₑ * C := by
  obtain ⟨Γ, -⟩ := h.exists_gauge_isHead p q
  let W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
  -- The integrals `∫ ‖⟪W (k * a), W (k * b)⟫_ℂ‖` over these floors are at most `C < ∞`.
  obtain ⟨C, hC, h_bd⟩ : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a b : T.G,
      ∫⁻ k, ‖frameCorrelation W 1 (k * a) (k * b)‖ₑ ∂F.quotientMeasureFrom i ≤ C :=
    (Γ.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0).exists_lintegral_le i
  refine ⟨C, hC, fun l y₁ y₂ ↦ ?_⟩
  let a : T.G := l * ((weylElem 𝔰.ϱ q)⁻¹ * y₂)
  let b : T.G := l * ((weylElem 𝔰.ϱ p)⁻¹ * y₁)
  have h_pair : ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i ≤ C := by
    simpa [W, frameCorrelation] using h_bd a b
  calc ∫⁻ k, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i
    _ = ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i := by
      simp [W, a, b, unfoldedPairing, mul_assoc, ← ofReal_norm, lintegral_const_mul']
    _ ≤ ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * C := by gcongr

/-- Let `F` be a large lattice datum, `i ≥ 𝔰.ϱ`, and `l` in the floor group `T.floorGroup 𝔰.ϱ`. The
integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` of the pairing of the scaled orbital integrals at
`k * l` is integrable in `(k, y₁, y₂)`. Here `k` is integrated against `F.quotientMeasureFrom i`,
the convolution of the measures of the floors from `i` on. -/
lemma integrable_unfoldedPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] {i : ℕ} (hi : 𝔰.ϱ ≤ i) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q (z.1 * l) z.2)
      ((F.quotientMeasureFrom i).prod (F.groupMeasure.prod F.groupMeasure)) := by
  -- The integral of the norm over `k` is bounded by a continuous function of the two group
  -- variables, and it vanishes off a compact set.
  obtain ⟨Γ, hp, hq⟩ : ∃ Γ : Gauge F, (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := h.exists_gauge_isHead p q
  let Φ (k : T.G) (y : T.G × T.G) : ℂ := unfoldedPairing Z p q (k * l) y
  let B (y : T.G × T.G) : ℂ := ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ
  have : BorelSpace (T.G × T.G) := Prod.borelSpace
  have hΦ : Measurable (uncurry Φ) := Continuous.measurable (by fun_prop)
  have hB : Continuous B := by fun_prop
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  obtain ⟨C, hC, h_le⟩ : ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ y : T.G × T.G, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ≤ ‖B y‖ₑ * C :=
    (exists_lintegral_enorm_unfoldedPairing_le Z p q i).imp
      fun C ⟨hC, h_bd⟩ ↦ ⟨hC, fun (y₁, y₂) ↦ h_bd l y₁ y₂⟩
  let S : Set T.G := {y : T.G | Γ.HasMatrixSize (60 * 𝔰.n ^ 2) (y : GL 𝔰.BesselIndex A).val}
  have hS : IsCompact S := Γ.isCompact_hasMatrixSize
  have h_supp : support (fun y : T.G × T.G ↦ ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i) ⊆ S ×ˢ S := by
    rintro ⟨y₁, y₂⟩ hy
    obtain ⟨k, hk, h_ne⟩ : ∃ k ∈ T.floorGroup i, ‖Φ k (y₁, y₂)‖ₑ ≠ 0 :=
      exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem) hy
    exact hasMatrixSize_of_unfoldedPairing_ne_zero Z hp.self_of_nhds hq.self_of_nhds
      (mul_mem (floorGroup_anti hi hk) hl) (enorm_ne_zero.1 h_ne)
  have hB_int : IntegrableOn B (S ×ˢ S) M₂ := hB.continuousOn.integrableOn_compact (hS.prod hS)
  refine ⟨hΦ.aestronglyMeasurable, ?_⟩
  calc ∫⁻ z, ‖uncurry Φ z‖ₑ ∂(F.quotientMeasureFrom i).prod M₂
    _ = ∫⁻ y, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      lintegral_prod_symm _ hΦ.enorm.aemeasurable
    _ = ∫⁻ y in S ×ˢ S, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      (setLIntegral_eq_of_support_subset h_supp).symm
    _ ≤ ∫⁻ y in S ×ˢ S, ‖B y‖ₑ * C ∂M₂ := lintegral_mono h_le
    _ = (∫⁻ y in S ×ˢ S, ‖B y‖ₑ ∂M₂) * C := lintegral_mul_const' C _ hC.ne
    _ < ∞ := ENNReal.mul_lt_top hB_int.hasFiniteIntegral hC

/-- If `F` is a large lattice datum and `l` lies in `T.floorGroup 𝔰.ϱ`, the group fixing every basis
vector of floor below `𝔰.ϱ`, then the inner product of `scaledOrbitalIntegral Z p (k * l)` and
`scaledOrbitalIntegral Z q (k * l)` is integrable in `k` for `F.measureH`. -/
lemma integrable_inner_scaledOrbitalIntegral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun k : T.G ↦ ⟪scaledOrbitalIntegral Z p (k * l),
      scaledOrbitalIntegral Z q (k * l)⟫_ℂ) F.measureH := by
  have h_mem : ∀ᵐ k : T.G ∂F.measureH, k ∈ besselH := F.ae_measureH_mem_besselH
  have h_top : F.quotientMeasureFrom 𝔰.ϱ.succ = F.measureH := by simp [descConv]
  have h_int : Integrable (fun k : T.G ↦ ∫ y : T.G × T.G, unfoldedPairing Z p q (k * l) y
      ∂F.groupMeasure.prod F.groupMeasure) F.measureH := by
    rw [← h_top]
    exact (integrable_unfoldedPairing Z p q 𝔰.ϱ.le_succ hl).integral_prod_left
  refine (h_int.const_mul (F.headDensity 𝔰.ϱ p q).toReal).congr ?_
  filter_upwards [h_mem] with k hk
  exact (inner_scaledOrbitalIntegral Z p q (mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl)).symm

/-- For `a` and `s` in the floor group `T.floorGroup 𝔰.ϱ`, the integrand `unfoldedPairing Z p q` at
the inverse link `a * s⁻¹` and the pair `(s * y, s * y * x)` is ⟪W (s y), W (s y x)⟫ times ⟪W (r (a
w_p⁻¹ y) x), W (a w_p⁻¹ y)⟫. Here `W = Z.besselVector`, `w_p = weylElem 𝔰.ϱ p` and
`r = weylRatio 𝔰.ϱ p q = w_q⁻¹ w_p`. -/
lemma _root_.New.Floors.PlaceData.unfoldedPairing_mul_inv {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {a s : T.G} (ha : a ∈ T.floorGroup 𝔰.ϱ)
    (hs : s ∈ T.floorGroup 𝔰.ϱ) (x y : T.G) :
    unfoldedPairing Z p q (a * s⁻¹) (s * y, s * y * x) =
      ⟪Z.besselVector (s * y), Z.besselVector (s * y * x)⟫_ℂ *
        ⟪Z.besselVector (weylRatio 𝔰.ϱ p q * (a * (weylElem 𝔰.ϱ p)⁻¹ * y) * x),
          Z.besselVector (a * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by
  -- The Weyl elements commute with the floor group.
  have h_ratio : weylRatio 𝔰.ϱ p q * (a * (weylElem 𝔰.ϱ p)⁻¹ * y) * x =
      a * (weylElem 𝔰.ϱ q)⁻¹ * (y * x) := by
    rw [weylRatio, mul_assoc a, mul_assoc _ (weylElem 𝔰.ϱ p), (weylElem_mul_left_comm ha).1,
      (weylElem_mul_left_comm ha).2]
    group
  simp only [unfoldedPairing, mul_assoc s y x, inv_weylElem_mul_inv_mul hs, h_ratio]

/-- Let `F` be a large lattice datum and `φ` a measurable weight on the group, left and right
invariant under `besselH`, the fixer of the hyperbolic pairs and the last frame vector. Then `Φ`,
the integrand `unfoldedPairing Z p q` at `(l, y₁, y₂)` weighted by `φ l⁻¹`, and `Ψ`, the integrand
of the form `F.floorForm 𝔰.ϱ` with all its integrals written out, have the same law under the
product measures shown. -/
lemma identDistrib_unfoldedPairing {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    (p q : ℕ → Aˣ) [h : P.IsLargeLatticeData F] {φ : T.G → ℂ} (hφ : Measurable φ)
    (hφ_inv : ∀ g ∈ T.besselH, ∀ k ∈ T.besselH, ∀ x : T.G, φ (g * x * k) = φ x) :
    let W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
    let Φ : T.G × T.G × T.G → ℂ :=
      fun z : T.G × T.G × T.G ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
    let Ψ : T.G × T.G × T.G × T.G × T.G × T.G → ℂ := fun (k, τ, g, σ, x, y) ↦
      let z : T.G := k * τ * (weylElem 𝔰.ϱ p)⁻¹ * y
      φ (σ * τ⁻¹) * ⟪W (g * σ * y), W (g * σ * y * x)⟫_ℂ * ⟪W (weylRatio 𝔰.ϱ p q * z * x), W z⟫_ℂ
    ProbabilityTheory.IdentDistrib Φ Ψ
      ((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure))
      (F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod (F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod
        (F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)))))) := by
  -- Substitute `l = k τ (g σ)⁻¹`, `y₁ = g σ y` and `y₂ = y₁ x`, with `g`, `k` in `besselH` and `σ`,
  -- `τ` in G^(ϱ). The laws are compared by integrating a measurable `χ : ℂ → ℝ≥0∞`.
  intro W Φ Ψ
  have hW : Measurable W := (continuous_besselVector Z).measurable
  have hΨ : Measurable Ψ := by fun_prop
  have hΦ : Measurable Φ := by fun_prop
  refine ⟨hΦ.aemeasurable, hΨ.aemeasurable, ext_of_lintegral _ fun χ hχ ↦ ?_⟩
  let θ : Measure T.G := F.floorMeasure 𝔰.ϱ
  let η : Measure T.G := F.floorMeasure 𝔰.n
  have h_fiber (x y : T.G) {σ g : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (hg : g ∈ floorGroup 𝔰.n) :
      ∫⁻ l, χ (Φ (l, g * σ * y, g * σ * y * x)) ∂F.partialGroupMeasure 𝔰.ϱ 2 =
        ∫⁻ τ, ∫⁻ k, χ (Ψ (k, τ, g, σ, x, y)) ∂η ∂θ := by
    -- Translate `l` on the right by `(g * σ)⁻¹`, and split it as `k * τ`.
    have hgσ : g * σ ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hg) hσ
    rw [← partialGroupMeasure_mconv_dirac rfl (inv_mem hgσ), lintegral_mconv_dirac,
      partialGroupMeasure_top,
      lintegral_mconv_symm (by fun_prop), ← floorMeasure_top]
    -- `τ` and `k` may be taken in the floor groups that carry `θ` and `η`.
    congr! 2 with τ hτ k hk
    have hkτ : k * τ ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hτ
    have h_weight : φ (k * τ * (g * σ)⁻¹)⁻¹ = φ (σ * τ⁻¹) := by
      have h_arg : (k * τ * (g * σ)⁻¹)⁻¹ = g * (σ * τ⁻¹) * k⁻¹ := by group
      rw [h_arg, hφ_inv g hg k⁻¹ (inv_mem hk)]
    simp only [Φ, Ψ]
    rw [h_weight, unfoldedPairing_mul_inv Z p q hkτ hgσ, mul_assoc (φ _)]
  have hM : F.groupMeasure = (η ∗ₘ θ) ∗ₘ F.partialGroupMeasure 0 𝔰.ϱ :=
    (descConv_add 𝔰.ϱ 2 0).trans (by simp [η, θ, partialGroupMeasure_top])
  calc ∫⁻ c, χ c ∂((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure)).map Φ
    _ = ∫⁻ x, ∫⁻ y₁, ∫⁻ l, χ (Φ (l, y₁, y₁ * x)) ∂F.partialGroupMeasure 𝔰.ϱ 2 ∂F.groupMeasure
        ∂F.groupMeasure := by
      rw [← (measurePreserving_prod_mul_swap F.groupMeasure F.groupMeasure).map_eq,
        lintegral_map hχ hΦ, lintegral_prod_symm' _ (by fun_prop),
        lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ σ, ∫⁻ g, ∫⁻ l, χ (Φ (l, g * σ * y, g * σ * y * x))
        ∂F.partialGroupMeasure 𝔰.ϱ 2 ∂η ∂θ ∂F.partialGroupMeasure 0 𝔰.ϱ ∂F.groupMeasure := by
      refine lintegral_congr fun x ↦ ?_
      rw [hM, lintegral_mconv_symm (by fun_prop)]
      refine lintegral_congr fun y ↦ ?_
      rw [lintegral_mconv_symm (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ σ, ∫⁻ g, ∫⁻ τ, ∫⁻ k, χ (Ψ (k, τ, g, σ, x, y))
        ∂η ∂θ ∂η ∂θ ∂F.partialGroupMeasure 0 𝔰.ϱ ∂F.groupMeasure := by
      unfold η θ
      congr! 6 with x y σ hσ g hg
      exact h_fiber x y hσ hg
    _ = ∫⁻ c, χ c ∂(F.measureH.prod (θ.prod (F.measureH.prod (θ.prod
        (F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)))))).map Ψ := by
      rw [lintegral_map hχ hΨ, ← floorMeasure_top]
      iterate 4 rw [lintegral_prod_symm' _ (by fun_prop)]
      rw [lintegral_prod _ (by fun_prop)]

/-- Fubini's theorem for the first four variables of an integrable function on a product of five
spaces with s-finite measures. -/
lemma _root_.New.Floors.integral_prod_prod_prod_prod_symm {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ₁ μ₂ μ₃ μ₄ : Measure X} {ν : Measure Y} [SFinite μ₁] [SFinite μ₂]
    [SFinite μ₃] [SFinite μ₄] [SFinite ν] {f : X × X × X × X × Y → ℂ}
    (hf : Integrable f (μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod ν))))) :
    ∫ z : X × X × X × X × Y, f z ∂μ₁.prod (μ₂.prod (μ₃.prod (μ₄.prod ν))) =
      ∫ y : Y, ∫ x₄ : X, ∫ x₃ : X, ∫ x₂ : X, ∫ x₁ : X, f (x₁, x₂, x₃, x₄, y)
        ∂μ₁ ∂μ₂ ∂μ₃ ∂μ₄ ∂ν := by
  rw [integral_prod_symm _ hf, integral_prod_symm _ hf.integral_prod_right,
    integral_prod_symm _ hf.integral_prod_right.integral_prod_right,
    integral_prod_symm _ hf.integral_prod_right.integral_prod_right.integral_prod_right]

/-- Let `F` be a large lattice datum, and let the weight `φ x` be `P.ψ (ξ * θ)`, with `P.ψ` the
additive character of the place and `θ = ⟨z, x z⟩` the last diagonal entry of `T.frameGram x`, `z`
being the last frame vector. Let `f l` be `φ l⁻¹` times the pairing of the scaled orbital integrals
with heads `p`, `q` at the inverse link `l`. Then `f` is integrable for the measure
`F.partialGroupMeasure 𝔰.ϱ 2` of the top floors, and its integral is the form `F.floorForm 𝔰.ϱ`: the
density of the heads times an integral, weighted by `φ`, of a product of two correlations of the
finite Bessel vector of `Z`. -/
lemma floorForm_top_eq_integral {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)
    [h : P.IsLargeLatticeData F] (ξ : A) :
    let φ (x : T.G) : ℂ := P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)
    let f (l : T.G) : ℂ := φ l⁻¹ * ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ
    Integrable f (F.partialGroupMeasure 𝔰.ϱ 2) ∧
      F.floorForm 𝔰.ϱ p q Z.besselVector φ = ∫ l : T.G, f l ∂F.partialGroupMeasure 𝔰.ϱ 2 := by
  -- By `inner_scaledOrbitalIntegral`, `f l` is a constant times the integral of `Φ (l, ·)` over two
  -- copies of the group. Changes of variables carry `Φ` to the integrand `Ψ` of
  -- `PlaceData.floorForm`, with the same law; `Φ` is integrable, and Fubini concludes.
  intro φ f
  set W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
  have hφ : Measurable φ := by fun_prop [frameGram]
  let Φ : T.G × T.G × T.G → ℂ := fun z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
  let Ψ : T.G × T.G × T.G × T.G × T.G × T.G → ℂ := fun (k, τ, g, σ, x, y) ↦
    let z : T.G := k * τ * (weylElem 𝔰.ϱ p)⁻¹ * y
    φ (σ * τ⁻¹) * ⟪W (g * σ * y), W (g * σ * y * x)⟫_ℂ * ⟪W (weylRatio 𝔰.ϱ p q * z * x), W z⟫_ℂ
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  have h_inv (g : T.G) (hg : g ∈ T.besselH) (k : T.G) (hk : k ∈ T.besselH) (x : T.G) :
      φ (g * x * k) = φ x :=
    congrArg (fun θ : A ↦ P.ψ (ξ * θ)) (frameGram_top_eq_of_mem_besselH hg hk x)
  let M₆ : Measure (T.G × T.G × T.G × T.G × T.G × T.G) :=
    F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod (F.measureH.prod ((F.floorMeasure 𝔰.ϱ).prod
      (F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)))))
  have h_law : ProbabilityTheory.IdentDistrib Φ Ψ ((F.partialGroupMeasure 𝔰.ϱ 2).prod M₂) M₆ :=
    identDistrib_unfoldedPairing Z p q hφ h_inv
  have h_int : Integrable Φ ((F.partialGroupMeasure 𝔰.ϱ 2).prod M₂) := by
    have h_top : F.quotientMeasureFrom 𝔰.ϱ = F.partialGroupMeasure 𝔰.ϱ 2 := by simp [descConv]
    have h_pairing : Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2)
        ((F.partialGroupMeasure 𝔰.ϱ 2).prod M₂) := by
      simpa only [h_top, mul_one] using integrable_unfoldedPairing Z p q le_rfl (one_mem _)
    have h_norm (x : T.G × T.G × T.G) : ‖φ x.1⁻¹‖ ≤ 1 := by simp [φ]
    exact h_pairing.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall h_norm)
  have hf : (fun l : T.G ↦ (F.headDensity 𝔰.ϱ p q).toReal * ∫ y, Φ (l, y) ∂M₂)
      =ᵐ[F.partialGroupMeasure 𝔰.ϱ 2] f := by
    filter_upwards [ae_partialGroupMeasure_mem] with l hl
    simp only [f, Φ, inner_scaledOrbitalIntegral Z p q hl, integral_const_mul]
    ring
  -- The first four variables of `Ψ` give the inner integrals of `PlaceData.formIntegrand` and
  -- `PlaceData.partialCorrelation`.
  have h_inner (z : T.G × T.G) : F.formIntegrand 𝔰.ϱ p q W z.1 φ z.2 =
      ∫ σ, ∫ g, ∫ τ, ∫ k, Ψ (k, τ, g, σ, z)
        ∂F.measureH ∂F.floorMeasure 𝔰.ϱ ∂F.measureH ∂F.floorMeasure 𝔰.ϱ := by
    simp [Ψ, ← integral_conj, formIntegrand, partialCorrelationProduct, partialCorrelation,
      descConv,
      mul_assoc, mul_left_comm (φ _), integral_const_mul, integral_mul_const]
  refine ⟨(h_int.integral_prod_left.const_mul _).congr hf, ?_⟩
  calc F.floorForm 𝔰.ϱ p q W φ
    _ = (F.headDensity 𝔰.ϱ p q).toReal * ∫ z, Ψ z ∂M₆ := by
      rw [integral_prod_prod_prod_prod_symm (h_law.integrable_iff.1 h_int)]
      simp only [floorForm, h_inner]
    _ = (F.headDensity 𝔰.ϱ p q).toReal * ∫ l, ∫ y, Φ (l, y) ∂M₂ ∂F.partialGroupMeasure 𝔰.ϱ 2 := by
      rw [← h_law.integral_eq, integral_prod _ h_int]
    _ = ∫ l, f l ∂F.partialGroupMeasure 𝔰.ϱ 2 := by rw [← integral_const_mul, integral_congr_ae hf]

end IntegralPlace.IsLargeLatticeData

end Correlation

end New.Floors

end

end GrhPort6
