module

public import GrhPort.G477_5
public import GrhPort.G638_11
public import GrhPort.G704_11
public import GrhPort.G715_8
public import GrhPort.G535_10
public import GrhPort.G608_9
public import GrhPort.G617_4
public import GrhPort.G482_10
public import GrhPort.G631_7
public import GrhPort.G675_8

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Congruences.FitTwistsExist
section GrhPort0

/-!
# All data have regular families of m-fold twists

This file states the conclusion of the Selmer group argument.

* `New.exists_isRegularFamily`: for all data `D` there is a family of `m`-fold twists, one for each
  prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, that is regular (`New.Data.IsRegularFamily`): for the
  first `m` powers of its members the inverse ratios of `L`-values have height at most `D.x₁`, and
  the logarithms of the denominators of the projections to lifts sum over the primes to at most
  `D.denominatorBudget`.
* `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: the twist for one prime and one isomorphism.
* `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`: the lifts are spanned by forms that
  lift one of finitely many eigensystems, which do not depend on the twist.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.IsNegligible`: nonnegative reals `e l` with `∑ e l log l ≤ x ^ C` over every finite set
  of primes, where `x = D.x` is the length of the prime sum, the smallest scale of the data.
* `New.Selmer.IsMainSummand`: an `ℓ`-adic Galois representation satisfies the local and global
  conditions `IsMainSummandLike` and, up to a twist and a string of characters, gives the traces of
  the representations attached to the lifts of a Hecke eigensystem, for all twists of a descent
  pair.
* `New.Selmer.DenominatorLe`: an operator `Λ` on a space `Z` of forms, with determinant of norm at
  least `exp (-(dim Z · r · β))` at `ι`, clears the denominators of the orthogonal projection to
  `Z`. Here `r` is the rank of the source of the lift.

## Relation to the literature

For each prime ℓ and each identification of the complex numbers with the algebraic closure of the
ℓ-adic numbers, there is a twist whose first m powers have few congruences. For these twists, the
denominators of projections to theta lifts and the divisibility of ratios of Hecke values sum over
all ℓ to a total that the heights afford. It is known that denominators of projections to lifts give
Selmer classes and that twisting lowers Selmer ranks. Related work: Prasanna, Integrality of a ratio
of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on
U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010.
-/

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- Let the projection to the space `Z` of lifts have denominator at most `exp β` per dimension of
`Z` and per unit of the rank `r` of the source (`DenominatorLe`). If `β ≤ β'`, then some operator
with determinant of norm at least `exp (-(dim Z · r · β'))` clears this denominator
(`New.Data.ClearsProjection`). -/
lemma New.Selmer.DenominatorLe.clearsProjection {P : Parameters} {D : Data P} {ℓ : ℕ}
    [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {ϑ : D.Twist} {j : ℕ} {β β' : ℝ}
    (h_denom : DenominatorLe ι (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range β) (hββ' : β ≤ β') :
    D.ClearsProjection ι ϑ j β' := by
  obtain ⟨Λ, h_det, h_int⟩ := h_denom
  refine ⟨Λ, ?_, fun y hy h_test ↦ (h_int y hy h_test).left⟩
  calc exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β')))
      ≤ exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (Fintype.card D.RowIndex * β))) := by
        rw [D.card_rowIndex]
        gcongr
    _ ≤ ‖ι Λ.det‖ := h_det

/-- Summed over a finite set `T` of primes `l` with weights `log l`, the `l`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`. -/
lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * log l ≤ log b :=
  calc ∑ l ∈ T, (padicValNat l a : ℝ) * log l = ∑ l ∈ T, a.factorization l * log l :=
      sum_congr rfl fun l hl ↦ by rw [Nat.padicValNat_def, a.factorization_def (hT l hl)]
    _ ≤ ∑ l ∈ T ∪ a.factorization.support, a.factorization l * log l := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

lemma New.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

/-- Let `natB` be the weight `b` of the data `D` as a natural number, and `halfGap = r ^ 8`. The
product of the natural numbers `k` with `natB - 30 halfGap³ < k ≤ natB + 30 halfGap³` (truncated
subtraction), which enters the crystalline loss `crystallineLoss`, is at most
`(natB + 30 halfGap³) ^ (60 halfGap³)`. -/
lemma New.Selmer.prod_Ioc_natB_le_pow {P : Parameters} (D : Data P) :
    ∏ k ∈ Finset.Ioc (D.natB - 30 * D.halfGap ^ 3) (D.natB + 30 * D.halfGap ^ 3), k ≤
      (D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3) := by
  have h_pos : 0 < D.halfGap := Nat.zero_lt_of_lt D.k_add_t_add_one_le_halfGap
  set hCube : ℕ := D.halfGap ^ 3
  have h_card : #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) ≤ 60 * hCube := by
    rw [Nat.card_Ioc]
    omega
  calc _ ≤ (D.natB + 30 * hCube) ^ #(Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube)) :=
      prod_le_pow_card _ _ _ fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    _ ≤ (D.natB + 30 * hCube) ^ (60 * hCube) := Nat.pow_le_pow_right (by positivity) h_card

/-- Let `m` be the number of lifts, `r` the rank of the target, `k = r + 1 - m` the rank of the
source, `b = D.natB` the weight as a natural number, `h = D.halfGap = r ^ 8`, and `M = D.M` the
product of the two level primes. The local loss `defectBound D l` is
`10⁶ (m / k) (b v_l(M) + v_l((2 b)! Π ^ h³))`, where `v_l` is the `l`-adic valuation and `Π` is the
product of the positive integers in `(b - 30 h³, b + 30 h³]`. Summed over any finite set `T` of
primes `l` with weights `log l`, these losses are at most
`10⁶ (m / k) (b log M + log ((2 b)! (b + 30 h³) ^ (60 h⁶)))`. -/
lemma New.Selmer.sum_defectBound_mul_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (defectBound D l : ℝ) * log l ≤
      10 ^ 6 * ((D.m : ℝ) / D.k) * (D.natB * log D.M +
        log ((2 * D.natB).factorial *
          ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ)) := by
  -- `defectBound` is a combination of two valuations; bound each weighted sum by a logarithm
  set hCube : ℕ := D.halfGap ^ 3
  let N : ℕ := (2 * D.natB).factorial *
    (∏ k ∈ Finset.Ioc (D.natB - 30 * hCube) (D.natB + 30 * hCube), k) ^ hCube
  have hN : N ≤ (2 * D.natB).factorial * ((D.natB + 30 * hCube) ^ (60 * hCube)) ^ hCube :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_Ioc_natB_le_pow D) _)
  calc ∑ l ∈ T, (defectBound D l : ℝ) * log l
      = 10 ^ 6 * ((D.m : ℝ) / D.k) * (D.natB * ∑ l ∈ T, (padicValNat l D.M : ℝ) * log l +
          ∑ l ∈ T, (padicValNat l N : ℝ) * log l) := by
        rw [mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [defectBound, crystallineLoss, N, hCube]
        ring
    _ ≤ _ := by
        gcongr
        exacts [sum_padicValNat_mul_log_le T hT le_rfl, sum_padicValNat_mul_log_le T hT hN]

/-- **Bound for the local loss.** The numbers `localDefectBound D l = 4 f · defectBound D l` have
`∑ localDefectBound D l · log l ≤ 4 · 10⁶ e¹⁸⁰ f (m / k) b log b` over every finite set `T` of
primes. Here `f` is the number of infinite places of `D.E`, `m` the number of lifts, `k = r + 1 - m`
the rank of the source, `b = exp D.logB` the weight, and `defectBound D l` is `10⁶ (m / k)` times a
sum of `l`-adic valuations of integers attached to `D`. -/
lemma New.Selmer.sum_localDefectBound_mul_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (localDefectBound D l : ℝ) * log l ≤
      4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) := by
  have h_bracket : D.natB * log D.M + log ((2 * D.natB).factorial *
      ((D.natB + 30 * D.halfGap ^ 3) ^ (60 * D.halfGap ^ 3)) ^ D.halfGap ^ 3 : ℕ) ≤
        exp 180 * D.b * D.logB := by
    push_cast
    exact D.le_of_hasLogBound
  calc ∑ l ∈ T, (localDefectBound D l : ℝ) * log l = 4 * D.f * ∑ l ∈ T,
         (defectBound D l : ℝ) * log l := by
        simp [localDefectBound, mul_sum, mul_assoc]
    _ ≤ 4 * D.f * (10 ^ 6 * ((D.m : ℝ) / D.k) * (exp 180 * D.b * D.logB)) := by
        grw [sum_defectBound_mul_log_le D T hT, h_bracket]
    _ = _ := by ring

/-- **The odd classes are few.** The integer `oddClassBound D` is at most `2 ^ (4 (N + t + 3) ^ 27)`
times the class number of `D.E`, for the cyclotomic conductor `N`. Its `l`-adic valuation bounds the
lengths of the groups of odd classes (`shaOdd`), Galois cohomology classes of `D.E` with
coefficients in Tate twists of `O/l^ν`. These valuations are negligible with the exponent `2000`:
with weights `log l` they sum to at most `D.x ^ 2000` over every finite set of primes. -/
lemma New.Selmer.isNegligible_padicValNat_oddClassBound {P : Parameters} (D : Data P) :
    D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l (oddClassBound D) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l
      ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) :=
        sum_padicValNat_mul_log_le T hT (oddClassBound_le D)
    _ = 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E) := by
        push_cast
        rw [log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero D.E), log_pow]
        push_cast
        ring
    _ ≤ 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30 := by
      grw [D.log_classNumber_le]
    _ ≤ D.x ^ 2000 := D.le_of_hasLogBound

/-- The numbers `twistError l D = (4 f + 3) r v_l(D.chosenGroupOrder) + 2⁻ˡ` are negligible with
the exponent `999`: with weights `log l` they sum to at most `D.x ^ 999` over every finite set of
primes. -/
lemma New.Selmer.isNegligible_twistError {P : Parameters} (D : Data P) :
    D.IsNegligible 999 fun l : ℕ ↦ twistError l D := by
  refine ⟨fun l ↦ NNReal.coe_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (twistError l D : ℝ) * log l
      = (4 * D.f + 3) * D.r * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l := by
        simp [twistError, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2 := by
        grw [sum_padicValNat_mul_log_le T hT le_rfl, sum_half_pow_mul_log_le T]
    _ ≤ D.x ^ 999 := D.le_of_hasLogBound

/-- The error term `denominatorError D l` of the bound for the denominators of projections to lifts
is finite: it is an explicit combination of the `l`-adic valuations of `oddClassBound D`, the bound
for odd Galois cohomology classes, and `D.chosenGroupOrder`, the order of a product of general
linear groups over residue fields. These terms are negligible with the exponent `4000`: with weights
`log l` they sum to at most `D.x ^ 4000` over every finite set of primes. -/
lemma New.Selmer.isNegligible_denominatorError {P : Parameters} (D : Data P) :
    D.IsNegligible 4000 fun l : ℕ ↦ (denominatorError D l).toReal := by
  refine ⟨fun l ↦ ENNReal.toReal_nonneg, fun T hT ↦ ?_⟩
  -- every term is a multiple of the valuation of `oddClassBound D` or of `D.chosenGroupOrder`
  let c : ℝ := 8 * D.f * D.t + 2 + ((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap)
  calc ∑ l ∈ T, (denominatorError D l).toReal * log l
      = D.t * ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l +
          c * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [denominatorError_eq_natCast, ENNReal.toReal_natCast]
        push_cast [c]
        ring
    _ ≤ D.t * D.x ^ 2000 + c * log D.chosenGroupOrder := by
        grw [(isNegligible_padicValNat_oddClassBound D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT le_rfl]
    _ ≤ D.x ^ 4000 := D.le_of_hasLogBound

/-- The `l`-adic valuations of the class number of `U(1)` at the level `D.chosenLevel` (the number
of double cosets `StdClasses`) are negligible with the exponent `30`: with weights `log l` they sum
to at most `D.x ^ 30` over every finite set of primes. -/
lemma New.Selmer.isNegligible_padicValNat_card_stdClasses {P : Parameters} (D : Data P) :
    D.IsNegligible 30 fun l : ℕ ↦
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  have h_classes : (Nat.card (StdClasses (n := Unit) D.chosenLevel) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  calc ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l
      ≤ log (Nat.card (StdClasses (n := Unit) D.chosenLevel)) :=
        sum_padicValNat_mul_log_le T hT le_rfl
    _ ≤ D.x ^ 30 := (log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2 h_classes

/-- The number `clearingBound D l` is the bound for the exponent of `l` in the denominator of a
projection to lifts, per dimension and per unit of rank of the source: a sum of the local loss
`localDefectBound D l`, multiples of the twist and error terms, and the valuation of
`D.chosenGroupOrder`. The number of `StdClasses` at the level `D.chosenLevel` is the class number of
`U(1)` there. Summed over a finite set `T` of primes `l` with weights `log l`, the clearing bounds
and the `l`-adic valuations of this class number are at most
`D.denominatorBudget = D.errorUnit / (m k)`, for `m` the number of lifts and `k = r + 1 - m`. -/
lemma New.Selmer.sum_clearingBound_add_padicValNat_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.denominatorBudget := by
  -- the terms are the local loss and negligible numbers, and all are small against
  -- `denominatorBudget`
  calc _ = ∑ l ∈ T, (localDefectBound D l : ℝ) * log l +
        (1 + 2 * D.t) * ∑ l ∈ T, (twistError l D : ℝ) * log l +
        ∑ l ∈ T, (denominatorError D l).toReal * log l +
        ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
        ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [clearingBound, ENNReal.coe_toNNReal_eq_toReal]
        ring
    _ ≤ 4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + D.x ^ 4000 + log D.chosenGroupOrder + D.x ^ 30 := by
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT,
          (isNegligible_denominatorError D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.denominatorBudget := D.le_of_hasLogBound

/-- A descent pair `O` consists of the data of a theta lift from a hermitian space `W` to one of
rank `#n`: a finite set of level places, a character of `U(1)` with its weight and tame part, and
the weight of the forms. Here `W` has rank one (index type `Unit`), and `O.ChosenIndex` indexes the
chosen places of `O`. The label of each chosen place, a polynomial over its residue field, is taken
to be `X - 1`. Then the trivial `ℓ`-adic representation of rank one satisfies `IsRepOfType`: it is
conjugate self-dual with the parameter `1`, meets the local conditions of `IsConjSelfDualOfLevel` at
all finite places (the level is `∅`) with the single jump `0` at each embedding of `D.E` in `ℂ`, and
inertia at each chosen place acts through the root of the label. -/
lemma New.Selmer.isRepOfType_one {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {n : Type} [Fintype n] [DecidableEq n] (O : DescentPair D.E Unit n) :
    IsRepOfType O (Fintype.card Unit) (fun _ : D.E →+* ℂ ↦ {0})
      (fun _ : O.ChosenIndex ↦ Polynomial.X - 1) ∅ (1 : GalRep ℓ D.E Unit) := by
  -- the local clauses are those of the trivial character
  have h_loc (A : ClosurePlace) : IsFiniteTypeAt (1 : GalRep ℓ D.E Unit) A ∧
      HasJumpsAt (1 : GalRep ℓ D.E Unit) A (fun _ : D.E →+* ℂ ↦ {0}) ∧
      ∀ s : AbsGal D, PolyKillsAt (1 : GalRep ℓ D.E Unit) A s (Polynomial.X - 1) := by
    simpa using
      localConditions_char_of_finite_image_inertia (E := D.E) (A := A) (μ := 1) (m := Unit)
        continuous_one (by simp)
  choose h_finite h_jumps h_kills using h_loc
  refine
    { continuous := continuous_one
      nondeg := by simp +contextual [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff]
      trace_conj := by simp
      local_conditions v _ A _ :=
        ⟨h_finite A, h_jumps A, fun _ ↦ isGoodAt_iff.2 ⟨h_finite A, fun s _ ↦ h_kills A s⟩⟩
      labelled i A s a _ := ?_ }
  -- the only root of the label `X - 1` is `1`
  rw [← C_1, aroots_X_sub_C]
  simpa using h_kills A s

/-- A critical pair `(ν, z)` is a main pair for an index `1 ≤ j ≤ m` if `m < z ≤ r`, the tame part
of `ν` is `D.chiMLocal ^ j`, and the weight `-c` of `ν` has `w + r - t ≤ c ≤ w` at each infinite
place, for `w = D.liftWeight j`. Here `m` is the number of lifts, `r = D.r`, `t = D.t`, and
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places. The
data `lValueData` describe the theta lift of `ν`, untwisted, from `U(1)` to `U(2 z)`. Then there is
an `ℓ`-adic representation `T` of rank one that is a main summand (`IsMainSummand`) for this lift
and the constant system `1` of Hecke eigenvalues: `T` satisfies `IsMainSummandLike`, and for every
twist of the lift the Galois representations attached to lifted eigenforms have, up to
normalisation, the trace of the twisted `T` plus a string of characters. -/
lemma New.Selmer.exists_isMainSummand_mainPair {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    {ι : PadicIso ℓ} (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}) :
    ∃ T : GalRep ℓ D.E Unit,
      IsMainSummand (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1 T := by
  obtain ⟨⟨q, j⟩, hq : q.IsMainPair j⟩ := p
  -- the main summand comes from the trivial representation, whose only jump is `0`
  refine exists_isMainSummand_of_isRepOfType ι (isLiftSetting_mainPair 1 hq) 1 (fun _ ↦ {0}) 1
    (isRepOfType_one _) (by simp) ?_
  -- the shifted jump is that of `isMainSummandWeights_mainPair`
  obtain ⟨h_card, hz_large⟩ : Fintype.card (RankOneIndex q.z) = 2 * q.z ∧ 2 ≤ q.z :=
    hq.hasLiftRank
  have h_weight (v : D.Φ) : q.negWeight v - q.z + 2 * q.z / 2 = q.negWeight v := by
    grind [q.le_negWeight v]
  have h_shift : ((1 : ℕ) - (2 * q.z - 1 : ℕ) : ℤ) / 2 = 1 - q.z := by omega
  have h_jump (s c z : ℤ) : 0 - (1 - z - s * -c) = z - 1 - s * c := by ring
  simpa only [DescentPair.rankDiff, Fintype.card_unit, h_card, h_weight, h_shift,
    Multiset.map_singleton, h_jump] using isMainSummandWeights_mainPair hq

/-- **Splitting, pairs of rank `r`.** Let `ϑ` be a twist and `1 ≤ j ≤ m`. The map `D.goodLift ϑ j`
is the theta lift, for the data `D.descentPair ϑ j`, of the good forms on the rank `r` space
`W_j = D.spaceW j`; good forms have principal level at the chosen places and lie in the image of the
idempotent `D.e₀`. Its range, the space of lifts, is spanned by its forms `y` with two properties.
* There is a tuple `c` of labels, one polynomial over the residue field at each chosen place, that
  satisfies `IsLiftSetting`: each label has degree `r`, some label over each level prime is
  primitive, and no twisted label has the root `1`. The form `y` lies in the image of the idempotent
  of `c` (`typeProjection`), which is contained in that of `D.e₀`.
* There is a system `q (w, i)` of Hecke eigenvalues, one for each finite place `w` and number `i` of
  the Hecke operator, that occurs in a good form on `W_m`, such that at the split places outside the
  level the Hecke polynomial of `y` is that of a lift of `q`. -/
theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (ϑ : D.Twist) :
    (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
      (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
        (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
        y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
        IsLiftSetting (D.descentPair ϑ j) c ϑ ∧
        (typeProjection (D.descentPair ϑ j) c).range ≤
          ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
      ∃ q : FinPlace D.E × ℕ → ℂ,
        D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
        (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
          q (w, i)} := by
  -- the space of lifts is spanned by the lifts of good eigenforms `y` on `W_j`
  refine D.range_goodLift_le fun q y hy c hc hy_c ↦ ?_
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp
  -- the eigensystem `q` of `y` also occurs on `W_m`
  let jmax : D.LiftIndex := ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
  have hq : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ := fun h_bot ↦
    hy_ne ((D.goodForms_inf_eigenPart_eq_bot_of_eq_bot (D.spaceW j) (D.spaceW jmax) h_bot).le hy)
  obtain ⟨hy_good : y ∈ D.goodForms (D.spaceW j), hy_eigen : y ∈ D.eigenPart (D.spaceW j) q⟩ := hy
  have h_range : D.singleLift ϑ j y ∈ (D.goodLift ϑ j).range := ⟨⟨y, hy_good⟩, rfl⟩
  have h_lifts : (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun w i ↦
    q (w, i) :=
    D.hasLiftHeckePolynomial_singleLift _ hy_eigen
  exact subset_span ⟨h_range, ⟨c, hy_c, isLiftSetting_descentPair D ϑ j hc,
    D.range_tupleIdem_le hc⟩,
    q, hq, h_lifts⟩

/-- **The twisting theorem for two families of main summands.** Let `ℓ` be a prime,
`ι : ℂ ≃ ℚ̄_ℓ`, and `e = twistError ℓ D = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)`, where
`f` is the number of infinite places of `D.E` and `D.chosenGroupOrder` the order of a product of
general linear groups over residue fields. Let `R a` and `R₁ b` be finitely many Galois
representations of rank `r` and one, each satisfying the conditions `IsMainSummandLike` on main
summands for some self-duality parameter `t` and some multisets `J` of Hodge–Tate jumps. There is a
twist `τ`, whose tame part has nontrivial powers up to `m` at each place of its modulus
(`MFoldTwist`), such that each power `ϑ = τ ^ j`, `1 ≤ j ≤ m`, has the following properties, where
`ψ = ϑ.invAvatar` is the `ℓ`-adic Galois character of `ϑ⁻¹`.
* The modulus `ϑ.Q` is auxiliary for the places dividing `ℓ p₀ p₁ N`, for the two level primes
  `p₀, p₁` and the level `N` (`badPlaces`): its places have prime norm, avoid these places and
  their conjugates, and no two are conjugate. The character `ψ` comes from the norm-one torus, and
  the valuations of `ψ σ - 1`, for tame generators `σ` at the places of `ϑ.Q`, sum to at most `e`
  (`IsAuxTwist`).
* For each given representation, some Galois element `γ` acts on a lattice in its twist by `ψ` as a
  scalar `ζ`, and the crystalline Selmer group of that lattice with coefficients in `Frac O / O`
  has length at most `e`, normalised so that `O / ℓ` has length one, for all large coefficient
  rings `O` (`HasDivisibleSelmerLengthLe`).
* For each pair `p = (ν, z)` ramified exactly at the chosen places and each sign `s`, the inverse of
  `p.ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`, a ratio of partial `L`-values, has norm at most
  `ℓ ^ e` at `ι`. -/
lemma New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le {P : Parameters} (D : Data P) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) {A B : Type} [Finite A] [Finite B]
    {R : A → GalRep ℓ D.E D.RowIndex} {R₁ : B → GalRep ℓ D.E Unit}
    (hR : ∀ a : A, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R a))
    (hR₁ : ∀ b : B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R₁ b)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ϑ : D.Twist := τ.powTwist j
      IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D) ∧
      (∀ a : A, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R a) ϑ.Q γ ζ (twistError ℓ D)) ∧
      (∀ b : B, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R₁ b) ϑ.Q γ ζ (twistError ℓ D)) ∧
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio ϑ s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ) := by
  -- join the families over `A ⊕ B`; `SummandCoordIndex` is the index type `D.RowIndex` on the left
  -- summand and `Unit` on the right
  let r (i : A ⊕ B) : Type := SummandCoordIndex D.RowIndex (t := 1) (i.getRight?.map 0)
  let S : ∀ i : A ⊕ B, GalRep ℓ D.E (r i)
    | .inl a => R a
    | .inr b => R₁ b
  have hS : ∀ i : A ⊕ B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (S i) :=
    Sum.forall.2 ⟨hR, hR₁⟩
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_hasDivisibleSelmerLengthLe D ℓ ι hS
  refine ⟨τ, fun j ↦ ?_⟩
  obtain ⟨h_aux, h_divisible, h_ratio⟩ := hτ j
  exact ⟨h_aux, fun a ↦ h_divisible (.inl a), fun b ↦ h_divisible (.inr b),
    fun p s hp ↦ norm_inv_le_exp_of_ellVal_le (h_ratio p s hp)⟩

/-- **Denominator for the space of lifts.** Let the modulus of the twist `ϑ` be auxiliary and its
ramification at most `twistError ℓ D` (`IsAuxTwist`). Suppose that every Hecke eigensystem `q` of
good forms on `W_m = D.spaceW D.m` has a main summand for the `j`-th descent pair of the trivial
twist `TameChar.one`. That is, there is a Galois representation `R` giving the traces attached to
all twisted lifts of `q` (`IsMainSummand`), and the twist of `R` by `ϑ⁻¹` has a short Selmer group
with divisible coefficients. Let `Z = (D.goodLift ϑ j).range` be the space of lifts for `ϑ` and `j`,
and let `r` be the size of `D.RowIndex`, the rank of `W_m`. Then some operator with determinant of
norm at least `ℓ ^ (-(dim Z · r · clearingBound D ℓ))` clears the denominators of the projection to
`Z` on integral forms orthogonal to the false lifts for the idempotent `D.e₀` of the good forms
(`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_range_goodLift {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) {ϑ : D.Twist} (j : D.LiftIndex)
    (h_aux : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    (h_summand : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ →
      ∃ R : GalRep ℓ D.E D.RowIndex,
        IsMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ q (w, i)) R ∧
        ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
          HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ ζ (twistError ℓ D)) :
    DenominatorLe ι.ιℓ (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
      (clearingBound D ℓ * log ℓ) := by
  have h_char : (D.descentPair ϑ j).u1Char = (D.descentPair TameChar.one j).u1Char *
    ϑ.toAutChar := by
    simp [descentPair, liftChar, toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_clearingBound ι ϑ h_aux
    ((range_goodLift_le_span_hasLiftHeckePolynomial j ϑ).trans (span_mono ?_))
  rintro y ⟨h_mem, h_labels, q, hq, h_lifts⟩
  obtain ⟨R, hR, h_selmer⟩ := h_summand q hq
  -- `y` is a lift generator, with the system `q` and the main summand `R`
  exact ⟨h_mem, h_labels, _, h_lifts, R, D.descentPair TameChar.one j, hR, h_char, h_selmer⟩

/-- **Denominator for the line of a main pair.** Let the modulus of the twist `ϑ` be auxiliary and
its ramification at most `twistError ℓ D` (`IsAuxTwist`). Let `p = (ν, z)` be a main pair for `j`
(`IsMainPair`), with `lValueData` the data of the theta lift of `ν ϑ` from `U(1)` to `U(2 z)` and
`trivialLift` the lifted form. Let `R` be a main summand for the untwisted lift and the trivial
eigensystem whose twist by `ϑ⁻¹` has a short Selmer group with divisible coefficients. Then an
operator with determinant of norm at least `ℓ ^ (-clearingBound D ℓ)` clears the denominators of the
projection to the line of `trivialLift` on integral forms orthogonal to the false lifts for the
idempotent of the labels `X - 1` at the chosen places (`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_span_trivialLift {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) {ϑ : D.Twist} {p : D.CriticalPair} {j : ℕ} (hp : p.IsMainPair j)
    (h_aux : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D)) {R : GalRep ℓ D.E Unit}
    (hR : IsMainSummand (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair 1 R)
    (h_selmer : ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
      HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ ζ (twistError ℓ D)) :
    open scoped Classical in
    DenominatorLe ι.ιℓ (p.lValueData hp.hasLiftRank ϑ).descentPair
      (tupleIdem Unit fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦
        Polynomial.X - 1)
      (ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift) (clearingBound D ℓ * log ℓ) := by
  have h_char : (p.lValueData hp.hasLiftRank ϑ).descentPair.u1Char =
      (p.lValueData hp.hasLiftRank (1 : D.Twist)).descentPair.u1Char * ϑ.toAutChar := by
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_clearingBound ι ϑ h_aux (span_mono (Set.singleton_subset_iff.2 ?_))
  -- `trivialLift` has the labels `X - 1` and lifts the eigensystem `1`
  refine ⟨mem_span_singleton_self _, ⟨fun _ ↦ Polynomial.X - 1, ?_, isLiftSetting_mainPair ϑ hp,
    le_rfl⟩,
    1, LValueData.hasLiftHeckePolynomial_trivialLift _, R, _, hR, h_char, h_selmer⟩
  -- `convert`, as the two `DecidableEq` instances on the index type agree only propositionally
  convert trivialLift_mem_range_typeProjection ϑ hp

/-- **A twist with few congruences at one prime.** For a prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ` there is an
`m`-fold twist `τ` (`D.MFoldTwist`) with three properties, where `ϑ = τ ^ j` (`τ.powTwist j`) and
`j : D.LiftIndex`, so `1 ≤ j ≤ m`. The product `τ.normQ` of the norms of the places in the set `Q`
of `τ` is prime to `ℓ`. Take each ramified pair `p = (ν, z)` (`p.IsRamified`: the tame part of `ν`
is nontrivial exactly at the places dividing `D.piM`, of norm `p₀ p₁`) and each sign `s`. The
inverse of `p.ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` (partial `L`-values) has norm at most
`ℓ ^ e` under `ι.ιℓ`, where `e = twistError ℓ D = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)`.
For each `j`, `D.HasDenominatorsLe ι.ιℓ ϑ j β` holds, with `exp β` equal to `ℓ ^ clearingBound D ℓ`
times the `ℓ`-part of the number of classes `StdClasses` of `U(1)` at level `D.chosenLevel`. -/
lemma New.Selmer.exists_mFoldTwist_hasDenominatorsLe {P : Parameters} (D : Data P) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) :
    ∃ τ : D.MFoldTwist, ℓ.Coprime τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe ι.ιℓ (τ.powTwist j) j (clearingBound D ℓ * log ℓ +
        padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ) := by
  -- There are finitely many main summands: one for each `j` and each eigensystem of good forms on
  -- `W_m`, one for each main pair. The twisting theorem gives a twist for whose powers all of them
  -- have short Selmer groups, and these bound the denominators.
  let systems : Set (FinPlace D.E × ℕ → ℂ) :=
    {q | D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥}
  have : Finite systems := D.finite_setOf_inf_eigenPart_ne_bot _ _
  have h_summands (a : D.LiftIndex × systems) : ∃ T : GalRep ℓ D.E D.RowIndex,
      IsMainSummand (D.descentPair TameChar.one a.1) (fun w i ↦ a.2.val (w, i)) T :=
    exists_isMainSummand_descentPair ι a.2.prop a.1
  choose R hR using h_summands
  choose R₁ hR₁ using exists_isMainSummand_mainPair (D := D) (ι := ι)
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_selmerLengthLe_inv_ratio_le D ι (R := R) (R₁ := R₁)
    (fun a ↦ ⟨_, (hR a).left⟩) fun b ↦ ⟨_, (hR₁ b).left⟩
  -- the powers of `τ`: auxiliary modulus, short Selmer groups for `R` and `R₁`, small ratios
  choose h_aux h_selmer h_selmer₁ h_ratio using hτ
  have h_coprime : ℓ.Coprime τ.normQ := by
    obtain ⟨h_auxiliary, -⟩ := h_aux ⟨1, le_rfl, D.nat_le_of_hasLogBound⟩
    exact (coprime_prod_q_of_isAuxiliary h_auxiliary).left
  have h_lifts (j : D.LiftIndex) : DenominatorLe ι.ιℓ (D.descentPair (τ.powTwist j) j) D.e₀
      (D.goodLift (τ.powTwist j) j).range (clearingBound D ℓ * log ℓ) :=
    denominatorLe_range_goodLift ι j (h_aux j) fun q hq ↦
      ⟨R (j, ⟨q, hq⟩), hR (j, ⟨q, hq⟩), h_selmer j (j, ⟨q, hq⟩)⟩
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  refine ⟨τ, h_coprime, h_ratio, fun j ↦ ⟨?_, fun p hp Ξ Ξ' hΞ hΞ' ↦ ?_⟩⟩
  · exact (h_lifts j).clearsProjection (le_add_of_nonneg_right (by positivity))
  · -- main pairs: the denominator for the line of `trivialLift` bounds the inner product
    have h_line := denominatorLe_span_trivialLift ι hp (h_aux j) (hR₁ ⟨(p, j), hp⟩)
      (h_selmer₁ j ⟨(p, j), hp⟩)
    exact h_line.norm_inner_starProjection_le _ h_free hΞ hΞ'

/-- **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`,
one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. The modulus of `θ κ` is prime to
`ℓ`. -/
lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  have h_twist (κ : PrimePadicIso) : ∃ τ : D.MFoldTwist, Nat.Coprime κ.1 τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.2 (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError κ.1 D * log (κ.1 : ℕ))) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.2 (τ.powTwist j) j
        (clearingBound D κ.1 * log (κ.1 : ℕ) +
          padicValNat κ.1 (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log (κ.1 : ℕ)) :=
    have : ThePrime κ.1 := ⟨⟩
    exists_mFoldTwist_hasDenominatorsLe D ⟨κ.2⟩
  choose θ h_coprime h_ratio h_denominators using h_twist
  -- it remains to sum the bounds over the primes
  have h_error (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) : ∑ l ∈ T, twistError l D * log l ≤ D.x₁ :=
    ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound
  exact ⟨θ,
    { coprime := h_coprime
      height_le j p s hp := HeightLe.of_le h_error fun κ ↦ h_ratio κ j p s hp
      exists_denominator_bound j := ⟨_, sum_clearingBound_add_padicValNat_le D, fun κ ↦
        h_denominators κ j⟩ }⟩

end GrhPort0

-- New.Determinant.AuxiliaryForms.Turns
section GrhPort1

/-!
# Turning path data, and turns off the diagonal

A turn of a path replaces two sides of a square by the two other sides. The `m`-fold twist is `ϑ`,
the characters of the edges are built from `D.untwistedLiftChar j`, of weight `-D.liftWeight j`, and
the vertical edges, whose character carries a power of `ϑ`, go from `Y^i_j` to `Y^i_(j+1)` and from
`Ỹ^i_j` to `Ỹ^i_(j+1)`. The forms that move in the grid of the `Y` are conjugate forms.

## Main definitions and results

* `New.Data.Corner.IsTurn.exists_isPathDatum`: the match of a path datum, after a Fourier transform
  in the column of the line if the turn is on the diagonal, is a path datum.
* `New.Data.exists_squareLaw_grid_hasAbsUpToNormPower`: the exchange
  `New.Exchange.one_square_identity_of_isEdgeFamily` on a square of a grid, with a constant
  `κ / c ϑ` whose denominator has, up to a power of the norm, the absolute value
  `New.Data.turnRatio`.
* `New.Data.TransfersPeriods`: path data pass forwards, and proportionality of periods passes
  backwards.
* `New.Data.exists_transfersPeriods_off_diagonal`: a turn off the diagonal transfers periods.

Notions from other files:
* `New.Data.GridNode`: a triple `(z, a, b)`, the node `Y^a_b` if `z = false` and `Ỹ^b_a` if
  `z = true`. Its index set is `D.NodeIndex`, which is `D.GridIndex z a b`.
* `New.Data.EdgeTuple`: a matrix over the residue ring modulo `gridModulus ϑ` for each pair of
  nodes. The modulus is that of the twist `ϑ` times a power of the product of the chosen places. A
  `New.Data.NodeFamily` is an invertible matrix `g q` for each node `q`; it takes the matrix `S e`
  on an edge `e = (p, q)` to `(g q)⁻¹ * S e * g p`. It is admissible (`New.Data.IsAdmissibleFamily`)
  if at each of the two starting nodes it lies in the level of the node and at each node
  `(true, a, a)` it is `g ⊕ 1` for its element `g` at `(false, a, a)`.
* `New.Data.IsPathDatum N w`: a function of the matrices on the edges `w` that admissible families
  fix up to `edgeCharProd`, that vanishes unless the vertical edges carry split injective matrices,
  and whose values are sums of at most `N` roots of unity.
* `New.AreMatched`: matched functions, `Φ(x_γ) = χ(det γ) Ψ(y_γ)` with both supported on such
  matrices, `y_γ` being the first columns of `γ` and `x_γ` the last rows of `γ⁻¹`. The subring
  argument, here `⊤`, is where the entries of `γ` and `γ⁻¹` lie. `New.Exchange.matchOf` is the match
  of a function.
* `New.Exchange.SquareLaw` with constant `C`, for functions `L` and `L'` on matrices over a finite
  ring: `∑ Ψ L' = C ∑ Φ L` for all matched `Φ`, `Ψ`.
-/

noncomputable section

namespace New.Data

/-!
## Turning a path datum

A turn of a path replaces the edges `V' → W₁`, `Ṽ' → W₂` of a square by `W₁ → V`, `W₂ → Ṽ`, where
`Ṽ' = V'` and `Ṽ = V` unless the turn is on the diagonal, at which a line is added to both.

The form that crosses the square goes from `W₁` to `W₂`. For a turn at `V' = (i, j)` in the grid
of the `Y`, and on the diagonal, `W₁` is the corner `(i, j + 1)` and `W₂` the corner `(i + 1, j)`;
in the grid of the `Ỹ` it is the other way round. On the diagonal the line sits on the edges at
`W₂`. The blocks of `y` and `x` at `W₁`, `W₂` are `y₁`, `y₂` and `x₁`, `x₂`.
-/

section GridMove

open Matrix Fintype Function Finset Exchange

variable {P : Parameters}

/-- The nodes at a turn of a path. The old path has the edges `V' → W₁` and `Ṽ' → W₂`, the new one
has `W₁ → V` and `W₂ → Ṽ`. A node (`GridNode`) is a place `(z, a, b)` in one of the two grids, and
`D.NodeIndex` is the index set of its basis. The type `T` indexes what `Ṽ'` has beyond `V'` and
`Ṽ` beyond `V`: in the use off the diagonal it is empty, and on the diagonal it indexes one line. -/
structure Corner (D : Data P) (B T : Type) where
  /-- The node `V'` that the turn removes. -/
  low : GridNode
  /-- The node `Ṽ' = V' ⊕ T`. -/
  lowExt : GridNode
  /-- The node `W₁`, kept by the turn and joined to `V'` and to `V`. -/
  fst : GridNode
  /-- The node `W₂`, kept by the turn and joined to `Ṽ'` and to `Ṽ`. -/
  snd : GridNode
  /-- The node `V` that the turn adds. -/
  high : GridNode
  /-- The node `Ṽ = V ⊕ T`. -/
  highExt : GridNode
  /-- The basis of `W₂` as it is numbered in the square. -/
  sndEquiv : B ≃ D.NodeIndex snd
  /-- The basis of `Ṽ'` is that of `V'` and `T`. -/
  lowEquiv : D.NodeIndex low ⊕ T ≃ D.NodeIndex lowExt
  /-- The basis of `Ṽ` is that of `V` and `T`. -/
  highEquiv : D.NodeIndex high ⊕ T ≃ D.NodeIndex highExt

namespace Corner

section Definitions

variable {D : Data P} {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]
  (c : D.Corner B T) {ϑ : D.MFoldTwist}

/-- The edges of the old path, `w` being those that the turn preserves. -/
abbrev oldEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.lowExt, c.snd) (insert (c.low, c.fst) w)

/-- The edges of the new path. -/
abbrev newEdges (w : Finset (GridNode × GridNode)) : Finset (GridNode × GridNode) :=
  insert (c.snd, c.highExt) (insert (c.fst, c.high) w)

/-- The character `χ` for which the data on the two sides of the square are matched: the inverse of
the product of the characters `edgeChar` of the two old edges. It lives on the residue ring modulo
`gridModulus ϑ`, the modulus of the twist `ϑ` times a power of the chosen places. -/
def char (ϑ : D.MFoldTwist) : MulChar (gridModulus ϑ).ResidueRing ℂ :=
  (edgeChar ϑ (c.low, c.fst) * edgeChar ϑ (c.lowExt, c.snd))⁻¹

/-- The conditions under which the corner is a turn of a path whose other edges are `w`, for the
twist `ϑ`. A family `g` of invertible matrices, one for each node, is admissible
(`IsAdmissibleFamily`) if it lies in the level at the two starting nodes and is `g ⊕ 1` on the
diagonal of the second grid, for its element `g` at the same place of the first. -/
structure IsTurn (ϑ : D.MFoldTwist) (w : Finset (GridNode × GridNode)) : Prop where
  /-- The two kept nodes differ. -/
  fst_ne_snd : c.fst ≠ c.snd
  /-- The removed nodes are not on the new edges. -/
  ne_low_and_ne_lowExt : ∀ q ∈ [c.fst, c.snd, c.high, c.highExt], q ≠ c.low ∧ q ≠ c.lowExt
  /-- The other edges avoid the removed nodes and do not end at the added ones. -/
  endpoints_notMem : ∀ e ∈ w, e.1 ∉ [c.low, c.lowExt] ∧ e.2 ∉ [c.low, c.lowExt, c.high, c.highExt]
  /-- One old edge is vertical, and the new edge at the same kept node is not. -/
  vertical : IsVerticalEdge c.low c.fst ∧ ¬IsVerticalEdge c.fst c.high ∨
    IsVerticalEdge c.lowExt c.snd ∧ ¬IsVerticalEdge c.snd c.highExt
  /-- Opposite edges have the same character. -/
  edgeChar_fst : edgeChar ϑ (c.fst, c.high) = edgeChar ϑ (c.lowExt, c.snd)
  /-- Opposite edges have the same character. -/
  edgeChar_snd : edgeChar ϑ (c.snd, c.highExt) = edgeChar ϑ (c.low, c.fst)
  /-- Only the group of `V` acts at `Ṽ`. -/
  apply_highExt (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g) :
    g c.highExt = blockInlGL c.highEquiv (g c.high)
  /-- The node `V'` is inner: any element `k` may act there, through `k ⊕ 1` at `Ṽ'`. -/
  exists_eq_low (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g)
      (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) :
    ∃ g' : NodeFamily ϑ, IsAdmissibleFamily g' ∧ g' c.low = k ∧
      g' c.lowExt = blockInlGL c.lowEquiv k ∧ ∀ q : GridNode, q ≠ c.low → q ≠ c.lowExt → g' q = g q

variable (S : EdgeTuple ϑ)

/-- The matrix `y : V' → W₁ ⊕ W₂` read on the old edges. -/
def oldMatrix : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing :=
  fromRows (S (c.low, c.fst)) ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₁

/-- The column `v : T → W₂` read on the old edge at `Ṽ'`. -/
def oldColumn : Matrix B T (gridModulus ϑ).ResidueRing :=
  ((S (c.lowExt, c.snd)).submatrix c.sndEquiv c.lowEquiv).toCols₂

/-- The matrix `x : W₁ ⊕ W₂ → V` read on the new edges. -/
def newMatrix : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  fromCols (S (c.fst, c.high)) ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₁

/-- The row `v' : W₂ → T` read on the new edge at `Ṽ`. -/
def newRow : Matrix T B (gridModulus ϑ).ResidueRing :=
  ((S (c.snd, c.highExt)).submatrix c.highEquiv c.sndEquiv).toRows₂

/-- The tuple with `y` and `v` on the old edges and the matrices of `S` elsewhere. -/
def oldTuple (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v : Matrix B T (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.low, c.fst) y.toRows₁) (c.lowExt, c.snd)
    ((fromCols y.toRows₂ v).submatrix c.sndEquiv.symm c.lowEquiv.symm)

/-- The tuple with `x` and `v'` on the new edges and the matrices of `S` elsewhere. -/
def newTuple (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) : EdgeTuple ϑ :=
  update (update S (c.fst, c.high) x.toCols₁) (c.snd, c.highExt)
    ((fromRows x.toCols₂ v').submatrix c.highEquiv.symm c.sndEquiv.symm)

/-- The column Fourier transform `Ψ̂'(y, v') = ∑ v, ψ(v' v) Ψ'(y, v)` in the column `v` of the line,
where `ψ(v' v)` is the additive character `ψ` at the trace of `v' v` and the matrices on the other
edges are those of `S`. -/
def columnFourier (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ)
    (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) : ℂ :=
  ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, ψ (v' * v).trace * Ψ' (c.oldTuple S y v)

/-- The datum on the new path: the match for the character `c.char ϑ` of the column Fourier
transform of `Ψ'`, taken at the row `v'` and the matrix `x` that are read on the new edges of `S`.
The bijection `ε` identifies the indices of `V'` and `V` with those of `W₁ ⊕ W₂`. -/
def turned (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (Ψ' : EdgeTuple ϑ → ℂ) (S : EdgeTuple ϑ) : ℂ :=
  matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S (c.newRow S)) (c.newMatrix S)

/-- The element of a family at `W₂`, in the basis of the square. -/
abbrev sndGL (g : NodeFamily ϑ) : GL B (gridModulus ϑ).ResidueRing :=
  reindexGL c.sndEquiv.symm (g c.snd)

/-- The element of a family on `W₁ ⊕ W₂`. -/
abbrev sumGL (g : NodeFamily ϑ) : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing :=
  blockGL (g c.fst, c.sndGL g)

end Definitions

variable {D : Data P} {B T : Type} [Fintype T] [DecidableEq T]
  {c : D.Corner B T} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)} {N : ℕ}
  {Ψ' : EdgeTuple ϑ → ℂ}

section Tuples

variable {S : EdgeTuple ϑ}
  (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
  (v : Matrix B T (gridModulus ϑ).ResidueRing)
  (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
  (v' : Matrix T B (gridModulus ϑ).ResidueRing)

omit [Fintype T] [DecidableEq T] in
lemma oldColumn_oldTuple : c.oldColumn (c.oldTuple S y v) = v := by simp [oldColumn, oldTuple]

omit [Fintype T] [DecidableEq T] in
lemma newRow_newTuple : c.newRow (c.newTuple S x v') = v' := by simp [newRow, newTuple]

namespace IsTurn

lemma low_notMem (hc : c.IsTurn ϑ w) : (c.low, c.fst) ∉ w := by grind [→ hc.endpoints_notMem]

lemma lowExt_notMem (hc : c.IsTurn ϑ w) : (c.lowExt, c.snd) ∉ w := by grind [→ hc.endpoints_notMem]

lemma high_notMem (hc : c.IsTurn ϑ w) : (c.fst, c.high) ∉ w := by grind [→ hc.endpoints_notMem]

lemma highExt_notMem (hc : c.IsTurn ϑ w) : (c.snd, c.highExt) ∉ w := by
  grind [→ hc.endpoints_notMem]

lemma oldTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.oldTuple S y v e = S e := by
  simp [oldTuple, ne_of_mem_of_not_mem he hc.lowExt_notMem, ne_of_mem_of_not_mem he hc.low_notMem]

lemma newTuple_apply_of_mem (hc : c.IsTurn ϑ w) {e : GridNode × GridNode} (he : e ∈ w) :
    c.newTuple S x v' e = S e := by
  simp [newTuple, ne_of_mem_of_not_mem he hc.highExt_notMem, ne_of_mem_of_not_mem he hc.high_notMem]

lemma oldTuple_low (hc : c.IsTurn ϑ w) : c.oldTuple S y v (c.low, c.fst) = y.toRows₁ := by
  simp [oldTuple, hc.fst_ne_snd]

lemma newTuple_fst (hc : c.IsTurn ϑ w) : c.newTuple S x v' (c.fst, c.high) = x.toCols₁ := by
  simp [newTuple, hc.fst_ne_snd]

lemma oldMatrix_oldTuple (hc : c.IsTurn ϑ w) : c.oldMatrix (c.oldTuple S y v) = y := by
  simp [oldMatrix, oldTuple, hc.fst_ne_snd]

lemma newMatrix_newTuple (hc : c.IsTurn ϑ w) : c.newMatrix (c.newTuple S x v') = x := by
  simp [newMatrix, newTuple, hc.fst_ne_snd]

end IsTurn

end Tuples

variable [Fintype B] [DecidableEq B]

namespace IsTurn

/-- Let the corner `c` be a turn, for the twist `ϑ`, of a path whose other edges are `w`. A sum over
the tuples on the old edges is a sum over three things, put together by `oldTuple`: a tuple `S` on
the preserved edges `w`, a matrix `y` on the old edges and a matrix `v` of type `Matrix B T`. Here
`tuplesOn ϑ w` is the set of tuples of matrices that are zero off `w`. -/
lemma sum_tuplesOn_oldEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing,
        ∑ v : Matrix B T (gridModulus ϑ).ResidueRing, F (c.oldTuple S y v) := by
  rw [sum_tuplesOn_insert (by simp [hc.lowExt_notMem, hc.fst_ne_snd.symm]),
    sum_tuplesOn_insert hc.low_notMem]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `y` has the rows `y₁` and `y₂`, and the matrix at `Ṽ' → W₂` has the columns `y₂` and `v`.
  rw [sum_eq_sum_fromRows]
  refine sum_congr rfl fun y₁ _ ↦ ?_
  rw [← (reindex c.sndEquiv c.lowEquiv).sum_comp, sum_eq_sum_fromCols, sum_comm]
  simp [oldTuple]

/-- Let the corner `c` be a turn, for the twist `ϑ`, of a path whose other edges are `w`. A sum over
the tuples on the new edges is a sum over three things, put together by `newTuple`: a tuple `S` on
the preserved edges `w`, a matrix `v'` of type `Matrix T B` and a matrix `x` on the new edges. -/
lemma sum_tuplesOn_newEdges (hc : c.IsTurn ϑ w) (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (c.newEdges w), F S = ∑ S ∈ tuplesOn ϑ w,
      ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
        ∑ x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
          F (c.newTuple S x v') := by
  rw [sum_tuplesOn_insert (by simp [hc.highExt_notMem, hc.fst_ne_snd.symm]),
    sum_tuplesOn_insert hc.high_notMem]
  refine sum_congr rfl fun S _ ↦ ?_
  -- `x` has the columns `x₁` and `x₂`, and the matrix at `W₂ → Ṽ` has the rows `x₂` and `v'`.
  rw [sum_comm (γ := Matrix T B (gridModulus ϑ).ResidueRing), sum_eq_sum_fromCols, eq_comm,
    sum_comm]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [← (reindex c.highEquiv c.sndEquiv).sum_comp, sum_eq_sum_fromRows]
  simp [newTuple]

section Turned

variable {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}

/-- The column Fourier transform of a path datum `Ψ'` on the old path depends on `S` only through
the matrices of the preserved edges `w`. -/
lemma columnFourier_congr {S S' : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ') (h_eq : ∀ e ∈ w, S e = S' e) :
    c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' := by
  funext v' y
  refine sum_congr rfl fun v _ ↦ congrArg _ (hΨ'.dependsOn fun e he ↦ ?_)
  -- The tuples of `S, y, v` and of `S', y, v` agree on every old edge.
  obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
  · simp [oldTuple]
  · simp [hc.oldTuple_low]
  · simp [hc.oldTuple_apply_of_mem _ _ he, h_eq e he]

/-- Let the corner be a turn and `Ψ'` a path datum on the old path, let `g` be an admissible family
and let `k` be an invertible matrix at the removed node `c.low`. Then moving `S` by `g`, replacing
`v'` by `v' * c.sndGL g` and `y` by `(c.sumGL g)⁻¹ * y * k` changes the column Fourier transform
only by the characters of the edges at the determinants. -/
lemma columnFourier_tupleAction (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (k : GL (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing) (S : EdgeTuple ϑ) :
    c.char ϑ k.val.det * edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
      edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w *
      c.columnFourier ψ Ψ' (tupleAction g S) (v' * (c.sndGL g).val)
        ((c.sumGL g)⁻¹.val * y * k.val) =
    c.columnFourier ψ Ψ' S v' y := by
  -- Let `g'` be `k` at `V'`, `k ⊕ 1` at `Ṽ'` and `g` elsewhere. By invariance `Ψ'` at a tuple moved
  -- by `g'` is its value divided by the characters; the sum over `v` is reindexed by `v ↦ g⁻¹ v`.
  obtain ⟨g', hg', h_low, h_ext, h_other⟩ := hc.exists_eq_low g hg k
  obtain ⟨h_fst, h_snd⟩ : g' c.fst = g c.fst ∧ g' c.snd = g c.snd := by
    simp [h_other, hc.ne_low_and_ne_lowExt]
  have h_w : ∀ e ∈ w, g' e.1 = g e.1 ∧ g' e.2 = g e.2 := by grind [→ hc.endpoints_notMem]
  have h_char : edgeCharProd g' (c.oldEdges w) =
      c.char ϑ k.val.det * edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
        edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w := by
    simp +contextual [edgeCharProd, char, hc.low_notMem, hc.lowExt_notMem, hc.fst_ne_snd.symm,
      h_low, h_ext, h_fst, h_snd, h_w, MulChar.inv_apply_eq_inv', field]
  -- Moving the tuple of `S, y, v` by `g'` moves `S`, `y` and `v` separately.
  have h_tuple (v : Matrix B T (gridModulus ϑ).ResidueRing) :
      Ψ' (tupleAction g' (c.oldTuple S y v)) = Ψ' (c.oldTuple (tupleAction g S)
        ((c.sumGL g)⁻¹.val * y * k.val) ((c.sndGL g)⁻¹.val * v)) := by
    refine hΨ'.dependsOn fun e he ↦ ?_
    obtain rfl | rfl | he : e = (c.lowExt, c.snd) ∨ e = (c.low, c.fst) ∨ e ∈ w := by simpa using he
    · -- On `Ṽ' → W₂` the equation holds entry by entry in the two blocks of columns.
      simp [tupleAction, oldTuple, h_ext, h_snd, ← Matrix.ext_iff, ← map_inv, Matrix.mul_apply,
        reindex_equiv c.sndEquiv, reindex_equiv c.lowEquiv, toRows₂, Matrix.one_apply]
    · -- On `V' → W₁` it is the block `y₁` that moves.
      simp [tupleAction, hc.oldTuple_low, h_low, h_fst, ← Matrix.ext_iff, ← map_inv,
        Matrix.mul_apply, toRows₁]
    · simp [tupleAction, hc.oldTuple_apply_of_mem _ _ he, h_w e he]
  rw [← h_char, columnFourier, columnFourier,
    ← (mul_right_injective_of_invertible (c.sndGL g)⁻¹.val).bijective_of_finite.sum_comp, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have h_cancel : v' * (c.sndGL g).val * ((c.sndGL g)⁻¹.val * v) = v' * v := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ v, Units.mul_inv, Matrix.one_mul]
  rw [h_cancel, ← h_tuple, mul_left_comm, hΨ'.invariant g' hg']

/-- If the column Fourier transform of a path datum `Ψ'` on the old path is nonzero at `(v', y)`,
then the blocks of rows of `y` that lie on vertical edges, and the matrices of `S` on the vertical
edges in `w`, have left inverses. -/
lemma hasLeftInv_of_columnFourier_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
    (v' : Matrix T B (gridModulus ϑ).ResidueRing) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (h_ne : c.columnFourier ψ Ψ' S v' y ≠ 0) :
    (IsVerticalEdge c.low c.fst → HasLeftInv y.toRows₁) ∧
    (IsVerticalEdge c.lowExt c.snd → HasLeftInv y.toRows₂) ∧
    ∀ e ∈ w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h_ne
  have h_inv : ∀ e ∈ c.oldEdges w, IsVerticalEdge e.1 e.2 → HasLeftInv (c.oldTuple S y v e) :=
    hΨ'.hasLeftInv _ (right_ne_zero_of_mul hv)
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, fun e he h_vert ↦ ?_⟩
  · simpa [hc.oldTuple_low] using h_inv (c.low, c.fst) (by simp) h_vert
  · -- A left inverse of `(y₂ v)` has a left inverse of `y₂` as its upper block.
    obtain ⟨L, hL⟩ : HasLeftInv (c.oldTuple S y v (c.lowExt, c.snd)) := h_inv _ (by simp) h_vert
    refine ⟨L.submatrix (c.lowEquiv ∘ .inl) c.sndEquiv, Matrix.ext fun i j ↦ ?_⟩
    simpa [oldTuple, Matrix.mul_apply, reindex_equiv c.sndEquiv, Matrix.one_apply] using
      congrFun₂ hL (c.lowEquiv (.inl i)) (c.lowEquiv (.inl j))
  · simpa [hc.oldTuple_apply_of_mem _ _ he] using h_inv e (by simp [he]) h_vert

/-- An admissible family `g` moves the row `v'` read on the new edge at `Ṽ` only through its
element at `W₂`. -/
lemma newRow_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) : c.newRow (tupleAction g S) = c.newRow S * (c.sndGL g).val := by
  -- Entry by entry, as `g` fixes the line at `Ṽ`.
  ext i j
  simp [newRow, tupleAction, hc.apply_highExt g hg, ← map_inv, Matrix.mul_apply,
    reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv, toRows₂, Matrix.one_apply]

/-- Let the corner `c` be a turn (`hc`). An admissible family `g` acts on tuples by `tupleAction`.
This moves the matrix `c.newMatrix S` read on the new edges on the left by `(g c.high)⁻¹`, the
inverse of its element at the node `V = c.high`. It moves it on the right by `c.sumGL g`, its
element on `W₁ ⊕ W₂`. -/
lemma newMatrix_tupleAction (hc : c.IsTurn ϑ w) {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    c.newMatrix (tupleAction g S) = (g c.high)⁻¹.val * (c.newMatrix S * (c.sumGL g).val) := by
  -- Entry by entry, in the columns of `W₁` and in those of `W₂`.
  rw [← Matrix.mul_assoc]
  ext i (j | j) <;> simp [newMatrix, tupleAction, hc.apply_highExt g hg, ← map_inv, toRows₁,
    Matrix.mul_apply, reindex_equiv c.sndEquiv, reindex_equiv c.highEquiv]

/-- Let the corner `c` be a turn (`hc`), `Ψ'` a path datum on the old edges (`hΨ'`) and `v'` a
matrix. Then the function `matchOf` of the column Fourier transform `c.columnFourier ψ Ψ' S v'` is
matched with this transform for the character `c.char ϑ`. -/
lemma areMatched_columnFourier (hc : c.IsTurn ϑ w) (v' : Matrix T B (gridModulus ϑ).ResidueRing)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    AreMatched ⊤ ε (c.char ϑ) (matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S v'))
      (c.columnFourier ψ Ψ' S v') := by
  refine areMatched_matchOf (fun y hy ↦ ?_) fun y k ↦ ?_
  · -- The support condition: one of the blocks of `y` lies on a vertical edge.
    obtain ⟨h_fst, h_snd, -⟩ := hc.hasLeftInv_of_columnFourier_ne_zero y v' hΨ' hy
    exact exists_eq_firstCols (Modulus.isValuationPair_residueRing _) ε (by grind [hc.vertical])
  · -- The character condition: invariance under the identity family, with `k` at `V'`.
    simpa [tupleAction_one, edgeCharProd, ← Prod.one_eq_mk] using
      hc.columnFourier_tupleAction y v' hΨ' (g := 1)
        (by simp [IsAdmissibleFamily, ← Prod.one_eq_mk]) k S

/-- Let the corner `c` be a turn and `Ψ'` a path datum on the old path. The turned datum
`c.turned ε ψ Ψ'` is the match of the Fourier transform of `Ψ'` in the column of the line, read on
the new edges; `ε` is the bijection between the indices of the removed and added nodes and those of
the two kept nodes. It is fixed by the action of an admissible family `g` up to `edgeCharProd g` of
the edges of the new path: the product over the edges `(p, q)` of their characters at
`det (g q) / det (g p)`. -/
lemma turned_tupleAction (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g) (S : EdgeTuple ϑ) :
    edgeCharProd g (c.newEdges w) * c.turned ε ψ Ψ' (tupleAction g S) = c.turned ε ψ Ψ' S := by
  -- The match commutes with the action at `W₁ ⊕ W₂` and transforms by `χ⁻¹` at `V`.
  let H := c.columnFourier ψ Ψ' (tupleAction g S) (c.newRow S * (c.sndGL g).val)
  let Φ := matchOf (c.char ϑ) ε H
  have h_moved : AreMatched ⊤ ε (c.char ϑ) Φ H := hc.areMatched_columnFourier _ hΨ' ε _
  let a : ℂ := edgeChar ϑ (c.low, c.fst) (g c.fst).val.det *
    edgeChar ϑ (c.lowExt, c.snd) (g c.snd).val.det * edgeCharProd g w
  have h_fourier :
      c.columnFourier ψ Ψ' S (c.newRow S) = fun y ↦ a * H ((c.sumGL g)⁻¹.val * y) := by
    funext y
    simpa [a, H] using (hc.columnFourier_tupleAction y (c.newRow S) hΨ' hg 1 S).symm
  have h_translate : AreMatched ⊤ ε (c.char ϑ)
      (fun x ↦ a * c.char ϑ (c.sumGL g).val.det * Φ (x * (c.sumGL g).val))
      (c.columnFourier ψ Ψ' S (c.newRow S)) := by
    simpa only [h_fourier] using h_moved.translate a (c.sumGL g)
  have h_sum : c.turned ε ψ Ψ' S =
      a * c.char ϑ (c.sumGL g).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [turned, (hc.areMatched_columnFourier (c.newRow S) hΨ' ε S).unique h_translate]
  have h_value : c.turned ε ψ Ψ' (tupleAction g S) =
      c.char ϑ (g c.high).val.det * Φ (c.newMatrix S * (c.sumGL g).val) := by
    rw [turned, hc.newRow_tupleAction hg, hc.newMatrix_tupleAction hg]
    refine (h_moved.left_mul (g := g c.high) (by simp [mem_intGL])).symm.trans ?_
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  -- Opposite edges have the same character.
  have h_char : edgeCharProd g (c.newEdges w) * c.char ϑ (g c.high).val.det =
      a * c.char ϑ (c.sumGL g).val.det := by
    simp [a, edgeCharProd, char, hc.high_notMem, hc.highExt_notMem, hc.fst_ne_snd.symm,
      hc.edgeChar_fst, hc.edgeChar_snd, hc.apply_highExt g hg, MulChar.inv_apply_eq_inv']
    field [MulChar.apply_eq_zero_iff]
  rw [h_value, ← mul_assoc, h_char, h_sum]

/-! ### The turned datum and the sum over a square -/

/-- Let the corner `c` be a turn (`hc`) and `Ψ'` a path datum on the old edges (`hΨ'`). If
`c.turned ε ψ Ψ' S` is nonzero, then there is an invertible matrix `γ` with
`c.newMatrix S = invLastRows ε γ`, the matrix on the new edges. For this `γ` the value
`c.turned ε ψ Ψ' S` is `χ(det γ)`, for `χ = c.char ϑ`, times `c.columnFourier ψ Ψ' S` taken at the
row `c.newRow S` and at `firstCols ε γ`. -/
lemma exists_turned_eq {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∃ γ : GL (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing,
      c.newMatrix S = invLastRows ε γ ∧
      c.turned ε ψ Ψ' S =
        c.char ϑ γ.val.det * c.columnFourier ψ Ψ' S (c.newRow S) (firstCols ε γ) := by
  have h_match := hc.areMatched_columnFourier (ψ := ψ) (c.newRow S) hΨ' ε S
  obtain ⟨γ, hγ, hx⟩ := h_match.supp_left _ hS
  exact ⟨γ, hx, by rw [turned, hx, h_match.apply_eq γ hγ]⟩

/-- Let the corner be a turn, `Ψ'` a path datum on the old path and `ε` the bijection between the
indices of the removed and added nodes and those of the two kept nodes, for which the turned datum
is formed. Where this datum is nonzero at `S`, the matrices of `S` on the vertical edges of the new
path have left inverses, as a path datum on the new path requires. -/
lemma hasLeftInv_of_turned_ne_zero {S : EdgeTuple ϑ} (hc : c.IsTurn ϑ w)
    (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (hS : c.turned ε ψ Ψ' S ≠ 0) :
    ∀ e ∈ c.newEdges w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e) := by
  obtain ⟨γ, hx, h_value⟩ := hc.exists_turned_eq hΨ' ε hS
  obtain ⟨h_fst, h_snd, h_w⟩ := hc.hasLeftInv_of_columnFourier_ne_zero (firstCols ε γ)
    (c.newRow S) hΨ' (right_ne_zero_of_mul (h_value.symm.trans_ne hS))
  obtain ⟨h_cols₂, h_cols₁⟩ :
      (HasLeftInv (firstCols ε γ).toRows₁ → HasLeftInv (c.newMatrix S).toCols₂) ∧
      (HasLeftInv (firstCols ε γ).toRows₂ → HasLeftInv (c.newMatrix S).toCols₁) := by
    simpa only [hx] using hasLeftInv_toCols_of_hasLeftInv_toRows ε γ
  -- A vertical new edge is opposite to a vertical old edge.
  have h_opp₁ : IsVerticalEdge c.fst c.high → IsVerticalEdge c.lowExt c.snd := by
    grind [hc.vertical]
  have h_opp₂ : IsVerticalEdge c.snd c.highExt → IsVerticalEdge c.low c.fst := by
    grind [hc.vertical]
  simp only [mem_insert, forall_eq_or_imp]
  refine ⟨fun h_vert ↦ ?_, fun h_vert ↦ ?_, h_w⟩
  · -- The matrix `(x₂; v')` is split injective where `x₂` is.
    obtain ⟨L, hL⟩ : HasLeftInv (c.newMatrix S).toCols₂ := h_cols₂ (h_fst (h_opp₂ h_vert))
    refine ⟨(fromCols L 0).submatrix c.sndEquiv.symm c.highEquiv.symm, ?_⟩
    simpa [newMatrix, ← Matrix.ext_iff, Matrix.mul_apply, reindex_equiv c.sndEquiv,
      reindex_equiv c.highEquiv, toRows₁, Matrix.one_apply] using hL
  · simpa [newMatrix] using h_cols₁ (h_snd (h_opp₁ h_vert))

/-- Let the corner `c` be a turn (`hc`) and `Ψ'` a path datum (`IsPathDatum`) on the old edges,
whose values are sums of at most `N` roots of unity. Then each value `c.turned ε ψ Ψ' S` of the
datum on the new path is a sum of roots of unity, at most `N` times the number of matrices in
`Matrix B T` over the residue ring. -/
lemma isSumOfRootsOfUnity_turned (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B) (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity (card (Matrix B T (gridModulus ϑ).ResidueRing) * N)
      (c.turned ε ψ Ψ' S) := by
  by_cases hS : c.turned ε ψ Ψ' S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  obtain ⟨γ, -, h_value⟩ := hc.exists_turned_eq hΨ' ε hS
  have h_char : IsOfFinOrder (c.char ϑ γ.val.det) :=
    (c.char ϑ).isOfFinOrder (isUnits_det_units γ).isOfFinOrder
  have h_psi (r : (gridModulus ϑ).ResidueRing) : IsOfFinOrder (ψ r) :=
    ψ.toMonoidHom.isOfFinOrder (isMulTorsion_of_finite _)
  rw [h_value]
  exact .mul_left (.sum fun v ↦ (hΨ'.isSumOfRootsOfUnity _).mul_left (h_psi _)) h_char

end Turned

/-- Turning a path datum: let the corner be a turn and let `Ψ'` be a path datum on the old path,
with at most `N` roots of unity in a value. Hold fixed the matrices of the preserved edges and take
the Fourier transform of `Ψ'` in the column of the line (`columnFourier`). For each row `v'` the
match of the transform is `Ψ(·, v')` for a path datum `Ψ` on the new path, and the bound for the
number of roots of unity in a value is multiplied by the number of column matrices `v`. -/
theorem exists_isPathDatum (hc : c.IsTurn ϑ w) (hΨ' : IsPathDatum N (c.oldEdges w) Ψ')
    (ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B)
    (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) :
    ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (card (Matrix B T (gridModulus ϑ).ResidueRing) * N) (c.newEdges w) Ψ ∧
      ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ ε (c.char ϑ)
          (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
            Ψ (c.newTuple S x v'))
          (c.columnFourier ψ Ψ' S v') := by
  -- The datum is the turned one; it depends only on the matrices of the new edges.
  have h_dep : DependsOn (c.turned ε ψ Ψ') (c.newEdges w : Set (GridNode × GridNode)) := by
    intro S S' h_agree
    have h_fourier : c.columnFourier ψ Ψ' S = c.columnFourier ψ Ψ' S' :=
      hc.columnFourier_congr hΨ' fun e he ↦ h_agree e (by simp [he])
    simp only [turned, newRow, newMatrix, h_agree (c.snd, c.highExt) (by simp),
      h_agree (c.fst, c.high) (by simp), h_fourier]
  refine ⟨c.turned ε ψ Ψ', ⟨h_dep, fun g hg ↦ hc.turned_tupleAction hΨ' ε hg,
    fun S ↦ hc.hasLeftInv_of_turned_ne_zero hΨ' ε, hc.isSumOfRootsOfUnity_turned hΨ' ε⟩,
    fun S v' ↦ ?_⟩
  have h_turned : (fun x ↦ c.turned ε ψ Ψ' (c.newTuple S x v')) =
      matchOf (c.char ϑ) ε (c.columnFourier ψ Ψ' S v') := by
    funext x
    rw [turned, newRow_newTuple, hc.newMatrix_newTuple,
      hc.columnFourier_congr hΨ' fun e he ↦ hc.newTuple_apply_of_mem x v' he]
  simpa only [h_turned] using hc.areMatched_columnFourier v' hΨ' ε S

/-- The exchange on a square at which the path turns. The sum over the tuples on the old path
(`tuplesOn`) against `Ψ'` equals `C` times the sum over the tuples on the new path against a datum
`Ψ` that matches the column Fourier transform of `Ψ'`. The square law with constant `C` is given for
a family of pairs `L i, L' i`. The index `f S v'` may depend on the matrices of the preserved edges
`w` and on the row `v'`. -/
lemma sum_eq_of_squareLaw (hc : c.IsTurn ϑ w) {Ψ : EdgeTuple ϑ → ℂ}
    {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ}
    {ε : D.NodeIndex c.low ⊕ D.NodeIndex c.high ≃ D.NodeIndex c.fst ⊕ B}
    (h_match : ∀ (S : EdgeTuple ϑ) (v' : Matrix T B (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ ε (c.char ϑ)
        (fun x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing ↦
          Ψ (c.newTuple S x v'))
        (c.columnFourier ψ Ψ' S v'))
    {J : Type} {C : ℂ}
    {L : J → Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing → ℂ}
    {L' : J → Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing → ℂ}
    (h_law : ∀ i : J, SquareLaw (c.char ϑ) ε C (L i) (L' i))
    {f : EdgeTuple ϑ → Matrix T B (gridModulus ϑ).ResidueRing → J} (hf : DependsOn f w) :
    ∑ S ∈ tuplesOn ϑ (c.oldEdges w), Ψ' S *
        ∑ v' : Matrix T B (gridModulus ϑ).ResidueRing,
          ψ (v' * c.oldColumn S).trace * L' (f S v') (c.oldMatrix S) =
      C * ∑ S ∈ tuplesOn ϑ (c.newEdges w), Ψ S * L (f S (c.newRow S)) (c.newMatrix S) := by
  rw [hc.sum_tuplesOn_oldEdges, hc.sum_tuplesOn_newEdges, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  -- The index does not see the matrices on the sides of the square.
  have h_old (y : Matrix (D.NodeIndex c.fst ⊕ B) (D.NodeIndex c.low) (gridModulus ϑ).ResidueRing)
      (v : Matrix B T (gridModulus ϑ).ResidueRing) : f (c.oldTuple S y v) = f S :=
    hf fun _ ↦ hc.oldTuple_apply_of_mem y v
  have h_new (x : Matrix (D.NodeIndex c.high) (D.NodeIndex c.fst ⊕ B) (gridModulus ϑ).ResidueRing)
      (v' : Matrix T B (gridModulus ϑ).ResidueRing) : f (c.newTuple S x v') = f S :=
    hf fun _ ↦ hc.newTuple_apply_of_mem x v'
  calc _
    _ = ∑ v', ∑ y, c.columnFourier ψ Ψ' S v' y * L' (f S v') y := by
      simp only [h_old, hc.oldMatrix_oldTuple, oldColumn_oldTuple, columnFourier, mul_sum, sum_mul]
      rw [sum_comm_cycle]
      simp only [mul_assoc, mul_left_comm (Ψ' _)]
    _ = ∑ v', C * ∑ x, Ψ (c.newTuple S x v') * L (f S v') x :=
      sum_congr rfl fun v' _ ↦ (h_law (f S v')).sum_eq_of_areMatched _ _ (h_match S v')
    _ = _ := by simp only [h_new, newRow_newTuple, hc.newMatrix_newTuple, mul_sum]

end IsTurn

end Corner

end GridMove

/-! ## The exchange on a square of the grids -/

section GridSquare

open Fintype Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

variable (D) in
/-- The ratio of the turn at `(i, j)`: the product over `1 ≤ s ≤ D.t` of the ratios of Hecke values
at `s` of the character `untwistedLiftChar (i + 1) * untwistedLiftChar (j + 1)` at the twist
`ϑ ^ (j + 1)`. -/
noncomputable def turnRatio (i j : ℕ) (ϑ : D.MFoldTwist) : ℝ :=
  D.lRatioProd (D.untwistedLiftChar (i + 1) * D.untwistedLiftChar (j + 1)) D.t (ϑ.pow (j + 1))

/-- The critical pair of a square: the character `ν = untwistedLiftChar (a + 1) * untwistedLiftChar
(b + 1)`, of weight `-(D.liftWeight (a + 1) + D.liftWeight (b + 1))`, with its tame part `tamePart`
and the integer `z = D.t`. In a critical pair (`D.CriticalPair`) minus the weight is at least `z`
and at most `4 * D.b` at every infinite place. -/
noncomputable def squarePair (ha : a < D.m) (hb : b < D.m) : D.CriticalPair where
  character := D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)
  negWeight := D.liftWeight (b + 1) + D.liftWeight (a + 1)
  tamePart := D.chiMLocal ^ (a + 1 + (b + 1) : ℤ)
  z := D.t
  hasWeight := by
    -- the weights add, and the tame parts multiply
    simpa [← zpow_add] using! (D.untwistedLiftChar_hasWeight a.succ).mul
      (D.untwistedLiftChar_hasWeight b.succ)
  tamePart_eq_one := by simp_all
  z_mem := by grind
  le_negWeight := by grind [Pi.add_apply]
  negWeight_le v := by
    simp only [Pi.add_apply]
    grind [liftWeight_le_two_mul_b]

/-- The pair `squarePair ha hb` of the square `(a, b)` is ramified: its tame part is nontrivial
exactly at the chosen places. -/
lemma isRamified_squarePair (ha : a < D.m) (hb : b < D.m) : (squarePair ha hb).IsRamified :=
  D.chiMLocal_zpow_ne_one_iff_isChosen (a + 1 + (b + 1)) (by omega) (by omega)

/-- For `i, j < D.m` the ratio `turnRatio i j` of a turn is the product of the ratios of Hecke
values of a ramified critical pair at the powers `ϑ ^ (j + 1)` of the twists. -/
lemma isRamifiedRatio_turnRatio {i j : ℕ} (hi : i < D.m) (hj : j < D.m) :
    D.IsRamifiedRatio (D.turnRatio i j) :=
  ⟨squarePair hi hj, ⟨j + 1, by omega, by omega⟩, isRamified_squarePair hi hj, fun _ ↦ rfl⟩

lemma isRamifiedRatio_turnRatio_of_mem (s : ℕ × ℕ)
    (hs : s ∈ Finset.range D.m ×ˢ Finset.range D.m) : D.IsRamifiedRatio (D.turnRatio s.1 s.2) :=
  isRamifiedRatio_turnRatio (by grind) (by grind)

/-- The two pairs of opposite corners of a square of the grid `z` have the same sum of ranks. -/
lemma card_gridIndex_square (z : Bool) (a b : ℕ) :
    card (D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1)) =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  cases z <;> simp [card_gridIndex] <;> grind

/-- The character of the residue ring with given tame parts is multiplicative in the tame parts. -/
lemma charOfTamePart_gridModulus_mul {ϑ : D.MFoldTwist}
    (ψ ψ' : ∀ w : FinPlace D.E, MulChar (ResField w) ℂ) :
    (gridModulus ϑ).charOfTamePart (ψ * ψ') =
      (gridModulus ϑ).charOfTamePart ψ * (gridModulus ϑ).charOfTamePart ψ' := by
  ext
  apply finprod_mul_distrib <;> toFinite_tac

/-- The characters of the two edges at the node `(a, b)` of the grid `z` multiply to the character
with components `(squarePair ha hb).tamePart * ϑ.tamePart ^ n`, for `n = a + 1` if `z` and
`n = b + 1` otherwise. -/
lemma edgeChar_columnEdge_mul_rowEdge (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist) :
    edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b) =
      (gridModulus ϑ).charOfTamePart ((squarePair ha hb).tamePart * ϑ.tamePart ^
        ((if z then a else b) + 1)) := by
  rw [edgeChar, edgeChar, ← charOfTamePart_gridModulus_mul]
  congr 1
  -- One of the two tame parts carries a power of the twist, the other the trivial twist.
  have h_one : (1 : D.Twist).tamePart = 1 := rfl
  cases z <;> simp [squarePair, liftTamePart, TameChar.pow, h_one, zpow_add, mul_assoc, mul_comm,
    mul_left_comm]

/-- Let `a, b < D.m`, let `r` be the sum of the ranks of the corners `(a, b + 1)` and `(a + 1, b)`
of the grid `z`, and let `p`, `q` be index types with `card p + card q = r`. The character
`gridChar ϑ z a p` of the edges of the lifts times `gridChar ϑ (!z) b q`, that of the edges of the
transposed lifts, is `rankTwist` of the product `ν * ϑ.toAutChar ^ n` in the rank `r`. Here
`ν = (squarePair ha hb).character = D.untwistedLiftChar (a + 1) * D.untwistedLiftChar (b + 1)`, with
`D.untwistedLiftChar j` the untwisted character of the `j`-th lift, `ϑ.toAutChar` is the character
of the twist `ϑ`, and `n = a + 1` if `z`, `n = b + 1` otherwise. -/
lemma gridChar_mul_gridChar_eq_rankTwist (z : Bool) (ha : a < D.m) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {p q : Type} [Fintype p] [Fintype q]
    (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
    gridChar ϑ z a p * gridChar ϑ (!z) b q =
      rankTwist ((squarePair ha hb).character * ϑ.toAutChar ^ ((if z then a else b) + 1))
        (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
  -- The sum of the two ranks is even, so the rounded halves of `card p` and `card q` add up.
  have h_half : (card p + (!z).toNat) / 2 + (card q + z.toNat) / 2 =
      card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) / 2 := by
    cases z <;> simp_all [card_gridIndex] <;> grind
  rw [rankTwist, ← h_half]
  cases z <;> simp only [squarePair, gridChar, liftChar, TameChar.pow, TameChar.one, Bool.cond_true,
    Bool.cond_false, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false, ite_true,
    ite_false, Bool.false_eq_true, pow_add] <;> ac_rfl

/-- For the sum `W` of the corners `(a, b + 1)` and `(a + 1, b)` of the square, half the rank of
`W` minus its number of negative signs is at most `(squarePair ha hb).negWeight τ`, minus the
weight of the pair of the square at the infinite place `τ`. The signs are `D.gridSigns z 0`, those
of the nodes of the grid `z` (offset `0`). -/
lemma card_gridIndex_square_le (z : Bool) (ha : a < D.m) (hb : b < D.m)
    (τ : NumberField.InfinitePlace D.E) :
    (card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) : ℤ) ≤
      2 * ((squarePair ha hb).negWeight τ : ℤ) +
        2 * (negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) : ℤ) := by
  -- both ranks are at most `2 * D.n D.m ≤ 2 * D.halfGap`, and both weights are at least `D.halfGap`
  have h_n : D.n D.m ≤ D.halfGap := D.nat_le_of_hasLogBound
  simp only [squarePair, Fintype.card_sum, Pi.add_apply, negCount_sumElim, Nat.cast_add]
  grw [card_gridIndex_le, card_gridIndex_le, h_n] <;> grind

/-- Crossing the square `(a, b)` of the grid `z`, for `a, b < m`: there are a constant `κ`, a
bijection `σ` between the indices of the two pairs of opposite corners and numbers `c ϑ ≠ 0` with
the following property. Let `f` be a form at the node `(a, b + 1)` and `l` a functional on the forms
at the node `(a + 1, b)`. Then the values of `l` at the images of `f` through `(a + 1, b + 1)`, by a
lift and a transposed lift, each by a matrix modulo `gridModulus ϑ`, and through `(a, b)`, by a
transposed lift and a lift, satisfy the square law with constant `κ / c ϑ`; the constant `κ` may be
`0`. The character of the law is the inverse of the product of the characters `edgeChar` of the
edges from `(a, b)` to `(a, b + 1)` (`columnEdge`) and to `(a + 1, b)` (`rowEdge`). The numbers
`c ϑ` have absolute value `turnRatio` up to a constant and a power of the norm of the modulus of
`ϑ`. -/
lemma exists_squareLaw_grid_hasAbsUpToNormPower (z : Bool) (ha : a < D.m) (hb : b < D.m) :
    ∃ (κ : ℂ) (σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
        D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (c : D.MFoldTwist → ℂˣ),
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (ϑ : D.MFoldTwist) (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw (edgeChar ϑ (columnEdge z a b) * edgeChar ϑ (rowEdge z a b))⁻¹ σ (κ / c ϑ)
          -- the lift of `f`, then the transposed lift
          (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
              (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
            l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          -- the transposed lift of `f`, then the lift
          (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
              (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
            l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) := by
  -- The character of the square is `(ν * ϑ.toAutChar ^ n)⁻¹` for `ν = pair.character`, with
  -- `n = a + 1` if `z` and `n = b + 1` otherwise. It is tame, and a function `c` of `ϑ` with
  -- `‖c ϑ‖ ^ 2` a constant times `lValueProd` of this character has the absolute value
  -- `turnRatio` up to a constant and a power of the norm.
  let pair : D.CriticalPair := squarePair ha hb
  let n : D.LiftIndex := ⟨(if z then a else b) + 1, by grind⟩
  have h_signs : negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) =
      negCount (D.gridSigns z 0 (a + 1) (b + 1)) + negCount (D.gridSigns z 0 a b) := by
    simp [negCount_gridSigns, add_comm]
  have h_rank : card (D.GridIndex z (a + 1) (b + 1)) = card (D.GridIndex z a b) + 2 * D.t := by
    cases z <;> simp [card_gridIndex] <;> grind
  have h_ratio : (fun ϑ : D.MFoldTwist ↦ D.lRatioProd pair.character pair.z (ϑ.pow n)) =
      if z then D.turnRatio b a else D.turnRatio a b := by
    funext ϑ
    cases z <;> simp [pair, n, squarePair, turnRatio, mul_comm (D.untwistedLiftChar (b + 1))]
  have h_card := card_gridIndex_square (D := D) z a b
  -- On the two kept corners together at least two more signs are positive than negative.
  have h_few_neg :
      2 * negCount (Sum.elim (D.gridSigns z 0 a (b + 1)) (D.gridSigns z 0 (a + 1) b)) + 2 ≤
        card (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    cases z <;> simp [card_gridIndex, negCount_gridSigns] <;> grind
  have h_chars (ϑ : D.MFoldTwist) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card (D.GridIndex z a (b + 1)) + card (D.GridIndex z (a + 1) b)) :
      gridChar ϑ z a p * gridChar ϑ (!z) b q =
        rankTwist (pair.character * ϑ.toAutChar ^ n.val)⁻¹⁻¹
          (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) := by
    simpa only [inv_inv] using gridChar_mul_gridChar_eq_rankTwist z ha hb ϑ hpq
  have h_square : ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ),
      ‖c‖ ^ 2 = C * lValueProd (D.twistModulus ϑ D.natB).places
        (pair.character * ϑ.toAutChar ^ n.val)⁻¹ D.t ∧
      ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
        SquareLaw ((gridModulus ϑ).charOfTamePart (pair.tamePart * ϑ.tamePart ^ n.val))⁻¹
          (equivOfCardEq h_card)
          (κ / c) (fun x ↦ l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
          (fun y ↦ l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))) :=
    one_square_identity_of_isEdgeFamily (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) (b + 1))
      (D.gridSpace 0 z a (b + 1))
      (D.gridSpace 0 z (a + 1) b) (isEdgeFamily_grid_succ_right id ha hb)
      (isEdgeFamily_grid_succ_left id ha hb) (isEdgeFamily_grid_succ_left id ha hb.le)
      (isEdgeFamily_grid_succ_right id ha.le hb) (equivOfCardEq h_card) h_signs D.t h_rank h_few_neg
      (card_gridIndex_square_le z ha hb)
      (pair.isTameFor_inv_mul_pow (isRamified_squarePair ha hb) D.natB n) h_chars
  choose C κ c hc_ne hc_norm h_law using h_square
  refine ⟨κ, equivOfCardEq h_card, fun ϑ ↦ Units.mk0 (c ϑ) (hc_ne ϑ), ?_, fun ϑ f l ↦ ?_⟩
  · simpa only [h_ratio, Units.val_mk0] using
      pair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd D.natB n hc_norm
  · rw [edgeChar_columnEdge_mul_rowEdge z ha hb ϑ]
    exact h_law ϑ f l

end GridSquare

/-!
## Transfers of periods, and turns off the diagonal

The property that one turn provides, `New.Data.TransfersPeriods`, passes to composites of turns.
-/

section RowLadder

open Fintype Finset Matrix Function Exchange

variable {P : Parameters} {D : Data P} {a b : ℕ}

/-- The property of turns and their composites, for any two paths `Γ'`, `Γ`: path data `Ψ'` on `Γ'`
give path data `Ψ` on `Γ` with the bound for the number of roots of unity in a value multiplied by
`k`, and if `Ψ` is proportional to `Ξ`, then `Ψ'` is proportional to `Ξ / c`. A triple
(`D.PeriodTriple`) is a twist and two forms, one at the start of each half of a path; `Ψ` is
proportional to `Ξ` (`IsProportional`) if at each real point its period, a function of the
triples, is a multiple of `Ξ` by a number independent of the triple. -/
def TransfersPeriods (Γ' Γ : TwoGridPath D.m) (k : D.MFoldTwist → ℕ) (c : D.MFoldTwist → ℂˣ) :
    Prop :=
  ∀ (N : D.MFoldTwist → ℕ) (Ψ' : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ),
    (∀ ϑ : D.MFoldTwist, IsPathDatum (N ϑ) Γ'.edges (Ψ' ϑ)) →
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (k ϑ * N ϑ) Γ.edges (Ψ ϑ)) ∧
      ∀ Ξ : D.PeriodTriple → ℂ, IsProportional Γ Ψ Ξ →
        IsProportional Γ' Ψ' fun x : D.PeriodTriple ↦ Ξ x / c x.1

lemma TransfersPeriods.refl (Γ : TwoGridPath D.m) : TransfersPeriods Γ Γ 1 1 :=
  fun N Ψ hΨ ↦ ⟨Ψ, by simpa using hΨ, by simp⟩

/-- A pair of paths that transfers periods with bound `k` also transfers them with every larger
bound `k'`. -/
lemma TransfersPeriods.mono {Γ' Γ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c : D.MFoldTwist → ℂˣ} (h_transfer : TransfersPeriods Γ' Γ k c) (hk : k ≤ k') :
    TransfersPeriods Γ' Γ k' c := by
  refine fun N Ψ' hΨ' ↦ (h_transfer N Ψ' hΨ').imp fun Ψ ⟨hΨ, h_prop⟩ ↦ ⟨fun ϑ ↦ ?_, h_prop⟩
  exact (hΨ ϑ).mono (Nat.mul_le_mul_right (N ϑ) (hk ϑ))

/-- Period transfers compose: the bounds and the constants multiply. -/
lemma TransfersPeriods.trans {Γ₁ Γ₂ Γ₃ : TwoGridPath D.m} {k k' : D.MFoldTwist → ℕ}
    {c c' : D.MFoldTwist → ℂˣ} (h₁₂ : TransfersPeriods Γ₁ Γ₂ k c)
    (h₂₃ : TransfersPeriods Γ₂ Γ₃ k' c') :
    TransfersPeriods Γ₁ Γ₃ (k * k') (c * c') := by
  intro N Ψ₁ hΨ₁
  obtain ⟨Ψ₂, hΨ₂, h_prop₁₂⟩ := h₁₂ N Ψ₁ hΨ₁
  obtain ⟨Ψ₃, hΨ₃, h_prop₂₃⟩ := h₂₃ (fun ϑ : D.MFoldTwist ↦ k ϑ * N ϑ) Ψ₂ hΨ₂
  refine ⟨Ψ₃, by simpa only [Pi.mul_apply, mul_assoc, mul_left_comm] using hΨ₃, fun Ξ hΞ ↦ ?_⟩
  simpa only [Pi.mul_apply, Units.val_mul, div_div, mul_comm] using h_prop₁₂ _ (h_prop₂₃ Ξ hΞ)

variable (D) in
/-- The corner at the node `(a, b)` of the grid `z`, for a turn off the diagonal. -/
abbrev innerCorner (z : Bool) (a b : ℕ) : D.Corner (D.GridIndex z (a + 1) b) Empty where
  low := (z, a, b)
  lowExt := (z, a, b)
  fst := (z, a, b + 1)
  snd := (z, a + 1, b)
  high := (z, a + 1, b + 1)
  highExt := (z, a + 1, b + 1)
  sndEquiv := .refl _
  lowEquiv := .sumEmpty _ Empty
  highEquiv := .sumEmpty _ Empty

/-- Let `a < b < m`, let `z` select one of the two grids and let `ϑ` be any `m`-fold twist. If the
edges `w` avoid the node `(z, a, b)` and do not end at `(z, a + 1, b + 1)`, then the corner at
`(z, a, b)` is a turn of a path whose other edges are `w`: it meets the conditions
(`Corner.IsTurn`) for replacing the two sides of the square at `(z, a, b)` by the two sides at
`(z, a + 1, b + 1)`. -/
lemma isTurn_innerCorner {z : Bool} (hab : a < b) (hb : b < D.m) (ϑ : D.MFoldTwist)
    {w : Finset (GridNode × GridNode)}
    (hw : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1)) :
    (D.innerCorner z a b).IsTurn ϑ w where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  endpoints_notMem e he := by simpa using hw e he
  vertical := by cases z <;> simp [IsVerticalEdge]
  edgeChar_fst := by simp [edgeChar, IsVerticalEdge]
  edgeChar_snd := by simp [edgeChar, IsVerticalEdge]
  apply_highExt g _ := (blockInlGL_sumEmpty _).symm
  exists_eq_low g hg k := by
    -- An admissible family is free at `(z, a, b)`, which is neither an end nor on the diagonal.
    refine ⟨update g (z, a, b) k, ⟨fun z' ↦ ?_, fun j ↦ ?_⟩, update_self ..,
      (update_self ..).trans (blockInlGL_sumEmpty k).symm, fun q hq _ ↦ update_of_ne hq ..⟩
    · rw [update_of_ne (by grind)]
      exact hg.1 z'
    · rw [update_of_ne (by grind), update_of_ne (by grind), hg.2 j]

/-- If the half in the grid `z` of `Γ'` is `q`, the two sides through `(a, b)`, then `r`, the edges
of `Γ'` are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_eq_oldEdges_innerCorner {z : Bool} (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex)
    (hΓ' : Γ'.half z = q.down.right.append r) :
    Γ'.edges = (D.innerCorner z a b).oldEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, hΓ', GridPath.edges_append, GridPath.edges]; grind

/-- If the half in the grid `z` is replaced by `q`, the two sides through `(a + 1, b + 1)`, then
`r`, the edges are these two sides and the edges of `q`, `r` and the other half. -/
lemma edges_update_eq_newEdges_innerCorner (z : Bool) (Γ' : TwoGridPath D.m)
    (q : GridPath 0 D.m a (b + 1)) (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex) :
    (⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ : TwoGridPath D.m).edges =
      (D.innerCorner z a b).newEdges (q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z) := by
  cases z <;> simp [TwoGridPath.edges, GridPath.edges_append, GridPath.edges]; grind

/-- The exchange at the corner `(a, b)` of the grid `z`, for one twist `ϑ`. Let `q` be a grid path
from `(0, D.m)` to `(a, b + 1)` and `r` one from `(a + 1, b)` to a diagonal node `(k, k)`. Let the
corner be a turn of a path whose other edges `w` contain those of `q` and `r`, let `Ψ` match the
column Fourier transform of `Ψ'`, and let the square law hold with constant `C`. Carry a form `F`
at `(0, D.m)` along `q`, two sides of the square and `r`, and read it at `(k, k)` by functionals
`l S` that depend on the tuple `S` only through its matrices on `w`. Then the sum against `Ψ'`
through `(a, b)` is `C` times the sum against `Ψ` through `(a + 1, b + 1)`. -/
lemma sum_formMap_eq_of_squareLaw {z : Bool} {ϑ : D.MFoldTwist} {w : Finset (GridNode × GridNode)}
    (h_turn : (D.innerCorner z a b).IsTurn ϑ w) {k : ℕ} {q : GridPath 0 D.m a (b + 1)}
    {r : GridPath (a + 1) b k k} (hq : q.edges z ⊆ w) (hr : r.edges z ⊆ w)
    {σ : D.GridIndex z a b ⊕ D.GridIndex z (a + 1) (b + 1) ≃
      D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b} {Ψ Ψ' : EdgeTuple ϑ → ℂ} {C : ℂ}
    (h_match : ∀ (S : EdgeTuple ϑ)
      (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
      AreMatched ⊤ σ ((D.innerCorner z a b).char ϑ)
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          Ψ ((D.innerCorner z a b).newTuple S x v'))
        ((D.innerCorner z a b).columnFourier 1 Ψ' S v'))
    (h_law : ∀ (f : D.GridForm z a (b + 1)) (l : D.GridForm z (a + 1) b →ₗ[ℂ] ℂ),
      SquareLaw ((D.innerCorner z a b).char ϑ) σ C
        (fun x : Matrix (D.GridIndex z (a + 1) (b + 1))
            (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing ↦
          l (transposedMove x.toCols₂ (liftMove x.toCols₁ f)))
        (fun y : Matrix (D.GridIndex z a (b + 1) ⊕ D.GridIndex z (a + 1) b)
            (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ↦
          l (liftMove y.toRows₂ (transposedMove y.toRows₁ f))))
    (F : D.GridForm z 0 D.m) {l : EdgeTuple ϑ → D.GridForm z k k →ₗ[ℂ] ℂ} (hl : DependsOn l w) :
    ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).oldEdges w),
        Ψ' S * l S ((q.down.right.append r).formMap S z F) =
      C * ∑ S ∈ tuplesOn ϑ ((D.innerCorner z a b).newEdges w),
        Ψ S * l S ((q.right.down.append r).formMap S z F) := by
  let K : D.Corner (D.GridIndex z (a + 1) b) Empty := D.innerCorner z a b
  -- The form at `(a, b + 1)` and the functional at `(a + 1, b)` depend on the preserved edges.
  have h_dep : DependsOn
      (fun (S : EdgeTuple ϑ) (_ : Matrix Empty (D.GridIndex z (a + 1) b)
        (gridModulus ϑ).ResidueRing) ↦
        (q.formMap S z F, l S ∘ₗ r.formMap S z)) (w : Set (GridNode × GridNode)) := fun S S' h ↦ by
    simp only [q.formMap_congr (z := z) fun e he ↦ h e (hq he),
      r.formMap_congr (z := z) fun e he ↦ h e (hr he), hl h]
  -- The line is empty, so the sum over the rows has one term.
  have h_square : ∑ S ∈ tuplesOn ϑ (K.oldEdges w), Ψ' S * l S (r.formMap S z (liftMove
        (K.oldMatrix S).toRows₂ (transposedMove (K.oldMatrix S).toRows₁ (q.formMap S z F)))) =
      C * ∑ S ∈ tuplesOn ϑ (K.newEdges w), Ψ S * l S (r.formMap S z (transposedMove
        (K.newMatrix S).toCols₂ (liftMove (K.newMatrix S).toCols₁ (q.formMap S z F)))) := by
    simpa [card_congr of.symm] using h_turn.sum_eq_of_squareLaw h_match
      (fun i : D.GridForm z a (b + 1) × (D.GridForm z (a + 1) b →ₗ[ℂ] ℂ) ↦ h_law i.1 i.2) h_dep
  -- The blocks of the matrices of the square are, by definition, the matrices on its sides.
  simp only [GridPath.formMap_append, GridPath.formMap, LinearMap.comp_apply]
  exact h_square

/-- Fix the data `D`, with `m = D.m`, let `a < b < m` and let `z` say which of the two halves of a
path is changed. A turn off the diagonal, at the corner `(a, b)` of that half, transfers periods
with bound `1` and nonzero numbers `c ϑ`, one for each `m`-fold twist `ϑ`, whose absolute value is,
up to a constant and a power of the norm of the modulus of `ϑ`, the ratio of Hecke values
`turnRatio` of the square (at `(b, a)` if `z`): the old half is `q`, the two sides through `(a, b)`,
then `r`, and the new half passes through `(a + 1, b + 1)` instead. -/
lemma exists_transfersPeriods_off_diagonal (z : Bool) (hab : a < b) (hb : b < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
        (if z then D.turnRatio b a else D.turnRatio a b) ∧
      ∀ (Γ' : TwoGridPath D.m) (q : GridPath 0 D.m a (b + 1))
        (r : GridPath (a + 1) b Γ'.diagonalIndex Γ'.diagonalIndex),
        Γ'.half z = q.down.right.append r →
        TransfersPeriods Γ' ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩ 1 c := by
  -- The exchange on the square, applied to the form that arrives at it along `q`, shows that the
  -- period of `Ψ'` is `κ / c` times that of the turned datum `Ψ`, with a constant `κ`.
  obtain ⟨κ, σ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower z (hab.trans hb) hb
  refine ⟨c, hc, fun Γ' q r hΓ' N Ψ' hΨ' ↦ ?_⟩
  let Γ : TwoGridPath D.m := ⟨Γ'.diagonalIndex, update Γ'.half z (q.right.down.append r)⟩
  let w : Finset (GridNode × GridNode) := q.edges z ∪ r.edges z ∪ (Γ'.half !z).edges !z
  let K : D.Corner (D.GridIndex z (a + 1) b) Empty := D.innerCorner z a b
  have h_old : Γ'.edges = K.oldEdges w := edges_eq_oldEdges_innerCorner Γ' q r hΓ'
  have h_new : Γ.edges = K.newEdges w := edges_update_eq_newEdges_innerCorner z Γ' q r
  have h_apart : ∀ e ∈ w, e.1 ≠ (z, a, b) ∧ e.2 ≠ (z, a, b) ∧ e.2 ≠ (z, a + 1, b + 1) := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  have h_turn (ϑ : D.MFoldTwist) : K.IsTurn ϑ w := isTurn_innerCorner hab hb ϑ h_apart
  have h_datum (ϑ : D.MFoldTwist) : ∃ Ψ : EdgeTuple ϑ → ℂ, IsPathDatum (1 * N ϑ) Γ.edges Ψ ∧
      ∀ (S : EdgeTuple ϑ) (v' : Matrix Empty (D.GridIndex z (a + 1) b) (gridModulus ϑ).ResidueRing),
        AreMatched ⊤ σ (K.char ϑ) (fun x ↦ Ψ (K.newTuple S x v'))
          (K.columnFourier 1 (Ψ' ϑ) S v') := by
    rw [h_old] at hΨ'
    -- The line is empty, so there is only one column matrix and the bound is unchanged.
    simpa [h_new, card_congr of.symm] using (h_turn ϑ).exists_isPathDatum (hΨ' ϑ) σ 1
  choose Ψ hΨ h_match using h_datum
  refine ⟨Ψ, hΨ, fun Ξ hΞ g ↦ ?_⟩
  -- The exchange for a form `F` that starts in the grid `z`, read by functionals `l S` that depend
  -- on the other half of the path only.
  have h_cross (ϑ : D.MFoldTwist) (F : D.GridForm z 0 D.m)
      (l : EdgeTuple ϑ → D.GridForm z Γ'.diagonalIndex Γ'.diagonalIndex →ₗ[ℂ] ℂ)
      (hl : DependsOn l ((Γ'.half !z).edges !z)) :
      ∑ S ∈ tuplesOn ϑ Γ'.edges, Ψ' ϑ S * l S ((q.down.right.append r).formMap S z F) =
      κ / c ϑ * ∑ S ∈ tuplesOn ϑ Γ.edges, Ψ ϑ S * l S ((q.right.down.append r).formMap S z F) := by
    rw [h_old, h_new]
    exact sum_formMap_eq_of_squareLaw (h_turn ϑ) (by grind) (by grind) (h_match ϑ) (h_law ϑ) F
      (hl.mono (by grind))
  have h_period : ∀ x : D.PeriodTriple, gridPeriod Γ' Ψ' g x = κ / c x.1 * gridPeriod Γ Ψ g x := by
    rintro ⟨ϑ, F₀, F₁⟩
    -- The form that starts in the grid `z` crosses the square, the other half gives the functional.
    cases z
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₀
        (fun S ↦ (diagonalPeriodForm ϑ Γ'.diagonalIndex_le g).flip
          ((Γ'.half true).formMap S true F₁))
        fun S S' h ↦ by simp only [(Γ'.half true).formMap_congr (z := true) h]
    · simpa [gridPeriod, hΓ', Γ] using h_cross ϑ F₁
        (fun S ↦ diagonalPeriodForm ϑ Γ'.diagonalIndex_le g ((Γ'.half false).formMap S false F₀))
        fun S S' h ↦ by simp only [(Γ'.half false).formMap_congr (z := false) h]
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod Γ Ψ g x = β * Ξ x := hΞ g
  exact ⟨κ * β, fun x ↦ by simp [h_period, hβ, field]⟩

end RowLadder

end New.Data

end

end GrhPort1

-- New.Determinant.AuxiliaryForms.DiagonalTurns
section GrhPort2

/-!
# Turns on the diagonal, and the transfer of periods from the first path to the last

A turn on the diagonal replaces the node `(j, j)` of a path through the two grids by
`(j + 1, j + 1)`. A seesaw moves the period to the space `S = Ỹ^(j+1)_j = Y^(j+1)_j` common to both
paths, where the line contributes a theta kernel. There the line is reversed and the two maps are
exchanged, and a second seesaw moves the period on. Together with the turns off the diagonal this
transfers the periods from the first path to the last.

## Main definitions and results

* `New.Data.columnPeriod`, `New.Data.rowPeriod`: the integrals over the group of `S`.
* `New.Data.isProportional_of_columnPeriod`, `New.Data.IsProportional.exists_rowPeriod_eq_mul`: the
  seesaws.
* `New.Data.exists_columnLineKernel_eq`: reversing the line.
* `New.Data.exists_transfersPeriods_of_turn`: one turn, with the absolute value of its constant.
* `New.Data.exists_transfersPeriods_first_last`: the `m ^ 2` turns composed.

Notions from other files:
* `D.gridSpace 0 false a b` is the space `Y^a_b` and `D.gridSpace 0 true a b` is `Ỹ^b_a`; their
  bases are indexed by `D.GridIndex`.
* `modKernel S T a b 𝔪 Ψ p` is the theta kernel of the pair `(S, T)` with characters `a`, `b` of
  `[U(1)]`, for a function `Ψ` on matrices modulo `𝔪` and a polynomial `p`. On a space of rank `k`
  the character `a` gives the splitting character `New.AutChar.spaceChar`, the base change of `a`
  times `υ ^ (-k)`.
* `D.GridForm false a b` holds the conjugate forms on `Y^a_b`, and `D.GridForm true a b` the forms
  on `Ỹ^b_a`. In sums over tuples of matrices, one for each edge, the letter `S` names the tuple.
* `IsProportional Γ Ψ Ξ`, written `Ψ ∝ Ξ`: the periods of `Ψ` on the path `Γ` are multiples of `Ξ`
  by numbers that depend neither on the twist nor on the forms.
* `TransfersPeriods Γ' Γ k c`: path data `Ψ'` on `Γ'` give path data `Ψ` on `Γ`, with the bound for
  the number of roots of unity in a value multiplied by `k`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`.
* `D.HasAbsUpToNormPower c f`: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²`, with `Q` the modulus of the twist `ϑ`
  and with `C`, `k` independent of `ϑ`.
-/

noncomputable section

namespace New.Data

open MeasureTheory Fintype Function Exchange Finset Space Matrix Submodule

section Subdiagonal

variable {P : Parameters} (D : Data P) (j : ℕ)

/-- The renumbering of the bases that identifies `Ỹ^(j+1)_j` with `Y^(j+1)_j`. -/
def subdiagEquiv : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j :=
  (gridSpace_subdiag (D := D) j).choose

/-- The renumbering `subdiagEquiv` carries the signs of `Ỹ^(j+1)_j` to those of `Y^(j+1)_j`. -/
lemma gridSigns_subdiagEquiv :
    D.gridSigns false 0 (j + 1) j ∘ (D.subdiagEquiv j).symm.symm = D.gridSigns true 0 j (j + 1) :=
  (gridSpace_subdiag (D := D) j).choose_spec.choose

/-- The space `Ỹ^(j+1)_j` is the space `Y^(j+1)_j` with its basis renumbered by `subdiagEquiv`. -/
lemma gridSpace_subdiagEquiv : D.gridSpace 0 true j (j + 1) =
    (D.gridSpace 0 false (j + 1) j).reindex (D.subdiagEquiv j).symm (D.gridSigns_subdiagEquiv j) :=
  (gridSpace_subdiag (D := D) j).choose_spec.choose_spec

/-- The identification of the group of `Ỹ^(j+1)_j` with that of `Y^(j+1)_j`. -/
def subdiagMap :
    C(New.G D.E (D.gridSigns true 0 j (j + 1)), New.G D.E (D.gridSigns false 0 (j + 1) j)) where
  toFun := (G.reindex (D.subdiagEquiv j).symm (D.gridSigns_subdiagEquiv j)).symm
  continuous_toFun := G.continuous_reindex _ (by simp [← D.gridSigns_subdiagEquiv j, comp_def])

/-- The map `subdiagMap` is a right inverse of the renumbering of the group of `Y^(j+1)_j`. -/
lemma reindex_subdiagMap (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    G.reindex (D.subdiagEquiv j).symm (D.gridSigns_subdiagEquiv j) (D.subdiagMap j g) = g :=
  (G.reindex (D.subdiagEquiv j).symm (D.gridSigns_subdiagEquiv j)).apply_symm_apply g

/-- The identification of the groups of `Ỹ^(j+1)_j` and `Y^(j+1)_j` preserves heights. -/
lemma height_subdiagMap (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (D.gridSpace 0 false (j + 1) j).height (D.subdiagMap j g) =
      (D.gridSpace 0 true j (j + 1)).height g := by
  rw [D.gridSpace_subdiagEquiv j, ← Space.height_reindex _ (D.gridSigns_subdiagEquiv j),
    reindex_subdiagMap]

/-- A function of moderate growth on the group of `S = Y^(j+1)_j`, as a weight for periods of a
form on `Ỹ^(j+1)_j` against a form on `Y^(j+1)_j`. -/
def subdiagWeight (θ : C(New.G D.E (D.gridSigns false 0 (j + 1) j), ℂ))
    (hθ : (D.gridSpace 0 false (j + 1) j).IsModerate θ) :
    ModerateWeight (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 false (j + 1) j) where
  weightFn := θ.comp (D.subdiagMap j)
  comparisonMap := D.subdiagMap j
  isModerate := by
    obtain ⟨C, N, h_bound⟩ := hθ
    exact ⟨C, N, fun g ↦ by simpa [height_subdiagMap] using h_bound (D.subdiagMap j g)⟩
  height_le := ⟨1, by simp [height_subdiagMap]⟩

end Subdiagonal

variable {P : Parameters} {D : Data P} {j : ℕ}

/-- The kernel `θ^j_(v,p)` of the pair from the line `E ẽ_j`, the summand that `Ỹ^j_j` has beyond
`Y^j_j`, to `S = Y^(j+1)_j`, for the point mass at the column `v` modulo `𝔪 = gridModulus ϑ` and
the polynomial `p`, at `u ^ j` on the line. Here `u` is the scalar `flipScalar` of `U(1)` of the
modulus `𝔪`, used to reverse a line. The character `gridChar ϑ false j` of `S` is that of a
horizontal edge at the index `j`, here the edge from `Y^j_j`. The line has the splitting character
`υ⁻¹`, given by the trivial character of `[U(1)]`; it completes the character of `Y^j_j` to that
of `Ỹ^j_j`. -/
def columnLineKernel (j : ℕ) (ϑ : D.MFoldTwist)
    (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ) :
    ModerateWeight (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 false (j + 1) j) :=
  D.subdiagWeight j
    ⟨modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
      (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) (Pi.single v 1) p
      (1, (gridModulus ϑ).flipScalar ^ j), by fun_prop [modKernel]⟩
    -- a theta kernel has moderate growth in each variable
    ((pairThetaKer ..).swap.isModerate ..)

/-- The weight function of `columnLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the
theta kernel from the line `E ẽ_j` to `S = Y^(j+1)_j`, for the point mass at the column `v` and the
polynomial `p`, taken at `flipScalar ^ j` on the line and at the image `subdiagMap g` of `g` in the
group of `S`. -/
lemma columnLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (columnLineKernel j ϑ v p).weightFn g =
      modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
        (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) (Pi.single v 1) p
        (1, (gridModulus ϑ).flipScalar ^ j) (D.subdiagMap j g) :=
  rfl

/-- The kernel `θ^(j+1)_(v',p)` of the pair from `S = Y^(j+1)_j` to the line `E ẽ_(j+1)`, the
summand that `Ỹ^(j+1)_(j+1)` has beyond `Y^(j+1)_(j+1)`, for the point mass at the row `v'` modulo
`𝔪 = gridModulus ϑ` and the polynomial `p`, at `u ^ (j + 1)` on the line, with `u = flipScalar`. The
character `gridChar ϑ true j` of `S` is that of a vertical edge at the index `j`, here the edge to
`Ỹ^(j+1)_(j+1)`. The line has the splitting character `υ`, given by `upsilonU1`; it completes the
character of `Y^(j+1)_(j+1)` to that of `Ỹ^(j+1)_(j+1)`. -/
def rowLineKernel (j : ℕ) (ϑ : D.MFoldTwist)
    (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ) :
    ModerateWeight (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 false (j + 1) j) :=
  D.subdiagWeight j
    ⟨fun x : New.G D.E (D.gridSigns false 0 (j + 1) j) ↦ modKernel (D.gridSpace 0 false (j + 1) j)
      (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
      (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
      (Pi.single v' 1) p x (1, (gridModulus ϑ).flipScalar ^ (j + 1)), by fun_prop [modKernel]⟩
    -- a theta kernel has moderate growth in each variable
    ((pairThetaKer ..).isModerate ..)

/-- The weight function of `rowLineKernel` at a point `g` of the group of `Ỹ^(j+1)_j` is the theta
kernel from `S = Y^(j+1)_j` to the line `E ẽ_(j+1)`, for the point mass at the row `v'` and the
polynomial `p`, taken at the image `subdiagMap g` of `g` in the group of `S` and at
`flipScalar ^ (j + 1)` on the line. -/
lemma rowLineKernel_weightFn (j : ℕ) (ϑ : D.MFoldTwist)
    (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    (rowLineKernel j ϑ v' p).weightFn g =
      modKernel (D.gridSpace 0 false (j + 1) j) (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
        (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
        (Pi.single v' 1) p (D.subdiagMap j g) (1, (gridModulus ϑ).flipScalar ^ (j + 1)) :=
  rfl

/-- The corner for a turn at `(j, j)`, that is the six nodes at which such a turn changes a path. A
node `(z, a, b)` is `Y^a_b` for `z = false` and `Ỹ^b_a` for `z = true`. The turn removes the nodes
`low = Y^j_j` and `lowExt = Ỹ^j_j`, keeps `fst = Y^j_(j+1)` and `snd = Ỹ^(j+1)_j`, and adds
`high = Y^(j+1)_(j+1)` and `highExt = Ỹ^(j+1)_(j+1)`. The type `Unit` indexes the line by which
`lowExt` exceeds `low` and `highExt` exceeds `high`; the basis of `snd` is numbered as that of
`Y^(j+1)_j`. -/
abbrev diagonalCorner (D : Data P) (j : ℕ) : D.Corner (D.GridIndex false (j + 1) j) Unit where
  low := (false, j, j)
  lowExt := (true, j, j)
  fst := (false, j, j + 1)
  snd := (true, j, j + 1)
  high := (false, j + 1, j + 1)
  highExt := (true, j + 1, j + 1)
  sndEquiv := (D.subdiagEquiv j).symm
  lowEquiv := D.gridDiagEquiv j
  highEquiv := D.gridDiagEquiv (j + 1)

/-- The path that continues both halves `q` down to `(j, j)`. -/
abbrev downPath (q : Bool → GridPath 0 D.m j (j + 1)) : TwoGridPath D.m :=
  ⟨j, fun b : Bool ↦ (q b).down⟩

/-- The path that continues both halves `q` to `(j + 1, j + 1)`. -/
abbrev rightPath (q : Bool → GridPath 0 D.m j (j + 1)) : TwoGridPath D.m :=
  ⟨j + 1, fun b : Bool ↦ (q b).right⟩

/-- The path through `(j, j)` has the edges of the halves `q b` in the grids `b` (`false` for that
of the `Y`) and the old edges of the corner, from `Y^j_j` and `Ỹ^j_j` to the nodes that it keeps. -/
lemma edges_downPath (q : Bool → GridPath 0 D.m j (j + 1)) : (downPath q).edges =
    (D.diagonalCorner j).oldEdges ((q false).edges false ∪ (q true).edges true) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- The path through `(j + 1, j + 1)` has the edges of the halves `q b` in the grids `b` and the new
edges of the corner, from the nodes that it keeps to `Y^(j+1)_(j+1)` and `Ỹ^(j+1)_(j+1)`. -/
lemma edges_rightPath (q : Bool → GridPath 0 D.m j (j + 1)) : (rightPath q).edges =
    (D.diagonalCorner j).newEdges ((q false).edges false ∪ (q true).edges true) := by
  simp [TwoGridPath.edges, GridPath.edges, insert_comm]

/-- The integral `I^S(Ψ; z, p)` over the group of `S = Y^(j+1)_j`, on the path through `(j, j)`. The
halves `q b` are monotone paths from `(0, m)` to `(j, j + 1)`, and `formMap` carries a form along
one of them by the matrices of the edges, by a `liftMove` (lift) where the first index grows and a
`transposedMove` (transposed lift) where the second drops. The `periodPairing` integrates the kernel
of the line times the form that reaches `S` in the grid of the `Ỹ` times the conjugate form that
reaches it through `Y^j_j`, translated by the point `z` of the archimedean group `GInf`. This is
summed against `Ψ` over the tuples `S` in `tuplesOn`, one matrix for each edge. The triple `x` holds
the twist and the two initial forms, and `D.Φ` indexes the infinite places. -/
def columnPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ tuplesOn x.1 (downPath q).edges, Ψ x.1 S *
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (columnLineKernel j x.1 ((D.diagonalCorner j).oldColumn S) p) z
        ((q true).formMap S true x.2.2)
      (liftMove ((D.diagonalCorner j).oldMatrix S).toRows₂
        (transposedMove ((D.diagonalCorner j).oldMatrix S).toRows₁
          ((q false).formMap S false x.2.1)))

/-- The integral `I^S(Ψ; z, p)` over the group of `S = Y^(j+1)_j`, on the path through
`(j + 1, j + 1)` that continues the halves `q b`, which are monotone paths from `(0, m)` to
`(j, j + 1)`: as `columnPeriod`, with the kernel to the line `E ẽ_(j+1)`, and with the conjugate
form reaching `S` by a lift to `Y^(j+1)_(j+1)` (`liftMove`) and a transposed lift
(`transposedMove`). -/
def rowPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ tuplesOn x.1 (rightPath q).edges, Ψ x.1 S *
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (rowLineKernel j x.1 ((D.diagonalCorner j).newRow S) p) z ((q true).formMap S true x.2.2)
      (transposedMove ((D.diagonalCorner j).newMatrix S).toCols₂
        (liftMove ((D.diagonalCorner j).newMatrix S).toCols₁
          ((q false).formMap S false x.2.1)))

/-- The characters `gridChar ϑ c l` of an edge of index `l`, vertical for `c = true` and horizontal
for `c = false`, agree at `Ỹ^(j+1)_j` and at `Y^(j+1)_j`, as the ranks are equal. -/
lemma gridChar_subdiag (ϑ : D.MFoldTwist) (c : Bool) (l : ℕ) :
    gridChar ϑ c l (D.GridIndex true j (j + 1)) = gridChar ϑ c l (D.GridIndex false (j + 1) j) := by
  simp only [gridChar, card_congr (D.subdiagEquiv j)]

/-- The kernel of the edge from `Ỹ^j_j = Y^j_j ⊕ E ẽ_j` to `Ỹ^(j+1)_j`, at the points `h ⊕ u ^ j`
(with `u = flipScalar`) and `g`, is the product of the kernel `columnLineKernel` of the line at `g`
and the kernel of the edge from `Y^j_j` to `S = Y^(j+1)_j` at `h` and `subdiagMap g`. The matrix `X`
of the edge is cut into columns, and the polynomial is a product of `A` in the variables of `Y^j_j`
and `B` in those of the line. -/
lemma modKernel_eq_columnLineKernel_mul (ϑ : D.MFoldTwist) (hj : j < D.m)
    (X : Matrix (D.GridIndex true j (j + 1)) (D.GridIndex true j j) (gridModulus ϑ).ResidueRing)
    (A : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × D.GridIndex false j j) ℂ)
    (B : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
    (h : New.G D.E (D.gridSigns false 0 j j)) (g : New.G D.E (D.gridSigns true 0 j (j + 1))) :
    modKernel (D.gridSpace 0 true j j) (D.gridSpace 0 true j (j + 1))
        (gridChar ϑ false j (D.GridIndex true j j))
        (gridChar ϑ false j (D.GridIndex true j (j + 1))) (gridModulus ϑ) (Pi.single X 1)
        (renameRowsCols (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inl) A *
          renameRowsCols (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inr) B)
        (.reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj.le)
          (.sum (h, 1, (gridModulus ϑ).flipScalar ^ j))) g =
      (columnLineKernel j ϑ (X.submatrix (D.subdiagEquiv j).symm (D.gridDiagEquiv j)).toCols₂
          B).weightFn g *
        modKernel (D.gridSpace 0 false j j) (D.gridSpace 0 false (j + 1) j)
          (gridChar ϑ false j (D.GridIndex false j j))
          (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ)
          (Pi.single (X.submatrix (D.subdiagEquiv j).symm (D.gridDiagEquiv j)).toCols₁ 1) A h
          (D.subdiagMap j g) := by
  let ι : D.GridIndex false (j + 1) j ≃ D.GridIndex true j (j + 1) := (D.subdiagEquiv j).symm
  let e : D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j := D.gridDiagEquiv j
  -- The characters agree by the parities of the ranks, as `D.t` is odd.
  have h_char : gridChar ϑ false j (D.GridIndex true j j) =
      gridChar ϑ false j (D.GridIndex false j j) * 1 := by
    obtain ⟨t, ht⟩ := D.t_odd
    have h_rank : (card (D.GridIndex true j j) + 1) / 2 =
        (card (D.GridIndex false j j) + 1) / 2 := by
      simp only [card_gridIndex, ht, Bool.toNat_true, Bool.toNat_false]
      grind
    simp [gridChar, h_rank]
  -- The point mass at `X` is the product of the point masses at its two blocks of columns.
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix ι e).toCols₁ 1 : _ → ℂ) (Y.submatrix ι e).toCols₁ *
        (Pi.single (X.submatrix ι e).toCols₂ 1 : _ → ℂ) (Y.submatrix ι e).toCols₂ := by
    ext Y
    have h_inj : (Y.submatrix ι e = X.submatrix ι e) ↔ Y = X :=
      (Matrix.reindex ι.symm e.symm).injective.eq_iff
    simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, ← fromCols_ext_iff, fromCols_toCols,
      h_inj]
  have h_poly : renameRowsCols ι (e ∘ .inl) A * renameRowsCols ι (e ∘ .inr) B =
      renameRowsCols ι e (renameRowsCols id .inl A * renameRowsCols id .inr B) := by
    simp [Prod.map_comp_map]
  rw [columnLineKernel_weightFn, eq_comm, mul_comm, ← modKernel_sum_left,
    ← modKernel_reindex e (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj.le) ι
      (D.gridSigns_subdiagEquiv j),
    reindex_subdiagMap, h_char, gridChar_subdiag, h_datum, h_poly, gridSpace_diag hj.le,
    D.gridSpace_subdiagEquiv j]

/-- The product of the kernel `rowLineKernel` of the line at `g` and the kernel of the edge from
`S = Y^(j+1)_j` to `Y^(j+1)_(j+1)` at `subdiagMap g` and `h` is the kernel of the edge from
`Ỹ^(j+1)_j` to `Ỹ^(j+1)_(j+1) = Y^(j+1)_(j+1) ⊕ E ẽ_(j+1)` at the points `g` and `h ⊕ u ^ (j + 1)`,
with `u = flipScalar`. -/
lemma rowLineKernel_mul_modKernel (ϑ : D.MFoldTwist) (hj : j < D.m)
    (X : Matrix (D.GridIndex true (j + 1) (j + 1)) (D.GridIndex true j (j + 1))
      (gridModulus ϑ).ResidueRing)
    (A : MvPolynomial (D.Φ × D.GridIndex false (j + 1) (j + 1) × D.GridIndex false (j + 1) j) ℂ)
    (B : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
    (g : New.G D.E (D.gridSigns true 0 j (j + 1)))
    (h : New.G D.E (D.gridSigns false 0 (j + 1) (j + 1))) :
    (rowLineKernel j ϑ (X.submatrix (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm).toRows₂
          B).weightFn g *
        modKernel (D.gridSpace 0 false (j + 1) j) (D.gridSpace 0 false (j + 1) (j + 1))
          (gridChar ϑ true j (D.GridIndex false (j + 1) j))
          (gridChar ϑ true j (D.GridIndex false (j + 1) (j + 1))) (gridModulus ϑ)
          (Pi.single (X.submatrix (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm).toRows₁ 1) A
          (D.subdiagMap j g) h =
      modKernel (D.gridSpace 0 true j (j + 1)) (D.gridSpace 0 true (j + 1) (j + 1))
        (gridChar ϑ true j (D.GridIndex true j (j + 1)))
        (gridChar ϑ true j (D.GridIndex true (j + 1) (j + 1))) (gridModulus ϑ) (Pi.single X 1)
        (renameRowsCols (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm
          (renameRowsCols .inl id A * renameRowsCols .inr id B)) g
        (.reindex (D.gridDiagEquiv (j + 1)) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj)
          (.sum (h, 1, (gridModulus ϑ).flipScalar ^ (j + 1)))) := by
  let ι : D.GridIndex false (j + 1) j ≃ D.GridIndex true j (j + 1) := (D.subdiagEquiv j).symm
  let e : D.GridIndex false (j + 1) (j + 1) ⊕ Unit ≃ D.GridIndex true (j + 1) (j + 1) :=
    D.gridDiagEquiv (j + 1)
  -- The characters differ by `υ` by the parities of the ranks, as `D.t` is odd.
  have h_char : gridChar ϑ true j (D.GridIndex true (j + 1) (j + 1)) =
      gridChar ϑ true j (D.GridIndex false (j + 1) (j + 1)) * WeilData.upsilonU1 := by
    obtain ⟨t, ht⟩ := D.t_odd
    have h_rank : card (D.GridIndex true (j + 1) (j + 1)) / 2 =
        card (D.GridIndex false (j + 1) (j + 1)) / 2 + 1 := by
      simp only [card_gridIndex, ht, Bool.toNat_true, Bool.toNat_false]
      grind
    simp [gridChar, h_rank, mul_assoc, pow_succ]
  -- The point mass at `X` is the product of the point masses at its two blocks of rows.
  have h_datum : (Pi.single X 1 : _ → ℂ) = fun Y ↦
      (Pi.single (X.submatrix e ι).toRows₁ 1 : _ → ℂ) (Y.submatrix e ι).toRows₁ *
        (Pi.single (X.submatrix e ι).toRows₂ 1 : _ → ℂ) (Y.submatrix e ι).toRows₂ := by
    ext Y
    have h_inj : (Y.submatrix e ι = X.submatrix e ι) ↔ Y = X :=
      (Matrix.reindex e.symm ι.symm).injective.eq_iff
    simp only [Pi.single_apply, ite_zero_mul_ite_zero, one_mul, ← fromRows_ext_iff, fromRows_toRows,
      h_inj]
  rw [rowLineKernel_weightFn, mul_comm, ← modKernel_sum_right,
    ← modKernel_reindex ι (D.gridSigns_subdiagEquiv j) e
      (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj),
    reindex_subdiagMap, h_char, gridChar_subdiag, h_datum, gridSpace_diag hj,
    D.gridSpace_subdiagEquiv j]

/-- Seesaw on the path through `(j, j)`: if all integrals `columnPeriod hj q Ψ z p` are multiples of
`Ξ` by constants that do not depend on the twist and the forms, then so are the periods of `Ψ` on
the path. -/
lemma isProportional_of_columnPeriod (hj : j < D.m) {q : Bool → GridPath 0 D.m j (j + 1)}
    {Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} {Ξ : D.PeriodTriple → ℂ}
    (h_column : ∀ (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
      (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ),
      ∃ β : ℂ, ∀ x : D.PeriodTriple, columnPeriod hj q Ψ z p x = β * Ξ x) :
    IsProportional (downPath q) Ψ Ξ := by
  intro g
  -- By `seesaw_periods` it suffices that the polynomials whose kernel splits into a weight with
  -- proportional periods and a kernel on the edge from `Y^j_j` span all polynomials. The variables
  -- split into two blocks of columns, and the products `A * B` span.
  have h_cover : ∀ i : D.Φ × D.GridIndex true j (j + 1) × D.GridIndex true j j,
      i ∈ Set.range (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inl))) ∪
        Set.range (Prod.map id (Prod.map (D.subdiagEquiv j).symm (D.gridDiagEquiv j ∘ .inr))) := by
    simp [reindex_equiv (D.gridDiagEquiv j)]
  -- The edge from `Y^j_j` to `S` is a lift, the edge from `Ỹ^j_j` to `S` a transposed lift.
  refine (seesaw_periods D.PeriodTriple (W := fun x ↦ tuplesOn x.1 (downPath q).edges)
    (u := fun x ↦ Ψ x.1) (T := D.gridSpace 0 false (j + 1) j) (S' := D.gridSpace 0 true j (j + 1))
    (isEdgeFamily_grid_succ_left Prod.fst hj hj.le) (isEdgeFamily_grid_succ_right Prod.fst hj.le hj)
    fun p _ ↦ ?_).imp fun β hβ x ↦ hβ x
  refine mul_le.2 ?_ (mem_rename_range_mul _ _ h_cover p)
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  -- A product `A * B` qualifies, with `A` on the edge from `Y^j_j` and `B` in the weight on `S`.
  refine subset_span ⟨A, fun x S ↦ Pi.single ((D.diagonalCorner j).oldMatrix S).toRows₂ 1,
    fun x S ↦ columnLineKernel j x.1 ((D.diagonalCorner j).oldColumn S) B, fun z ↦ h_column z B,
    fun x S g₁ g₂ ↦ ?_⟩
  -- The weight of the period on the path is the constant `1`.
  exact (one_mul _).trans (modKernel_eq_columnLineKernel_mul x.1 hj (S (columnEdge true j j)) A B g₁
    g₂)

/-- Seesaw on `rightPath q`, the path through `(j + 1, j + 1)` that continues the halves `q`: if
`IsProportional (rightPath q) Ψ Ξ` holds, i.e. the periods of `Ψ` on that path are multiples of `Ξ`
by constants independent of the twist and the forms, then there is `β` with
`rowPeriod hj q Ψ z p x = β * Ξ x` for every `x : D.PeriodTriple`. -/
lemma IsProportional.exists_rowPeriod_eq_mul (hj : j < D.m) {q : Bool → GridPath 0 D.m j (j + 1)}
    {Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} (z : GInf D.E (D.gridSigns false 0 (j + 1) j))
    {Ξ : D.PeriodTriple → ℂ} (h_path : IsProportional (rightPath q) Ψ Ξ)
    (p : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ) :
    ∃ β : ℂ, ∀ x : D.PeriodTriple, rowPeriod hj q Ψ z p x = β * Ξ x := by
  refine (seesaw_periods D.PeriodTriple (W := fun x ↦ tuplesOn x.1 (rightPath q).edges)
    (u := fun x ↦ Ψ x.1) (T := D.gridSpace 0 true (j + 1) (j + 1))
    (S' := D.gridSpace 0 false (j + 1) (j + 1)) (isEdgeFamily_grid_succ_left Prod.fst hj hj)
    (isEdgeFamily_grid_succ_right Prod.fst hj hj) fun A _ ↦ subset_span ?_).imp fun β hβ x ↦ hβ x
  -- With `p` fixed, every polynomial `A` on the edge to `Y^(j+1)_(j+1)` qualifies, with `A * p` on
  -- the edge to `Ỹ^(j+1)_(j+1)`, as the periods on the path are proportional by hypothesis.
  refine ⟨renameRowsCols (D.gridDiagEquiv (j + 1)) (D.subdiagEquiv j).symm
      (renameRowsCols .inl id A * renameRowsCols .inr id p),
    fun x S ↦ Pi.single (S (rowEdge true j (j + 1))) 1, _, h_path, fun x S g g' ↦ ?_⟩
  -- The weight of the period on the path is the constant `1`.
  exact (rowLineKernel_mul_modKernel x.1 hj (S (rowEdge true j (j + 1))) A p g g').trans
    (one_mul _).symm

/-- The theta kernel is linear in the function `Ψ` on matrices modulo `𝔪`: it is the sum of the
kernels of the point masses, weighted by `Ψ`. -/
lemma modKernel_eq_sum_single {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space D.E n s) (T : Space D.E n' s')
    (a b : AutChar D.E) (𝔪 : Modulus D.E) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (D.Φ × n' × n) ℂ) (g : New.G D.E s) (h : New.G D.E s') :
    modKernel S T a b 𝔪 Ψ p g h =
      ∑ v : Matrix n' n 𝔪.ResidueRing, Ψ v * modKernel S T a b 𝔪 (Pi.single v 1) p g h := by
  simp [modKernel, pairTheta, modDatum_eq_sum _ _ Ψ]

/-- Reversing the line: the kernel from the line `E ẽ_j = Ỹ^j_j ⊖ Y^j_j` with column `v` is, up to a
factor `c` with `‖c‖² = (Nm 𝔪) ^ (-rk S)`, the Fourier transform of the kernels to the line
`E ẽ_(j+1)` with rows `v'`, with respect to an additive character `ψ`. Here `𝔪 = gridModulus ϑ` and
`S = Y^(j+1)_j`. The map `τ` of polynomials does not depend on the twist. -/
lemma exists_columnLineKernel_eq (D : Data P) (j : ℕ) :
    ∃ (τ : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ →
        MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ)
      (ψ : ∀ ϑ : D.MFoldTwist, AddChar (gridModulus ϑ).ResidueRing ℂ) (c : D.MFoldTwist → ℂˣ),
      (∀ ϑ : D.MFoldTwist,
        ‖(c ϑ : ℂ)‖ ^ 2 * card (D.GridIndex false (j + 1) j → (gridModulus ϑ).ResidueRing) = 1) ∧
      ∀ (ϑ : D.MFoldTwist)
        (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing)
        (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
        (g : New.G D.E (D.gridSigns true 0 j (j + 1))),
        (columnLineKernel j ϑ v p).weightFn g =
          c ϑ * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
            ψ ϑ (v' * v).trace * (rowLineKernel j ϑ v' (τ p)).weightFn g := by
  let τ := flipPoly (E := D.E) (fun _ : Unit ↦ (-1) ^ (j + 1)) (D.gridSigns false 0 (j + 1) j)
  have h_flip (ϑ : D.MFoldTwist) : ∃ (ψ : AddChar (gridModulus ϑ).ResidueRing ℂ) (c : ℂˣ),
      ‖(c : ℂ)‖ ^ 2 * card (D.GridIndex false (j + 1) j → (gridModulus ϑ).ResidueRing) = 1 ∧
      ∀ (p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ)
        (f : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing → ℂ)
        (h : New.G D.E (D.gridSigns false 0 (j + 1) j)),
        modKernel (signedSpace D.E fun _ : Unit ↦ (-1) ^ j) (D.gridSpace 0 false (j + 1) j) 1
            (gridChar ϑ false j (D.GridIndex false (j + 1) j)) (gridModulus ϑ) f p
            (1, (gridModulus ϑ).flipScalar ^ j) h =
          c * modKernel (D.gridSpace 0 false (j + 1) j)
            (signedSpace D.E fun _ : Unit ↦ (-1) ^ (j + 1))
            (gridChar ϑ true j (D.GridIndex false (j + 1) j)) WeilData.upsilonU1 (gridModulus ϑ)
            (matrixFourier ψ f) (τ p) h (1, (gridModulus ϑ).flipScalar ^ (j + 1)) := by
    rw [show (-1 : ℤˣ) ^ j = -(-1) ^ (j + 1) by simp [pow_succ],
      pow_succ ((gridModulus ϑ).flipScalar Unit)]
    apply exists_modKernel_flip_line
  choose ψ c h_norm h_kernel using h_flip
  refine ⟨τ, ψ, c, h_norm, fun ϑ v p g ↦ ?_⟩
  rw [columnLineKernel_weightFn, h_kernel, modKernel_eq_sum_single]
  -- The Fourier transform of the point mass at `v` takes the value `ψ (v' * v).trace` at `v'`.
  simp [rowLineKernel_weightFn, matrixFourier, Pi.single_apply]

/-- The corner on the diagonal, which removes the nodes `Y^j_j`, `Ỹ^j_j` and adds `Y^(j+1)_(j+1)`,
`Ỹ^(j+1)_(j+1)`, is a turn of a path whose other edges are those of two halves `q` from `(0, m)` to
`(j, j + 1)`. These edges avoid the removed nodes and do not end at the added ones; at one kept node
the old edge is vertical and the new one is not; opposite edges of the corner have equal characters.
An admissible family has at `Ỹ^(j+1)_(j+1)` its element at `Y^(j+1)_(j+1)` extended by `1` on the
line, and it stays admissible if any `k` is put at `Y^j_j` and `k ⊕ 1` at `Ỹ^j_j`. -/
lemma isTurn_diagonalCorner (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    (ϑ : D.MFoldTwist) :
    (D.diagonalCorner j).IsTurn ϑ ((q false).edges false ∪ (q true).edges true) where
  fst_ne_snd := by simp
  ne_low_and_ne_lowExt := by simp
  -- The edges of the halves lie in the rectangle spanned by `(0, m)` and `(j, j + 1)`.
  endpoints_notMem := by
    rintro ⟨u, v⟩ he
    grind [→ GridPath.eq_and_le_of_mem_edges, Prod.le_def]
  vertical := by simp [IsVerticalEdge]
  edgeChar_fst := by simp [edgeChar, IsVerticalEdge]
  edgeChar_snd := by simp [edgeChar, IsVerticalEdge]
  apply_highExt _ := fun ⟨_, h_diag⟩ ↦ h_diag (j + 1)
  exists_eq_low g hg k := by
    obtain ⟨h_end, h_diag⟩ := hg
    refine ⟨update (update g (false, j, j) k) (true, j, j) (blockInlGL (D.gridDiagEquiv j) k),
      ⟨fun z ↦ ?_, fun a ↦ ?_⟩, ?_, by simp, fun p hp hp' ↦ ?_⟩
    · have h_ne (b : Bool) : (z, 0, D.m) ≠ (b, j, j) := by grind
      rw [update_of_ne (h_ne true), update_of_ne (h_ne false)]
      exact h_end z
    · obtain rfl | ha := eq_or_ne a j
      · simp
      · simpa [ha] using h_diag a
    · simp
    · rw [update_of_ne hp', update_of_ne hp]

/-- The character of the corner on the diagonal is the inverse product of the characters `edgeChar`
modulo `𝔪` of the edges `Y^j_j → Y^j_(j+1)` (`columnEdge`) and `Y^j_j → Y^(j+1)_j` (`rowEdge`),
since the edge from `Ỹ^j_j` to `Ỹ^(j+1)_j` has the character of the latter. -/
lemma char_diagonalCorner (ϑ : D.MFoldTwist) : (D.diagonalCorner j).char ϑ =
    (edgeChar ϑ (columnEdge false j j) * edgeChar ϑ (rowEdge false j j))⁻¹ := by
  simp [Corner.char, edgeChar, IsVerticalEdge]

/-- For `S = Y^(j+1)_j` the number of columns modulo `𝔪`, the modulus `gridModulus ϑ`, is at most
`vectorCountBound ϑ`. -/
lemma card_column_le_vectorCountBound (hj : j < D.m) (ϑ : D.MFoldTwist) :
    card (Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing) ≤ vectorCountBound
      ϑ :=
  (card_congr Matrix.of.symm).trans_le <| by
    simpa [vectorCountBound] using Nat.pow_le_pow_right Fintype.card_pos
      (D.card_gridIndex_le hj hj.le)

/-- If the kernel from the line with column `v` is `c` times the Fourier transform of the kernels to
the line with rows `v'`, the same holds for their `periodPairing`, the integral of such a kernel
against a form `φ` on `Ỹ^(j+1)_j` and a form `y` on `Y^(j+1)_j` translated by the point `z` of the
archimedean group `GInf`. -/
lemma periodPairing_columnLineKernel_eq (hj : j < D.m) {ϑ : D.MFoldTwist}
    {v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus ϑ).ResidueRing}
    {p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ}
    {p' : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ}
    {ψ : AddChar (gridModulus ϑ).ResidueRing ℂ} {c : ℂ}
    (h_line : ∀ g : New.G D.E (D.gridSigns true 0 j (j + 1)),
      (columnLineKernel j ϑ v p).weightFn g =
      c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
        ψ (v' * v).trace * (rowLineKernel j ϑ v' p').weightFn g)
    (z : GInf D.E (D.gridSigns false 0 (j + 1) j)) (φ : D.GridForm true j (j + 1))
    (y : D.GridForm false (j + 1) j) :
    periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (columnLineKernel j ϑ v p) z φ y =
      c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus ϑ).ResidueRing,
        ψ (v' * v).trace *
          periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (rowLineKernel j ϑ v' p') z φ
            y := by
  let F v' (g : New.G D.E (D.gridSigns true 0 j (j + 1))) : ℂ :=
    (rowLineKernel j ϑ v' p').weightFn g *
      (φ g * y ((rowLineKernel j ϑ v' p').comparisonMap g * (z, 1)))
  have h_int v' : Integrable (F v') (D.gridSpace 0 true j (j + 1)).quotMeasure := by
    simpa only [mul_assoc] using integrable_moderate_mul_forms
      (isConjKernelPair_gridKernel ⟨hj.le, hj⟩) (rowLineKernel j ϑ v' p') φ y
  have h_swap : ∫ g, ∑ v', ψ (v' * v).trace * F v' g ∂(D.gridSpace 0 true j (j + 1)).quotMeasure =
      ∑ v', ψ (v' * v).trace * ∫ g, F v' g ∂(D.gridSpace 0 true j (j + 1)).quotMeasure := by
    simp [integral_finsetSum _ fun v' _ ↦ (h_int v').const_mul _, integral_const_mul]
  simp only [periodPairing, LinearMap.mk₂_apply, h_line, sum_mul, mul_assoc, integral_const_mul]
  -- Both weights have the comparison map `D.subdiagMap j`.
  exact congrArg (c * ·) h_swap

/-- Reversing the line and crossing the square `(j, j)`, for one triple `x` of a twist and two
forms. Suppose the kernels from the line for the polynomial `p` (`columnLineKernel`) are `c` times
the Fourier transforms of the kernels to the line for the polynomial `p'` (`rowLineKernel`), the
exchange on the square with identification `σ` of its sides holds with factor `C`, and `Ψ`, with `X`
and `v'` put on the new edges by `newTuple`, corresponds under `σ` to the Fourier transform of `Ψ'`
in the column of the line. Then `columnPeriod` of `Ψ'` for `p` is `c * C` times `rowPeriod` of `Ψ`
for `p'`. -/
lemma columnPeriod_eq_mul_rowPeriod (hj : j < D.m) (q : Bool → GridPath 0 D.m j (j + 1))
    {Ψ Ψ' : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ} {x : D.PeriodTriple}
    {p : MvPolynomial (D.Φ × D.GridIndex false (j + 1) j × Unit) ℂ}
    {p' : MvPolynomial (D.Φ × Unit × D.GridIndex false (j + 1) j) ℂ}
    {ψ : AddChar (gridModulus x.1).ResidueRing ℂ} {c C : ℂ}
    {σ : D.GridIndex false j j ⊕ D.GridIndex false (j + 1) (j + 1) ≃
      D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j}
    (h_line : ∀ (v : Matrix (D.GridIndex false (j + 1) j) Unit (gridModulus x.1).ResidueRing)
      (g : New.G D.E (D.gridSigns true 0 j (j + 1))), (columnLineKernel j x.1 v p).weightFn g =
        c * ∑ v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus x.1).ResidueRing,
          ψ (v' * v).trace * (rowLineKernel j x.1 v' p').weightFn g)
    (h_law : ∀ (f : D.GridForm false j (j + 1)) (l : D.GridForm false (j + 1) j →ₗ[ℂ] ℂ),
      SquareLaw ((D.diagonalCorner j).char x.1) σ C
        (fun X : Matrix (D.GridIndex false (j + 1) (j + 1))
            (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
              (gridModulus x.1).ResidueRing ↦
          l (transposedMove X.toCols₂ (liftMove X.toCols₁ f)))
        (fun Y : Matrix (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
            (D.GridIndex false j j) (gridModulus x.1).ResidueRing ↦
          l (liftMove Y.toRows₂ (transposedMove Y.toRows₁ f))))
    (h_match : ∀ (S : EdgeTuple x.1)
      (v' : Matrix Unit (D.GridIndex false (j + 1) j) (gridModulus x.1).ResidueRing),
      AreMatched ⊤ σ ((D.diagonalCorner j).char x.1)
        (fun X : Matrix (D.GridIndex false (j + 1) (j + 1))
            (D.GridIndex false j (j + 1) ⊕ D.GridIndex false (j + 1) j)
              (gridModulus x.1).ResidueRing ↦
          Ψ x.1 ((D.diagonalCorner j).newTuple S X v'))
        ((D.diagonalCorner j).columnFourier ψ (Ψ' x.1) S v'))
    (z : GInf D.E (D.gridSigns false 0 (j + 1) j)) :
    columnPeriod hj q Ψ' z p x = c * (C * rowPeriod hj q Ψ z p' x) := by
  obtain ⟨ϑ, y, φ⟩ := x
  -- The form that arrives at the square, and the pairing with the form that arrives at `S`.
  let f (S : EdgeTuple ϑ) (v' : Matrix Unit (D.GridIndex false (j + 1) j)
    (gridModulus ϑ).ResidueRing) :
      D.GridForm false j (j + 1) × (D.GridForm false (j + 1) j →ₗ[ℂ] ℂ) :=
    ((q false).formMap S false y, periodPairing (isConjKernelPair_gridKernel ⟨hj.le, hj⟩)
      (rowLineKernel j ϑ v' p') z ((q true).formMap S true φ))
  have h_dep : DependsOn f ↑((q false).edges false ∪ (q true).edges true) := fun S S' h ↦ by
    have h_map (b : Bool) : (q b).formMap S b = (q b).formMap S' b :=
      (q b).formMap_congr fun e he ↦ h e (by cases b <;> simp [he])
    simp only [f, h_map]
  have h_square : ∑ S ∈ tuplesOn ϑ (downPath q).edges, Ψ' ϑ S *
      ∑ v', ψ (v' * (D.diagonalCorner j).oldColumn S).trace *
        (f S v').2 (liftMove ((D.diagonalCorner j).oldMatrix S).toRows₂
          (transposedMove ((D.diagonalCorner j).oldMatrix S).toRows₁ (f S v').1)) =
      C * rowPeriod hj q Ψ z p' (ϑ, y, φ) := by
    rw [rowPeriod, edges_rightPath, edges_downPath]
    exact (isTurn_diagonalCorner hj q ϑ).sum_eq_of_squareLaw h_match
      (fun i : D.GridForm false j (j + 1) × (D.GridForm false (j + 1) j →ₗ[ℂ] ℂ) ↦ h_law i.1 i.2)
      h_dep
  rw [columnPeriod, ← h_square, mul_sum]
  simp only [f, periodPairing_columnLineKernel_eq hj (h_line _), mul_left_comm]

/-- One turn on the diagonal, at `j < m`. There are numbers `c ϑ ≠ 0` of absolute value
`turnRatio j j ϑ` up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that the following holds for all pairs `q` of monotone paths from `(0, m)` to `(j, j + 1)`, one
in each grid. Path data `Ψ'` on `downPath q` give path data `Ψ` on `rightPath q`, with the bound for
the number of roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`. -/
lemma exists_transfersPeriods_diagonal (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio j j) ∧
      ∀ q : Bool → GridPath 0 D.m j (j + 1),
        TransfersPeriods (downPath q) (rightPath q) vectorCountBound c := by
  -- Reverse the line and exchange on the square, between two seesaws.
  obtain ⟨κ, σ, c, hc, h_law⟩ := exists_squareLaw_grid_hasAbsUpToNormPower false hj hj
  obtain ⟨τ, ψ, c_line, h_norm, h_line⟩ := D.exists_columnLineKernel_eq j
  refine ⟨c / c_line, ?_, fun q N Ψ' hΨ' ↦ ?_⟩
  · have h_inv : D.HasAbsUpToNormPower (fun ϑ ↦ (c_line ϑ : ℂ)⁻¹) 1 :=
      .of_norm_sq_eq_mul_card_zpow _ 1 (card (D.GridIndex false (j + 1) j))
        (by simpa [field, eq_comm] using h_norm)
    simpa [div_eq_mul_inv, Pi.mul_def] using hc.mul h_inv
  have h_exists_matched (ϑ : D.MFoldTwist) : ∃ Ψ : EdgeTuple ϑ → ℂ,
      IsPathDatum (vectorCountBound ϑ * N ϑ) (rightPath q).edges Ψ ∧
      ∀ S v', AreMatched ⊤ σ ((D.diagonalCorner j).char ϑ)
        (fun X ↦ Ψ ((D.diagonalCorner j).newTuple S X v'))
        ((D.diagonalCorner j).columnFourier (ψ ϑ) (Ψ' ϑ) S v') := by
    simp only [edges_downPath, edges_rightPath] at hΨ' ⊢
    obtain ⟨Ψ, hΨ, h_match⟩ := (isTurn_diagonalCorner hj q ϑ).exists_isPathDatum (hΨ' ϑ) σ (ψ ϑ)
    exact ⟨Ψ, hΨ.mono (Nat.mul_le_mul_right _ (card_column_le_vectorCountBound hj ϑ)), h_match⟩
  choose Ψ hΨ h_match using h_exists_matched
  refine ⟨Ψ, hΨ, fun Ξ hΞ ↦ isProportional_of_columnPeriod hj fun z p ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hΞ.exists_rowPeriod_eq_mul hj z (τ p)
  simp only [← char_diagonalCorner] at h_law
  refine ⟨κ * β, fun x ↦ ?_⟩
  calc columnPeriod hj q Ψ' z p x
    _ = c_line x.1 * (κ / c x.1 * rowPeriod hj q Ψ z (τ p) x) :=
      columnPeriod_eq_mul_rowPeriod hj q (fun v ↦ h_line x.1 v p) (h_law x.1) (h_match x.1) z
    _ = κ * β * (Ξ x / (c / c_line) x.1) := by simp [hβ, Units.val_div_eq_div_val, field]

/-- One turn. For `i, j < m` there are numbers `c ϑ ≠ 0`, of absolute value `turnRatio i j` up to a
constant and a power of `Nm Q`, with `Q` the modulus of `ϑ`, such that for every turn at `(i, j)`
path data `Ψ'` on the old path give path data `Ψ` on the new one, with the bound for the number of
roots of unity in a value multiplied by `vectorCountBound = (Nm 𝔪) ^ (2 * n_m)`, where
`𝔪 = gridModulus ϑ` and `n_m = D.n D.m`, and `Ψ ∝ Ξ` implies `Ψ' ∝ Ξ / c`. -/
theorem exists_transfersPeriods_of_turn {j i : ℕ} (hi : i < D.m) (hj : j < D.m) :
    ∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ) (D.turnRatio i j) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn (i, j) Γ → TransfersPeriods Γ' Γ vectorCountBound c := by
  have h_one_le : (1 : D.MFoldTwist → ℕ) ≤ vectorCountBound := fun _ ↦ pow_pos Fintype.card_pos _
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal false hij hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, r, hΓ', rfl⟩ := h_turn.exists_corner_of_lt hij
    exact (h_transfer Γ' q r hΓ').mono h_one_le
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_diagonal hj
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, rfl, rfl⟩ := h_turn.exists_eq_down_and_eq_right
    exact h_transfer q
  · obtain ⟨c, hc, h_transfer⟩ := exists_transfersPeriods_off_diagonal true hij hi
    refine ⟨c, hc, fun Γ' Γ h_turn ↦ ?_⟩
    obtain ⟨q, r, hΓ', rfl⟩ := h_turn.exists_half_true_eq_of_gt hij
    exact (h_transfer Γ' q r hΓ').mono h_one_le

/-- There are numbers `c ϑ ≠ 0` whose absolute value is the product over `i, j < m` of
`turnRatio i j ϑ`, up to a constant and a power of `Nm Q`, with `Q` the modulus of the twist `ϑ`,
such that path data `Ψ'` on the first path give path data `Ψ` on the last, with the bound for the
number of roots of unity in a value multiplied by `vectorCountBound ^ m ^ 2`, and `Ψ ∝ Ξ` implies
`Ψ' ∝ Ξ / c`. -/
theorem exists_transfersPeriods_first_last (D : Data P) : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ s ∈ range D.m ×ˢ range D.m, D.turnRatio s.1 s.2) ∧
    TransfersPeriods (.first D.m) (.last D.m) (vectorCountBound ^ D.m ^ 2) c := by
  have h_turn (s : ℕ × ℕ) (hs : s ∈ range D.m ×ˢ range D.m) : ∃ c : D.MFoldTwist → ℂˣ,
      D.HasAbsUpToNormPower (fun ϑ ↦ c ϑ) (D.turnRatio s.1 s.2) ∧
      ∀ Γ' Γ : TwoGridPath D.m, Γ'.Turn s Γ → TransfersPeriods Γ' Γ vectorCountBound c :=
    exists_transfersPeriods_of_turn (mem_range.1 (mem_product.1 hs).1)
      (mem_range.1 (mem_product.1 hs).2)
  choose! c hc h_transfer using h_turn
  refine ⟨∏ s ∈ range D.m ×ˢ range D.m, c s, ?_, ?_⟩
  · simpa only [Finset.prod_fn, Finset.prod_apply, Units.coe_prod] using HasAbsUpToNormPower.prod hc
  rw [show D.m ^ 2 = #(range D.m ×ˢ range D.m) by simp [sq]]
  apply TwoGridPath.turn_induction
    (motive := fun Γ T ↦ TransfersPeriods Γ (.last D.m) (vectorCountBound ^ #T) (∏ s ∈ T, c s))
  · simpa using TransfersPeriods.refl (.last D.m)
  · intro Γ' s Γ T hΓ hs ih
    rw [card_insert_of_notMem hs, prod_insert hs, pow_succ']
    exact (h_transfer s hΓ.mem_product Γ' Γ hΓ).trans ih

end New.Data

end

end GrhPort2

-- New.Determinant.AuxiliaryForms.DeepLevelVanishing
section GrhPort3

/-!
# Vanishing of forms on Y₀ orthogonal to the deep level on Ỹ^0_0

A form `y` of level `J_M = D.chosenLevel` on a hermitian space `V` is zero if it is orthogonal to
the restrictions of all forms of the deep level `J(𝔟)` on `V ⊕ ⟨1⟩`, translated by a suitable real
point `ω`. This requires size conditions on the level and a lower bound for the pairing of the
matrix coefficients for the parameter `l` of `V` and the parameter `l'` of `V ⊕ ⟨1⟩`.

Every bound `S` of `‖y‖` is halved. The smoothing of `y` is its convolution with the translated
coefficient for `l'`; the point `ω` with the lower bound for the pairing comes from steepness, in
the proof of `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms`.

1. Decay: `New.Exchange.integral_typeKernelMajorant_le`.
2. The cusp: `New.Exchange.norm_le_half_of_firstMinimum_lt`.
3. A Poincaré series is a form, so its period is zero:
   `New.Exchange.poincare_period_translatedCoeff_eq_zero`.
4. Unfolding shows that the smoothing of `y` is small: `New.Exchange.norm_poincare_period_sub_le`
   and `New.Exchange.norm_realConv_translatedCoeff_le`.
5. Undoing the smoothing: `New.Exchange.norm_le_half_of_le_firstMinimum`.

## Main definitions and results

* `New.Exchange.HasDeepLevelSizes`: the size conditions. The real number `m` in them is at least a
  power of `β` that absorbs all constants in the estimates.
* `New.Exchange.eq_zero_of_petersson_translate_eq_zero`: the criterion at a given real point;
  `New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero` chooses the point place by
  place.
* `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms`: the forms of level `J(𝔟)` on `Ỹ^0_0`,
  restricted to `U(Y₀)` after translation by one real point, detect every nonzero form of level
  `J_M` on `Y₀`.

Notions from other files:
* `New.typeKernel`: `typeKernel l s` is the product over the infinite places `w` of the formal
  degree times the conjugate matrix coefficient `(l w).dsCoeff` of the parameter `l w`.
* `New.Space.IsForm`: `V.IsForm e F` says that `F` is automorphic, bounded, and fixed by the right
  convolution `New.realConv` with `e` over the real points (if `e` is integrable).
* `New.Space.firstMinimum`: the least norm of a nonzero vector of the lattice of a space, cut off at
  `1`; `V.move x` is the space `V` with its adelic frame multiplied by `x`.
* `New.Data.principalForms`, `New.Data.gridLevelForms`: the forms fixed by `D.chosenLevel`, and the
  forms on `Ỹ^i_0` fixed by the deep level, that is, the principal level of
  `D.gridLevelGen = D.piM ^ D.natB`, where `D.piM * star D.piM = D.M` is `M`.
* `New.Data.spaceY`: the hermitian space `Y_j` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.
* `(l w).HasLargeGap B`: the entries of `l w = 2λ` are distinct, of the parity of `card n - 1`, and
  entries of `λ` with different signs are at least `500 n³ + B` apart; `dsCoeff` is the matrix
  coefficient of the parameter and `dsKernel` its conjugate times the formal degree.

## Relation to the literature

Nonvanishing periods via Poincaré series of deep level and restriction results of Burger–Sarnak type
are known in the literature. Related work: Prasad–Schulze-Pillot, Generalised form of a conjecture
of Jacquet, 2008; Harris, Testing rationality of coherent cohomology of Shimura varieties, 2014;
Muić, Fourier coefficients of automorphic forms and integrable discrete series, 2015.
-/

/-!
## A vanishing criterion through restrictions of deep level forms

The parameter `l` of the forms on `V` has large gaps for `4 A`, and the parameter `l'` of the forms
on `V ⊕ ⟨1⟩` has large gaps for `2 A`, with `8 (card n + 1)² < A`.
-/

section DeepLevelTest

open New MeasureTheory Matrix Finset Fintype Norms.L2Operator ComplexConjugate Space DiscreteSeries
  U

variable {P : Parameters} {D : Data P} (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ}

/-- A Lipschitz bound under left translation for the product over the infinite places `w` of the
conjugate matrix coefficients `(l w).dsCoeff`. The parameters `l w` are integer vectors with entries
bounded by `L` and large gaps: entries of `l w / 2` with different signs differ by at least
`500 n³ + 4 A`. If `β` bounds `2000 (card n + L + 1)⁶` and the number `D.f` of infinite places and
`u` is a real point within `δ` of `1`, the values at `u⁻¹ * z` and `z` differ by at most `β² δ`. -/
lemma New.Exchange.norm_prod_conj_dsCoeff_inv_mul_sub_le {β δ : ℝ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (hβ : 2000 * (card n + L + 1) ^ 6 ≤ β) (hfβ : D.f ≤ β) {u : GInf D.E s} (hu : dist u 1 ≤ δ)
    (z : GInf D.E s) :
    ‖∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff ((u⁻¹ * z) w)) -
      ∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff (z w))‖ ≤ β * (β * δ) := by
  -- There are at most `β` factors, each of norm at most `1` and with Lipschitz constant `β`.
  have β_nonneg : 0 ≤ β := hβ.trans' (by positivity)
  have δ_nonneg : 0 ≤ δ := dist_nonneg.trans hu
  let c (g : GInf D.E s) (w : NumberField.InfinitePlace D.E) : ℂ := conj ((l w).dsCoeff (g w))
  have factor_le (w : NumberField.InfinitePlace D.E) : ‖c (u⁻¹ * z) w - c z w‖ ≤ β * δ := by
    have const_le : (100 * (card n + L + 1) ^ 5 : ℝ) ≤ β := hβ.trans' (mod_cast by lia)
    -- `conj (dsCoeff g) = dsCoeff g⁻¹`, and `dsCoeff` is Lipschitz under right translation.
    calc ‖c (u⁻¹ * z) w - c z w‖
      _ = ‖(l w).dsCoeff ((z w)⁻¹ * u w : USign s) - (l w).dsCoeff ((z w)⁻¹ : USign s)‖ := by
        simp_rw [c, ← dsCoeff_inv (h_gap w), Pi.mul_apply, Pi.inv_apply, _root_.mul_inv_rev,
          inv_inv]
      _ ≤ 100 * (card n + L + 1) ^ 5 * ‖(u w : Matrix n n ℂ) - 1‖ :=
        norm_dsCoeff_sub_le (hg := h_gap w) (hl w) _ _
      _ ≤ β * δ := by
        gcongr
        exact (dist_eq_norm _ _).symm.trans_le ((dist_le_pi_dist u 1 w).trans hu)
  have sub_le : ‖c (u⁻¹ * z) - c z‖ ≤ β * δ := (pi_norm_le_iff_of_nonempty _).2 factor_le
  have norm_le_one (g : GInf D.E s) : ‖c g‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty _).2 fun w ↦ by simp [c, norm_dsCoeff_le_one (h_gap w)]
  -- `prodMap` is the product map `c ↦ ∏ w, c w`, multilinear of norm `1`.
  let prodMap : ContinuousMultilinearMap ℂ (fun _ : NumberField.InfinitePlace D.E ↦ ℂ) ℂ :=
    .mkPiAlgebra ℂ (NumberField.InfinitePlace D.E) ℂ
  calc ‖prodMap (c (u⁻¹ * z)) - prodMap (c z)‖
    _ ≤ ‖prodMap‖ * D.f * max ‖c (u⁻¹ * z)‖ ‖c z‖ ^ (D.f - 1) * ‖c (u⁻¹ * z) - c z‖ :=
      prodMap.norm_image_sub_le _ _
    _ ≤ ‖prodMap‖ * β * 1 ^ (D.f - 1) * (β * δ) := by
      grw [norm_le_one, norm_le_one, max_self, hfβ, sub_le]
    _ = β * (β * δ) := by simp [prodMap]

variable {n A} {β m : ℝ}

/-- The size conditions of the vanishing criterion for a space of rank `card n` over the field `D.E`
of the data `D`. The exponent `A` dominates the rank, the exponent `N` of a lower bound
`v * β ^ (-N)`, with `v` a volume, for local pairings of matrix coefficients, and the real
dimension; `β` dominates the constants, among them the cusp constant
`cuspConst D.E n D.cyclotomicConductor` and the bound `L` of the parameters; `m` is at least a large
power of `β`; and the generator of the deep level is large against `m` at every infinite place `w`,
with embedding `Φ w`. The radius `m` is a real number, not the number `D.m` of lifts. -/
structure New.Exchange.HasDeepLevelSizes (D : Data P) (n : Type) [Fintype n] (A L N : ℕ)
    (β m : ℝ) : Prop where
  /-- `A` is large against the square of the rank. -/
  rank_sq_lt : 8 * (card n + 1) ^ 2 < A
  /-- `A` exceeds the exponent `N` of the lower bound for the local pairings. -/
  exponent_lt : N < A
  /-- `A` exceeds by `2` or more the real dimension of a space of rank `card n + 1` over `E ⊗ ℝ`. -/
  dim_le : 2 * D.f * (card n + 1) + 2 ≤ A
  /-- `β` bounds the constant of the cusp estimate: `D.M` is the level and `cuspConst` depends on
  the rank and on the number `D.cyclotomicConductor` in the different of `D.E`. -/
  cuspConst_sq_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β
  /-- `β` bounds a polynomial in the rank and the bound `L` of the parameters. -/
  rank_pow_le : 2000 * (card n + L + 1) ^ 6 ≤ β
  /-- `β` bounds the number of infinite places. -/
  places_le : D.f ≤ β
  /-- `m` is at least a large power of `β`. -/
  pow_le : β ^ (20 * A * (D.f + 1)) ≤ m
  /-- The level is deep: its generator is large at every infinite place. -/
  pow_le_norm_gridLevelGen : ∀ w : NumberField.InfinitePlace D.E,
    m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖

section Sizes
omit [Nonempty n]

section

omit [DecidableEq n]

lemma New.Exchange.HasDeepLevelSizes.sixteen_le
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) : 16 ≤ β :=
  h_size.rank_pow_le.trans' (mod_cast by lia)

/-- The size conditions for the deep level force the constant `β` to be at most the radius `m`,
which is at least a power of `β`. -/
lemma New.Exchange.HasDeepLevelSizes.beta_le_m (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    β ≤ m := by
  have one_le : 1 ≤ β := by linarith [h_size.sixteen_le]
  have hA : N < A := h_size.exponent_lt
  exact (le_self_pow₀ one_le (by lia)).trans h_size.pow_le

/-- The comparison of constants behind `integral_typeKernelMajorant_le`. Of the size conditions for
the deep level it uses `8 (card n + 1)² < A`, `N < A`, `2000 (card n + L + 1)⁶ ≤ β` and
`β ^ (20 A (D.f + 1)) ≤ m`. The left side is the `D.f`-th power of the bound for the local
integrals; it is small against `m`. -/
lemma New.Exchange.HasDeepLevelSizes.pow_places_le_div
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ D.f ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  have hN : N < A := h_size.exponent_lt
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have exponent_le : 1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A)) ≤ 20 * A := by nlinarith
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ (β * β ^ (2 * card n ^ 2) * β ^ (2 * A)) ^ D.f * (β ^ N * (β * β) ^ (3 * A)) ^ D.f *
        (β * β) := by
      gcongr
      exacts [by linarith, h_size.rank_pow_le, by linarith, by linarith]
    _ = β ^ ((1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A))) * D.f + 2) := by ring
    _ ≤ β ^ (20 * A * (D.f + 1)) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.mul_le_mul_right D.f exponent_le])
    _ ≤ m := h_size.pow_le

end

/-- Under the size conditions `HasDeepLevelSizes`, `D.M * κ²` is at most `β ≤ m`. Here
`κ = cuspConst D.E n D.cyclotomicConductor` is the constant of the cusp estimate
`IsForm.norm_le_of_firstMinimum_lt`. So where `V.firstMinimum` is at least the threshold
`(m⁻² / (D.M κ²)) ^ card n` of that estimate, `m² ≤ m ^ (3 card n + 2) * V.firstMinimum`. -/
lemma New.Exchange.HasDeepLevelSizes.sq_le_pow_mul_firstMinimum
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m)
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      V.firstMinimum) :
    m ^ 2 ≤ m ^ (3 * card n + 2) * V.firstMinimum := by
  have m_ge : 16 ≤ m := h_size.sixteen_le.trans h_size.beta_le_m
  have const_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ m :=
    h_size.cuspConst_sq_le.trans h_size.beta_le_m
  have const_pos : 0 < D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 := by
    grw [← one_le_cuspConst]
    simp [NeZero.pos]
  calc m ^ 2
    _ = m ^ (3 * card n + 2) * (m⁻¹ ^ 2 / m) ^ card n := by
      rw [show m⁻¹ ^ 2 / m = (m ^ 3)⁻¹ by field, inv_pow, ← pow_mul, pow_add]
      field
    _ ≤ m ^ (3 * card n + 2) * V.firstMinimum := by grw [← h_large, const_le]

end Sizes

/-- The function `u ↦ ∏_w deg(l w) (2 / ‖u w‖) ^ (2 A)` on the real points, with `deg` the formal
degree. It is a majorant of `‖typeKernel l s‖` that keeps half of its decay when the parameters
`l w` have large gaps for `4 A`. -/
noncomputable def New.Exchange.typeKernelMajorant (l : NumberField.InfinitePlace D.E → HCParam s)
    (A : ℕ) (u : GInf D.E s) : ℝ :=
  ∏ w : NumberField.InfinitePlace D.E, (l w).formalDegree * (2 / ‖(u w).val.val‖) ^ (2 * A)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let the parameters `l w` have large gaps for `4 A` and entries bounded by `L`. Then
`typeKernelMajorant l A`, the product over the infinite places `w` of the formal degree of `l w`
times `(2 / ‖u w‖) ^ (2 A)`, is integrable over the real points `u`. Under the size conditions for
the deep level, where `β` dominates the constants, `β ^ N` is the loss in the local pairings and
`m` is at least a large power of `β`, its integral is at most
`m / (16 β) / (β ^ N (2 β) ^ (3 A)) ^ D.f`, with `D.f` the number of infinite places. -/
lemma New.Exchange.integral_typeKernelMajorant_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L) :
    Integrable (typeKernelMajorant l A) ∧
    ∫ u : GInf D.E s, typeKernelMajorant l A u ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  let factor (w : NumberField.InfinitePlace D.E) (g : USign s) : ℝ :=
    (l w).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (2 * A)
  let C : ℝ := 8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)
  have tail (w : NumberField.InfinitePlace D.E) :
      Integrable (factor w) ∧ ∫ g : USign s, factor w g ≤ C :=
    integral_tail_le (hg := h_gap w) (hl w) (2 * A) (by lia)
  have major_eq : typeKernelMajorant l A = fun u ↦ ∏ w, factor w (u w) := rfl
  have major_int : Integrable (typeKernelMajorant l A) := by
    rw [major_eq]
    exact Integrable.fintype_prod fun w ↦ (tail w).left
  refine ⟨major_int, ?_⟩
  calc ∫ u : GInf D.E s, ∏ w, factor w (u w)
    _ = ∏ w, ∫ g : USign s, factor w g := integral_fintype_prod_volume_eq_prod factor
    _ ≤ C ^ D.f := (prod_le_prod₀ (fun w _ ↦ by positivity [formalDegree_pos (h_gap w)])
      fun w _ ↦ (tail w).right).trans_eq (by rw [prod_const, card_univ])
    _ ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := h_size.pow_places_le_div

/-- The kernel `typeKernel l s` varies slowly. Let the parameters `l w` have large gaps for `4 A`
and entries bounded by `L`, and assume the size conditions `HasDeepLevelSizes D n A L N β m`: `β`
dominates the constants and `m` is at least a large power of `β`. For a real point `u` within
`m⁻¹ ^ 2` of `1`, the values of the kernel at `u⁻¹ * z` and `z` differ by at most `β / m` times the
sum of the values at these points of `typeKernelMajorant l A`, the function
`u ↦ ∏ w, deg(l w) (2 / ‖u w‖) ^ (2 A)` with `deg` the formal degree. -/
lemma New.Exchange.norm_typeKernel_inv_mul_sub_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {u : GInf D.E s} (hu : dist u 1 ≤ m⁻¹ ^ 2) (z : GInf D.E s) :
    ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖ ≤
      (typeKernelMajorant l A (u⁻¹ * z) + typeKernelMajorant l A z) * (β / m) := by
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  let deg : ℝ := ∏ w, (l w).formalDegree
  let ψ (g : GInf D.E s) : ℂ := ∏ w, conj ((l w).dsCoeff (g w))
  let decay (g : GInf D.E s) : ℝ := ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (2 * A)
  have deg_pos : 0 < deg := prod_pos fun w _ ↦ formalDegree_pos (h_gap w)
  have kernel_eq (g : GInf D.E s) : typeKernel l s g = deg * ψ g := by
    simp [typeKernel, dsKernel, deg, ψ, prod_mul_distrib]
  have majorant_eq (g : GInf D.E s) : typeKernelMajorant l A g = deg * decay g := prod_mul_distrib
  have ψ_le (g : GInf D.E s) : ‖ψ g‖ ≤ decay g ^ 2 :=
    calc ‖ψ g‖
      _ = ∏ w, ‖(l w).dsCoeff (g w)‖ := by simp only [ψ, norm_prod, RCLike.norm_conj]
      _ ≤ ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (4 * A) := by
        gcongr with w
        exact norm_dsCoeff_le_pow (h_gap w) le_add_self (g w)
      _ = decay g ^ 2 := by simp only [decay, ← prod_pow, ← pow_mul]; ring_nf
  have lipschitz : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ β * (β * m⁻¹ ^ 2) :=
    norm_prod_conj_dsCoeff_inv_mul_sub_le n A h_gap hl h_size.rank_pow_le h_size.places_le hu z
  have ψ_sub_le : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ (decay (u⁻¹ * z) + decay z) * (β / m) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖ψ (u⁻¹ * z) - ψ z‖ ^ 2
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) ^ 2 + decay z ^ 2) := by
        rw [sq ‖_‖]
        nth_grw 1 [lipschitz, norm_sub_le, ψ_le, ψ_le]
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) + decay z) ^ 2 := by
        gcongr
        exact pow_add_pow_le (by positivity) (by positivity) two_ne_zero
      _ = ((decay (u⁻¹ * z) + decay z) * (β / m)) ^ 2 := by ring
  calc ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖
    _ = deg * ‖ψ (u⁻¹ * z) - ψ z‖ := by
      rw [kernel_eq, kernel_eq, ← mul_sub, norm_mul, Complex.norm_of_nonneg deg_pos.le]
    _ ≤ deg * ((decay (u⁻¹ * z) + decay z) * (β / m)) := by gcongr
    _ = _ := by rw [majorant_eq, majorant_eq, ← mul_add, mul_assoc]

/-- High in a cusp a form is at most half of its bound. Assume the size conditions
`HasDeepLevelSizes D n A L N β m`, and let the parameters `l w` have large gaps for `4 A` and
entries bounded by `L`. Let `y` be a form on `V` of type `l`, right invariant under the principal
congruence subgroup of level `D.M` (`HasLevel`) and bounded by `S`. Where the first minimum of the
lattice of `V.move x` is below the threshold of the cusp estimate, whose constant is
`cuspConst D.E n D.cyclotomicConductor`, we have `‖y x‖ ≤ S / 2`. -/
lemma New.Exchange.norm_le_half_of_firstMinimum_lt {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.M))
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_small : (V.move x).firstMinimum <
      (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n) :
    ‖y x‖ ≤ S / 2 := by
  -- By cuspidality (`IsForm.norm_le_of_firstMinimum_lt`) it is enough to bound
  -- `‖y (x * (u, 1)) - y x‖` by `S / 2` for real points `u` within `m⁻¹ ^ 2` of `1`.
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  have S_nonneg : 0 ≤ S := (norm_nonneg (y x)).trans (hS x)
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  let major : GInf D.E s → ℝ := typeKernelMajorant l A
  obtain ⟨major_int, integral_major⟩ := integral_typeKernelMajorant_le h_size h_gap hl
  have integral_le : ∫ u, major u ≤ m / (16 * β) :=
    integral_major.trans (div_le_self (by positivity) (by bound))
  refine hy.norm_le_of_firstMinimum_lt cusp P.conductor_mem_differentIdeal NeZero.out hy_level
    (δ := m⁻¹ ^ 2) (by positivity) (by bound) h_small fun u hu ↦ ?_
  have integrand_le (z : GInf D.E s) :
      ‖typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ ≤ (major (u⁻¹ * z) + major z) * (β / m) * S := by
    rw [show x * (u, 1) * (u⁻¹ * z, 1) = x * (z, 1) by simp [mul_assoc], ← sub_mul]
    exact norm_mul_le_of_le (norm_typeKernel_inv_mul_sub_le h_size h_gap hl hu z) (hS _)
  -- Write both values of `y` as convolutions with its kernel, and integrate.
  have conv_int (g : G D.E s) : Integrable fun z ↦ typeKernel l s z * y (g * (z, 1)) :=
    hy.isBoundedMeasurable.integrable_mul_comp cusp.integrable _
  have shift_int : Integrable fun z ↦ major (u⁻¹ * z) := major_int.comp_mul_left u⁻¹
  calc ‖y (x * (u, 1)) - y x‖
    _ = ‖∫ z, typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ := by
      nth_rw 1 2 [← hy.realConv_eq cusp.integrable]
      rw [realConv, realConv, ← integral_mul_left_eq_self _ u⁻¹,
        ← integral_sub ((conv_int _).comp_mul_left _) (conv_int _)]
    _ ≤ ∫ z, (major (u⁻¹ * z) + major z) * (β / m) * S :=
      norm_integral_le_of_norm_le (((shift_int.add major_int).mul_const _).mul_const _)
        (.of_forall integrand_le)
    _ = 2 * (∫ z, major z) * (β / m) * S := by
      rw [integral_mul_const, integral_mul_const, integral_add shift_int major_int,
        integral_mul_left_eq_self major, two_mul]
    _ ≤ 2 * (m / (16 * β)) * (β / m) * S := by gcongr
    _ = S / 8 := by field
    _ ≤ S / 2 := by linarith

omit [Nonempty n] in
/-- Let `y` be a function on the group of `V` whose Petersson product with `x ↦ φ ((x ⊕ 1) ω)` is
zero for all forms `φ` on `Z = V ⊕ ⟨1⟩` of type `l'` and level `K`, where the parameters `l' w` have
large gaps for `2 A` and `8 (card n + 1)² < A`. Fix a real point `α` and put `c g = ∏ w, conj ((l'
w).dsCoeff ((α w)⁻¹ * g w * ω w))`, the translated coefficient for `l'`. Then the Poincaré series
over the rational points `γ` of `Z` of `c` times the indicator of `K` at the finite part
(`poincareKernel`), centred at `x ⊕ 1`, has zero period against `y` over the quotient of the group
of `V` by its rational points (`quotMeasure`). -/
lemma New.Exchange.poincare_period_translatedCoeff_eq_zero
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA : 8 * (card n + 1) ^ 2 < A)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ}
    {K : Subgroup (Gf D.E (n ⊕ Unit))} [IsLevel K]
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    (x : G D.E s) (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ h : G D.E s, ∑' γ : (V.sum (signedSpace D.E (1 : Unit → ℤˣ))).Γ,
      poincareKernel (translatedCoeff l' α ω) K
        ((G.inlLine D.E s x)⁻¹ * γ * G.inlLine D.E s h) * y h ∂V.quotMeasure = 0 := by
  -- The Poincaré series is, up to the nonzero formal degrees, the conjugate of the value at
  -- `G.sum (h, 1) * (ω, 1)` of a form `Q` of type `l'` and level `K` on `Z`; the series converges
  -- to a form by the decay of the coefficient.
  let Z : Space D.E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace D.E 1)
  let term (γ : Z.Γ) (h : G D.E s) : ℂ :=
    poincareKernel (translatedCoeff l' α ω) K ((G.inlLine D.E s x)⁻¹ * γ.val * G.inlLine D.E s h)
  let deg : ℂ := ∏ w, (l' w).formalDegree
  have deg_ne : deg ≠ 0 := by simp [deg, prod_ne_zero_iff, (formalDegree_pos (h_gap' _)).ne']
  have h_order : 8 * card (n ⊕ Unit) ^ 2 < 2 * A := by grind [card_sum, card_unit]
  let centreInv : G D.E (s ⊕ᵥ 1) := (G.sum (x, 1) * (α, 1))⁻¹
  obtain ⟨Q, hQ⟩ : ∃ Q : levelSpace (Z.formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      ∀ g : G D.E (s ⊕ᵥ 1), conj (Q.val g) = ∑' γ : Z.Γ,
        typeKernel l' (s ⊕ᵥ 1) (centreInv * γ * g).1 * Set.indicator K 1 (centreInv * γ * g).2 :=
    Z.exists_kernel_form h_order (isCuspKernel_typeKernel h_gap') centreInv K
  have conj_Q (h : G D.E s) :
      conj (Q.val (G.sum (h, 1) * (ω, 1))) = deg * ∑' γ : Z.Γ, term γ h := by
    rw [hQ, ← tsum_mul_left]
    congr! 2 with γ
    simp [term, deg, centreInv, poincareKernel, G.inlLine, translatedCoeff, typeKernel, dsKernel,
      prod_mul_distrib, mul_assoc]
  refine (mul_eq_zero_iff_left deg_ne).1 ?_
  calc deg * ∫ h : G D.E s, ∑' γ : Z.Γ, term γ h * y h ∂V.quotMeasure
    _ = V.petersson (fun h : G D.E s ↦ Q.val (G.sum (h, 1) * (ω, 1))) y := by
      simp_rw [petersson, conj_Q, tsum_mul_right, ← integral_const_mul, mul_assoc]
    _ = 0 := by rw [← conj_petersson, h_orth Q.val Q.prop, map_zero]

omit [Nonempty n] in
/-- Assume the size conditions `HasDeepLevelSizes D n A L N β m` and large gaps for `2 A` of the
parameters `l' w`. Let `y` be automorphic on `V`, of the deep level
`principalLevel n D.gridLevelGen`, and bounded by `S`. Let it also be orthogonal to
`x ↦ φ ((x ⊕ 1) ω)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and deep level. For a real point
`α`, the translated coefficient `translatedCoeff l' α ω g` is
`∏ w, conj ((l' w).dsCoeff ((α w)⁻¹ * g w * ω w))`. Where
`m² ≤ m ^ (3 card n + 2) * (V.move x).firstMinimum`, its restriction along the block embedding
`inl s 1` is integrable. The convolution of this restriction with `y` at `x` is then at most
`10 S / m` times `sliceConst A α ω = ∏ w, (2 (‖α w‖ ‖ω w‖)²) ^ A * 16 ^ A * v`, with `v` the volume
of the unit ball around `1` in `U(s)`. -/
lemma New.Exchange.norm_realConv_translatedCoeff_le
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ} (hy : V.IsAutomorphic y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : m ^ 2 ≤ m ^ (3 * card n + 2) * (V.move x).firstMinimum)
    (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) ∧
    ‖realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y x‖ ≤
      sliceConst A α ω * S * (10 / m) := by
  -- The period of the Poincaré series of the coefficient against `y` is `0` by `h_orth`, so its
  -- identity term is as small as the error in `norm_poincare_period_sub_le`.
  have m_ge : 16 ≤ m := h_size.sixteen_le.trans h_size.beta_le_m
  let vol : ℝ := volume.real (principalLevel n D.gridLevelGen : Set (Gf D.E n))
  let slice (r : GInf D.E s) : ℂ := translatedCoeff l' α ω (inl s 1 ∘ r)
  have key : Integrable slice ∧
      ‖0 - vol • realConv slice y x‖ ≤ vol * sliceConst A α ω * S * (10 / m) := by
    rw [← poincare_period_translatedCoeff_eq_zero h_size.rank_sq_lt h_gap' h_orth x α]
    exact norm_poincare_period_sub_le hy hS Fact.out hy_level h_size.pow_le_norm_gridLevelGen
      h_size.dim_le
      h_size.rank_sq_lt h_gap' (by positivity) x h_large (h_size.places_le.trans h_size.beta_le_m)
      (by linarith) ω α
  -- The positive volume `vol` of the level cancels.
  simpa [slice, vol, measureReal_pos_of_isLevel, abs_of_pos, mul_assoc] using key

/-- Let the parameter `l` have large gaps for `4 * A` (`HasLargeGap`), let `16 ≤ β` and
`‖ω‖ ^ 2 ≤ β`. Then the norm of the kernel `dsKernel l r`, times
`(2 (‖inl s 1 r * ω‖ ‖ω‖)²) ^ A * 16 ^ A`, is at most
`l.formalDegree * (2 / ‖r‖) ^ (2 A) * (2 β) ^ (3 A)`. Here `inl s 1 r = diag(r, 1)`. -/
lemma New.Exchange.norm_dsKernel_mul_pow_le {l : HCParam s} (h_gap : l.HasLargeGap (4 * A))
    (hβ : 16 ≤ β) {ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β) (r : USign s) :
    ‖dsKernel l r‖ *
      ((2 * (‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
        ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A * 16 ^ A) ≤
      l.formalDegree * (2 / ‖(r : Matrix n n ℂ)‖) ^ (2 * A) * (2 * β) ^ (3 * A) := by
  set ρ : ℝ := ‖(r : Matrix n n ℂ)‖
  set σ : ℝ := ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖
  have ρ_pos : 0 < ρ := one_pos.trans_le (one_le_norm r)
  have hdeg : 0 < l.formalDegree := formalDegree_pos h_gap
  have kernel_le : ‖dsKernel l r‖ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) := by
    grw [← norm_dsCoeff_le_pow h_gap le_add_self r]
    simp [dsKernel, abs_of_pos hdeg]
  have norm_le :
      ‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤ ρ * σ :=
    (norm_mul_le _ _).trans_eq (by simp [ρ, σ, one_le_norm])
  calc
    _ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) * ((2 * (ρ * β) ^ 2) ^ A * β ^ A) := by
      grw [kernel_le, norm_le, mul_assoc ρ, ← sq, hω, hβ]
    _ = l.formalDegree * (2 / ρ) ^ (2 * A) * (2 * β) ^ (3 * A) := by
      simp only [pow_mul, mul_assoc, ← mul_pow]
      congr 2
      field

/-- Let the parameters `l w` have large gaps for `4 A`, so that their formal degrees are positive,
and let `ω` be a real point, with a component `ω w` in `U(s ⊕ᵥ 1)` at each infinite place `w`. Pair
the conjugate of the kernel `typeKernel l s`, divided by the value of the kernel at `1`, with the
restriction along `inl s 1 : r ↦ r ⊕ 1` of
`translatedCoeff l' ω ω g = ∏ w, conj ((l' w).dsCoeff ((ω w)⁻¹ * g w * ω w))`. This integral over
the real points is the product over `w` of the local pairings of the matrix coefficients. -/
lemma New.Exchange.integral_translatedCoeff_mul_eq_prod
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ z : GInf D.E s,
        translatedCoeff l' ω ω (inl s 1 ∘ z) * (conj (typeKernel l s z) / typeKernel l s 1) =
      ∏ w : NumberField.InfinitePlace D.E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1))) := by
  rw [← integral_fintype_prod_volume_eq_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- The formal degrees in `dsKernel` are positive and cancel in the quotient.
  simp [translatedCoeff, field, typeKernel, dsKernel, prod_mul_distrib, prod_eq_zero_iff, ne_of_gt,
    formalDegree_pos (h_gap _)]

omit [Nonempty n] in
/-- Right translation of the point by the real point `u` moves `u ⊕ 1` into the left argument of
the translated coefficient. -/
lemma New.Exchange.realConv_translatedCoeff_mul
    (l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ)))
    (α ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : G D.E s → ℂ) (x : G D.E s) (u : GInf D.E s) :
    realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y (x * (u, 1)) =
      realConv (fun r : GInf D.E s ↦ translatedCoeff l' (inl s 1 ∘ u * α) ω (inl s 1 ∘ r)) y x := by
  rw [realConv, realConv, ← integral_mul_left_eq_self (fun z ↦ _ * y (x * (z, 1))) u]
  -- The products stay in the group, where `(inl u)⁻¹ * inl u` cancels.
  simp [translatedCoeff, mul_assoc, -Subgroup.coe_mul, -MulMemClass.coe_mul]

/-- Let `y` be a form on `V` of type `l` and of the deep level `D.gridLevelGen`, bounded by `S` and
orthogonal to `x ↦ φ ((x ⊕ 1) ω)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and deep level. Assume
the size conditions for the deep level, large gaps of the parameters, bounded entries of `l`, that
`ω` is not large (`hω`) and that the local pairings of the coefficients for `l` and `l'` are bounded
from below (`h_pair`). Where the first minimum of `V.move x` is at least the threshold of the cusp
estimate, whose constant `cuspConst D.E n D.cyclotomicConductor` depends on the rank and on a number
in the different of `D.E`, we have `‖y x‖ ≤ S / 2`. -/
lemma New.Exchange.norm_le_half_of_le_firstMinimum {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      (V.move x).firstMinimum) :
    ‖y x‖ ≤ S / 2 := by
  -- Average the small convolution of `norm_realConv_translatedCoeff_le` over the kernel of `y`.
  -- The result is `η * y x`, where `η` is the product of the local pairings of `h_pair`.
  set v : ℝ := volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  have S_nonneg : 0 ≤ S := (norm_nonneg (y x)).trans (hS x)
  have v_pos : 0 < v := ENNReal.toReal_pos (measure_sublevel_ne_zero volume (by simp))
    (measure_ball_ne_top_of_isProperMap volume .monoidHom_id 1)
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  obtain ⟨major_int, integral_major⟩ := integral_typeKernelMajorant_le h_size h_gap hl
  let ψ (α : GInf D.E (s ⊕ᵥ 1)) (r : GInf D.E s) : ℂ := translatedCoeff l' α ω (inl s 1 ∘ r)
  let growth (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) (w : NumberField.InfinitePlace D.E) : ℝ :=
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A
  have conv_bound (α : GInf D.E (s ⊕ᵥ 1)) : Integrable (ψ α) ∧
      ‖realConv (ψ α) y x‖ ≤ (∏ w, growth α w * (16 ^ A * v)) * S * (10 / m) :=
    norm_realConv_translatedCoeff_le h_size h_gap' hy.toIsAutomorphic hy_level h_orth hS
      (h_size.sq_le_pow_mul_firstMinimum h_large) α
  -- Fubini, then the rank one formula `realConv_translate`.
  let η : ℂ := ∫ z, ψ ω z * (conj (typeKernel l s z) / typeKernel l s 1)
  have average : ∫ u, typeKernel l s u * realConv (ψ ω) y (x * (u, 1)) = η * y x := by
    rw [integral_mul_realConv hy.isBoundedMeasurable (conv_bound ω).1 cusp.integrable _]
    simp_rw [hy.realConv_translate cusp, ← mul_assoc, integral_mul_const, η]
  have η_ge : (v / β ^ N) ^ D.f ≤ ‖η‖ := by
    simp only [η, ψ, integral_translatedCoeff_mul_eq_prod h_gap, norm_prod]
    grw [← fun w ↦ (div_le_iff₀' (by bound)).2 (h_pair w)]
    simp [div_pow]
  have integrand_le (u : GInf D.E s) : ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖ ≤
      typeKernelMajorant l A u * (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
    calc ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖
      _ ≤ (∏ w, ‖dsKernel (l w) (u w)‖ * (growth (inl s 1 ∘ u * ω) w * 16 ^ A) * v) *
          (S * (10 / m)) := by
        grw [norm_mul, realConv_translatedCoeff_mul, (conv_bound (inl s 1 ∘ u * ω)).2]
        simp [typeKernel, prod_mul_distrib, mul_assoc]
      _ ≤ (∏ w, (l w).formalDegree * (2 / ‖(u w : Matrix n n ℂ)‖) ^ (2 * A) *
          (2 * β) ^ (3 * A) * v) * (S * (10 / m)) := by
        gcongr (∏ w, ?_ * _) * _ with w
        exact norm_dsKernel_mul_pow_le (h_gap w) hβ₁₆ (hω w) (u w)
      _ = typeKernelMajorant l A u * (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
        simp only [typeKernelMajorant, prod_mul_distrib, prod_const, card_univ]
        ring
  -- Integrate: the constants of `η_ge`, `integrand_le` and `integral_major` cancel.
  have average_le : (v / β ^ N) ^ D.f * ‖y x‖ ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f *
        (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
    grw [η_ge, ← norm_mul, ← average, ← integral_major, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (major_int.mul_const _) (.of_forall integrand_le)
  have norm_le : ‖y x‖ * 16 * β ≤ S * 10 := by simpa [field, mul_pow, div_pow] using average_le
  grw [← hβ₁₆] at norm_le
  linarith

/-- The vanishing criterion at a real point `ω` of `GInf D.E (s ⊕ᵥ 1)`. Assume the following. First,
the size conditions `HasDeepLevelSizes D n A L N β m`. Second, large gaps of the parameters: entries
of `l w / 2` with different signs differ by at least `500 n³ + 4 A`, and likewise for `l'` with
`n + 1` and `2 A`. Third, entries of `l` bounded by `L`. Fourth, `ω` is not large (`hω`). Fifth, at
each infinite place the coefficient for `l` pairs nontrivially with the restriction of the
coefficient for `l'` conjugated by `ω`, with the explicit lower bound `h_pair`. Then a form `y` on
`V` of type `l` and level `D.chosenLevel` vanishes if it is orthogonal to `x ↦ φ ((x ⊕ 1) ω)` for
every form `φ` on `V ⊕ ⟨1⟩` of type `l'` and of the deep level
`principalLevel (n ⊕ Unit) D.gridLevelGen`. -/
theorem New.Exchange.eq_zero_of_petersson_translate_eq_zero
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y) (hy_level : HasLevel y D.chosenLevel)
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0) :
    y = 0 := by
  -- By `le_of_halving` it is enough to halve every bound `S` of `‖y‖`.
  -- Where `(V.move x).firstMinimum` is large this follows from the orthogonality, by unfolding a
  -- Poincaré series; where it is small, from cuspidality and the fact that `y` varies slowly.
  have level (a : NumberField.RingOfIntegers D.E) (ha : D.piM ∣ a) :
      HasLevel y (principalLevel n a) :=
    fun k hk ↦ hy_level k (D.principalLevel_le_chosenLevel ha hk)
  have half (S : ℝ) (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) (x : G D.E s) : ‖y x‖ ≤ S / 2 := by
    obtain h_large | h_small := le_or_gt
      ((m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n)
      (V.move x).firstMinimum
    · exact norm_le_half_of_le_firstMinimum h_size h_gap h_gap' hl hω h_pair hy
        (level D.gridLevelGen D.piM_dvd_gridLevelGen) h_orth hS h_large
    · exact norm_le_half_of_firstMinimum_lt h_size h_gap hl hy
        (level D.M (Dvd.intro _ D.piM_mul_star)) hS h_small
  obtain ⟨C, hC⟩ := hy.bounded
  exact funext fun x ↦
    norm_le_zero_iff.1 (le_of_halving hC le_rfl (fun S _ hS x ↦ .inl (half S hS x)) x)

variable (n A β) in
/-- Let `l` be the parameters of the forms on `V` and `l'` those of the forms on `V ⊕ ⟨1⟩`, whose
signs `t` are `s ⊕ᵥ 1`. Assume large gaps for `4 A` of `l w` and for `2 A` of `l' w`, `|l w i| ≤ L`,
the size conditions of `HasDeepLevelSizes`, and that at each infinite place some point `ω` with
`‖ω‖ ^ 2 ≤ β` makes the pairing for `l` and `l'` not small (`h_place`). Then there is a real point
`g` such that a form `y` on `V` of type `l` and level `D.chosenLevel` vanishes if it is orthogonal
to `x ↦ φ ((x ⊕ 1) g)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and of the deep level
`D.gridLevelGen`. -/
lemma New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero {t : n ⊕ Unit → ℤˣ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (h_rank : 8 * (card n + 1) ^ 2 < A) (h_exponent : N < A)
    (h_dim : 2 * D.f * (card n + 1) + 2 ≤ A)
    (h_cusp : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β)
    (h_rank_pow : 2000 * (card n + L + 1) ^ 6 ≤ β) (h_places : D.f ≤ β)
    (h_pow_le : β ^ (20 * A * (D.f + 1)) ≤ m)
    (h_level : ∀ w : NumberField.InfinitePlace D.E,
      m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
    (h_place : ∀ w : NumberField.InfinitePlace D.E, ∃ ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ)),
      ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            (ω⁻¹ * inl s 1 r * ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
    ∃ g : GInf D.E t, ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) D.chosenLevel,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace D.E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel l' t))
          (principalLevel (n ⊕ Unit) D.gridLevelGen),
        V.petersson y
          (fun x : G D.E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by
  subst h_signs
  choose ω hω_norm h_pair using h_place
  exact ⟨ω, fun y hy_level h_orth ↦ eq_zero_of_petersson_translate_eq_zero
    ⟨h_rank, h_exponent, h_dim, h_cusp, h_rank_pow, h_places, h_pow_le, h_level⟩ h_gap h_gap'
    h_entry hω_norm h_pair y.prop (mem_levelSpace_formRep_iff.1 hy_level) h_orth⟩

end DeepLevelTest

/-! ## Forms of level `J_M` on Y₀ -/

section RowsReached

open Matrix.Norms.L2Operator

/-- At every infinite place the generator `D.gridLevelGen = D.piM ^ D.natB` of the deep level
has modulus `√D.M ^ D.natB`. -/
lemma New.Data.norm_gridLevelGen {P : Parameters} (D : Data P)
    (w : NumberField.InfinitePlace D.E) : ‖Φ w D.gridLevelGen.val‖ = √D.M ^ D.natB := by
  have h_sq : ‖Φ w D.piM‖ ^ 2 = D.M := by
    simpa [sq] using congrArg (fun a : NumberField.RingOfIntegers D.E ↦ ‖Φ w a‖) D.piM_mul_star
  simp [← h_sq]

/-- There is a real point `g` of `GInf D.E (D.gridSigns true 0 0 0)`, the archimedean unitary group
on the index type `D.Y 0 ⊕ Unit`, the index type of `Ỹ^0_0 = Y₀ ⊕ ⟨1⟩`, with the following property.
Let `y` lie in `D.principalForms`, so it is a form on `Y₀ = D.spaceY 0` of type `D.paramW` and level
`J_M = D.chosenLevel`. Then `y` vanishes if it is Petersson orthogonal to `x ↦ φ ((x ⊕ 1) g)` for
all `φ` in `D.gridLevelForms 0`, the forms on `Ỹ^0_0` of type `D.gridKernel true 0 0 true` and of
the principal level of `D.gridLevelGen`. -/
lemma New.Data.exists_eq_zero_of_orthogonal_gridLevelForms {P : Parameters} (D : Data P) :
    ∃ g : GInf (n := D.Y 0 ⊕ Unit) D.E (D.gridSigns true 0 0 0),
      ∀ y ∈ D.principalForms (D.spaceY 0),
      (∀ φ ∈ D.gridLevelForms 0, (D.spaceY 0).petersson y.val
        (fun x : New.G D.E (D.signsY 0) ↦
          φ (G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm (.sum (x, 1)) * (g, 1))) =
            0) →
      y.val = 0 := by
  -- At each infinite place `IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` gives a point at
  -- which the pairing of the matrix coefficients of the two types is bounded from below. Then
  -- `Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero` applies with the sizes `h_sizes`
  -- below.
  obtain ⟨e, h_steep⟩ : ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2) ≃ D.GridIndex false 0 0,
      ∀ w : D.Φ, DiscreteSeries.IsSteep (D.gridParam false 0 0 0 w) (D.liftWeight 0 w) e :=
    D.exists_isSteep false
  obtain ⟨e', h_steep'⟩ : ∃ e' : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + 1) ≃ D.GridIndex true 0 0,
      ∀ w : D.Φ, DiscreteSeries.IsSteep (D.gridParam true 0 0 0 w) (D.liftWeight 0 w) e' :=
    D.exists_isSteep true
  have h_mono : Monotone fun k : ℕ ↦ √D.M ^ k := pow_right_mono₀ D.le_of_hasLogBound
  have abs_param_le (z : Bool) (w : D.Φ) (x : D.GridIndex z 0 0) :
      |D.gridParam z 0 0 0 w x| ≤ ⌈20 * D.b⌉₊ :=
    D.abs_gridParam_le (z := z) w bot_le bot_le x
  -- These bounds for `β` and for the two ranks are found as instances by `D.le_of_hasLogBound` and
  -- its versions for natural numbers, which compare quantities by their logarithmic bounds.
  have β_lb : D.HasLogLower (√D.M ^ ⌈D.x⌉₊) (3 * (20 * D.logB / 2)) :=
    D.hasLogLower_of_le (G := √D.M ^ 3) (h_mono D.nat_le_of_hasLogBound)
  have rank_ub : D.HasLogUpper (Fintype.card (D.Y 0)) (5 * D.logX + 3) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.r) (by simp [D.card_rowIndex]) (Nat.cast_nonneg _)
  have rank_ub' : D.HasLogUpper (Fintype.card (D.Y 0 ⊕ Unit)) (max (5 * D.logX + 3) 0 + 1) :=
    D.hasLogUpper_of_le_of_nonneg (F := D.r + 1) (by simp [D.card_rowIndex]) (Nat.cast_nonneg _)
  let β : ℝ := √D.M ^ ⌈D.x⌉₊
  let A : ℕ := D.r ^ 4
  let N : ℕ := 20 * (Fintype.card (D.Y 0 ⊕ Unit) + Fintype.card (D.Y 0)) ^ 2
  have h_sizes : Exchange.HasDeepLevelSizes D (D.Y 0) A ⌈20 * D.b⌉₊ N β
      (β ^ (20 * A * (D.f + 1))) :=
    { rank_sq_lt := D.nat_lt_of_hasLogBound
      exponent_lt := D.nat_lt_of_hasLogBound
      dim_le := D.nat_le_of_hasLogBound
      cuspConst_sq_le := by rw [cuspConst]; exact D.le_of_hasLogBound
      rank_pow_le := D.le_of_hasLogBound
      places_le := D.le_of_hasLogBound
      pow_le := le_rfl
      pow_le_norm_gridLevelGen := fun w ↦ by
        rw [D.norm_gridLevelGen w, ← pow_mul, ← pow_mul]
        exact h_mono D.nat_le_of_hasLogBound }
  refine Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero (D.Y 0) A β
    (h_gap := fun w ↦ (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound)
    (h_gap' := fun w ↦ (D.hasGap_gridParam w true 0 0 0).neg.mono D.nat_le_of_hasLogBound)
    (h_entry := abs_param_le false) h_sizes.rank_sq_lt h_sizes.exponent_lt h_sizes.dim_le
      h_sizes.cuspConst_sq_le
    h_sizes.rank_pow_le h_sizes.places_le h_sizes.pow_le h_sizes.pow_le_norm_gridLevelGen fun w ↦ ?_
  -- `gridSigns_true_zero` writes the signs of `Ỹ^0_0` as those of `Y₀` followed by `1`; along this
  -- equality the facts on `D.gridParam true 0 0 0 w` are facts on `l'`.
  let l' : HCParam (Sum.elim (D.signsY 0) (1 : Unit → ℤˣ)) := D.gridParam true 0 0 0 w
  obtain ⟨h_steep_l', h_gap'⟩ : DiscreteSeries.IsSteep l' (D.liftWeight 0 w) e' ∧ l'.HasGap D.gap :=
    D.gridSigns_true_zero ▸ ⟨h_steep' w, D.hasGap_gridParam w true 0 0 0⟩
  have h_steep_neg : DiscreteSeries.IsSteep (-(-l')) (D.liftWeight 0 w) e' := by rwa [neg_neg]
  have h_card_bound : (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ^ 4 *
      (6 * D.liftWeight 0 w) ^ (2 * (2 * D.ϱ + 2) + 2) ≤ β := by
    grw [show (Fintype.card (D.Y 0 ⊕ Unit) : ℝ) ≤ √D.M from D.le_of_hasLogBound,
      show (6 * D.liftWeight 0 w : ℝ) ≤ √D.M from D.le_of_hasLogBound, ← pow_add]
    exact h_mono D.nat_le_of_hasLogBound
  have h_log : 10 ^ 30 * (((Fintype.card (D.Y 0 ⊕ Unit) : ℝ) + Fintype.card (D.Y 0)) ^ 2 *
      Real.log β) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
    rw [Real.log_pow]
    exact D.le_of_hasLogBound
  have h_even : Even (2 * D.ϱ + 2) := by grind
  exact (h_steep w).exists_volume_le_mul_norm_integral_dsCoeff h_even h_steep_neg
    (hB := D.le_of_hasLogBound)
    (hl := (D.hasGap_signsY_paramW w).mono D.nat_le_of_hasLogBound)
    (hl' := h_gap'.neg.mono D.nat_le_of_hasLogBound)
    (hL := abs_param_le false w) (hL' := fun x ↦ (abs_neg _).trans_le (abs_param_le true w x))
    (hβ := D.le_of_hasLogBound) (hn := D.le_of_hasLogBound) h_card_bound h_log

end RowsReached

end GrhPort3

-- New.UpperBound.Seesaw.LevelIdeles
section GrhPort4

/-!
# Valuations of the chosen ideles, and lattices and levels at the chosen places

Facts at the finite places about the chosen data `D : New.Data P` and a tame character `ϑ`. The
notions used:
* `New.Data.piM` is the integer `π̄₀ π̄₁` of `E`, whose product with its conjugate is `M = p₀ p₁`
  (`New.Data.M`). The chosen places are the prime divisors of `π̄₀ π̄₁`.
* `New.Data.chosenIdele` is a finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from
  the chosen places.
* `New.Data.ideleA` is the idele `a = α / star chosenIdele`, with `α` the idele of the Weil data.
* `New.Data.gradingY k` presents the hermitian space `Y_k = New.Data.spaceY k` as an orthonormal
  part plus a string of `2 ϱ + 1 - k` vectors.
* `New.levelOf w H` is the group of integral elements of the finite adelic unitary group whose
  reductions at the places `w i` form an element of `H`.

## Main definitions and results

* `New.Data.v_chosenIdele`: `New.Data.chosenIdele` has the valuations of `π̄₀ π̄₁` at every finite
  place.
* `New.Data.v_gradingY_genericConst_eq_ideleA_mul_star`: the constant of the grading
  `New.Data.gradingY` has the valuations of `a ā`.
* `New.Data.spansLattice_gradingY`: the graded space `Y_k` carries the lattice with basis
  `New.gradedLatticeBasis`.
* `New.Data.chosenLevel_inf_trivialOn_le`: elements of principal level `π̄₀ π̄₁` that are `1` at the
  places `ϑ.Q` lie in the trivial level at the places `New.Data.levelPlaces`.

## Relation to the literature

These are auxiliary facts about the data `New.Data`; no external source is cited.
-/

namespace New.Data

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : Data P)

/-- The ideal of `E` spanned by `D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, has norm
`M ^ f`, where `M = D.M = p₀ p₁` and `f = D.f` is the number of infinite places of `E`. -/
lemma absNorm_piM : absNorm (span {D.piM}) = D.M ^ D.f := by
  simp [span_piM, prod_q_chosenPlace]

/-- At each finite place `w` of `E`, the finite idele `D.chosenIdele` has the same valuation `v` as
`D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, whose ideal the idele generates. -/
lemma v_chosenIdele (w : FinPlace D.E) :
    v (D.chosenIdele.val w) = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) :=
  calc v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) :=
        D.valued_chosenIdele w
    _ = w.intValuation D.piM := (w.intValuation_eq_exp_neg_multiplicity D.piM_ne_zero).symm
    _ = v (algebraMap D.E (LocField w) D.piM) := (v_algebraMap_eq_intValuation D.piM).symm
    _ = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) := rfl

/-- Let `D` be admissible data, with field `E = D.E` and level `M = D.M = p₀ p₁`, a natural number.
At each finite place `w` of `E`, with `v` the valuation of the completion of `E` at `w`, the norm
`α ᾱ` of the finite idele `α = WeilData.α` in the Weil data of `E` has the valuation of `a ā M`.
Here `a = D.ideleA = α / star D.chosenIdele`, and `D.chosenIdele` generates an ideal whose product
with its conjugate is `(M)`. -/
lemma v_alpha_mul_star_eq_ideleA_norm_mul_M (w : FinPlace D.E) :
    v (((WeilData.α (E := D.E)).val * star (WeilData.α (E := D.E)).val) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) * w.valuation D.E (D.M : D.E) := by
  have h_α : D.ideleA.val * (star D.chosenIdele).val = (WeilData.α (E := D.E)).val := by
    rw [← Units.val_mul, ideleA, div_mul_cancel]
  have h_piM_mul_star : ((D.piM * star D.piM : 𝓞 D.E) : D.E) = D.M := by
    rw [D.piM_mul_star]
    rfl
  -- `D.chosenIdele` has the valuations of `D.piM`, whose norm is `M`.
  have h_norm : v ((D.chosenIdele * star D.chosenIdele.val) w) =
      w.valuation D.E (D.M : D.E) := by
    simp [← h_piM_mul_star, v_chosenIdele]
  rw [← h_α, ← h_norm]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- Let `D` be admissible data, with field `E = P.E D.towerExp`, level `M = D.M = p₀ p₁` and
`D.m = 2 ϱ + 2` lifts (`ϱ = D.ϱ`), and let `k ≤ 2 ϱ + 1`, that is `k < D.m`. The grading
`D.gradingY k` presents the hermitian space `Y_k = D.spaceY k` over `E` as an orthonormal part plus
a string of `2 ϱ + 1 - k` vectors with antidiagonal Gram matrix, and carries the constant
`genericConst = -(j M δ_E)⁻¹` of `E`. At each finite place `w` of `E`, with `v` the valuation of
the completion at `w`, this constant has the valuation of `a ā`.
Here `j` and `α` are the purely imaginary element and the finite idele of the Weil data of `E`,
`δ_E = P.deltaE D.towerExp` generates the different of `E`, and
`a = D.ideleA = α / star D.chosenIdele`. -/
lemma v_gradingY_genericConst_eq_ideleA_mul_star {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} (w : FinPlace D.E) :
    v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) := by
  let j : D.E := WeilData.j
  let α : (𝔸f D.E)ˣ := WeilData.α
  -- The order of `j α ᾱ` is minus the order of the different, which `δ_E` generates, so
  -- `j α ᾱ δ_E` is a unit at `w`. As `α ᾱ` has the valuation of `a ā M`, so is `j M δ_E a ā`.
  have h_deltaE : w.valuation D.E (P.deltaE D.towerExp) =
      .exp (-multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E))) := by
    rw [w.valuation_of_algebraMap, differentIdeal_eq_span_deltaE,
      w.intValuation_eq_exp_neg_multiplicity
        (ne_zero_of_differentIdeal_eq_span differentIdeal_eq_span_deltaE)]
  have h_unit : v ((algebraMap D.E (𝔸f D.E) j * α.val * star α.val : 𝔸f D.E) w) *
      w.valuation D.E (P.deltaE D.towerExp) = 1 := by
    refine (congrArg₂ HMul.hMul (v_weilData_j_mul_alpha_mul_star w) h_deltaE).trans ?_
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h_genericConst : v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      (w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E
        (P.deltaE D.towerExp)))⁻¹ := by
    change v (algebraMap D.E (LocField w) (-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹)) = _
    rw [v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, map_mul, map_mul]
  refine h_genericConst.trans (inv_eq_of_mul_eq_one_right ?_)
  calc w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E (P.deltaE D.towerExp)) *
        v ((D.ideleA.val * star D.ideleA.val) w)
    _ = w.valuation D.E j * v ((α.val * star α.val : 𝔸f D.E) w) *
        w.valuation D.E (P.deltaE D.towerExp) := by
        rw [D.v_alpha_mul_star_eq_ideleA_norm_mul_M]
        ac_rfl
    _ = 1 := by simpa [v_algebraMap_eq_valuation, mul_assoc] using h_unit

/-- Let `k ≤ 2 ϱ + 1`, where `ϱ = D.ϱ`. The grading `D.gradingY k` presents the hermitian space
`Y_k = D.spaceY k` over `E` as an orthonormal part, with last vector `y`, plus a string of
`s = 2 ϱ + 1 - k` vectors. Let `a = D.ideleA`, let `π = D.piNIdele` be the principal idele of the
integer `D.piN` of `E` with `π π̄ = D.N`, and let `u = D.latticeScale k = (a / ā) ^ ⌈(2 ϱ + 2 -
k) / 2⌉`. Then the finite adelic basis `xFin` of `Y_k` spans the same lattice over `Ô` as the
following basis `New.gradedLatticeBasis`. For odd `s`, multiply the string vectors by `u` and
replace `y` by `y / π̄ + u z / (π π̄)`, with `z` the middle vector of the string. For even `s`,
multiply the first half of the string by `u / a` and the second half by `u ā`. All other vectors are
unchanged. -/
lemma spansLattice_gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    (D.gradingY k hk).SpansLattice D.ideleA D.piNIdele (D.latticeScale k) := by
  have hk_lt : k < D.m := by grind
  -- By definition of `SpansLattice` and of the index equivalence of `D.gradingY k`:
  change ∃ g ∈ intGL (D.Y k) (Ô D.E), (D.spaceY k).xFin.val =
    gradedLatticeBasis (D.indexEquivY k hk_lt) D.ideleA D.piNIdele (D.latticeScale k) * g.val
  obtain ⟨g, -, h_xFin⟩ := D.exists_spaceY_xFin_eq k hk_lt
  exact ⟨g, g.property, h_xFin⟩

/-- Let `ϑ` be a tame character: an automorphic character of `U(1)` of weight `0` whose tame part, a
family of characters of the residue fields, is trivial outside the finite set of places `ϑ.Q`. Let
`g` in the finite adelic unitary group indexed by `n` be integral with reduction `1` at the chosen
places (`D.chosenLevel`) and have component `1` at the places of `ϑ.Q` (`trivialOn`). Then `g` is
integral with reduction `1` at all places of `D.levelPlaces ϑ`, which are the chosen places and
those of `ϑ.Q`: it lies in `levelOf` at these places for the trivial group `⊥` of reductions. -/
lemma chosenLevel_inf_trivialOn_le (ϑ : D.TameChar) {n : Type} [Fintype n] [DecidableEq n] :
    D.chosenLevel (n := n) ⊓ trivialOn n ϑ.Q ≤ levelOf (n := n) (D.levelPlaces ϑ).placeAt ⊥ := by
  rintro g ⟨hg_level, hg_trivial⟩
  obtain ⟨hg_integral, h_red⟩ : ∃ hg_integral : g ∈ stdLevel D.E n,
      reduceFamily D.chosenPlace ⟨g, hg_integral⟩ ∈ (⊥ : Subgroup _) :=
    mem_levelOf.1 hg_level
  rw [Subgroup.mem_bot] at h_red
  refine mem_levelOf.2 ⟨hg_integral, Subgroup.mem_bot.2 ?_⟩
  ext1 (w | w)
  · -- At the chosen places the reduction is `1`, as `g` lies in `D.chosenLevel`.
    exact congrFun h_red w
  · -- At the places of `ϑ.Q` the component itself is `1`.
    exact reduceAt_eq_one_of_atPlace (mem_trivialOn.1 hg_trivial w.val w.property)

end New.Data

end GrhPort4

-- New.Determinant.AuxiliaryForms.GridFirstColumns
section GrhPort5

/-!
# Periods on the diagonal and path data on the first path

The first path goes from `Ỹ^m_0` to `Ỹ^0_0 = Y₀ ⊕ E ẽ₀` and from `Y₀` to `Y_m`. Its spaces are the
nodes `(z, 0, i)`, the first columns of the two grids: `(false, 0, i)` is `Y_i` and `(true, 0, i)`
is `Ỹ^i_0`. A form on `Ỹ^m_0` and a conjugate form on `Y_m` move down these columns by transposed
lifts and meet at `i = 0`. The product `Ψ¹` of the point data of the edges computes the period of
the two iterated transposed lifts `New.Data.transposedChain`. The sum `Ψ⁰` of the translates of
`Ψ¹`, weighted by the characters of the edges, is a path datum, and its period is the number of
translates times that of `Ψ¹`.

## Main definitions and results

* `New.Data.exists_petersson_eq_diagonalPeriodForm`: the period with a form on `Ỹ^0_0`, as a
  functional of the form on `Y₀`, is a Petersson product.
* `New.Data.diagonalPeriodForm_tupleAction`: translating the matrices by a family that is `1` at
  the ends and `diag(g, 1)` at `(0, 0)` of the `Ỹ`, `g` being its member at `(0, 0)` of the `Y`,
  multiplies the period by the characters of the edges.
* `New.Data.firstPointDatum`, `New.Data.firstPathDatum`: the functions `Ψ¹` and `Ψ⁰`.
* `New.Data.exists_isPathDatum_diagonalPeriodForm_eq`: the period of the iterated transposed lifts
  is a constant times the period of path data on the first path.

Notions from other files:
* `New.Data.triangleModulus`: the modulus `𝔪₀ = π_M Q` for the chain of the `Y` and `𝔟 = π_M ^ b`
  for that of the `Ỹ`, with `π_M = D.piM`. `New.Data.gridModulus` is `𝔪 = 𝔟Q`, where `Q` comes
  from the twist `ϑ`. `New.Data.triangleGLCard` is the index `n_𝔪₀(Y_i)` or `n_𝔟(Ỹ^i_0)`.
* `New.Data.levelIndex`: the index of the level `New.Data.nodeLevel` at a node, which is the level
  `𝔪` at the `Y_i` and the level `𝔟` elsewhere.
* `New.Data.diagonalPeriodForm`: the period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j`
  along the embedding of unitary groups, shifted on the line by a scalar from the twist, at a real
  point.
* `New.Data.EdgeTuple`: a matrix modulo `𝔪` for each pair of nodes. A `NodeFamily` of invertible
  matrices acts on it by `New.Data.tupleAction`; `New.Data.edgeCharProd` is the product of the
  characters of the edges at the determinants of such a family.
* `New.GridPath.formMap`: the composite of the maps by the matrices of a tuple along a path.
-/

noncomputable section

namespace New.Data

/-!
## Periods on the diagonal and translates along the first column

The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` does not see a common translation.
-/
section GridStart

open Function Matrix Fintype Finset Exchange Rows Ideal Quotient Space Gf LevelPlaces

variable {P : Parameters}

/-- The mean of the indicator of the invertible matrices over a finite ring is the share of
invertible matrices. -/
lemma finMean_isUnit_indicator {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [Fintype R]
    [DecidablePred fun x : Matrix n n R ↦ IsUnit x] [Fintype (GL n R)] :
    finMean (fun x : Matrix n n R ↦ if IsUnit x then (1 : ℂ) else 0) =
      card (GL n R) / card R ^ card n ^ 2 := by
  simp [finMean, card_congr of.symm, sq, pow_mul, ↓finsum_eq_sum_of_fintype,
    (card_congr (.ofInjective _ Units.val_injective)).trans (card_subtype IsUnit)]

/-- The edges of a first column in the two grids are disjoint. -/
lemma disjoint_edges_column {D : Data P} {b : ℕ} (hb : b ≤ D.m) :
    Disjoint ((GridPath.column hb).edges false) ((GridPath.column hb).edges true) := by
  rw [disjoint_left]
  rintro ⟨u, v⟩ h_false h_true
  have hu_false : u.1 = false := (GridPath.eq_and_le_of_mem_edges h_false).1
  have hu_true : u.1 = true := (GridPath.eq_and_le_of_mem_edges h_true).1
  simp [hu_false] at hu_true

/-- Reduction modulo `𝔪₀ = π_M Q` from the residue ring of `𝔪 = 𝔟Q` (`reduceToTriangle ϑ false`, for
the grid of the `Y`) is a local homomorphism, because the two moduli have the same primes. -/
instance (D : Data P) (ϑ : D.MFoldTwist) : IsLocalHom (reduceToTriangle ϑ false) where
  -- A unit modulo an ideal `I` is a unit modulo `I ^ D.natB`, which lies in the ideal of `𝔪`.
  map_nonunit := Quot.ind fun _ h ↦
    ((isUnit_mk_pow_iff_isUnit_mk _ (NeZero.ne D.natB)).2 h).map
      (factor (by simp [levelModulus, mul_pow, mul_mono, pow_le_self NeZero.out]))

/-- Let `π_M = D.piM`, let `Q` be the product of the places of a twist `ϑ`, and put `𝔪₀ = π_M Q` and
`𝔪 = π_M ^ D.natB * Q` (`gridModulus ϑ`). For the space `Y_j` at the node `(false, 0, j)`, the order
`triangleGLCard false ϑ j` of `GL(Y_j)` modulo `𝔪₀` is a number `C`, the same for all `ϑ`, times
`levelIndex ϑ false 0 j`. -/
lemma exists_triangleGLCard_eq_mul_levelIndex (D : Data P) (j : ℕ) :
    ∃ C : ℂ, ∀ ϑ : D.MFoldTwist, D.triangleGLCard false ϑ j = C * levelIndex ϑ false 0 j := by
  -- Both sides count invertible matrices, the left one modulo `𝔪₀` and the right one modulo `𝔪`.
  refine ⟨(card (D.triangleModulus false 1).ResidueRing / card (D.gridModulus 1).ResidueRing) ^
    card (D.Y j) ^ 2, fun ϑ ↦ ?_⟩
  let R₀ : Type := (D.triangleModulus false ϑ).ResidueRing
  let R : Type := (gridModulus ϑ).ResidueRing
  -- The level at `Y_j` is trivial by definition.
  have h_index : levelIndex ϑ false 0 j = card (GL (D.Y j) R) :=
    congrArg Nat.cast (Subgroup.index_bot.trans Nat.card_eq_fintype_card)
  -- The reduction from `𝔪` to `𝔪₀` is onto and local, so it keeps the share of invertible
  -- matrices, which is the mean of their indicator.
  have h_share : (D.triangleGLCard false ϑ j : ℂ) / card R₀ ^ card (D.Y j) ^ 2 =
      card (GL (D.Y j) R) / card R ^ card (D.Y j) ^ 2 := by
    let π := (reduceToTriangle ϑ false).mapMatrix (m := D.Y j)
    have h_surj : Surjective (reduceToTriangle ϑ false) := factor_surjective _
    have h_unit (x : Matrix (D.Y j) (D.Y j) R) : IsUnit (π x) ↔ IsUnit x := by
      simp [π, isUnit_iff_isUnit_det, ← RingHom.map_det, -RingHom.mapMatrix_apply]
    calc _ = finMean fun x ↦ if IsUnit (π x) then (1 : ℂ) else 0 :=
        finMean_isUnit_indicator.symm.trans (finMean_comp_surjective π.toAddMonoidHom
          h_surj.comp_left.comp_left fun x ↦ if IsUnit x then 1 else 0).symm
      _ = _ := by simpa only [h_unit] using finMean_isUnit_indicator
  -- In the ratio of the norms of `𝔪₀` and `𝔪` the factor from the primes of `ϑ` cancels.
  have h_ratio : (card (D.triangleModulus false 1).ResidueRing / card
    (D.gridModulus 1).ResidueRing : ℂ) =
      card R₀ / card R := by
        have hQ : (∏ x ∈ ϑ.Q, (x.q : ℂ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun x _ ↦ Nat.cast_ne_zero.mpr x.q_pos.ne'
        simp [R₀, R, card_residueRing_twistModulus, triangleTwist, mul_div_mul_right, hQ,
          toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_index, h_ratio, div_pow, div_mul_comm, ← h_share, div_mul_cancel₀ _ (by simp)]

/-- The period of a conjugate form `y` on `Y^j_j` (grid `false`) and a form `φ` on `Ỹ^j_j` (grid
`true`) at the real point `g` does not change when `y` is translated by a finite adelic point `u` of
the unitary group and `φ` by the block matrix `diag(u, 1)`. -/
lemma diagonalPeriodForm_formRep (D : Data P) (ϑ : D.MFoldTwist) {j : ℕ} {hj : j ≤ D.m}
    {g : GInf D.E (D.gridSigns true 0 j j)} (u : Gf D.E (D.GridIndex false j j))
    (y : D.GridForm false j j) (φ : D.GridForm true j j) :
    diagonalPeriodForm ϑ hj g
        ((D.gridSpace 0 false j j).formRep (D.gridKernel false j j true) u y)
        ((D.gridSpace 0 true j j).formRep (D.gridKernel true j j true)
          (U.block (D.gridDiagEquiv j) (u, 1)) φ) =
      diagonalPeriodForm ϑ hj g y φ := by
  -- Both periods are integrals of `F`, the left one translated by `u`; `F` is invariant under the
  -- rational points, so its integral does not change.
  let ι (x : New.G D.E (D.gridSigns false 0 j j)) : New.G D.E (D.gridSigns true 0 j j) :=
    .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj)
      (.sum (x, 1, (gridModulus ϑ).flipScalar ^ j))
  let F (x : New.G D.E (D.gridSigns false 0 j j)) : ℂ := y.1 x * φ.1 (ι x * (g, 1))
  have h_rat : (gridSpace 0 false j j).Γ.FixesLeft F := fun γ hγ x ↦ by
    let γ' : New.G D.E (D.gridSigns true 0 j j) :=
      .reindex (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj) (.sum (γ, 1))
    -- Membership in `Γ` is rationality; the block sum with `1` keeps it.
    have hγ' : γ' ∈ (gridSpace 0 true j j).Γ := by
      simp_all [γ', gridSpace_diag hj, mem_Gamma_iff_range, Space.reindex, Space.sum, ← map_inv,
        reindex_equiv (D.gridDiagEquiv j), -coe_units_inv, -RingHom.mem_range, fromBlocks_multiply]
    have h_mul : ι (γ * x) = γ' * ι x := by simp [ι, γ', ← map_mul]
    simp only [F, h_mul, mul_assoc, y.2.rat_mul _ hγ, φ.2.rat_mul _ hγ']
  have h_cont : Continuous F := y.2.continuous.mul (φ.2.continuous.comp (by fun_prop))
  have h_int (y : D.GridForm false j j) (φ : D.GridForm true j j) : diagonalPeriodForm ϑ hj g y φ =
      ∫ x, y.1 x * φ.1 (ι x * (g, 1)) ∂(D.gridSpace 0 false j j).quotMeasure := by
    simp [periodPairing, ι]
  have h_mul (x) : ι (x * (1, u)) = ι x * (1, U.block (D.gridDiagEquiv j) (u, 1)) := by
    refine Prod.ext ?_ ?_
    · simp [ι, Prod.mul_def]
      rfl
    · refine .trans ?_ ((U.block _).map_mul (x.2, (gridModulus ϑ).flipScalar Unit ^ j) (u, 1))
      simp
      rfl
  rw [h_int, h_int, ← (integral_comp_mul_right u h_rat h_cont).1]
  simp only [F, h_mul] -- before `Prod.mul_def` takes the product in `h_mul` apart
  simp [Prod.mul_def]

/-- Let `𝔟` be `D.gridLevelGen = D.piM ^ D.natB`. A form `φ` in `D.gridLevelForms 0`, that is of
level `𝔟` on `Ỹ^0_0`, is fixed under `formRep` by the block matrix
`U.block (D.gridDiagEquiv 0) (u, 1)`, written `diag(u, 1)`, for every `u` on `Y₀` in
`principalLevel` of `𝔟`. -/
lemma formRep_block_one_eq_self (D : Data P) (φ : D.gridLevelForms 0)
    {u : Gf D.E (D.GridIndex false 0 0)}
    (hu : u ∈ principalLevel (D.GridIndex false 0 0) D.gridLevelGen) :
    (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true)
      (U.block (D.gridDiagEquiv 0) (u, 1)) φ.val = φ.val := by
  have h_mem : U.block (D.gridDiagEquiv 0) (u, 1) ∈
      principalLevel (D.GridIndex true 0 0) D.gridLevelGen := by
    obtain ⟨hu_Kf, hu_entry⟩ := hu
    refine ⟨by simp_all [mem_stdLevel, reindex_equiv (D.gridDiagEquiv 0), Matrix.one_apply],
      (D.gridDiagEquiv 0).surjective.forall₂.2 ?_⟩
    -- Off the block of `u` the entries are those of the identity, so there the witness is `0`.
    rintro (i | i) (j | j) <;> simp_all [Matrix.one_apply]
    all_goals exact ⟨0, by simp⟩
  exact (φ.2 ⟨_, h_mem⟩).trans (one_smul ℂ φ.1)

/-- At the node `Y^0_0` of grid `Y`, the kernel `gridKernel false 0 0 true`, that of the conjugate
forms `GridForm false 0 0`, is the complex conjugate (`star`) of `gridKernel false 0 0 false`, the
kernel of the forms on `Y^0_0`. -/
lemma gridKernel_zero_true_eq_star (D : Data P) :
    D.gridKernel false 0 0 true = star (D.gridKernel false 0 0 false) :=
  (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).right

/-- The period with a form `φ` on `Ỹ^0_0`, as a functional of the forms `y` on `Y₀`, is a Petersson
product. The chosen places are the prime divisors of `π_M = D.piM`, and `J_M = D.chosenLevel` is the
group of integral points that reduce to `1` at them. The family `(D.levelPlaces ϑ).placeAt` adds the
places of the modulus `Q` of a twist `ϑ`, so its level `levelOf … ⊥` is the level `𝔪₀ = π_M Q`. The
space `gridLevelForms 0` consists of the forms on `Ỹ^0_0` of principal level `𝔟 = π_M ^ D.natB`. At
a real point `g` there is a linear map `periodRepr` from it to the forms on `Y₀` of level `J_M` such
that, for every `ϑ` and every form `y` on `Y₀` of level `𝔪₀`, the Petersson product of `y` and
`periodRepr φ` is the period at `g` of the conjugate of `y` and `φ`. -/
lemma exists_petersson_eq_diagonalPeriodForm (D : Data P)
    (g : GInf D.E (D.gridSigns true 0 0 0)) :
    ∃ periodRepr : D.gridLevelForms 0 →ₗ[ℂ]
        levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)) D.chosenLevel,
      ∀ (φ : D.gridLevelForms 0) (ϑ : D.MFoldTwist),
        ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
          (levelOf (D.levelPlaces ϑ).placeAt ⊥),
        (D.gridSpace 0 false 0 0).petersson y (periodRepr φ) =
          diagonalPeriodForm ϑ zero_le g (conjForm D.gridKernel_zero_true_eq_star y) φ := by
  -- `periodRepr φ` represents the functional `conjPeriod φ`, the conjugate of the period, on the
  -- finite-dimensional space of forms of level `J_M`. For `y` of level `𝔪₀`, translation by `J_M`
  -- changes neither side of the identity, so `y` may be replaced by its mean over `J_M`.
  let ρ := (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false)
  have he_cusp : IsCuspKernel 0 (D.gridKernel false 0 0 false) :=
    (isConjKernelPair_gridKernel ⟨D.m.zero_le, D.m.zero_le⟩ false).left
  have he_star : D.gridKernel false 0 0 true = star (D.gridKernel false 0 0 false) :=
    D.gridKernel_zero_true_eq_star
  have : IsSmoothRep ρ := ⟨fun y ↦ by
    obtain ⟨K, hK⟩ := y.2.exists_level
    filter_upwards [K.mem_nhds_one] with k hk using Subtype.ext (funext (hK k hk))⟩
  have : Module.Finite ℂ (levelSpace ρ D.chosenLevel) :=
    finite_levelSpace he_cusp ⟨D.chosenLevel, isOpen_levelOf⟩
  let conjPeriod := (diagonalPeriodForm 1 zero_le g ∘ₛₗ conjForm he_star).flip.compr₂ₛₗ
    (starLinearEquiv ℂ).toLinearMap
  have conjPeriod_apply (φ : D.GridForm true 0 0) (y) :
      conjPeriod φ y = star (diagonalPeriodForm 1 zero_le g (conjForm he_star y) φ) := rfl
  let periodRepr : D.gridLevelForms 0 →ₗ[ℂ] levelSpace ρ D.chosenLevel :=
    LinearMap.applyₗ 1 ∘ₗ LinearMap.adjoint.toLinearMap ∘ₛₗ
      conjPeriod.domRestrict₁₂ (D.gridLevelForms 0) (levelSpace ρ D.chosenLevel)
  -- `periodRepr φ` is the value at `1` of the adjoint of the functional `conjPeriod φ`.
  have h_repr (φ : D.gridLevelForms 0) (y : levelSpace ρ D.chosenLevel) :
      innerₛₗ ℂ (periodRepr φ).1 y = conjPeriod φ y := by
    simpa [-diagonalPeriodForm] using!
      ((conjPeriod φ).domRestrict (levelSpace ρ D.chosenLevel)).adjoint_inner_left y 1
  refine ⟨periodRepr, fun φ ϑ y hy ↦ star_injective ?_⟩
  have h_petersson (u : Gf D.E (D.GridIndex false 0 0)) (hu : u ∈ D.chosenLevel) :
      innerₛₗ ℂ (periodRepr φ).1 (ρ u y) =
        star ((D.gridSpace 0 false 0 0).petersson y (periodRepr φ)) := by
    have h_fix : ρ u (periodRepr φ).1 = (periodRepr φ).1 :=
      ((periodRepr φ).2 ⟨u, hu⟩).trans (one_smul ℂ (periodRepr φ).1)
    simpa [ρ, h_fix] using! inner_formRep u (periodRepr φ).1 y
  -- Translation by `J_M` does not change the period of the conjugate of `y` and `φ`.
  have h_period (u : Gf D.E (D.GridIndex false 0 0)) (hu : u ∈ D.chosenLevel) :
      conjPeriod φ (ρ u y) = star (diagonalPeriodForm ϑ zero_le g (conjForm he_star y) φ) := by
    lift u to stdLevel D.E (D.GridIndex false 0 0) using levelOf_le_stdLevel hu
    -- Take `v` supported on the places of `𝔟` and their conjugates, with `u * v` of level `𝔟`.
    -- Then `v` lies in `J_M` and is trivial at the places of `ϑ`, so it has level `𝔪₀` and fixes
    -- `y`, and `(u * v, 1)` fixes `φ`.
    obtain ⟨v, hv_supp, hv_red⟩ := exists_reductionGL_eq ((D.gridModulus 1).reductionGL u)⁻¹
    have huv : (u * v).1 ∈ principalLevel (D.GridIndex false 0 0) D.gridLevelGen :=
      (Modulus.mem_principalLevel_iff gridModulus_one_ideal (u * v)).2 (by simp [hv_red])
    have hv_chosen : v.1 ∈ D.chosenLevel := (D.chosenLevel.mul_mem_cancel_left hu).1
      (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen huv)
    have hv : v.1 ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥ := by
      refine D.chosenLevel_inf_trivialOn_le ϑ ⟨hv_chosen, ?_⟩
      -- At the primes of `ϑ` it is trivial: they are none of those on which it is supported.
      simp_all [places_twistModulus, IsChosen, mem_supportedOn.1 hv_supp,
        toAutChar_one_and_toTwist_one_and_Q_one,
        normQ_mem_and_notMem_of_mem_Q _ ϑ.1.1]
    calc conjPeriod φ (ρ u y)
      _ = star (diagonalPeriodForm ϑ zero_le g ((D.gridSpace 0 false 0 0).formRep
            (D.gridKernel false 0 0 true) (u * v).1 (conjForm he_star y)) φ) := by
        simp [conjPeriod_apply, ρ, periodPairing, ← mem_levelSpace_formRep_iff.1 hy v hv (_ * u.1)]
      _ = _ := by rw [← diagonalPeriodForm_formRep D ϑ (u * v).1 (conjForm he_star y),
        formRep_block_one_eq_self D φ huv]
  calc
    _ = innerₛₗ ℂ (periodRepr φ).1 (compactMean ρ D.chosenLevel y) :=
      (map_compactMean_of_const _ h_petersson).symm
    _ = conjPeriod φ (compactMean ρ D.chosenLevel y) := h_repr φ ⟨_, compactMean_mem_levelSpace y⟩
    _ = _ := map_compactMean_of_const _ h_period

/-- Put `m = D.m` and `𝔪 = gridModulus ϑ`. Let `S` be a tuple of matrices modulo `𝔪`, one for each
pair of nodes, and `F` a form at the end `(z, 0, m)` of the first column. Let the family `g` of
invertible matrices modulo `𝔪` be `1` at that end, and let `k` be an integral lift of `g (z, 0, b)`,
equal to `1` if `b = m`. Translate `S` by `g`, map `F` down the column to `(z, 0, b)` by `formMap`,
and translate the image on the right by `k`. The result is the image of `F` for `S` times
`edgeCharProd g`, the product over the edges from `p` to `q` of the column of their characters at
`det (g q) / det (g p)`. -/
lemma formRep_formMap_column_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    {z : Bool} {b : ℕ} (hb : b ≤ D.m)
    (hg_end : g (z, 0, D.m) = 1) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m)
    (k : stdLevel D.E (D.NodeIndex (z, 0, b))) (hk : g (z, 0, b) = (gridModulus ϑ).reductionGL k)
    (hk_end : b = D.m → k = 1) :
    (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.val
        ((GridPath.column hb).formMap (tupleAction g S) z F) =
      edgeCharProd g ((GridPath.column hb).edges z) • (GridPath.column hb).formMap S z F := by
  -- Downward induction on `b`: across the edge from `(0, b)` to `(0, b + 1)` the translation by
  -- `k` becomes one by a lift `u` of `g (z, 0, b + 1)`, at the price of the character of the edge.
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.formMap, GridPath.edges, edgeCharProd, hk_end rfl]
  | of_succ b hb ih =>
    let u : stdLevel D.E (D.NodeIndex (z, 0, b + 1)) :=
      if b + 1 = D.m then 1 else Rows.liftMod (g (z, 0, b + 1))
    have hu : g (z, 0, b + 1) = (gridModulus ϑ).reductionGL u := by grind [reductionGL_liftMod]
    have h_edge (x : D.GridForm z 0 (b + 1)) :
        (D.gridSpace 0 z 0 b).formRep (D.gridKernel z 0 b true) k.1
            (transposedMove (tupleAction g S (columnEdge z 0 b)) x) =
          edgeCharProd g {columnEdge z 0 b} • transposedMove (S (columnEdge z 0 b))
            ((D.gridSpace 0 z 0 (b + 1)).formRep (D.gridKernel z 0 (b + 1) true) u.1 x) := by
      simp only [tupleAction, hk, hu]
      -- The Weil representation moves the translations from the matrix to the two forms.
      refine ((D.isEdgeFamily_grid_succ_right (z := z) id zero_le hb).isArrow_modDatum.2
        |>.formRep_formLift_of_eq_smul (pairWeil_modDatum_single k u) _).trans ?_
      simp [gridChar_det, edgeCharProd, edgeChar, hk, hu, div_eq_mul_inv]
      rfl -- Both sides are the transposed lift that defines `transposedMove`.
    have he : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by
      intro h_mem
      obtain ⟨-, -, h_le, -⟩ := GridPath.eq_and_le_of_mem_edges h_mem
      simp at h_le
    simp only [GridPath.column_of_lt hb, GridPath.formMap, GridPath.edges, LinearMap.comp_apply]
    rw [h_edge, ih u hu (ite_eq_left ·), map_smul, smul_smul]
    simp [edgeCharProd, prod_insert he]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, that is `1`
at the ends `(z, 0, D.m)` of both first columns and is the block matrix `diag(g (false, 0, 0), 1)`
at `(true, 0, 0)`. Map a conjugate form `y'` on `Y_m` and a form `φ` on `Ỹ^m_0` down these columns
by the matrices `S`, and take the period at the real point `gInf`. Replacing the matrix from `p` to
`q` by `(g q)⁻¹ * S (p, q) * g p` multiplies this period by `edgeCharProd`, the product over the
edges of both columns of their characters at `det (g q) / det (g p)`. -/
lemma diagonalPeriodForm_tupleAction {D : Data P} {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg_end : ∀ z : Bool, g (z, 0, D.m) = 1)
    (hg_diag : g (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (g (false, 0, 0)))
    (gInf : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
    (φ : D.GridForm true 0 D.m) (S : EdgeTuple ϑ) :
    diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) false y')
        ((GridPath.column D.m.zero_le).formMap (tupleAction g S) true φ) =
      edgeCharProd g (TwoGridPath.first D.m).edges * diagonalPeriodForm ϑ zero_le gInf
        ((GridPath.column D.m.zero_le).formMap S false y')
        ((GridPath.column D.m.zero_le).formMap S true φ) := by
  -- A lift `u` of `g (false, 0, 0)` translates both forms, and the period does not see it.
  let u : stdLevel D.E (D.NodeIndex (false, 0, 0)) := Rows.liftMod (g (false, 0, 0))
  have hu : (gridModulus ϑ).reductionGL u = g (false, 0, 0) := reductionGL_liftMod _
  obtain ⟨h_block, h_red⟩ := map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv 0) u 1
  let u' : stdLevel D.E (D.NodeIndex (true, 0, 0)) :=
    ⟨U.block (D.gridDiagEquiv 0) (u.1, 1), h_block⟩
  have hu' : g (true, 0, 0) = (gridModulus ϑ).reductionGL u' := by
    refine hg_diag.trans (.trans ?_ h_red.symm)
    simp [← hu, Modulus.reductionGL]
  have hm : 0 ≠ D.m := by simp [m_eq_two_mul_varrho_add_two]
  let p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_char : edgeCharProd g (TwoGridPath.first D.m).edges =
      edgeCharProd g (p.edges false) * edgeCharProd g (p.edges true) :=
    prod_union (disjoint_edges_column _)
  have h_false : (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) u.1
        (p.formMap (tupleAction g S) false y') =
      edgeCharProd g (p.edges false) • p.formMap S false y' :=
    formRep_formMap_column_tupleAction _ (hg_end false) S y' u hu.symm (absurd · hm)
  have h_true : (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true) u'.1
        (p.formMap (tupleAction g S) true φ) =
      edgeCharProd g (p.edges true) • p.formMap S true φ :=
    formRep_formMap_column_tupleAction _ (hg_end true) S φ u' hu' (absurd · hm)
  -- `erw`: the index set of the node `(z, 0, 0)` is `D.GridIndex z 0 0` only by definition.
  erw [← diagonalPeriodForm_formRep D ϑ u.1, h_false, h_true]
  rw [h_char, LinearMap.map_smul₂, map_smul, smul_smul, smul_eq_mul]

end GridStart

/-!
## Path data on the first path

The product `Ψ¹` of the point data of the edges is symmetrized to the path datum `Ψ⁰`, the sum of
its translates.
-/

section GridFirstColumns

open Function Matrix Fintype Finset Exchange Rows Subgroup MulAction Equiv

variable {P : Parameters} {D : Data P}

/-- For a set `w` of pairs of nodes, `tuplesOn ϑ w` is the set of tuples of matrices modulo
`gridModulus ϑ`, one for each pair of nodes, that are zero outside `w`. A tuple on the union of
disjoint sets `w` and `w'` is glued by `Finset.piecewise` from a tuple on `w` and one on `w'`, so a
sum over tuples on the union is a double sum. -/
lemma sum_tuplesOn_union {ϑ : D.MFoldTwist} {w w' : Finset (GridNode × GridNode)}
    (hw : Disjoint w w') (F : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ (w ∪ w'), F S =
      ∑ S ∈ tuplesOn ϑ w, ∑ S' ∈ tuplesOn ϑ w', F (w.piecewise S S') := by
  rw [← sum_product']
  -- The inverse of gluing cuts a tuple into its parts on `w` and off `w`.
  refine sum_nbij' (fun S ↦ (w.piecewise S 0, w.piecewise 0 S)) (fun p ↦ w.piecewise p.1 p.2)
    (fun S hS ↦ by simp_all +contextual [mem_tuplesOn, Finset.piecewise])
    (fun p hp ↦ by simp_all +contextual [mem_tuplesOn, Finset.piecewise])
    (fun S _ ↦ by simp [piecewise_same]) (fun p hp ↦ ?_) fun S _ ↦ by simp [piecewise_same]
  simp only [mem_product, mem_tuplesOn] at hp
  ext e : 2 <;> by_cases he : e ∈ w <;> simp [he, hp, disjoint_left.1 hw]

/-- The edges of the column from `(0, m)` down to `(0, b)` in the grid `z` are those from `(0, i)`
to `(0, i + 1)` with `b ≤ i < m`. -/
lemma edges_column {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    (GridPath.column hb).edges z = (Ico b D.m).image (columnEdge z 0) := by
  induction hb using Nat.decreasingInduction with
  | self => simp [GridPath.column_self, GridPath.edges]
  | of_succ b hb ih =>
    simp [GridPath.column_of_lt hb, GridPath.edges, ih, ← insert_Ico_add_one_left_eq_Ico hb]

/-- An edge lies on the first path exactly when it is an edge of the first column of a grid. -/
lemma mem_edges_first {e : GridNode × GridNode} :
    e ∈ (TwoGridPath.first D.m).edges ↔ ∃ z : Bool, ∃ i < D.m, columnEdge z 0 i = e := by
  simp [TwoGridPath.edges, TwoGridPath.first, edges_column]

/-! ### The point data -/

/-- The point datum of the edge from `(0, b)` to `(0, b + 1)`, regarded modulo `𝔪`: the
indicator of the matrices that reduce to the standard inclusion modulo `𝔪₀` in the grid of the
`Y` and modulo `𝔟` in that of the `Ỹ`. -/
def edgePointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ)
    (y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing) :
    ℂ :=
  pointDatum (triangleModulus z ϑ).ResidueRing (y.map (reduceToTriangle ϑ z))

/-- The product of the point data `edgePointDatum` of the edges from `(0, b)` to `(0, m)` in the
grid `z`, at the matrices of `S`: the indicator that each of these matrices reduces to the standard
inclusion modulo `triangleModulus z ϑ`. -/
def columnPointDatum {ϑ : D.MFoldTwist} (z : Bool) (b : ℕ) (S : EdgeTuple ϑ) : ℂ :=
  ∏ i ∈ Ico b D.m, edgePointDatum z i (S (columnEdge z 0 i))

/-- The product `Ψ¹` of the point data of the edges of the first path. -/
def firstPointDatum {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) : ℂ :=
  columnPointDatum false 0 S * columnPointDatum true 0 S

/-- The product of the point data from `(0, b)` to `(0, m)` depends only on the matrices of the
edges between these two nodes. -/
lemma columnPointDatum_congr {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} {S S' : EdgeTuple ϑ}
    (hS : ∀ i ∈ Ico b D.m, S (columnEdge z 0 i) = S' (columnEdge z 0 i)) :
    columnPointDatum z b S = columnPointDatum z b S' :=
  prod_congr rfl fun i hi ↦ by rw [hS i hi]

/-- A value of `Ψ¹` is `0` or `1`, so it is a sum of at most one root of unity. -/
lemma isSumOfRootsOfUnity_firstPointDatum {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) :
    IsSumOfRootsOfUnity 1 (firstPointDatum S) := by
  by_cases hS : firstPointDatum S = 0
  · simpa only [hS] using IsSumOfRootsOfUnity.zero
  have h_one (z : Bool) (hz : columnPointDatum z 0 S ≠ 0) : columnPointDatum z 0 S = 1 :=
    prod_eq_one fun i hi ↦ by grind [edgePointDatum, prod_ne_zero_iff.1 hz i hi]
  rw [firstPointDatum, h_one _ (left_ne_zero_of_mul hS), h_one _ (right_ne_zero_of_mul hS), mul_one]
  exact .of_isOfFinOrder .one

/-- Let `y` be a matrix modulo `𝔪 = gridModulus ϑ` from the space `Y_b` at the node `(false, 0, b)`
to `Y_(b+1)`. If `edgePointDatum false b y` is nonzero, that is, `y` reduces to the standard
inclusion modulo `𝔪₀ = triangleModulus false ϑ`, then `y` has a left inverse modulo `𝔪`, because
`𝔪₀` and `𝔪` have the same primes. -/
lemma hasLeftInv_of_edgePointDatum_ne_zero {ϑ : D.MFoldTwist} {b : ℕ}
    {y : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing} (hy : edgePointDatum false b y ≠ 0) : HasLeftInv y := by
  -- The transposed inclusion times `y` reduces to `1`, so it is invertible. (`erw`: the index
  -- set at `(0, b + 1)` is the sum of that at `(0, b)` and a finite set only by definition.)
  let J : Matrix (D.NodeIndex (false, 0, b + 1)) (D.NodeIndex (false, 0, b))
      (gridModulus ϑ).ResidueRing := inclMatrix _ .inl
  have h_red : y.map (reduceToTriangle ϑ false) = inclMatrix _ .inl := Pi.support_single_subset hy
  have h_unit : IsUnit (Jᵀ * y) := isUnit_of_mapMatrix (reduceToTriangle ϑ false) <| by
    simp only [J, RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map]
    erw [h_red, map_inclMatrix, inclMatrix_transpose_mul_self .inl]
    exact isUnit_one
  exact ⟨_ * Jᵀ, (Matrix.mul_assoc ..).trans h_unit.val_inv_mul⟩

/-! ### The period -/

/-- Both `pointTransposedLift` and `transposedMove y` are transposed theta lifts from forms at
`(0, b + 1)` to forms at `(0, b)` of the grid `z`. The datum of the first is the indicator of the
inclusion matrix modulo `triangleModulus z ϑ`, scaled by the order `triangleGLCard z ϑ b`; that of
the second is the indicator of the single matrix `y` modulo `𝔪`. The first is `triangleGLCard z ϑ b`
times the sum of the second over `y`, weighted by the point datum `edgePointDatum` of the edge. -/
lemma pointTransposedLift_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} :
    pointTransposedLift ϑ z b = (triangleGLCard z ϑ b : ℂ) •
      ∑ y : Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing,
        edgePointDatum z b y • transposedMove (ϑ := ϑ) y := by
  -- Pull the datum back along the reduction from `𝔪`, then expand it in indicator functions;
  -- `rfl` identifies the pullback with `edgePointDatum` and each summand with `transposedMove`.
  erw [pointTransposedLift, modTransposedLift, ← modDatum_factor, modDatum_eq_sum]
  simp only [map_sum, map_smul]
  rfl

/-- Let `b ≤ m = D.m` and take the first column of the grid `z` from `(0, m)` down to `(0, b)`. With
`π_M = D.piM`, `𝔟 = π_M ^ D.natB` and `Q` the product of the places of `ϑ`, the modulus
`triangleModulus z ϑ` is `π_M Q` for `false` and `𝔟` for `true`, and `triangleGLCard z ϑ i` is the
order of `GL` of the node `(0, i)` modulo it. The composite `transposedChain ϑ z b` of the
transposed theta lifts `pointTransposedLift` along the column is the product of these orders,
`b ≤ i < m`, times a sum over the tuples `S` of matrices modulo `𝔪 = 𝔟Q` on its edges: the composite
`formMap` of the transposed lifts whose data are the single matrices of `S`, weighted by the
indicator `columnPointDatum z b S` that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`. -/
lemma transposedChain_eq_sum {ϑ : D.MFoldTwist} {z : Bool} {b : ℕ} (hb : b ≤ D.m) :
    transposedChain ϑ z b = (∏ i ∈ Ico b D.m, (triangleGLCard z ϑ i : ℂ)) •
      ∑ S ∈ tuplesOn ϑ ((GridPath.column hb).edges z),
        columnPointDatum z b S • (GridPath.column hb).formMap S z := by
  induction hb using Nat.decreasingInduction with
  | self => simp [transposedChain_self, GridPath.column_self, GridPath.edges, GridPath.formMap,
      tuplesOn_empty, columnPointDatum]
  | of_succ b hb ih =>
    -- The factors and the maps of the later edges do not see the matrix `y` of the new edge.
    let M := Matrix (D.NodeIndex (z, 0, b + 1)) (D.NodeIndex (z, 0, b)) (gridModulus ϑ).ResidueRing
    have h_new : columnEdge z 0 b ∉ (GridPath.column hb).edges z := by simp [edges_column]
    have h_datum (S : EdgeTuple ϑ) (y : M) :
        columnPointDatum z b (update S (columnEdge z 0 b) y) =
          edgePointDatum z b y * columnPointDatum z (b + 1) S := by
      rw [columnPointDatum, prod_eq_prod_Ico_succ_bot hb, update_self]
      exact congrArg _ (columnPointDatum_congr (by grind))
    have h_map (S : EdgeTuple ϑ) (y : M) :
        (GridPath.column hb).formMap (update S (columnEdge z 0 b) y) z =
          (GridPath.column hb).formMap S z := GridPath.formMap_congr _ (by grind)
    rw [transposedChain_of_lt ϑ hb, ih, pointTransposedLift_eq_sum, GridPath.column_of_lt hb,
      GridPath.edges,
      sum_tuplesOn_insert h_new, sum_comm, prod_eq_prod_Ico_succ_bot hb]
    ext φ : 1
    simp [GridPath.formMap, h_datum, h_map, smul_sum, smul_smul, mul_assoc, mul_left_comm]

/-- In the grid of the `Ỹ` the iterated transposed lifts `transposedChain` along the first column do
not depend on the twist. -/
lemma transposedChain_one_true_eq_transposedChain {b : ℕ} (ϑ : D.MFoldTwist) (hb : b ≤ D.m) :
    D.transposedChain 1 true b = transposedChain ϑ true b := by
  induction hb using Nat.decreasingInduction with
  | self => rw [transposedChain_self, transposedChain_self]
  | of_succ b hb ih => rw [transposedChain_of_lt 1 hb, transposedChain_of_lt ϑ hb, ih,
      show D.pointTransposedLift 1 true b = pointTransposedLift ϑ true b from rfl]

/-- Let `ϑ` be an m-fold twist (`MFoldTwist`), `y'` a conjugate form on `Y_m` and `φ` a form on
`Ỹ^m_0`. Move them to `Y₀` and `Ỹ^0_0` by `transposedChain`, the composites of transposed theta
lifts down the first columns of the two grids `Y` (`false`) and `Ỹ` (`true`). The pairing of the
images by a bilinear form `B` equals a product times a sum. The product runs over `i < D.m` and both
grids `z` of `triangleGLCard z ϑ i`, the order of `GL` at the node `(z, 0, i)` modulo
`triangleModulus z ϑ`. The sum runs over the tuples `S ∈ tuplesOn ϑ` of matrices on the edges of the
first path `TwoGridPath.first D.m`, which goes down both first columns. Its term is
`firstPointDatum S`, the indicator that each matrix reduces to the standard inclusion modulo
`triangleModulus z ϑ`, times `B` of the two forms mapped down the columns by `S` (`formMap`). -/
lemma pairing_transposedChain_eq_sum {ϑ : D.MFoldTwist}
    (B : D.GridForm false 0 0 →ₗ[ℂ] D.GridForm true 0 0 →ₗ[ℂ] ℂ)
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    B (transposedChain ϑ false 0 y') (D.transposedChain 1 true 0 φ) =
      (∏ i ∈ range D.m, (triangleGLCard false ϑ i : ℂ) * triangleGLCard true ϑ i) *
        ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPointDatum S *
          B ((GridPath.column D.m.zero_le).formMap S false y')
            ((GridPath.column D.m.zero_le).formMap S true φ) := by
  set p : GridPath 0 D.m 0 0 := .column D.m.zero_le
  have h_disjoint : Disjoint (p.edges false) (p.edges true) := disjoint_edges_column _
  have h_glue_true (S S' : EdgeTuple ϑ) :
      ∀ e ∈ p.edges true, (p.edges false).piecewise S S' e = S' e :=
    fun e he ↦ piecewise_eq_of_notMem _ _ _ (disjoint_right.1 h_disjoint he)
  have h_mem (z : Bool) : ∀ i ∈ Ico 0 D.m, columnEdge z 0 i ∈ p.edges z := by
    simp +contextual [p, edges_column]
  -- Of a tuple glued from `S` and `S'` the column of the `Y` sees `S`, that of the `Ỹ` sees `S'`.
  have h_datum (S S' : EdgeTuple ϑ) : firstPointDatum ((p.edges false).piecewise S S') =
      columnPointDatum false 0 S * columnPointDatum true 0 S' := by
    rw [firstPointDatum, columnPointDatum_congr fun i hi ↦ h_glue_true S S' _ (h_mem true i hi),
      columnPointDatum_congr fun i hi ↦ piecewise_eq_of_mem _ _ _ (h_mem false i hi)]
  have h_formMap_false (S S' : EdgeTuple ϑ) :
      p.formMap ((p.edges false).piecewise S S') false = p.formMap S false :=
    p.formMap_congr fun e ↦ piecewise_eq_of_mem _ S S'
  have h_sum : ∑ S ∈ tuplesOn ϑ (p.edges false ∪ p.edges true),
        firstPointDatum S * B (p.formMap S false y') (p.formMap S true φ) =
      B ((∑ S ∈ tuplesOn ϑ (p.edges false), columnPointDatum false 0 S • p.formMap S false) y')
        ((∑ S ∈ tuplesOn ϑ (p.edges true), columnPointDatum true 0 S • p.formMap S true) φ) := by
    rw [sum_tuplesOn_union h_disjoint, sum_comm]
    simp [h_datum, h_formMap_false, p.formMap_congr (h_glue_true _ _), mul_sum, mul_assoc,
      mul_left_comm]
  rw [show (TwoGridPath.first D.m).edges = p.edges false ∪ p.edges true from rfl, h_sum,
    transposedChain_one_true_eq_transposedChain ϑ zero_le, transposedChain_eq_sum zero_le,
      transposedChain_eq_sum zero_le,
      range_eq_Ico]
  simp only [prod_mul_distrib, LinearMap.smul_apply, map_smul, smul_eq_mul, p, mul_assoc,
    mul_left_comm]

/-! ### Invariance -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `k` be an invertible matrix modulo `gridModulus ϑ = 𝔟Q` in the level `nodeLevel` at a node
`(z, 0, i)` of the first column: the trivial subgroup for `z = false`, the kernel of reduction
modulo `𝔟` for `z = true`. Then `k` reduces to `1` under `reduceToTriangle ϑ z`, the reduction
modulo `π_M Q` for `z = false` and modulo `𝔟` for `z = true`, and for any `b` the character
`edgeChar` of the edge from `(z, 0, b)` to `(z, 0, b + 1)` is `1` at the determinant of `k`. -/
lemma map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel {ϑ : D.MFoldTwist} {z : Bool} {b i : ℕ}
    {k : GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing}
    (hk : k ∈ nodeLevel ϑ (z, 0, i)) :
    k.map (reduceToTriangle ϑ z) = 1 ∧ edgeChar ϑ (columnEdge z 0 b) k.val.det = 1 := by
  cases z
  · -- For `z = false` the level is trivial.
    simp [show k = 1 by simpa [nodeLevel] using hk]
  -- For `z = true` the character is untwisted, so it may be read at the modulus of the trivial
  -- twist, where `k` is `1`.
  replace hk : k.map (reduceToTriangle ϑ true) = 1 := by simpa [nodeLevel] using hk
  obtain ⟨k₀, rfl⟩ := reductionGL_surjective k
  have hk₀ : (D.gridModulus 1).reductionGL k₀ = 1 :=
    (Units.ext Modulus.factor_reductionGL).symm.trans hk
  -- Both sides are the value at `k₀` of the adelic character `gridChar`, in which the twist
  -- does not enter.
  have h_char : edgeChar ϑ (columnEdge true 0 b) ((gridModulus ϑ).reductionGL k₀).1.det =
      (D.gridModulus 1).charOfTamePart (gridTamePart 1 false b)
        ((D.gridModulus 1).reductionGL k₀).1.det :=
    (gridChar_det (ϑ := ϑ) false b Unit 1 k₀).symm.trans (gridChar_det (ϑ := 1) false b Unit 1 k₀)
  exact ⟨hk, by simp [h_char, hk₀]⟩

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ`, one at each node, whose
members on the first path (the nodes `(z, 0, i)`, `i ≤ D.m`) lie in `nodeLevel`: they are `1` for
`z = false` and `1` modulo `D.piM ^ D.natB` for `z = true`. Then `g` fixes `Ψ¹ = firstPointDatum`,
the indicator that each matrix of the path reduces to the standard inclusion, under the action on
functions of tuples: the matrix from `p` to `q` becomes `(g q)⁻¹ * S (p, q) * g p`, and the value
is multiplied by the product of the characters of the edges at `det (g q) / det (g p)`. -/
lemma firstPointDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ}
    (hg : ∀ z : Bool, ∀ i ≤ D.m, g (z, 0, i) ∈ nodeLevel ϑ (z, 0, i)) (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPointDatum (tupleAction g S) =
      firstPointDatum S := by
  have h_char : edgeCharProd g (TwoGridPath.first D.m).edges = 1 := prod_eq_one fun e he ↦ by
    obtain ⟨z, i, hi, rfl⟩ := mem_edges_first.1 he
    simp [(map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z i hi.le)).2,
      (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (hg z (i + 1) hi)).2]
  have h_red (z : Bool) (j : ℕ) (hj : j ≤ D.m) : (g (z, 0, j)).map (reduceToTriangle ϑ z) = 1 :=
    (map_eq_one_and_edgeChar_eq_one_of_mem_nodeLevel (b := 0) (hg z j hj)).1
  have h_column (z : Bool) : columnPointDatum z 0 (tupleAction g S) = columnPointDatum z 0 S := by
    refine prod_congr rfl fun i hi ↦ ?_
    replace hi : i < D.m := (mem_Ico.1 hi).2
    -- `-coe_units_inv` keeps the inverse a unit, so that the map passes through it.
    simp [edgePointDatum, tupleAction, Matrix.map_mul, -coe_units_inv,
      ← GeneralLinearGroup.val_map_apply, h_red z i hi.le, h_red z (i + 1) hi]
  simp [h_char, firstPointDatum, h_column]

/-- The cosets of the level `nodeLevel` at a node form a finite type. -/
instance fintypeQuotientNodeLevel {ϑ : D.MFoldTwist} (z : Bool) (a b : ℕ) :
    Fintype (GL (D.GridIndex z a b) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (z, a, b)) :=
  .ofFinite _

/-- A coset of the level `nodeLevel` for each of the spaces `Y_i` and `Ỹ^i_0` with `i < m`: of the
level `𝔪` at `Y_i` and of the level `𝔟` at `Ỹ^i_0`. -/
abbrev LevelCosets (ϑ : D.MFoldTwist) : Type :=
  ∀ p : Bool × Fin D.m,
    GL (D.NodeIndex (p.1, 0, p.2)) (gridModulus ϑ).ResidueRing ⧸ nodeLevel ϑ (p.1, 0, p.2)

/-- Representatives of the cosets `x`, extended by `1` to the other spaces. -/
def LevelCosets.out {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ
  | (z, 0, i) => if h : i < D.m then (x (z, ⟨i, h⟩)).out else 1
  | _ => 1

/-- The family by which the cosets `x` translate: the representatives, except that `Ỹ^0_0`
moves with `Y^0_0`. -/
def LevelCosets.family {ϑ : D.MFoldTwist} (x : LevelCosets ϑ) : NodeFamily ϑ :=
  update x.out (true, 0, 0) (blockInlGL (D.gridDiagEquiv 0) (x.out (false, 0, 0)))

/-- The sum `Ψ⁰` of the translates of `Ψ¹` over the coset families, each weighted by the
characters of the edges. The coset at `Ỹ^0_0` does not act, so each translate is counted a constant
number of times. -/
def firstPathDatum (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) : ℂ :=
  ∑ x : LevelCosets ϑ, edgeCharProd x.family (TwoGridPath.first D.m).edges *
    firstPointDatum (tupleAction x.family S)

/-- Let `g` be an admissible family of invertible matrices modulo `gridModulus ϑ`: it is `1` at
`(false, 0, D.m)`, is `1` modulo `D.piM ^ D.natB` at `(true, 0, D.m)`, and at `(true, a, a)` is the
block sum of `g (false, a, a)` with `1`. Then `g` fixes `Ψ⁰ = firstPathDatum ϑ` under translation
of the matrices (`tupleAction`) followed by multiplication by the product `edgeCharProd` of the
characters of the edges, because `Ψ⁰` is the sum of the translates of the indicator
`firstPointDatum` over cosets of the levels `nodeLevel`, and `g` permutes these cosets. -/
lemma firstPathDatum_invariant {ϑ : D.MFoldTwist} {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g)
    (S : EdgeTuple ϑ) :
    edgeCharProd g (TwoGridPath.first D.m).edges * firstPathDatum ϑ (tupleAction g S) =
      firstPathDatum ϑ S := by
  obtain ⟨hg_end, hg_diag⟩ : (∀ z : Bool, g (z, 0, D.m) ∈ nodeLevel ϑ (z, 0, D.m)) ∧
      ∀ a : ℕ, g (true, a, a) = blockInlGL (D.gridDiagEquiv a) (g (false, a, a)) := hg
  let σ : LevelCosets ϑ ≃ LevelCosets ϑ := piCongrRight fun p ↦ toPerm (g (p.1, 0, p.2))
  -- Reindex the translates by `σ`: the family of `σ x` and `g` times that of `x` differ by a
  -- family in the levels, which fixes `Ψ¹`.
  rw [firstPathDatum, firstPathDatum, mul_sum,
    ← σ.sum_comp fun y ↦ _ * firstPointDatum (tupleAction y.family S)]
  refine sum_congr rfl fun x _ ↦ ?_
  have h_coset (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).out (z, 0, i))⁻¹ * (g (z, 0, i) * x.out (z, 0, i)) ∈ nodeLevel ϑ (z, 0, i) := by
    obtain rfl | hi := hi.eq_or_lt
    · simp [LevelCosets.out, hg_end]
    · simp [LevelCosets.out, ← QuotientGroup.eq, σ, ← Quotient.mk_smul_out, hi]
  -- The level at `Y^0_0` is trivial, so the component at `Ỹ^0_0` is `1`.
  have h_zero : ((σ x).out (false, 0, 0))⁻¹ * (g (false, 0, 0) * x.out (false, 0, 0)) = 1 :=
    mem_bot.1 (h_coset false 0 D.m.zero_le)
  have h_level (z : Bool) (i : ℕ) (hi : i ≤ D.m) :
      ((σ x).family⁻¹ * (g * x.family)) (z, 0, i) ∈ nodeLevel ϑ (z, 0, i) := by
    by_cases h_corner : ((z, 0, i) : GridNode) = (true, 0, 0)
    · cases h_corner
      simp [LevelCosets.family, hg_diag, ← map_inv, ← map_mul, h_zero, Prod.mk_one_one]
    · simp [LevelCosets.family, h_coset z i hi, h_corner]
  rw [← firstPointDatum_invariant h_level (tupleAction (σ x).family S)]
  simp only [← mul_assoc, ← edgeCharProd_mul, ← tupleAction_mul, mul_inv_cancel, one_mul]

/-- The number of coset families `LevelCosets ϑ` is at most `edgeMatrixCountBound ϑ ^ (2 * D.m)`.
`edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` of an edge between
nodes of index at most `D.m`. -/
lemma card_levelCosets_le {ϑ : D.MFoldTwist} :
    card (LevelCosets ϑ) ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) := by
  rw [Fintype.card_pi]
  refine (prod_le_pow_card univ _ (edgeMatrixCountBound ϑ) fun ⟨z, i⟩ _ ↦ ?_).trans_eq (by simp)
  calc _ ≤ card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_surjective _ QuotientGroup.mk_surjective
    _ ≤ card (Matrix (D.NodeIndex (z, 0, i)) (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing) :=
        card_le_of_injective _ Units.val_injective
    _ ≤ edgeMatrixCountBound ϑ := card_matrix_le_edgeMatrixCountBound (by simp) (by simp)

/-- Put `m = D.m`. The function `Ψ⁰ = firstPathDatum ϑ`, the weighted sum of the translates of the
indicator `firstPointDatum`, is a path datum on the first path, the edges from `(z, 0, i)` to
`(z, 0, i + 1)` with `i < m`. Its values are sums of at most `N ^ (2 m)` roots of unity, where
`N = edgeMatrixCountBound ϑ` bounds the number of matrices modulo `gridModulus ϑ` between two nodes
with indices at most `m`. -/
lemma isPathDatum_firstPathDatum (ϑ : D.MFoldTwist) :
    IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges
      (firstPathDatum ϑ) where
  dependsOn S S' hS := by
    have h_column (x : LevelCosets ϑ) (z : Bool) : columnPointDatum z 0 (tupleAction x.family S) =
        columnPointDatum z 0 (tupleAction x.family S') :=
      columnPointDatum_congr fun i hi ↦ by
        rw [tupleAction, tupleAction, hS _ (mem_edges_first.2 ⟨z, i, (mem_Ico.1 hi).2, rfl⟩)]
    simp only [firstPathDatum, firstPointDatum, h_column]
  invariant _ := firstPathDatum_invariant
  hasLeftInv S hS e he h_vertical := by
    -- Some translate of `Ψ¹` is nonzero at `S`, and translation keeps split injectivity.
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨z, i, hi, rfl⟩ := mem_edges_first.1 he
    obtain rfl : z = false := by simpa [IsVerticalEdge] using h_vertical
    have h_false : columnPointDatum false 0 (tupleAction x.family S) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hx)
    obtain ⟨L, hL⟩ : HasLeftInv (tupleAction x.family S (columnEdge false 0 i)) :=
      hasLeftInv_of_edgePointDatum_ne_zero (prod_ne_zero_iff.1 h_false i (by simpa))
    refine ⟨(x.family (false, 0, i)).1 * L * (x.family (false, 0, i + 1))⁻¹.1, ?_⟩
    -- Conjugate the equation of the left inverse `L` by the matrix at `(0, i)`.
    simpa [tupleAction, Matrix.mul_assoc] using congrArg
      (fun M ↦ (x.family (false, 0, i)).1 * M * (x.family (false, 0, i))⁻¹.1) hL
  isSumOfRootsOfUnity S := by
    have h_sum : IsSumOfRootsOfUnity (card (LevelCosets ϑ) * 1) (firstPathDatum ϑ S) := .sum fun x ↦
      (isSumOfRootsOfUnity_firstPointDatum _).mul_left (isOfFinOrder_edgeCharProd _ _)
    exact h_sum.mono (by simpa using card_levelCosets_le)

/-- For a tuple `S` of matrices let `periodAt S` be the period, for the twist `ϑ` and at the real
point `gInf`, of the images under `formMap S` down the first columns of a conjugate form `y'` on
`Y_m` and a form `φ` on `Ỹ^m_0`. The sum of `periodAt` over the tuples on the first path weighted by
`Ψ⁰` is the cardinality of `LevelCosets ϑ` times the sum weighted by `Ψ¹`, because every translate
of `Ψ¹` gives the same sum. -/
lemma sum_firstPathDatum_mul {ϑ : D.MFoldTwist} (gInf : GInf D.E (D.gridSigns true 0 0 0))
    (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m) :
    let periodAt (S : EdgeTuple ϑ) : ℂ := diagonalPeriodForm ϑ zero_le gInf
      ((GridPath.column D.m.zero_le).formMap S false y')
      ((GridPath.column D.m.zero_le).formMap S true φ)
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPathDatum ϑ S * periodAt S =
      card (LevelCosets ϑ) * ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges,
        firstPointDatum S * periodAt S := by
  intro periodAt
  set pathEdges : Finset (GridNode × GridNode) := (TwoGridPath.first D.m).edges
  have h_end (x : LevelCosets ϑ) (z : Bool) : x.family (z, 0, D.m) = 1 := by
    simp [LevelCosets.family, LevelCosets.out, m_eq_two_mul_varrho_add_two]
  have h_diag (x : LevelCosets ϑ) :
      x.family (true, 0, 0) = blockInlGL (D.gridDiagEquiv 0) (x.family (false, 0, 0)) := by
    simp [LevelCosets.family]
  have h_period (x : LevelCosets ϑ) (S : EdgeTuple ϑ) :
      periodAt (tupleAction x.family S) = edgeCharProd x.family pathEdges * periodAt S :=
    diagonalPeriodForm_tupleAction (h_end x) (h_diag x) gInf y' φ S
  have h_translate (x : LevelCosets ϑ) : ∑ S ∈ tuplesOn ϑ pathEdges,
      edgeCharProd x.family pathEdges * firstPointDatum (tupleAction x.family S) * periodAt S =
        ∑ S ∈ tuplesOn ϑ pathEdges, firstPointDatum S * periodAt S := by
    rw [← sum_tuplesOn_tupleAction x.family fun S ↦ firstPointDatum S * periodAt S]
    simp only [h_period, mul_assoc, mul_left_comm]
  simp only [firstPathDatum, sum_mul]
  rw [sum_comm, sum_eq_card_nsmul fun x _ ↦ h_translate x, card_univ, nsmul_eq_mul]

/-- The number of coset families `LevelCosets` is the product of the indices `levelIndex` of the
levels of the nodes `(0, i)` in the grid of the `Y` and of the orders `triangleGLCard` in that of
the `Ỹ`, over `i < m`. -/
lemma card_levelCosets_eq (ϑ : D.MFoldTwist) : (card (LevelCosets ϑ) : ℂ) =
    ∏ i ∈ range D.m, levelIndex ϑ false 0 i * triangleGLCard true ϑ i := by
  have h_index (z : Bool) (i : ℕ) : (card (GL (D.NodeIndex (z, 0, i)) (gridModulus ϑ).ResidueRing ⧸
      nodeLevel ϑ (z, 0, i)) : ℂ) = levelIndex ϑ z 0 i := by
    rw [levelIndex, index_eq_card, Nat.card_eq_fintype_card]
  have h_true (i : ℕ) : levelIndex ϑ true 0 i = triangleGLCard true ϑ i :=
    levelIndex_eq_card_GL_untwisted (Or.inl rfl)
  rw [Fintype.card_pi, Nat.cast_prod, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  simp only [h_index, h_true, prod_range, prod_mul_distrib]

/-- Let `y'` be a conjugate form on `Y_m`, `φ` a form on `Ỹ^m_0`, and `g` a real point of the
unitary group of `Ỹ^0_0`. Move `y'` and `φ` down the first columns by the composites
`transposedChain` of transposed theta lifts, `y'` at the twist `ϑ` and `φ` at the trivial twist `1`.
The period at `g` of the images is a constant, independent of `ϑ`, times `gridPeriod` of
`Ψ⁰ = firstPathDatum` at `(ϑ, y', φ)`: the sum over the tuples `S` on the first path of `Ψ⁰ ϑ S`
times the period at `g` of the images of `y'` and `φ` under the matrices of `S`. -/
lemma exists_diagonalPeriodForm_transposedChain_eq :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (g : GInf D.E (D.gridSigns true 0 0 0))
      (y' : D.GridForm false 0 D.m) (φ : D.GridForm true 0 D.m),
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
          (D.transposedChain 1 true 0 φ) =
        C * gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) := by
  choose κ hκ using (D.exists_triangleGLCard_eq_mul_levelIndex :
    ∀ j : ℕ, ∃ C : ℂ, ∀ ϑ : D.MFoldTwist, D.triangleGLCard false ϑ j = C * levelIndex ϑ false 0 j)
  refine ⟨∏ i ∈ range D.m, κ i, fun ϑ g y' φ ↦ ?_⟩
  have h_period : gridPeriod (.first D.m) firstPathDatum g (ϑ, y', φ) =
      card (LevelCosets ϑ) * ∑ S ∈ tuplesOn ϑ (TwoGridPath.first D.m).edges, firstPointDatum S *
        diagonalPeriodForm ϑ zero_le g ((GridPath.column D.m.zero_le).formMap S false y')
          ((GridPath.column D.m.zero_le).formMap S true φ) :=
    sum_firstPathDatum_mul g y' φ
  -- The period of `Ψ⁰` is the number of coset families times that of `Ψ¹`. This number is the
  -- product of the indices of the levels, and the orders for the `Y` are `κ i` times the indices.
  rw [h_period, card_levelCosets_eq, pairing_transposedChain_eq_sum]
  simp only [hκ, prod_mul_distrib, mul_assoc]

/-- Put `m = D.m`; the first path `TwoGridPath.first m` consists of the edges from `(z, 0, i)` to
`(z, 0, i + 1)` with `i < m`. There are a constant `C` and, for each `m`-fold twist `ϑ`, a path
datum `Ψ ϑ` on the first path. They satisfy the following for a conjugate form `y'` on `Y^0_m`, a
form `φ` on `Ỹ^m_0` (`GridForm true 0 m`) and a point `g` of the archimedean unitary group `GInf` of
`Ỹ^0_0`. Move `y'` and `φ` down the first columns by the composites `transposedChain` of transposed
theta lifts, `y'` at `ϑ` and `φ` at the trivial twist `1`. The period `diagonalPeriodForm` at `g` of
the images is `C` times `gridPeriod`: the sum over the tuples `S` on the first path of `Ψ ϑ S` times
the period at `g` of the images of `y'` and `φ` under the matrices of `S`. -/
lemma exists_isPathDatum_diagonalPeriodForm_eq :
    ∃ (C : ℂ) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ), ∀ ϑ : D.MFoldTwist,
      IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ) ∧
      ∀ (g : GInf D.E (D.gridSigns true 0 0 0)) (y' : D.GridForm false 0 D.m)
        (φ : D.GridForm true 0 D.m),
        diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
            (D.transposedChain 1 true 0 φ) =
          C * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨C, hC⟩ := exists_diagonalPeriodForm_transposedChain_eq (D := D)
  exact ⟨C, firstPathDatum, fun ϑ ↦ ⟨isPathDatum_firstPathDatum ϑ, hC ϑ⟩⟩

end GridFirstColumns

end New.Data

end

end GrhPort5

-- New.Determinant.AuxiliaryForms.FirstPath
section GrhPort6

/-!
# The maps `Θ^♭` and `res^♭`, and the first path

The first path consists of the spaces `Ỹ^m_0, …, Ỹ^0_0` and `Y₀, …, Y_m`, which are hermitian spaces
over the CM field `D.E`. These are the nodes `(z, 0, i)`, the first columns of the two grids:
`(false, 0, i)` is `Y_i` and `(true, 0, i)` is `Ỹ^i_0`. The iterated transposed lifts
`New.Data.transposedChain` along such a column are the transposes of the chain of theta lifts
`New.Exchange.weightedChain`. In the grid of the `Ỹ` the composite of all `m` of them is
`Θ^♭ = D.transposedChain 1 true 0`. The letter `ϑ` stands for an `m`-fold twist (`D.MFoldTwist`): a
tame character whose powers up to the `m`-th are non-trivial at each place of its modulus `Q`.

Notions from other files:
* `New.Data.GridForm` and `New.Data.TriangleForm`: in the grid of the `Y` (the Boolean `false`) the
  conjugate forms and the forms at a node; in the grid of the `Ỹ` (the Boolean `true`) the forms and
  the conjugate forms.
* `New.Data.triangleModulus`: the modulus of the point data along the first column of a grid. It is
  `𝔪₀ = π_M Q` for the `Y` and `𝔟 = π_M ^ b` for the `Ỹ`, with `π_M = D.piM`.
* `New.Data.triangleGLCard`: the index `n_𝔪₀(Y_i)` or `n_𝔟(Ỹ^i_0)` of the level of that modulus.
  Each lift and each transposed lift along the column is multiplied by the index of its smaller
  space; for the `Ỹ` these factors are constants.
* `New.Data.principalForms`: the forms of the level `J_M = D.chosenLevel`, here on `Y₀`.
* `New.Data.lowerChainUpTo`: the chain of twisted lifts from `Y₀` to `Y_j`; for `j = m` it is `Θ_ϑ`.

## Main definitions and results

* `New.Data.eq_zero_of_weightedChain_triangleLift_eq_zero`,
  `New.Data.gridLevelForms_eq_map_transposedChain`: the chain of the `Ỹ` is injective on level `𝔟`,
  and its transpose `Θ^♭` is onto that level.
* `New.Data.IsFlatRestriction`: the map `res^♭`, given by its pairings;
  `New.Data.exists_isFlatRestriction_range_eq_top`: at a suitable real point it is onto.
* `New.Data.exists_isPathDatum_integral_eq`: the pairing with the lifts of a restriction is a
  constant multiple of a period of path data on the first path.

## Relation to the literature

See `New.Determinant.AuxiliaryForms.DeepLevelVanishing` for related work.
-/

namespace New.Data

/-! ## Transposes of the chains of lifts, and surjectivity of `Θ^♭` -/

section DescentOnto

open Space Submodule MeasureTheory Modulus

variable {P : Parameters} (D : Data P)

/-- Grid `z` is the grid of the `Y` for `z = false` and that of the `Ỹ` for `z = true`; its first
column has the nodes `0, …, m`. Let `χ = gridChar ϑ (!z) i n'` be the idele class character of
`U(1)` attached to the edge between the nodes `i` and `i + 1` of this column. It carries the twist
`ϑ ^ (i + 1)` for the `Y` and no twist for the `Ỹ`; the type `n'` enters only through the exponent
of the restriction `upsilonU1` to `U(1)` of the splitting character of the Weil representation.
Then `χ` is trivial on the determinant `detFin s u` of every finite integral point `u` of a unitary
group that is trivial modulo `triangleModulus z ϑ`, the ideal `π_M Q` for the `Y` and
`π_M ^ D.natB` for the `Ỹ`. The signs `s` are those of the hermitian form at the infinite places
and do not matter at the finite ones. -/
lemma gridChar_detFin_eq_one (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) (n' : Type) [Fintype n']
    {n : Type} [Fintype n] [DecidableEq n] (s : n → ℤˣ) {u : stdLevel D.E n}
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (gridChar ϑ (!z) i n').val (detFin s u.val) = 1 := by
  -- The tame part is trivial outside the modulus, so the value depends only on `u` modulo it.
  have h_unramified (w : FinPlace D.E) (hw : w ∉ (triangleModulus z ϑ).places) :
      gridTamePart ϑ (!z) i w = 1 := by
    -- The places of the modulus are the chosen and twist places, outside which the part is trivial.
    cases z <;> rw [Rows.places_levelModulus] at hw
    · exact (D.descentPair (ϑ.pow (i + 1)) (i + 1)).tame_eq_one w hw
    · exact (D.descentPair .one (i + 1)).tame_eq_one w hw
  have h_value : ((gridChar ϑ (!z) i n').val (detFin s u.val) : ℂ) =
      (triangleModulus z ϑ).charOfTamePart (gridTamePart ϑ (!z) i)
        ((triangleModulus z ϑ).reductionGL u).val.det :=
    (gridChar_hasWeight ϑ (!z) i n').apply_det_eq_charOfTamePart h_unramified u
  ext
  simp [h_value, hu]

/-- Let `S` and `T` be the hermitian spaces `D.gridSpace 0 z 0 i` and `D.gridSpace 0 z 0 (i + 1)` at
the nodes `i` and `i + 1` of the first column of the grid of the `Y` (`z = false`) or of the `Ỹ`
(`z = true`); the first argument `0`, the offset, selects the grids themselves. The product of their
adelic unitary groups acts on the data on `Hom(S, T)` by `New.pairWeil`, the Weil representation
times the characters `gridChar` of the edge on the two determinants. A pair `(u, u')` of finite
integral points that are trivial modulo the ideal `𝔫 = triangleModulus z ϑ` fixes the datum
`New.modDatum S T 𝔫 Ψ v`. This is the product of `v` at the infinite places, a vector of the Fock
model for the signs of `Hom(S, T)`, the function `Ψ` of matrices modulo `𝔫` at the places of `𝔫`,
and the vacuum elsewhere. -/
lemma pairWeil_gridChar_modDatum_eq_self (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    {u : stdLevel D.E (D.GridIndex z 0 i)} (hu : (triangleModulus z ϑ).reductionGL u = 1)
    {u' : stdLevel D.E (D.GridIndex z 0 (i + 1))} (hu' : (triangleModulus z ϑ).reductionGL u' = 1)
    (Ψ : Matrix (D.GridIndex z 0 (i + 1)) (D.GridIndex z 0 i) (triangleModulus z ϑ).ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model
      (Fock.realHeisenberg
        (realSigns D.E (homSigns (D.gridSigns z 0 0 i) (D.gridSigns z 0 0 (i + 1)))))) :
    pairWeil (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1))
        (gridChar ϑ (!z) i (D.GridIndex z 0 i)) (gridChar ϑ (!z) i (D.GridIndex z 0 (i + 1)))
        ((1, u.val), 1, u'.val)
        (modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v) =
      modDatum (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1)) (triangleModulus z ϑ) Ψ v := by
  -- The pair acts through its reduction modulo the modulus and through the two characters.
  rw [pairWeil_modDatum_stdLevel, D.gridChar_detFin_eq_one z ϑ i _ _ hu,
    D.gridChar_detFin_eq_one z ϑ i _ _ hu', hu, hu']
  simp

/-- Let `φ` be an element of `GridForm z 0 D.m`: a conjugate form on `Y_m` for `z = false`, a form
on `Ỹ^m_0` for `z = true`. For a node `i < m` of that column, `transposedChain ϑ z i φ` is the image
of `φ` at the node `i` under the composite of the transposed theta lifts between neighbouring nodes,
a form with the weight `gridKernel z 0 i true`. Right translation `formRep` by a finite integral
point `u` that is trivial modulo `triangleModulus z ϑ` fixes this image. -/
lemma formRep_transposedChain_eq_self (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ} (hi_lt : i < D.m)
    (φ : D.GridForm z 0 D.m) (u : stdLevel D.E (D.GridIndex z 0 i))
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (transposedChain ϑ z i φ) =
      transposedChain ϑ z i φ := by
  -- The last transposed lift has a datum that `(u, 1)` fixes.
  have h_pointLift_fixed (x : D.GridForm z 0 (i + 1)) :
      (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (pointTransposedLift ϑ z i x) =
        pointTransposedLift ϑ z i x := by
    obtain ⟨-, h_arrow⟩ := (isEdgeFamily_grid_succ_right (z := z) id zero_le hi_lt).isArrow_modDatum
      (i := ϑ) (S := D.gridSpace 0 z 0 i) (T := D.gridSpace 0 z 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
    let transposedLift : D.GridForm z 0 (i + 1) →ₗ[ℂ] D.GridForm z 0 i :=
      Exchange.modTransposedLift (D.gridSpace 0 z 0 i) (D.gridSpace 0 z 0 (i + 1))
        (gridChar ϑ (!z) i)
        (D.gridHarmonic 0 false (!z) i z 0 i 0 (i + 1))
        (Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
        (D.gridKernel z 0 (i + 1) true) (D.gridKernel z 0 i true)
    -- As `(u, 1)` fixes the datum, `u` fixes every transposed lift.
    have h_datum := D.pairWeil_gridChar_modDatum_eq_self z ϑ i hu (u' := 1) (map_one _)
    have h_law : (D.gridSpace 0 z 0 i).formRep (D.gridKernel z 0 i true) u.val (transposedLift x) =
        transposedLift x := by
      simpa using! h_arrow.formRep_formLift_of_eq_smul (c := 1)
        ((h_datum _ _).trans (one_smul ℂ _).symm) x
    have h_weight :
        pointTransposedLift ϑ z i x = (triangleGLCard z ϑ i : ℂ) • transposedLift x := rfl
    rw [h_weight, map_smul, h_law]
  rw [transposedChain_of_lt ϑ hi_lt, LinearMap.comp_apply, h_pointLift_fixed]

/-- The space `TriangleForm z 0 i` consists of forms on `Y_i` for `z = false` and of conjugate forms
on `Ỹ^i_0` for `z = true`. For `0 < i ≤ m` let `y` be such a form at the node `0`. Its image under
the weighted chain of the `i` theta lifts `triangleLift` between neighbouring nodes, the one from
the node `b` multiplied by `triangleGLCard z ϑ b`, is fixed under right translation `triangleRep` by
every finite integral point `u` of the unitary group at the node `i` that is trivial modulo
`triangleModulus z ϑ`. -/
lemma triangleRep_weightedChain_eq_self (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ} (hi_ne : i ≠ 0)
    (hi_le : i ≤ D.m) (y : D.TriangleForm z 0 0) (u : stdLevel D.E (D.GridIndex z 0 i))
    (hu : (triangleModulus z ϑ).reductionGL u = 1) :
    D.triangleRep z 0 i u.val (Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i
      y) =
      Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i y := by
  -- The last lift has a datum that `(1, u)` fixes.
  obtain ⟨i, rfl⟩ : ∃ j : ℕ, i = j + 1 := Nat.exists_eq_succ_of_ne_zero hi_ne
  have h_lift (x : D.TriangleForm z 0 i) :
      D.triangleRep z 0 (i + 1) u.val (D.triangleLift z ϑ 0 i x) = D.triangleLift z ϑ 0 i x := by
    obtain ⟨h_arrow, -⟩ := (isEdgeFamily_grid_succ_right (z := z) id zero_le hi_le).isArrow_modDatum
      (i := ϑ) (S := D.gridSpace 0 z 0 i) (T := D.gridSpace 0 z 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
    -- As `(1, u)` fixes the datum, `u` fixes every lift.
    have h_datum := D.pairWeil_gridChar_modDatum_eq_self z ϑ i (u := 1) (map_one _) hu
    simpa using! h_arrow.formRep_formLift_of_eq_smul (c := 1)
      ((h_datum _ _).trans (one_smul ℂ _).symm) x
  rw [Exchange.weightedChain_succ_apply, map_smul, h_lift]

/-- For a node `i ≤ m`, let `U` be the image of `y` under the weighted chain of the `i` theta lifts
`triangleLift`, the one from the node `b` multiplied by `triangleGLCard z ϑ b`, the index at `b` of
the level of modulus `triangleModulus z ϑ`. Let `T b = transposedChain ϑ z b` be the composite of
the transposed lifts, equally weighted, from the node `m` to the node `b`; it acts on `φ`, which has
the conjugate weight to that of `y`. Then `∫ T i φ * U = ∫ T 0 φ * y`, each integral over the adelic
unitary group `New.G` of the node with its measure `quotMeasure` on the automorphic quotient. -/
lemma integral_transposedChain_mul_weightedChain (z : Bool) (ϑ : D.MFoldTwist) {i : ℕ}
    (hi_le : i ≤ D.m) (y : D.TriangleForm z 0 0) (φ : D.GridForm z 0 D.m) :
    ∫ g : New.G D.E (D.gridSigns z 0 0 i),
        transposedChain ϑ z i φ g *
          Exchange.weightedChain (D.triangleGLCard z) (D.triangleLift z) ϑ 0 i y g
        ∂(D.gridSpace 0 z 0 i).quotMeasure =
      ∫ g : New.G D.E (D.gridSigns z 0 0 0), transposedChain ϑ z 0 φ g * y g
        ∂(D.gridSpace 0 z 0 0).quotMeasure := by
  -- Induction on `i`; the step uses the edge from node `i` to node `i + 1`.
  induction i with
  | zero => rfl
  | succ i ih => ?_
  obtain ⟨h_lift, h_transposed⟩ :=
    (isEdgeFamily_grid_succ_right (z := z) id zero_le hi_le).isArrow_modDatum
      (i := ϑ) (S := D.gridSpace 0 z 0 i) (T := D.gridSpace 0 z 0 (i + 1))
      (Ψ := Exchange.pointDatum (triangleModulus z ϑ).ResidueRing)
  -- The lift and the transposed lift along the edge carry the same weight.
  have h_transpose (x : D.GridForm z 0 (i + 1)) (w : D.TriangleForm z 0 i) :
      ∫ g, x g * ((triangleGLCard z ϑ i : ℂ) • D.triangleLift z ϑ 0 i w) g
          ∂(D.gridSpace 0 z 0 (i + 1)).quotMeasure =
        ∫ g, pointTransposedLift ϑ z i x g * w g ∂(D.gridSpace 0 z 0 i).quotMeasure := by
    -- Move the weight inside the lift, transpose, and regroup it with the transposed lift.
    rw [← map_smul]
    refine (h_lift.integral_mul_formLift_swap h_transposed
      ((triangleGLCard z ϑ i : ℂ) • w) x).trans ?_
    congr 1 with g
    exact mul_right_comm (triangleGLCard z ϑ i : ℂ) (w g) _
  rw [Exchange.weightedChain_succ_apply, h_transpose, ← ih (Nat.le_of_succ_le hi_le),
    transposedChain_of_lt ϑ hi_le, LinearMap.comp_apply]

/-- The grid of the `Ỹ` (the Boolean `true`) has the weight of the `Y` with the opposite sign, so
its `TriangleForm`s are conjugate forms; `D.triangleBase true` consists of those on `Ỹ^0_0` of level
`𝔟 = D.piM ^ D.natB`. The weighted chain of all `D.m` theta lifts `New.Data.triangleLift` from
`Ỹ^0_0` to `Ỹ^m_0`, for the trivial twist `1`, is injective on this space. -/
lemma eq_zero_of_weightedChain_triangleLift_eq_zero {y : D.triangleBase true}
    (hy : Exchange.weightedChain (D.triangleGLCard true) (D.triangleLift true) 1 0 D.m y = 0) :
    y = 0 := by
  obtain ⟨d, h_triangle, -⟩ := D.exists_isTriangle true
  exact h_triangle.eq_zero_of_weightedChain_eq_zero D.m 0 (by simp) y hy

/-- Let `Ỹ^i_0` be the hermitian space at the node `(0, i)` of the grid of the `Ỹ` (the Boolean
`true`), and `D.gridLevelForms i` the forms of level `𝔟` on it: those fixed under right translation
by the finite integral points congruent to `1` modulo `𝔟 = D.piM ^ D.natB`, a power of the generator
of the product of the chosen places. For `i < m` the transposed theta lift from `Ỹ^(i+1)_0` to
`Ỹ^i_0` is weighted by the index of that level on `Ỹ^i_0`. The composite
`Θ^♭ = D.transposedChain 1 true 0` of all `D.m` of them, for the trivial twist `1`, maps forms of
level `𝔟` on `Ỹ^m_0` to forms of level `𝔟` on `Ỹ^0_0`. -/
lemma map_transposedChain_le_gridLevelForms :
    (D.gridLevelForms D.m).map (D.transposedChain 1 true 0) ≤ D.gridLevelForms 0 := by
  rintro _ ⟨φ, -, rfl⟩
  refine mem_levelSpace_formRep_iff.2 fun k hk g ↦ ?_
  have h_fixed : (D.gridSpace 0 true 0 0).formRep (D.gridKernel true 0 0 true) k
      (D.transposedChain 1 true 0 φ) = D.transposedChain 1 true 0 φ :=
    D.formRep_transposedChain_eq_self true 1 (Nat.pos_of_neZero D.m) φ ⟨k, hk.1⟩
      ((mem_principalLevel_iff gridModulus_one_ideal _).1 hk)
  exact congrFun (congrArg Subtype.val h_fixed) g

/-- Take the transposed theta lifts from `Ỹ^(i+1)_0` to `Ỹ^i_0` for `i < D.m`. Their composite
`Θ^♭ = D.transposedChain 1 true 0`, for the trivial twist `1`, maps the forms of level `𝔟` on
`Ỹ^m_0` onto those on `Ỹ^0_0`. -/
lemma gridLevelForms_eq_map_transposedChain :
    D.gridLevelForms 0 = (D.gridLevelForms D.m).map (D.transposedChain 1 true 0) := by
  -- The image of `Θ^♭` lies in `D.gridLevelForms 0`, so it suffices that a form `z` of this level
  -- orthogonal to the image vanishes. The chain of lifts is the transpose of `Θ^♭`
  -- (`integral_transposedChain_mul_weightedChain`), so the lift `U` of `conj z` has
  -- `‖U‖ ^ 2 = ⟪z, Θ^♭ (conj U)⟫ = 0`; and the chain is injective.
  have : Module.Finite ℂ (D.gridLevelForms D.m) :=
    finite_levelSpace (isConjKernelPair_gridKernel (by simp) _).1
      ⟨_, isOpen_principalLevel Fact.out⟩
  suffices orth_le : ((D.gridLevelForms D.m).map (D.transposedChain 1 true 0))ᗮ ⊓ D.gridLevelForms 0
    ≤ ⊥ by
    simpa [le_bot_iff.1 orth_le] using
      (sup_orthogonal_inf_of_hasOrthogonalProjection D.map_transposedChain_le_gridLevelForms).symm
  rintro z ⟨hz_orth, hz_level⟩
  -- `y` is the conjugate of `z`, `U` its chain of lifts, and `φ` the conjugate of `U`.
  let y : D.triangleBase true := ⟨conjForm (isConjKernelPair_gridKernel (by simp) true).2 z,
    mem_levelSpace_formRep_iff.2 fun k hk g ↦
      congrArg star (mem_levelSpace_formRep_iff.1 hz_level k hk g)⟩
  let U : D.TriangleForm true 0 D.m :=
    Exchange.weightedChain (D.triangleGLCard true) (D.triangleLift true) 1 0 D.m y
  let φ : D.GridForm true 0 D.m := conjForm (isConjKernelPair_gridKernel (by simp) false).2 U
  have φ_mem : φ ∈ D.gridLevelForms D.m := by
    refine mem_levelSpace_formRep_iff.2 fun k hk g ↦ ?_
    have h_fixed : D.triangleRep true 0 D.m k U = U :=
      D.triangleRep_weightedChain_eq_self true 1 (NeZero.ne D.m) le_rfl y ⟨k, hk.1⟩
        ((mem_principalLevel_iff gridModulus_one_ideal _).1 hk)
    exact congrArg star (congrFun (congrArg Subtype.val h_fixed) g)
  -- The transposition identity at `φ`; `transposedChain ϑ z D.m` is the identity.
  have h_integral : ∫ g, φ.1 g * U.1 g ∂(D.gridSpace 0 true 0 D.m).quotMeasure =
      ∫ g, y.1.1 g * (D.transposedChain 1 true 0 φ).1 g ∂(D.gridSpace 0 true 0 0).quotMeasure := by
    simpa [transposedChain_self, mul_comm (D.transposedChain 1 true 0 φ _)] using
      D.integral_transposedChain_mul_weightedChain true 1 le_rfl y φ
  -- As `φ` and `y` are the conjugates of `U` and `z`, both integrals are inner products.
  have transpose : inner ℂ U U = inner ℂ z (D.transposedChain 1 true 0 φ) := h_integral
  -- The right side vanishes, as `z` is orthogonal to the image.
  have U_zero : U = 0 := by
    simpa [inner_eq_zero_symm.1 (hz_orth _ ⟨φ, φ_mem, rfl⟩)] using transpose
  have h_conj : conjForm (isConjKernelPair_gridKernel (by simp) true).2 z = 0 :=
    congrArg Subtype.val (D.eq_zero_of_weightedChain_triangleLift_eq_zero U_zero)
  exact Subtype.ext (star_eq_zero.1 (congrArg Subtype.val h_conj))

end DescentOnto

/-!
## The first path

Restrictions of forms that come from the definite space `Ỹ^m_0` reach every form of level `J_M` on
`Y₀`, and the pairing with the chain of lifts of such a restriction is a period of path data on the
first path.
-/

section FirstPath

open MeasureTheory Function Exchange Space Submodule

variable {P : Parameters} (D : Data P)

/-- Every form is reached. Here `Y₀ = D.spaceY 0`, and `Ỹ^0_0` is its orthogonal sum with a line.
The level `J_M` consists of the finite integral points that are congruent to `1` modulo every chosen
place, that is, modulo every prime divisor of `π_M = D.piM`; `principalForms` are the forms of this
level. There is a real point `g₀` of `U(Ỹ^0_0)` such that for every such form `y ≠ 0` on `Y₀` there
is a form `φ` of level `𝔟 = π_M ^ D.natB` on the definite space `Ỹ^m_0` (`gridLevelForms D.m`) with
a nonzero pairing `diagonalPeriodForm` of the conjugate `conjForm` of `y` and `Θ^♭ φ` at `g₀`: the
integral of `star (y h)` times `(Θ^♭ φ) (h g₀)` over `U(Y₀)`. Here `Θ^♭` is
`D.transposedChain 1 true 0`, the composite of the transposed theta lifts whose datum at the places
of `𝔟` is the indicator of the inclusion matrix (`pointDatum`), each weighted by the index of the
level `𝔟` on its target. -/
lemma exists_forall_diagonalPeriodForm_ne_zero :
    ∃ g₀ : GInf D.E (D.gridSigns true 0 0 0), ∀ y ∈ D.principalForms (D.spaceY 0), y ≠ 0 →
      ∃ φ ∈ D.gridLevelForms D.m,
        diagonalPeriodForm 1 zero_le g₀ (conjForm D.gridKernel_zero_true_eq_star y)
          (D.transposedChain 1 true 0 φ) ≠ 0 := by
  -- `Θ^♭` is onto the forms of level `𝔟`, and no `y ≠ 0` is orthogonal to all their restrictions.
  obtain ⟨g₀, h_eq_zero_of_orthogonal⟩ := D.exists_eq_zero_of_orthogonal_gridLevelForms
  refine ⟨g₀, fun y hy hy_ne ↦ ?_⟩
  by_contra! h_zero
  refine hy_ne (Subtype.ext (h_eq_zero_of_orthogonal y hy fun ψ hψ ↦ ?_))
  obtain ⟨φ, hφ, rfl⟩ := D.gridLevelForms_eq_map_transposedChain.le hψ
  -- The pairing of `y` with a restriction is, by definition, the period of the conjugate of `y`.
  have h_period (F : D.GridForm true 0 0) :
      (D.spaceY 0).petersson y.val
          (fun x ↦ F (G.reindex (.refl (D.Y 0 ⊕ Unit)) D.gridSigns_true_zero.symm (.sum (x, 1)) *
            (g₀, 1))) =
        diagonalPeriodForm 1 zero_le g₀ (conjForm D.gridKernel_zero_true_eq_star y) F := by
    simp [petersson, periodPairing]
    rfl
  exact (h_period _).trans (h_zero φ hφ)

variable {D} in
/-- `r` is a restriction map `res^♭` at the real point `g` of the unitary group of `Ỹ^0_0`, the sum
of `Y₀` and a line, in the sense of its pairings: every form `y` on `Y₀` of level `𝔪₀ = π_M Q`,
where `Q` is the modulus of some twist, has the same pairing with `r φ` as with the function
`h ↦ (Θ^♭ φ) (h g)` on `U(Y₀)`. Here `φ` is a form of level `𝔟` on `Ỹ^m_0` and `Θ^♭` is
`D.transposedChain 1 true 0`. The forms `y` of the level `J_M` (that of the prime divisors of
`π_M`) are among these, and their pairings determine `r`. -/
def IsFlatRestriction (g : GInf D.E (D.gridSigns true 0 0 0))
    (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) : Prop :=
  ∀ (φ : D.gridLevelForms D.m) (ϑ : D.MFoldTwist),
    ∀ y ∈ levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
      (levelY ϑ 0),
    (D.spaceY 0).petersson y (r φ) =
      diagonalPeriodForm ϑ zero_le g (conjForm D.gridKernel_zero_true_eq_star y)
        (D.transposedChain 1 true 0 φ)

/-- Let `g` be a real point (`GInf`) of the unitary group of `Ỹ^0_0`, the sum of `Y₀ = D.spaceY 0`
and a line. Some linear map `r` from the forms of level `𝔟 = π_M ^ D.natB`, where `π_M = D.piM`, on
`Ỹ^m_0` (`gridLevelForms D.m`) to the forms on `Y₀` of level `J_M` (`principalForms`: integral
points congruent to `1` modulo the prime divisors of `π_M`) satisfies `IsFlatRestriction g`. -/
lemma exists_isFlatRestriction (g : GInf D.E (D.gridSigns true 0 0 0)) :
    ∃ r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0), IsFlatRestriction g r := by
  obtain ⟨proj, h_proj⟩ := D.exists_petersson_eq_diagonalPeriodForm g
  let thetaFlat : D.gridLevelForms D.m →ₗ[ℂ] D.gridLevelForms 0 :=
    (D.transposedChain 1 true 0).restrict
      fun φ hφ ↦ D.gridLevelForms_eq_map_transposedChain.ge (mem_map_of_mem hφ)
  exact ⟨proj ∘ₗ thetaFlat, fun φ ↦ h_proj (thetaFlat φ)⟩

/-- Let `Ỹ^0_0` be the orthogonal sum of `Y₀` and a line. There are a real point `g` of its unitary
group and a surjective linear map `r` from the forms of level `𝔟 = π_M ^ D.natB` on `Ỹ^m_0` to the
forms on `Y₀` of level `J_M` with `IsFlatRestriction g r`: every form `y` on `Y₀` of level
`𝔪₀ = π_M Q`, for an `m`-fold twist with modulus `Q`, has the same Petersson product with `r φ` as
with the function `h ↦ (Θ^♭ φ) (h g)` on `U(Y₀)`. -/
lemma exists_isFlatRestriction_range_eq_top :
    ∃ (g : GInf D.E (D.gridSigns true 0 0 0))
      (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
      IsFlatRestriction g r ∧ r.range = ⊤ := by
  obtain ⟨g, h_reach⟩ := D.exists_forall_diagonalPeriodForm_ne_zero
  obtain ⟨r, hr⟩ := D.exists_isFlatRestriction g
  -- The space is finite-dimensional, and a form `y` orthogonal to the range is zero.
  refine ⟨g, r, hr, orthogonal_eq_bot_iff.1 (bot_unique fun y hy ↦ Subtype.ext ?_)⟩
  by_contra hy_ne
  obtain ⟨φ, hφ, h_ne⟩ := h_reach _ y.2 hy_ne
  have h_orthogonal : (D.spaceY 0).petersson y.1.1 (r ⟨φ, hφ⟩).1.1 = 0 :=
    inner_eq_zero_symm.1 (hy _ (LinearMap.mem_range_self r ⟨φ, hφ⟩))
  -- The forms of level `J_M` have the level `𝔪₀` of the trivial twist.
  have h_pairing : (D.spaceY 0).petersson y.1.1 (r ⟨φ, hφ⟩).1.1 =
      diagonalPeriodForm 1 zero_le g (conjForm D.gridKernel_zero_true_eq_star y.val)
        (D.transposedChain 1 true 0 φ) :=
    hr ⟨φ, hφ⟩ 1 _ (levelSpace_anti (levelY_le_chosenLevel ..) y.2)
  exact h_ne (h_pairing.symm.trans h_orthogonal)

variable {D} in
/-- Let `r` be a restriction map at `g` (`IsFlatRestriction`): it sends a form `φ` of level `𝔟` on
`Ỹ^m_0` to the form on `Y₀` with the Petersson products of `h ↦ (Θ^♭ φ) (h g)`. Let `y'` be in
`GridForm false 0 D.m`, a form on `Y_m` of the conjugate weight, and `ϑ` an `m`-fold twist. Then the
integral of `y'` times `lowerChainUpTo` of `r φ`, its image under the theta lifts twisted by `ϑ` and
weighted by level indices, is the period `diagonalPeriodForm` at `g`: the integral over `U(Y₀)` of
`y'Lift h * (Θ^♭ φ) (h g)`, where `y'Lift = transposedChain ϑ false 0 y'`. -/
lemma IsFlatRestriction.integral_lowerChainUpTo {g : GInf D.E (D.gridSigns true 0 0 0)}
    {r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)} (hr : IsFlatRestriction g r)
    (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m) :
    ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
      diagonalPeriodForm ϑ zero_le g (transposedChain ϑ false 0 y')
        (D.transposedChain 1 true 0 φ) := by
  -- Transpose to `Y₀`; against the transposed lift `y'Lift` of `y'`, of level `𝔪₀`, one may
  -- replace `r φ` by the restriction of `Θ^♭ φ`.
  let y'Lift : D.GridForm false 0 0 := transposedChain ϑ false 0 y'
  let y'Lift_conj : (D.gridSpace 0 false 0 0).Form (D.gridKernel false 0 0 false) :=
    conjForm (isConjKernelPair_gridKernel (by simp) true).2 y'Lift
  have h_level : y'Lift_conj ∈
      levelSpace ((D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 false))
        (levelY ϑ 0) := by
    refine mem_levelSpace_formRep_iff.2 fun k hk x ↦ ?_
    have h_fix :
        (D.gridSpace 0 false 0 0).formRep (D.gridKernel false 0 0 true) k y'Lift = y'Lift :=
      D.formRep_transposedChain_eq_self false ϑ (Nat.pos_of_neZero D.m) y' ⟨k, (mem_levelOf.1 hk).1⟩
        ((LevelPlaces.ker_reductionGL_eq _).ge (mem_levelOf.1 hk).2)
    exact congrArg (fun F : D.GridForm false 0 0 ↦ star (F x)) h_fix
  have h_restrict :
      ∫ x, y'Lift x * (r φ).1 x ∂(D.spaceY 0).quotMeasure =
        diagonalPeriodForm ϑ zero_le g y'Lift (D.transposedChain 1 true 0 φ) := by
    simpa [y'Lift_conj, petersson, periodPairing] using! hr φ ϑ y'Lift_conj h_level
  -- The chain of lifts is `weightedChain` with the weight written as the order of a group.
  have h_chain : D.lowerChainUpTo ϑ D.m (r φ) =
      weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m (r φ).1 := by
    simp +unfoldPartialApp [liftY, lowerChainUpTo, ← LevelPlaces.card_GL_levelModulus]
    rfl
  -- By transposition the left side is `∫ y'Lift x * r φ x`.
  refine Eq.trans ?_ h_restrict
  simpa [transposedChain_self, h_chain] using!
    D.integral_transposedChain_mul_weightedChain false ϑ le_rfl (r φ).1 y'

/-- The twisted edges are those that carry a power of the twist `ϑ` (`IsVerticalEdge`). There are
functions `Ψ ϑ`, one for each twist `ϑ`, of tuples `EdgeTuple ϑ` and a constant `α` as follows.
* `Ψ ϑ` is a path datum (`IsPathDatum`) on the first path: a function of the matrices on its edges,
  invariant up to the edge characters under admissible families of group elements at the nodes, zero
  unless those on twisted edges have left inverses, with values sums of at most
  `edgeMatrixCountBound ϑ ^ (2 * D.m)` roots of unity.
* Whenever `r` is a restriction map at `g`, the pairing of a conjugate form `y'` on `Y_m` with the
  chain `lowerChainUpTo` of theta lifts of `r φ` is `α` times `gridPeriod`: the sum over the tuples
  `S` on the path of `Ψ ϑ S` times the period `diagonalPeriodForm` at `g` of the images of `y'` and
  `φ` under the transposed lifts with the matrices of `S` along the two halves. -/
lemma exists_isPathDatum_integral_eq :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ α : ℂ, ∀ (g : GInf D.E (D.gridSigns true 0 0 0))
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)), IsFlatRestriction g r →
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨α, Ψ, hΨ⟩ := exists_isPathDatum_diagonalPeriodForm_eq (D := D)
  exact ⟨Ψ, fun ϑ ↦ (hΨ ϑ).1, α, fun g r hr ϑ y' φ ↦
    (hr.integral_lowerChainUpTo ϑ y' φ).trans ((hΨ ϑ).2 g y' φ)⟩

/-- There are functions `Ψ ϑ`, one for each twist `ϑ`, of tuples `EdgeTuple ϑ`, a real point `g`, a
constant `α` and a map `r` from the forms of level `𝔟` on `Ỹ^m_0` onto the forms on `Y₀` of level
`J_M` as follows.
* `Ψ ϑ` is a path datum (`IsPathDatum`) on the first path: a function of the matrices on its edges,
  invariant up to the edge characters under admissible families of group elements at the nodes, zero
  unless those on twisted edges have left inverses, with values sums of at most
  `edgeMatrixCountBound ϑ ^ (2 * D.m)` roots of unity.
* The pairing of a conjugate form `y'` on `Y_m` with the chain `lowerChainUpTo` of theta lifts of
  `r φ` is `α` times `gridPeriod`: the sum over the tuples `S` on the path of `Ψ ϑ S` times the
  period `diagonalPeriodForm` at `g` of the images of `y'` and `φ` under the transposed lifts with
  the matrices of `S` along the two halves. -/
lemma exists_isPathDatum_first :
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist,
        IsPathDatum (edgeMatrixCountBound ϑ ^ (2 * D.m)) (TwoGridPath.first D.m).edges (Ψ ϑ)) ∧
      ∃ (g : GInf D.E (D.gridSigns true 0 0 0)) (α : ℂ)
        (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          ∫ x, y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            α * gridPeriod (.first D.m) Ψ g (ϑ, y', φ) := by
  obtain ⟨Ψ, hΨ, α, h_period⟩ := D.exists_isPathDatum_integral_eq
  obtain ⟨g, r, hr, h_onto⟩ := D.exists_isFlatRestriction_range_eq_top
  exact ⟨Ψ, hΨ, g, α, r, h_onto, h_period g r hr⟩

end FirstPath

end New.Data

end GrhPort6
