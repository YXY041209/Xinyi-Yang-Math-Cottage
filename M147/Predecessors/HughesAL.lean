module

public import Predecessors.HughesDefs
public import Predecessors.HughesMean
public import Predecessors.HughesMellin

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 ArcL2Targets
section
/-!
# Target shapes of ArcL2 (the paper lines 1062-1066, 1075-1081). Statements only.

* `MvMaj := MV → MvMajBody`: (eq:mvmaj), lines 1062-1066 ("because the coefficient at `n` is
 `≪ L^C τ(n/s_0) 1_{s_0 ∣ n}/X`"), in the log form that the frozen `ArcsMV.MV` gives: `L^{2C+4}` for the paper's
 `L^{2C+3}`.
* `ArcL2 := ZBody → S2Body → MellinBody → MV → ArcL2Body`: the REDUCED (eq:arcL2), with `P_s(t+u)` in place of
 `B_λ(t)` and uniformly in `u` (line 1075, last sentence), proved at lines 1077-1081 (to "which proves
 (eq:arcL2) on taking `A_s, A'` large"). The exponents of the modulus (`q ≤ L^{Bq}`) and of the range
 (`|t| ≤ X L^{Bt}`, `X = MN`) are free; the paper's are `Bq = A_0 + 1`, `Bt = A_0 + 2`. The passage from
 `B_λ` to `P_s` (lines 1071-1075) and (eq:arcL2) as printed belong to the downstream module.
* `NonVacAL`: every hypothesis of `ArcL2Body` holds, for every `C_♭ ≥ 1` and arbitrarily large `x`, with
 `q ≥ 3`, `s0 ≥ 2`, `χm` non-principal and the integral positive.
-/

namespace ArcsAL

open ArcsMV

/-- (eq:mvmaj), log form. -/
def MvMajBody : Prop :=
  ∀ C cX : ℝ, 0 ≤ C → 0 < cX → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (M N T0 T : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x → 0 ≤ T →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        K * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))

/-- MvMaj: (eq:mvmaj) from the closed mean value theorem. -/
def MvMaj : Prop := MV → MvMajBody

/-- The reduced (eq:arcL2). -/
def ArcL2Body : Prop :=
  ∀ Bq Bt C Ad κ ϑ cX : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < Ad → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 →
    0 < cX →
    ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq → 1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) → (∀ p : ℕ, ‖w p‖ ≤ 1) →
        Adm x κ M α →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) ≤
          K * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ)

/-- ArcL2: the reduced (eq:arcL2) from lem:zetasum, the second claim of lem:sparse, lem:mellin and the mean
value theorem, all closed (the first modulo Ford, the third modulo Khale, Ford and IK (5.80)). -/
def ArcL2 : Prop := ArcsZS.ZBody → ArcsZS.S2Body → ArcsMS.MellinBody → MV → ArcL2Body

/-- Non-vacuity of `ArcL2Body`: for every `C_♭ ≥ 1`, arbitrarily large `x`, with `q ≥ 3`, `s0 ≥ 2`, `χm`
non-principal and the integral positive. -/
def NonVacAL : Prop :=
  ∀ Bq Bt C κ ϑ cX Cflat : ℝ, 0 < Bq → 0 < Bt → 0 ≤ C → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 → 0 < cX →
    1 ≤ Cflat → ∀ x1 : ℝ, ∃ x : ℝ, x1 ≤ x ∧
      ∃ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (Pset : Finset ℕ) (w : ℕ → ℂ)
        (α β : ℤ → ℂ),
        3 ≤ q ∧ (q : ℝ) ≤ Real.log x ^ Bq ∧ 2 ≤ s0 ∧ (∀ p ∈ s0.primeFactors, p ∣ q) ∧ χm ≠ 1 ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        Real.log x ^ Cflat ≤ 2 * P ∧ Real.log P ≤ Real.log x ^ ϑ ∧
        (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) ∧ (∀ p : ℕ, ‖w p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) ∧ (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) ∧
        0 < ∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2

end ArcsAL
end


-- 原模块 ArcL2Plan
section
/-!
Decomposition for ArcL2, the paper lines 1062-1066 and 1077-1081.
Statements only. All analytic inputs remain visible hypotheses.
The three Estimate definitions only name closed propositions used by the pieces.
-/

namespace ArcsALPlan

open ArcsMV ArcsAL

/-- The real-cutoff tau-square bound of Headline n41, in a fresh namespace. -/
def Tau2 : Prop :=
  ∀ T : ℝ, 1 ≤ T →
    ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤
      T * (1 + Real.log T) ^ 3

/-- Line 1066. The actual normalized Dirichlet convolution, including its zero coefficients. -/
def CoefBound : Prop :=
  ∀ C x M N : ℝ, 0 ≤ C → 1 ≤ Real.log x → 0 < M → 0 < N →
    ∀ (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      1 ≤ s0 →
      (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ m : ℤ, ‖α m‖ ≤ 1) →
      (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
      (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
      let a : ℕ → ℂ := fun n => ((M * N : ℝ) : ℂ)⁻¹ *
        ∑ m ∈ n.divisors,
          if s0 ∣ m ∧ Nat.Coprime (m / s0) q then
            α (m : ℤ) * χm (m / s0 : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0
      (∀ t : ℝ, Mal M q s0 χm α t * Nbe N q χk β t = dpoly ⌊4 * (M * N)⌋₊ a t) ∧
      ∀ n : ℕ, ‖a n‖ ≤
        if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N)
        else 0

/-- Lines 1062-1066. Summing the coefficient squares, then applying MV. -/
def MvMajFromCoef : Prop := CoefBound → Tau2 → MV → MvMajBody

/-- Lines 821-826, used at line 1077: admissibility supplies both hypotheses needed by MvMajBody. -/
def AdmBounds : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- Lines 1078-1081. Uniform pointwise bound for the full range M ≤ 2x; no lower bound on M is needed. -/
def MalPointEstimate : Prop :=
  ∀ Bq A κ : ℝ, 0 < Bq → 0 < A → 0 < κ → κ < 1 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M t : ℝ) (q s0 : ℕ) (χm : DirichletCharacter ℂ q) (α : ℤ → ℂ),
        0 < M → M ≤ 2 * x →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) → Adm x κ M α → |t| ≤ x ^ (2 : ℝ) →
        ‖Mal M q s0 χm α t‖ ≤ K * Real.log x ^ (1 - A) / (s0 : ℝ)

/-- Lines 1078-1081. MellinBody is the sole analytic input. -/
def MalPoint : Prop := ArcsMS.MellinBody → MalPointEstimate

/-- Line 1077. The restricted integral on the small-value part of the complete t-band. -/
def SmallPartEstimate : Prop :=
  ∀ As Bt C cX : ℝ, 0 < As → 0 < Bt → 0 ≤ C → 0 < cX →
    ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
        (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
        1 ≤ s0 → x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
        (∀ m : ℤ, ‖α m‖ ≤ 1) →
        (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
        (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
        (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
            if ‖Ps P Pset w (t + u)‖ ≤ Real.log x ^ (-As) then
              ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
            else 0) ≤ K * Real.log x ^ (-2 * As + 2 * C + 4 + Bt) / (s0 : ℝ)

/-- Line 1077. The small-value bound from the mean value majorant. -/
def SmallPart : Prop := MvMajBody → SmallPartEstimate

/-- Line 1081. The restricted integral on the complementary, sparse part of the t-band. -/
def SparsePartEstimate : Prop :=
  ∀ cz Cz x1 : ℝ, 0 < cz → ArcsZS.ZAt (1 / 6) 2 cz Cz x1 →
    ∀ As A Bq Bt C κ ϑ cX : ℝ,
      0 < As → 0 < A → 0 < Bq → 0 < Bt → 0 ≤ C → 0 < κ → κ < 1 → 0 < ϑ → ϑ < 1 → 0 < cX →
      ∀ Cflat : ℝ, 1 ≤ Cflat → 6 * (2 * As + 2) / cz ≤ Cflat →
        ∃ K x0 : ℝ, 0 ≤ K ∧ 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
          ∀ (M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
            (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ),
            1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
            1 ≤ s0 → (∀ p ∈ s0.primeFactors, p ∣ q) →
            x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
            Real.log x ^ Cflat ≤ 2 * P → Real.log P ≤ Real.log x ^ ϑ →
            (∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P) →
            (∀ p : ℕ, ‖w p‖ ≤ 1) → Adm x κ M α →
            (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
            (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
            (∫ t in (-(M * N * Real.log x ^ Bt))..(M * N * Real.log x ^ Bt),
                if Real.log x ^ (-As) < ‖Ps P Pset w (t + u)‖ then
                  ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
                else 0) ≤ K * Real.log x ^ (3 - 2 * A + 2 * C) / (s0 : ℝ) ^ 2

/-- Line 1081. The sparse estimate from exactly the named inputs used in the paper. -/
def SparsePart : Prop := ArcsZS.S2Body → MalPointEstimate → SparsePartEstimate

/-- Lines 1077-1081. The small-value and strict large-value pieces partition the band, including equality. -/
def BandSplit : Prop :=
  ∀ (R h M N P u : ℝ) (q s0 : ℕ) (χm χk : DirichletCharacter ℂ q)
    (Pset : Finset ℕ) (w : ℕ → ℂ) (α β : ℤ → ℂ), 0 ≤ R →
    (∫ t in (-R)..R,
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) =
      (∫ t in (-R)..R, if ‖Ps P Pset w (t + u)‖ ≤ h then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0) +
      (∫ t in (-R)..R, if h < ‖Ps P Pset w (t + u)‖ then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)

/-- Lines 1077-1081. Choose As and A, obtain cz before Cflat0, combine both pieces, weaken s0^-2 to s0^-1. -/
def ArcL2FromParts : Prop :=
  AdmBounds → SmallPartEstimate → SparsePartEstimate → BandSplit → ArcsZS.ZBody → ArcL2Body

end ArcsALPlan
end


-- 原模块 AdmProof766
section
/-! A direct proof from the frozen admissibility definition; no analytic input. -/
namespace ArcsALAdm766

open Complex

/-- The support and norm conclusions hold without a separate positivity hypothesis on M. -/
theorem allBounds766 (x κ M : ℝ) (α : ℤ → ℂ) (hα : ArcsAL.Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  rcases hα with ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg0, hformula⟩
  have hM : 0 ≤ M := by linarith
  constructor
  · intro m hm
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hw.1, hw.2.trans hM2⟩
    · have hz : α m = 0 := by rw [hformula m, ite_eq_right hw]
      exact (hm hz).elim
  · intro m
    rw [hformula m]
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [ite_eq_left hw]
      have hm : 0 < (m : ℝ) := lt_of_le_of_lt (hM.trans hM1) hw.1
      have hphase : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
        simp
      have hmob : ‖((ArithmeticFunction.moebius
          (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        have hh := ArithmeticFunction.abs_moebius_le_one
          (n := ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)
        rw [Complex.norm_intCast]
        exact_mod_cast hh
      split_ifs
      · simp only [mul_one, norm_mul, hphase, one_mul]
        exact mul_le_one₀ (hg0 _) (norm_nonneg _) hmob
      · simp
    · rw [ite_eq_right hw]
      simp

/-- The exact frozen statement of n18. -/
theorem admBounds766 : ArcsALPlan.AdmBounds := by
  intro x κ M α _ hα
  exact allBounds766 x κ M α hα

end ArcsALAdm766
end


-- 原模块 BandSplit770
section
/-! unit audit: ArcsALPlan.BandSplit (n23) holds with no hypothesis beyond 0 ≤ R (which it does not
even need). Ps is NOT continuous when 0 ∈ Pset ((0:ℂ)^(s*I) is 1 at s = 0 and 0 elsewhere), so the proof
uses measurability plus a global bound, not continuity. Local check only, not a gate submission. -/

namespace Audit770Band

open ArcsMV ArcsAL MeasureTheory

lemma norm_nat_cpow_le_one (n : ℕ) (s : ℝ) : ‖(n : ℂ) ^ ((s : ℂ) * Complex.I)‖ ≤ 1 := by
  have h := Complex.norm_cpow_le (n : ℂ) ((s : ℂ) * Complex.I)
  simpa [Complex.natCast_arg] using h

lemma norm_dpoly_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖dpoly N a t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  unfold dpoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one n t)

lemma norm_Ps_le (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) :
    ‖Ps P Pset w t‖ ≤ ‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖ := by
  unfold Ps
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_cpow_le_one p t)

lemma measurable_dpoly (N : ℕ) (a : ℕ → ℂ) : Measurable (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  fun_prop

lemma measurable_Ps (P : ℝ) (Pset : Finset ℕ) (w : ℕ → ℂ) (u : ℝ) :
    Measurable (fun t : ℝ => Ps P Pset w (t + u)) := by
  unfold Ps
  fun_prop

/-- The abstract split: bounded measurable F, measurable G, any threshold h. -/
lemma split_aux (R h : ℝ) (G F : ℝ → ℝ) (hG : Measurable G) (hF : Measurable F) (B : ℝ)
    (hB : ∀ t, ‖F t‖ ≤ B) :
    (∫ t in (-R)..R, F t) =
      (∫ t in (-R)..R, if G t ≤ h then F t else 0) + (∫ t in (-R)..R, if h < G t then F t else 0) := by
  have hi1 : IntervalIntegrable (fun t => if G t ≤ h then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_le hG measurable_const) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  have hi2 : IntervalIntegrable (fun t => if h < G t then F t else 0) volume (-R) R := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const ?_ ?_
    · exact (Measurable.ite (measurableSet_lt measurable_const hG) hF measurable_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      split_ifs
      · exact hB t
      · simpa using (norm_nonneg (F t)).trans (hB t)
  rw [← intervalIntegral.integral_add hi1 hi2]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases hc : G t ≤ h
  · simp [hc, not_lt.mpr hc]
  · simp [hc, lt_of_not_ge hc]

theorem bandSplit : ArcsALPlan.BandSplit := by
  intro R h M N P u q s0 χm χk Pset w α β _hR
  have hMal : Measurable (fun t : ℝ => Mal M q s0 χm α t) := by
    unfold Mal
    exact (measurable_dpoly _ _).const_mul _
  have hNbe : Measurable (fun t : ℝ => Nbe N q χk β t) := by
    unfold Nbe
    exact (measurable_dpoly _ _).const_mul _
  have hPs := measurable_Ps P Pset w u
  refine split_aux R h (fun t => ‖Ps P Pset w (t + u)‖)
    (fun t => ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2)
    hPs.norm (((hPs.norm.pow_const 2).mul (hMal.norm.pow_const 2)).mul (hNbe.norm.pow_const 2))
    ((‖((P : ℂ))⁻¹‖ * ∑ p ∈ Pset, ‖w p‖) ^ 2 *
      (‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖) ^ 2 *
      (‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖) ^ 2) ?_
  intro t
  have b1 := norm_Ps_le P Pset w (t + u)
  have b2 : ‖Mal M q s0 χm α t‖ ≤ ‖((M : ℂ))⁻¹‖ * ∑ n ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ‖(if s0 ∣ n ∧ Nat.Coprime (n / s0) q then α n * χm (n / s0 : ℕ) else 0)‖ := by
    unfold Mal
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  have b3 : ‖Nbe N q χk β t‖ ≤ ‖((N : ℂ))⁻¹‖ * ∑ k ∈ Finset.Icc 1 ⌊2 * N⌋₊, ‖β k * χk k‖ := by
    unfold Nbe
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_dpoly_le _ _ _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

end Audit770Band
end


-- 原模块 CoefProof771
section
namespace CoefProof771

open Finset ArcsMV ArcsAL

set_option maxHeartbeats 800000

/-- Regroup a supported rectangle by the product of its positive indices. -/
theorem regroup771 (A B K : ℕ) (hAB : A * B ≤ K) (h : ℕ → ℕ → ℂ)
    (hs : ∀ m k, h m k ≠ 0 → m ≤ A ∧ k ≤ B) :
    (∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B, h m k) =
      ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors, h m (n / m) := by
  classical
  symm
  simp_rw [← Nat.sum_divisorsAntidiagonal h]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  apply Finset.sum_bij_ne_zero (fun a _ _ => a.2)
  · intro a ha hz
    obtain ⟨han, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hmul, hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hap
    have hp : a.2.1 ≠ 0 ∧ a.2.2 ≠ 0 := mul_ne_zero_iff.mp (hmul.symm ▸ hnz)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).1⟩,
      Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).2⟩⟩
  · intro a ha hza b hb hzb hab
    obtain ⟨_, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_, hbp⟩ := Finset.mem_sigma.mp hb
    have he : a.1 = b.1 := by
      calc
        a.1 = a.2.1 * a.2.2 := (Nat.mem_divisorsAntidiagonal.mp hap).1.symm
        _ = b.2.1 * b.2.2 := by rw [hab]
        _ = b.1 := (Nat.mem_divisorsAntidiagonal.mp hbp).1
    exact Sigma.ext he (by simpa using hab)
  · intro b hb hz
    obtain ⟨hm, hk⟩ := Finset.mem_product.mp hb
    obtain ⟨hmpos, hmA⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hkpos, hkB⟩ := Finset.mem_Icc.mp hk
    have hp : b.1 * b.2 ≠ 0 := mul_ne_zero (by omega) (by omega)
    refine ⟨⟨b.1 * b.2, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hz, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp, (Nat.mul_le_mul hmA hkB).trans hAB⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp⟩
  · intro a ha hz
    rfl

/-- The exact Dirichlet-polynomial product for finitely supported coefficients. -/
theorem polyProduct771 (A B K : ℕ) (hAB : A * B ≤ K) (f g : ℕ → ℂ)
    (hf : ∀ m, f m ≠ 0 → m ≤ A) (hg : ∀ k, g k ≠ 0 → k ≤ B) (t : ℝ) :
    dpoly A f t * dpoly B g t =
      dpoly K (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
  classical
  unfold dpoly
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B,
        (f m * g k) * ((m * k : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    _ = ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors,
        (f m * g (n / m)) * ((m * (n / m) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply regroup771 A B K hAB
      intro m k hmk
      have hfg : f m * g k ≠ 0 := (mul_ne_zero_iff.mp hmk).1
      exact ⟨hf m (mul_ne_zero_iff.mp hfg).1, hg k (mul_ne_zero_iff.mp hfg).2⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]

/-- Divide the s-divisible divisors of n by s; this gives an injection. -/
theorem cardDivisible771 (n s : ℕ) (hs : 0 < s) (hsn : s ∣ n) :
    (n.divisors.filter (fun m => s ∣ m)).card ≤ (n / s).divisors.card := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  apply Finset.card_le_card_of_injOn (fun m => m / s)
  · intro m hm
    obtain ⟨hmd, hsm⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hsm (Nat.dvd_of_mem_divisors hmd),
      (Nat.div_ne_zero_iff_of_dvd hsn).mpr ⟨hn, hs.ne'⟩⟩
  · intro m hm k hk hmk
    change m / s = k / s at hmk
    have hsm := (Finset.mem_filter.mp hm).2
    have hsk := (Finset.mem_filter.mp hk).2
    calc
      m = (m / s) * s := (Nat.div_mul_cancel hsm).symm
      _ = (k / s) * s := by rw [hmk]
      _ = k := Nat.div_mul_cancel hsk

/-- The unnormalized convolution bound; no support conditions are needed. -/
theorem normConvolution771 (R : ℝ) (hR : 0 ≤ R) (q s n : ℕ) (hs : 0 < s)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hα : ∀ m : ℤ, ‖α m‖ ≤ 1) (hβ : ∀ k : ℤ, ‖β k‖ ≤ R) :
    ‖∑ m ∈ n.divisors,
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
      else 0‖ ≤ if s ∣ n then R * ((n / s).divisors.card : ℝ) else 0 := by
  classical
  by_cases hsn : s ∣ n
  · rw [ite_eq_left hsn]
    calc
      _ ≤ ∑ m ∈ n.divisors, ‖if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ n.divisors, if s ∣ m then R else 0 := by
        apply Finset.sum_le_sum
        intro m hm
        by_cases hsm : s ∣ m
        · rw [ite_eq_left hsm]
          by_cases hcop : Nat.Coprime (m / s) q
          · rw [ite_eq_left ⟨hsm, hcop⟩]
            simp only [norm_mul]
            calc
              _ ≤ 1 * 1 * R * 1 := by
                gcongr
                · exact hα _
                · exact χm.norm_le_one _
                · exact hβ _
                · exact χk.norm_le_one _
              _ = R := by ring
          · simp [hcop, hR]
        · simp [hsm]
      _ = ((n.divisors.filter (fun m => s ∣ m)).card : ℝ) * R := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ((n / s).divisors.card : ℝ) * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cardDivisible771 n s hs hsn) hR
      _ = R * ((n / s).divisors.card : ℝ) := mul_comm _ _
  · rw [ite_eq_right hsn]
    have hz : (∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hsm : ¬s ∣ m := fun h => hsn (h.trans (Nat.dvd_of_mem_divisors hm))
      simp [hsm]
    rw [hz, norm_zero]

/-- Exact proof of the module's unchanged frozen coefficient statement. -/
theorem coefBound771 : ArcsALPlan.CoefBound := by
  classical
  intro C x M N hC hx hM hN q s χm χk α β hs hαs hα hβs hβ
  let f : ℕ → ℂ := fun m =>
    if s ∣ m ∧ Nat.Coprime (m / s) q then α (m : ℤ) * χm (m / s : ℕ) else 0
  let g : ℕ → ℂ := fun k => β (k : ℤ) * χk k
  have hf : ∀ m, f m ≠ 0 → m ≤ ⌊2 * M⌋₊ := by
    intro m hm
    have ham : α (m : ℤ) ≠ 0 := by
      intro hz
      simp [f, hz] at hm
    exact Nat.le_floor (by simpa using (hαs (m : ℤ) ham).2)
  have hg : ∀ k, g k ≠ 0 → k ≤ ⌊2 * N⌋₊ := by
    intro k hk
    have hbk : β (k : ℤ) ≠ 0 := by
      intro hz
      simp [g, hz] at hk
    exact Nat.le_floor (by simpa using (hβs (k : ℤ) hbk).2)
  have hAB : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ ⌊4 * (M * N)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      (⌊2 * M⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) ≤ (2 * M) * (2 * N) :=
        mul_le_mul (Nat.floor_le (by positivity : 0 ≤ 2 * M))
          (Nat.floor_le (by positivity : 0 ≤ 2 * N)) (by positivity) (by positivity)
      _ = 4 * (M * N) := by ring
  have hfg (m k : ℕ) : f m * g k =
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β (k : ℤ) * χk k else 0 := by
    dsimp [f, g]
    split_ifs <;> ring
  have hconv (n : ℕ) : (∑ m ∈ n.divisors, f m * g (n / m)) =
      ∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    exact hfg m (n / m)
  constructor
  · intro t
    change ((M : ℂ)⁻¹ * dpoly ⌊2 * M⌋₊ f t) *
      ((N : ℂ)⁻¹ * dpoly ⌊2 * N⌋₊ g t) = _
    calc
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          (dpoly ⌊2 * M⌋₊ f t * dpoly ⌊2 * N⌋₊ g t) := by
        push_cast
        rw [mul_inv]
        ring
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          dpoly ⌊4 * (M * N)⌋₊ (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
        rw [polyProduct771 _ _ _ hAB f g hf hg t]
      _ = _ := by
        simp only [dpoly, Finset.mul_sum, ← mul_assoc, hconv]
  · intro n
    change ‖((M * N : ℝ) : ℂ)⁻¹ * _‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hM hN)]
    have hb := normConvolution771 (Real.log x ^ C) (le_trans (norm_nonneg (β 0)) (hβ 0)) q s n
      (by omega) χm χk α β hα hβ
    by_cases hsn : s ∣ n
    · rw [ite_eq_left hsn] at hb ⊢
      calc
        _ ≤ (M * N)⁻¹ * (Real.log x ^ C * ((n / s).divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hsn] at hb ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hb


end CoefProof771
end


-- 原模块 FromParts770
section
/-! unit audit: ArcsALPlan.ArcL2FromParts (n24) is provable from exactly its visible hypotheses.
Local check only, not a gate submission (the pins gate has not passed). -/

namespace Audit770FromParts

open ArcsMV ArcsAL ArcsALPlan

theorem fromParts : ArcsALPlan.ArcL2FromParts := by
  intro hAdm hSmall hSparse hBand hZ
  intro Bq Bt C Ad κ ϑ cX hBq hBt hC hAd hκ hκ1 hϑ hϑ1 hcX
  -- cz, Cz, x1 from ZBody at δ = 1/6, C0 = 2, before Cflat0
  obtain ⟨cz, Cz, x1, hcz, hZAt⟩ := hZ (1 / 6) 2 (by norm_num) (by norm_num)
  -- As and A chosen from Ad, C, Bt only, before Cflat0
  obtain ⟨As, hAs_def⟩ : ∃ As : ℝ, As = Ad + C + 2 + Bt / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = Ad + C + 3 / 2 := ⟨_, rfl⟩
  have hAs : 0 < As := by rw [hAs_def]; linarith
  have hA : 0 < A := by rw [hA_def]; linarith
  refine ⟨max 1 (6 * (2 * As + 2) / cz), ?_⟩
  intro Cflat hCflat
  have hC1 : 1 ≤ Cflat := le_trans (le_max_left _ _) hCflat
  have hC2 : 6 * (2 * As + 2) / cz ≤ Cflat := le_trans (le_max_right _ _) hCflat
  obtain ⟨K1, x01, hK1, hx01, hS⟩ := hSmall As Bt C cX hAs hBt hC hcX
  obtain ⟨K2, x02, hK2, hx02, hP⟩ :=
    hSparse cz Cz x1 hcz hZAt As A Bq Bt C κ ϑ cX hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hC1 hC2
  refine ⟨K1 + K2, max x01 x02, ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα hβ1 hβ2
  have hx1 : x01 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x02 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  obtain ⟨hαs, hαb⟩ := hAdm x κ M α hMpos hα
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hR : 0 ≤ M * N * Real.log x ^ Bt := by
    have := Real.rpow_nonneg hlog Bt
    positivity
  rw [hBand (M * N * Real.log x ^ Bt) (Real.log x ^ (-As)) M N P u q s0 χm χk Pset w α β hR]
  have h1 := hS x hx1 M N P u q s0 χm χk Pset w α β hs01 hM hN hMN hαs hαb hβ1 hβ2
  have h2 := hP x hx2 M N P u q s0 χm χk Pset w α β hq1 hqB hs01 hs0q hM hN hMN hP1 hP2 hPset hw hα
    hβ1 hβ2
  have e1 : (-2 : ℝ) * As + 2 * C + 4 + Bt = -(2 * Ad) := by rw [hAs_def]; ring
  have e2 : (3 : ℝ) - 2 * A + 2 * C = -(2 * Ad) := by rw [hA_def]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hs0 : (1 : ℝ) ≤ s0 := by exact_mod_cast hs01
  have hL : 0 ≤ Real.log x ^ (-(2 * Ad)) := Real.rpow_nonneg hlog _
  -- s0^(-2) ≤ s0^(-1)
  have h3 : K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 ≤ K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hK2 hL) (by linarith) (by nlinarith)
  calc _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ K1 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) + K2 * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by linarith
    _ = (K1 + K2) * Real.log x ^ (-(2 * Ad)) / (s0 : ℝ) := by ring

end Audit770FromParts
end


-- 原模块 MalArithmetic773
section
namespace MalWork773
open ArcsAL Complex Finset

lemma filt_pos (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = f p := by
  rw [Finsupp.filter_apply, ite_eq_left h]

lemma filt_neg (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = 0 := by
  rw [Finsupp.filter_apply, ite_eq_right h]

lemma sPart_eq_prod (Z : ℝ) (n : ℕ) :
    sPart Z n = (n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z)).prod (fun p k => p ^ k) := by
  unfold sPart Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos Z _ p (Finset.mem_filter.mp hp).2]

lemma sPart_factorization (Z : ℝ) (n : ℕ) :
    (sPart Z n).factorization = n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z) := by
  rw [sPart_eq_prod]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (sPart_ne_zero Z n) hn.ne', sPart_factorization]
  intro p
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h]
  · rw [filt_neg Z _ p h]; exact Nat.zero_le _

theorem srprod (Z : ℝ) (n : ℕ) : sPart Z n * rPart Z n = n := by
  unfold rPart
  exact Nat.mul_div_cancel' (sPart_dvd Z n)

theorem roughr (Z : ℝ) (n : ℕ) : ArcsMS.RZ Z (rPart Z n) = 1 := by
  unfold ArcsMS.RZ
  rw [ite_eq_left]
  intro p hp
  by_contra hle
  push_neg at hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ rPart Z n := Nat.dvd_of_mem_primeFactors hp
  have hr0 : rPart Z n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hfac : (rPart Z n).factorization p = 0 := by
    unfold rPart
    rw [Nat.factorization_div (sPart_dvd Z n), sPart_factorization, Finsupp.coe_tsub, Pi.sub_apply,
      filt_pos Z _ p hle, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hpr hr0).mp hdvd
  omega

theorem smooths (Z : ℝ) (n p : ℕ) (hp : p ∈ (sPart Z n).primeFactors) : (p : ℝ) ≤ Z := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : (sPart Z n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpr (sPart_ne_zero Z n)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [sPart_factorization] at h0
  by_contra h
  exact h0 (filt_neg Z _ p h)

/-- `sPart Z (a * b) = a` when every prime of `a` is `≤ Z` and every prime of `b` is `> Z`. -/
lemma sPart_split (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hB : ∀ p ∈ b.primeFactors, Z < (p : ℝ)) :
    sPart Z (a * b) = a := by
  apply Nat.eq_of_factorization_eq (sPart_ne_zero Z _) ha
  intro p
  rw [sPart_factorization, Nat.factorization_mul ha hb]
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h, Finsupp.add_apply]
    have : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact absurd (hB p hm) (not_lt.mpr h)
    omega
  · rw [filt_neg Z _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)


lemma smooth_of_fixed (Z : ℝ) (a : ℕ) (ha : sPart Z a = a) :
    ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  exact smooths Z a p (ha.symm ▸ hp)

lemma fixed_of_smooth (Z : ℝ) (a : ℕ) (ha : a ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) : sPart Z a = a := by
  simpa using sPart_split Z a 1 ha one_ne_zero hA (by simp)

lemma smooth_dvd_sPart (Z : ℝ) (a n : ℕ) (ha : a ≠ 0) (hn : n ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hd : a ∣ n) : a ∣ sPart Z n := by
  rw [← Nat.factorization_le_iff_dvd ha (sPart_ne_zero Z n), sPart_factorization]
  have hf := (Nat.factorization_le_iff_dvd ha hn).mpr hd
  intro p
  by_cases hp : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p hp]; exact hf p
  · rw [filt_neg Z _ p hp]
    have hz : a.factorization p = 0 := by
      by_contra h
      have hm : p ∈ a.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      exact hp (hA p hm)
    rw [hz]

lemma smooth_mul (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z)
    (hB : ∀ p ∈ b.primeFactors, (p : ℝ) ≤ Z) :
    ∀ p ∈ (a*b).primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · exact hA p (Nat.mem_primeFactors.mpr ⟨hpr, h, ha⟩)
  · exact hB p (Nat.mem_primeFactors.mpr ⟨hpr, h, hb⟩)

lemma smooth_div (Z : ℝ) (n a : ℕ) (ha : a ≠ 0) (hn : n ≠ 0) (hd : a ∣ n)
    (hN : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Z) :
    ∀ p ∈ (n/a).primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hd' : n/a ∣ n := Nat.div_dvd_of_dvd hd
  exact hN p (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd', hn⟩)

lemma rough_pos (Z : ℝ) (n : ℕ) (hn : n ≠ 0) : 0 < rPart Z n := by
  have hh := srprod Z n
  have : rPart Z n ≠ 0 := by intro h; rw [h, mul_zero] at hh; exact hn hh.symm
  omega

lemma rough_of_RZ (Z : ℝ) (d : ℕ) (hd : ArcsMS.RZ Z d = 1) :
    ∀ p ∈ d.primeFactors, Z < (p : ℝ) := by
  unfold ArcsMS.RZ at hd
  split_ifs at hd with h
  · exact h
  · norm_num at hd

lemma split_parts (Z : ℝ) (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hD : ArcsMS.RZ Z d = 1) :
    sPart Z (a*d) = a ∧ rPart Z (a*d) = d := by
  have hs := sPart_split Z a d ha hd hA (rough_of_RZ Z d hD)
  exact ⟨hs, by simp [rPart, hs, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]⟩

lemma s0_smooth (Z : ℝ) (q s0 : ℕ) (hq : 0 < q) (hqZ : (q : ℝ) < Z)
    (hs : ∀ p ∈ s0.primeFactors, p ∣ q) :
    ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z := by
  intro p hp
  have hpq := Nat.le_of_dvd hq (hs p hp)
  exact (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq).trans hqZ.le

lemma drop_coprime (q s0 m : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    (if s0 ∣ m ∧ Nat.Coprime (m/s0) q then z * χ (m/s0 : ℕ) else 0) =
      if s0 ∣ m then z * χ (m/s0 : ℕ) else 0 := by
  classical
  by_cases hd : s0 ∣ m
  · by_cases hc : Nat.Coprime (m/s0) q
    · simp [hd, hc]
    · have hz : χ (m/s0 : ℕ) = 0 := by
        apply MulChar.map_nonunit
        simpa only [ZMod.isUnit_iff_coprime] using hc
      simp [hd, hc, hz]
  · simp [hd]

lemma phase_mul (h d : ℕ) (w : ℝ) :
    ((h*d : ℕ) : ℂ) ^ ((w : ℂ)*I) =
      (h : ℂ)^((w : ℂ)*I) * (d : ℂ)^((w : ℂ)*I) := by
  simpa only [Nat.cast_mul] using Complex.natCast_mul_natCast_cpow h d ((w : ℂ)*I)

lemma phase_add (m : ℕ) (hm : 0 < m) (v t : ℝ) :
    (m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I) = (m : ℂ)^(((t+v : ℝ) : ℂ)*I) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hm.ne')]
  congr 1
  push_cast
  ring

lemma phase_norm (h : ℕ) (hh : 0 < h) (w : ℝ) : ‖(h : ℂ)^((w : ℂ)*I)‖ = 1 := by
  have he : (h : ℂ) = ((h : ℝ) : ℂ) := by simp
  rw [he, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hh)]
  simp

end MalWork773
end


-- 原模块 MalBlocks773
section
namespace MalWork773
open ArcsAL Complex Finset

noncomputable def block (M1 M2 U : ℝ) (h : ℕ) : Finset ℕ :=
  Icc (⌊max (M1 / (h : ℝ)) U⌋₊ + 1) ⌊M2 / (h : ℝ)⌋₊

noncomputable def smoothIndices (Z : ℝ) (J s0 : ℕ) : Finset ℕ :=
  (Icc 1 J).filter (fun s => sPart Z (s0*s) = s0*s)

noncomputable def sourceTerm (Z U M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ) (m : ℕ) : ℂ :=
  if s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) then
    g (sPart Z m) * ((ArithmeticFunction.moebius (rPart Z m) : ℤ) : ℂ) *
      χ (m/s0 : ℕ) * (m : ℂ)^((w : ℂ)*I)
  else 0

noncomputable def innerTerm (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ)^((w : ℂ)*I)

noncomputable def outerTerm (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (s : ℕ) : ℂ :=
  g (s0*s) * χ s * ((s0*s : ℕ) : ℂ)^((w : ℂ)*I)

lemma source_nonzero (Z U M1 M2 : ℝ) (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (m : ℕ) (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
  unfold sourceTerm at hne
  split_ifs at hne with h
  · exact h
  · exact (hne rfl).elim

lemma block_pos (M1 M2 U : ℝ) (h d : ℕ) (hd : d ∈ block M1 M2 U h) : 0 < d := by
  have := (mem_Icc.mp hd).1
  omega

lemma mem_block (M1 M2 U : ℝ) (h d : ℕ) (hh : 0 < h) (hU : 0 ≤ U) :
    d ∈ block M1 M2 U h ↔ M1 < (h : ℝ)*(d : ℝ) ∧
      (h : ℝ)*(d : ℝ) ≤ M2 ∧ U < (d : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha : 0 ≤ max (M1/(h : ℝ)) U := hU.trans (le_max_right _ _)
  constructor
  · intro hd
    have hdp := block_pos M1 M2 U h d hd
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hd
    have hleft : max (M1/(h : ℝ)) U < (d : ℝ) :=
      (Nat.floor_lt ha).mp (by omega)
    have hright : (d : ℝ) ≤ M2/(h : ℝ) := (Nat.le_floor_iff' hdp.ne').mp hhi
    exact ⟨(div_lt_iff₀ hh').mp (lt_of_le_of_lt (le_max_left _ _) hleft) |>.trans_eq (mul_comm _ _),
      by nlinarith [(le_div_iff₀ hh').mp hright], lt_of_le_of_lt (le_max_right _ _) hleft⟩
  · rintro ⟨hleft, hright, hdu⟩
    have hdpos : 0 < d := by exact_mod_cast (lt_of_le_of_lt hU hdu)
    apply mem_Icc.mpr
    constructor
    · have hmax : max (M1/(h : ℝ)) U < (d : ℝ) :=
        max_lt ((div_lt_iff₀ hh').mpr (by nlinarith)) hdu
      have := (Nat.floor_lt ha).mpr hmax
      omega
    · exact (Nat.le_floor_iff' hdpos.ne').mpr ((le_div_iff₀ hh').mpr (by nlinarith))

lemma source_at_product (Z U M1 M2 : ℝ) (s0 s d q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hs : 0 < s) (hd : 0 < d)
    (hsm : sPart Z (s0*s) = s0*s) (hr : ArcsMS.RZ Z d = 1)
    (hI : M1 < ((s0*s*d : ℕ) : ℝ) ∧ ((s0*s*d : ℕ) : ℝ) ≤ M2 ∧ U < (d : ℝ)) :
    sourceTerm Z U M1 M2 s0 q χ g w (s0*s*d) =
      outerTerm s0 q χ g w s * innerTerm Z w q χ d := by
  have hp := split_parts Z (s0*s) d (Nat.mul_pos hs0 hs).ne' hd.ne'
    (smooth_of_fixed Z _ hsm) hr
  have hdiv : s0 ∣ s0*s*d := by exact ⟨s*d, by ring⟩
  have he : (s0*s*d)/s0 = s*d := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs0]
  unfold sourceTerm outerTerm innerTerm
  rw [hp.1, hp.2, ite_eq_left ⟨hdiv, hI.1, hI.2.1, hI.2.2⟩, he]
  have hc : χ (s*d : ℕ) = χ s * χ d := by rw [Nat.cast_mul, map_mul]
  rw [hc, phase_mul, hr, Complex.ofReal_one]
  ring

lemma source_eq_product (Z U M1 M2 : ℝ) (s0 q m : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z)
    (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    sourceTerm Z U M1 M2 s0 q χ g w m =
      outerTerm s0 q χ g w (sPart Z m/s0) * innerTerm Z w q χ (rPart Z m) := by
  have hc := source_nonzero Z U M1 M2 s0 q χ g w m hne
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hc.1
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  have hem : s0*(sPart Z m/s0)*rPart Z m = m := by rw [he, srprod]
  have hs : 0 < sPart Z m/s0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0
  have hfixed : sPart Z (s0*(sPart Z m/s0)) = s0*(sPart Z m/s0) := by
    rw [he]; exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
  have hI : M1 < ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ∧
      ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
    rw [hem]; exact hc.2
  have h := source_at_product Z U M1 M2 s0 (sPart Z m/s0) (rPart Z m) q χ g w hs0 hs
    (rough_pos Z m hm.ne') hfixed (roughr Z m) hI
  rwa [hem] at h

end MalWork773
end


-- 原模块 MalReindex773
section
namespace MalWork773
open ArcsAL Complex Finset

lemma reconstruct (Z : ℝ) (s0 m : ℕ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) (hd : s0 ∣ m) :
    s0*(sPart Z m/s0) = sPart Z m ∧ 0 < sPart Z m/s0 ∧
      s0*(sPart Z m/s0)*rPart Z m = m := by
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hd
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  exact ⟨he, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0,
    by rw [he, srprod]⟩

lemma inner_nonzero_rough (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ)
    (hne : innerTerm Z w q χ d ≠ 0) : ArcsMS.RZ Z d = 1 := by
  have hr : (ArcsMS.RZ Z d : ℂ) ≠ 0 := by
    intro h
    apply hne
    simp [innerTerm, h]
  unfold ArcsMS.RZ at hr ⊢
  by_cases h : ∀ p ∈ d.primeFactors, Z < (p : ℝ)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h] at hr
    exact (hr (by rfl)).elim

lemma reindex_source (Z U M M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hM : 0 < M) (hM2 : M2 ≤ 2*M) (hU : 0 ≤ U) (hs0 : 0 < s0)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) :
    ∑ m ∈ Icc 1 ⌊2*M⌋₊, sourceTerm Z U M1 M2 s0 q χ g w m =
      ∑ s ∈ smoothIndices Z ⌊2*M⌋₊ s0, outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 U (s0*s), innerTerm Z w q χ d := by
  classical
  let J : ℕ := ⌊2*M⌋₊
  let S := smoothIndices Z J s0
  let T := S.sigma (fun s => block M1 M2 U (s0*s))
  have hfwd (m : ℕ) (hm : m ∈ Icc 1 J)
      (hn : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
      (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ T := by
    have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
    have hmpos : 0 < m := (mem_Icc.mp hm).1
    obtain ⟨he, hsp, hem⟩ := reconstruct Z s0 m hs0 hmpos hS hc.1
    have hsle : sPart Z m/s0 ≤ J :=
      (Nat.div_le_self _ _).trans ((Nat.le_of_dvd hmpos (sPart_dvd Z m)).trans (mem_Icc.mp hm).2)
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hsp, hsle⟩, ?_⟩
      rw [he]
      exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
    · apply (mem_block M1 M2 U (s0*(sPart Z m/s0)) (rPart Z m)
        (Nat.mul_pos hs0 hsp) hU).mpr
      have hr : (s0 : ℝ)*((sPart Z m/s0 : ℕ) : ℝ)*(rPart Z m : ℝ) = (m : ℝ) := by exact_mod_cast hem
      simpa only [Nat.cast_mul, ← mul_assoc, hr] using hc.2
  trans ∑ p ∈ T, outerTerm s0 q χ g w p.1 * innerTerm Z w q χ p.2
  · apply sum_bij_ne_zero
      (fun m _ _ => (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)))
    · exact hfwd
    · intro m hm hn n hnm hnn heq
      have hmpos : 0 < m := (mem_Icc.mp hm).1
      have hnpos : 0 < n := (mem_Icc.mp hnm).1
      have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
      have hcn := source_nonzero Z U M1 M2 s0 q χ g w n hnn
      have hmrec := (reconstruct Z s0 m hs0 hmpos hS hc.1).2.2
      have hnrec := (reconstruct Z s0 n hs0 hnpos hS hcn.1).2.2
      have he1 : sPart Z m/s0 = sPart Z n/s0 := congrArg Sigma.fst heq
      have he2 : rPart Z m = rPart Z n := congrArg Sigma.snd heq
      rw [he1, he2, hnrec] at hmrec
      exact hmrec.symm
    · intro p hp hn
      obtain ⟨hsS, hdI⟩ := mem_sigma.mp hp
      obtain ⟨hsI, hsmooth⟩ := mem_filter.mp hsS
      have hspos : 0 < p.1 := (mem_Icc.mp hsI).1
      have hdpos := block_pos M1 M2 U (s0*p.1) p.2 hdI
      have hr := inner_nonzero_rough Z w q χ p.2 (right_ne_zero_of_mul hn)
      have hhpos := Nat.mul_pos hs0 hspos
      have hparts := split_parts Z (s0*p.1) p.2 hhpos.ne' hdpos.ne'
        (smooth_of_fixed Z _ hsmooth) hr
      have hb := (mem_block M1 M2 U (s0*p.1) p.2 hhpos hU).mp hdI
      have hmr : ((s0*p.1*p.2 : ℕ) : ℝ) ≤ 2*M := by
        simpa only [Nat.cast_mul] using hb.2.1.trans hM2
      have hmpos : 0 < s0*p.1*p.2 := Nat.mul_pos hhpos hdpos
      have hmI : s0*p.1*p.2 ∈ Icc 1 J :=
        mem_Icc.mpr ⟨hmpos, (Nat.le_floor_iff' hmpos.ne').mpr hmr⟩
      have hI : M1 < ((s0*p.1*p.2 : ℕ) : ℝ) ∧ ((s0*p.1*p.2 : ℕ) : ℝ) ≤ M2 ∧ U < (p.2 : ℝ) := by
        simpa only [Nat.cast_mul] using hb
      have heq := source_at_product Z U M1 M2 s0 p.1 p.2 q χ g w hs0 hspos hdpos hsmooth hr hI
      refine ⟨s0*p.1*p.2, hmI, heq.symm ▸ hn, ?_⟩
      apply Sigma.ext
      · rw [hparts.1, Nat.mul_div_cancel_left _ hs0]
      · simpa only [heq_iff_eq] using hparts.2
    · intro m hm hn
      exact source_eq_product Z U M1 M2 s0 q m χ g w hs0 (mem_Icc.mp hm).1 hS hn
  · change (∑ p ∈ S.sigma _, _) = _
    rw [← sum_sigma' S (fun s => block M1 M2 U (s0*s))
      (fun s d => outerTerm s0 q χ g w s * innerTerm Z w q χ d)]
    apply sum_congr rfl
    intro s hs
    exact (mul_sum _ _ _).symm

lemma mal_source (x κ M t : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ)
    (v M1 M2 : ℝ) (g : ℕ → ℂ) (hM : 0 < M) (hM1 : M ≤ M1)
    (hα : ∀ m : ℤ, α m = if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
      (m : ℂ)^((v : ℂ)*I) * g (sPart (Real.exp (Real.log x^(1-κ))) m.toNat) *
        ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m.toNat) : ℤ) : ℂ) *
        (if x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m.toNat : ℝ) then 1 else 0)
      else 0) :
    Mal M q s0 χ α t = (M : ℂ)⁻¹ *
      ∑ m ∈ Icc 1 ⌊2*M⌋₊,
        sourceTerm (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M1 M2 s0 q χ g (t+v) m := by
  classical
  unfold Mal ArcsMV.dpoly
  congr 1
  apply sum_congr rfl
  intro m hm
  dsimp only
  rw [drop_coprime]
  rw [hα (m : ℤ)]
  simp only [Int.cast_natCast, Int.toNat_natCast, sourceTerm]
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  by_cases hd : s0 ∣ m
  · by_cases hI : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · by_cases hU : x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)
      · rw [ite_eq_left hd, ite_eq_left hI, ite_eq_left hU, ite_eq_left ⟨hd, hI.1, hI.2, hU⟩]
        simp only [mul_one]
        have hp := phase_add m hmpos v t
        calc
          _ = (g (sPart (Real.exp (Real.log x^(1-κ))) m) *
            ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m) : ℤ) : ℂ) * χ (m/s0 : ℕ)) *
            ((m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I)) := by ring
          _ = _ := by rw [hp]
      · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
        rw [ite_eq_left hd, ite_eq_left hI, ite_eq_right hU, ite_eq_right hn]
        simp only [mul_zero, zero_mul]
    · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
      rw [ite_eq_left hd, ite_eq_right hI, ite_eq_right hn]
      simp only [zero_mul]
  · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
    rw [ite_eq_right hd, ite_eq_right hn]
    simp only [zero_mul]

end MalWork773
end


-- 原模块 MalRanges773
section
namespace MalWork773
open Filter Asymptotics

lemma eventually_ranges (B κ : ℝ) (hB : 0 < B) (hκ : κ < 1) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 1 + Real.log 4 ≤ Real.log x ∧
      Real.log x ^ B < Real.exp (Real.log x ^ (1-κ)) ∧
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
  have hc : 0 < 1-κ := by linarith
  have ho := (isLittleO_log_rpow_atTop hc).const_mul_left B
  have he := ho.def (by norm_num : 0 < (1/2 : ℝ))
  have hl : ∀ᶠ L : ℝ in atTop, L ^ B < Real.exp (L ^ (1-κ)) := by
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with L hh hL
    have hLpos : 0 < L := by linarith
    have hpow : 0 < L ^ (1-κ) := Real.rpow_pos_of_pos hLpos _
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB.le hlog),
      abs_of_pos hpow] at hh
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hu : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1/6 : ℝ) ≤ x ^ (1/5 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/30 : ℝ))).eventually
      (eventually_ge_atTop (2 : ℝ))
    filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hh hx
    calc
      2 * x ^ (1/6 : ℝ) ≤ x ^ (1/30 : ℝ) * x ^ (1/6 : ℝ) :=
        mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx.le _)
      _ = x ^ (1/5 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  filter_upwards [Real.tendsto_log_atTop.eventually hl, hu,
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 + Real.log 4))]
    with x hx1 hx2 hx3 hx4
  exact ⟨hx3, hx4, hx1, hx2⟩

lemma frequency_bound (x t v : ℝ) (hx : 2 ≤ x) (ht : |t| ≤ x ^ (2 : ℝ))
    (hv : |v| ≤ x) : |t+v| ≤ x ^ (3 : ℝ) := by
  norm_num only [Real.rpow_ofNat] at ht ⊢
  have h0 : 0 ≤ x := by linarith
  have hsq : x ≤ x^2 := by nlinarith
  have hcub : x^2+x ≤ x^3 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ x^2) (by linarith : 0 ≤ x-2)]
  exact (abs_add_le t v).trans ((add_le_add ht hv).trans hcub)

lemma harmonic_full (x M : ℝ) (hx : 0 < x) (hlog : 1 + Real.log 4 ≤ Real.log x)
    (hM : 0 < M) (hMx : M ≤ 2*x) :
    ∑ j ∈ Finset.Icc 1 ⌊2*M⌋₊, (1/(j : ℝ)) ≤ 2 * Real.log x := by
  let J : ℕ := ⌊2*M⌋₊
  have hJ : (J : ℝ) ≤ 4*x := (Nat.floor_le (by positivity : 0 ≤ 2*M)).trans (by linarith)
  have hlog0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hz : J = 0
  · change (∑ j ∈ Finset.Icc 1 J, 1/(j : ℝ)) ≤ _
    simp only [hz, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), Finset.sum_empty]
    linarith
  · have hJp : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    calc
      _ = (harmonic J : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, J]
      _ ≤ 1 + Real.log J := harmonic_le_one_add_log J
      _ ≤ 1 + Real.log (4*x) := add_le_add_right (Real.log_le_log hJp hJ) 1
      _ = 1 + (Real.log 4 + Real.log x) := by rw [Real.log_mul (by norm_num) hx.ne']
      _ ≤ 2 * Real.log x := by linarith

end MalWork773
end


-- 原模块 MalEstimate773
section
namespace MalWork773
open ArcsAL Complex Finset

lemma block_bound (x κ M M1 M2 w A Km : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hM1 : M ≤ M1) (hM2 : M2 ≤ 2*M) (hx : 1 ≤ x)
    (hU : 2*x^(1/6 : ℝ) ≤ x^(1/5 : ℝ))
    (hMel : ∀ D : ℝ, x^(1/6 : ℝ) ≤ D → D ≤ 2*x → ∀ a b : ℝ,
      D ≤ a → b ≤ 2*D →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          Km * D * Real.log x^(-A)) :
    ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A) := by
  intro h hh
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hD : 0 < M/(h : ℝ) := div_pos hM hp
  have hDupper : M/(h : ℝ) ≤ 2*x := (div_le_self hM.le h1).trans hMx
  have hU0 : 0 ≤ x^(1/5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  let a0 : ℝ := max (M1/(h : ℝ)) (x^(1/5 : ℝ))
  let a : ℝ := (⌊a0⌋₊ + 1 : ℕ)
  let b : ℝ := M2/(h : ℝ)
  have ha0 : 0 ≤ a0 := hU0.trans (le_max_right _ _)
  have halt : a0 < a := by simpa only [a, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a0
  have hDa : M/(h : ℝ) ≤ a :=
    (div_le_div_of_nonneg_right hM1 hp.le).trans ((le_max_left _ _).trans halt.le)
  have hb : b ≤ 2*(M/(h : ℝ)) := by
    dsimp [b]
    calc M2/(h : ℝ) ≤ (2*M)/(h : ℝ) := div_le_div_of_nonneg_right hM2 hp.le
         _ = _ := by ring
  have ha : ⌈a⌉₊ = ⌊a0⌋₊+1 := Nat.ceil_natCast _
  by_cases hne : (block M1 M2 (x^(1/5 : ℝ)) h).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hi := (mem_block M1 M2 (x^(1/5 : ℝ)) h d hh hU0).mp hd
    have hd2 : (d : ℝ) ≤ 2*(M/(h : ℝ)) := by
      calc (d : ℝ) ≤ M2/(h : ℝ) := (le_div_iff₀ hp).mpr (by nlinarith [hi.2.1])
           _ ≤ _ := hb
    have hDlower : x^(1/6 : ℝ) ≤ M/(h : ℝ) := by linarith [hi.2.2]
    have hm := hMel (M/(h : ℝ)) hDlower hDupper a b hDa hb
    have he : Icc ⌈a⌉₊ ⌊b⌋₊ = block M1 M2 (x^(1/5 : ℝ)) h := by rw [ha]; rfl
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Km 0) hD.le) (Real.rpow_nonneg hlog0 _))
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right Km 0) hD.le) (Real.rpow_nonneg hlog0 _)

lemma outer_norm (s0 q : ℕ) (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hg : ∀ n, ‖g n‖ ≤ 1) : ∀ s : ℕ, 0 < s →
      ‖outerTerm s0 q χ g w s‖ ≤ 1 := by
  intro s hs
  unfold outerTerm
  rw [norm_mul, norm_mul, phase_norm _ (Nat.mul_pos hs0 hs), mul_one]
  simpa using mul_le_mul (hg _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one

lemma assemble_bound (x κ M M1 M2 w A Km : ℝ) (q s0 : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hx : 0 < x) (hlog : 1+Real.log 4 ≤ Real.log x) (hs0 : 0 < s0)
    (hg : ∀ n, ‖g n‖ ≤ 1)
    (hb : ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A)) :
    ‖(M : ℂ)⁻¹ *
      ∑ s ∈ smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0,
        outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (2*max Km 0) * Real.log x^(1-A)/(s0 : ℝ) := by
  classical
  let S := smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0
  have hs0r : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hlog0 : 0 < Real.log x := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hkn : 0 ≤ max Km 0 := le_max_right _ _
  have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0.le _
  have hsum : ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
          innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) *
        ∑ s ∈ S, (1/(s : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hsp : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hsr : (0 : ℝ) < s := by exact_mod_cast hsp
    rw [norm_mul]
    calc
      _ ≤ 1 * (max Km 0 * (M/((s0*s : ℕ) : ℝ)) * Real.log x^(-A)) :=
        mul_le_mul (outer_norm s0 q χ g w hs0 hg s hsp) (hb (s0*s) (Nat.mul_pos hs0 hsp))
          (norm_nonneg _) zero_le_one
      _ = _ := by push_cast; field_simp <;> ring
  have hH : ∑ s ∈ S, (1/(s : ℝ)) ≤ 2*Real.log x := by
    calc
      _ ≤ ∑ s ∈ Icc 1 ⌊2*M⌋₊, (1/(s : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro s _ _; positivity
      _ ≤ _ := harmonic_full x M hx hlog hM hMx
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  calc
    _ ≤ M⁻¹ * ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ((max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) * (2*Real.log x)) :=
      mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hH (by positivity))) (by positivity)
    _ = _ := by
      have he : Real.log x^(-A) * Real.log x = Real.log x^(1-A) := by
        calc
          _ = Real.log x^(-A) * Real.log x^(1 : ℝ) := by rw [Real.rpow_one]
          _ = Real.log x^(-A+1) := (Real.rpow_add hlog0 (-A) 1).symm
          _ = _ := by congr 1; ring
      calc
        _ = (2*max Km 0) * (Real.log x^(-A) * Real.log x)/(s0 : ℝ) := by field_simp <;> ring
        _ = _ := by rw [he]

end MalWork773
end


-- 原模块 MalPointProof773
section
namespace MalWork773
open ArcsAL Complex Finset

theorem malPoint : ArcsALPlan.MalPoint := by
  intro hMellin B A κ hB hA hκ hκ1
  obtain ⟨Km, xm, hm⟩ := hMellin (1/6) B 3 κ A (by norm_num) hB (by norm_num) hκ hκ1 hA
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_ranges B κ hB hκ1)
  refine ⟨2*max Km 0, max 1 (max xm xr), by positivity, le_max_left _ _, ?_⟩
  intro x hx M t q s0 χ α hM hMx hq hqb hs0 hs0p hAdm ht
  have hxm : xm ≤ x := (le_max_left xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  have hxxr : xr ≤ x := (le_max_right xm xr).trans ((le_max_right 1 (max xm xr)).trans hx)
  obtain ⟨hx2, hlog, hqZ, hU⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hs0pos : 0 < s0 := hs0
  have hS := s0_smooth (Real.exp (Real.log x^(1-κ))) q s0 hq (hqb.trans_lt hqZ) hs0p
  obtain ⟨v, M1, M2, g, hv, hM1, h12, hM2, hg, hα⟩ := hAdm
  have hf := frequency_bound x t v hx2 ht hv
  have hb := block_bound x κ M M1 M2 (t+v) A Km q χ hM hMx hM1 hM2 (by linarith) hU
    (fun D hD hD2 a b ha hb => by
      exact hm x hxm D hD hD2 a b ha hb q χ hq hqb (t+v) hf)
  rw [mal_source x κ M t q s0 χ α v M1 M2 g hM hM1 hα,
    reindex_source (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M M1 M2 s0 q χ g (t+v)
      hM hM2 (Real.rpow_nonneg hxpos.le _) hs0pos hS]
  exact assemble_bound x κ M M1 M2 (t+v) A Km q s0 χ g hM hMx hxpos hlog hs0pos hg hb

end MalWork773
end


-- 原模块 MvMajProof772
section
/-!
# unit: proof of `ArcsALPlan.MvMajFromCoef` (node n17; the paper lines 1062-1066)

`MvMajFromCoef := CoefBound → Tau2 → MV → MvMajBody`, with the three inputs as hypotheses.

Chain, with `L = log x`, `P = M N`, `J = ⌊4P⌋₊`, `k = J / s0` (natural division):
* CoefBound rewrites `Mal · Nbe` as `dpoly J a`, with `‖a n‖ ≤ L^C τ(n/s0)/P` on `s0 ∣ n`, else `0`.
* MV: `∫ ≤ (T + 4J(1 + log J)) Σ_{n ≤ J} ‖a n‖²`.
* Reindexing `n = s0 j`: `Σ_{n ≤ J} ‖a n‖² ≤ (L^C/P)² Σ_{j ≤ k} τ(j)²`.
* `k = 0`: the sum is `0`. `k ≥ 1`: Tau2 at `T = k` gives `Σ_{j ≤ k} τ(j)² ≤ k(1 + log k)³`,
 with `k ≤ 4P/s0` and `1 + log k ≤ 1 + log J ≤ 2L` once `x ≥ 4e·cX` (then `J ≤ x · x/e`).
* `4J(1 + log J) ≤ 32 P L`, and `T + 32 P L ≤ 32 L (P + T)` for `L ≥ 1`.
Hence `K = 1024`, `x0 = max(e, 4e·cX)`, depending only on `cX`.
-/

open Finset ArcsMV ArcsAL ArcsALPlan

namespace MvMajProof772

/-- Reindexing a sum over the multiples of `s0` in `[1, J]` by `n = s0 j`. -/
theorem sum_dvd_reindex (s0 : ℕ) (g : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Icc 1 J, (if s0 ∣ n then g (n / s0) else 0) =
      ∑ j ∈ Icc 1 (J / s0), g j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ J + 1 by omega), ih, Nat.succ_div]
    by_cases h : s0 ∣ J + 1
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 (J / s0))]
    · simp only [h, ↓reduceIte, add_zero]

/-- Sum of squares of coefficients bounded by `B τ(n/s0)` on multiples of `s0` and vanishing elsewhere. -/
theorem sum_sq_le (J s0 : ℕ) (a : ℕ → ℂ) (B : ℝ)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤
      B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
  calc ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2
      ≤ ∑ n ∈ Icc 1 J,
          (if s0 ∣ n then (B * (((n / s0).divisors.card : ℕ) : ℝ)) ^ 2 else 0) := by
        apply Finset.sum_le_sum
        intro n _
        have h1 := h n
        by_cases hn : s0 ∣ n
        · simp only [hn, ↓reduceIte] at h1 ⊢
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        · simp only [hn, ↓reduceIte] at h1 ⊢
          have h2 : ‖a n‖ = 0 := le_antisymm h1 (norm_nonneg _)
          rw [h2]
          norm_num
    _ = ∑ j ∈ Icc 1 (J / s0), (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2 :=
        sum_dvd_reindex s0 (fun j => (B * ((j.divisors.card : ℕ) : ℝ)) ^ 2) J
    _ = B ^ 2 * ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- The analytic core: MV, Tau2 and the coefficient bound `B τ(n/s0) 1_{s0 ∣ n}`. -/
theorem core (hT2 : Tau2) (hMV : MV) (x cX P T0 T B : ℝ) (s0 J : ℕ) (a : ℕ → ℂ)
    (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hP : 0 < P) (hPx : P ≤ cX * x) (hJ : (J : ℝ) ≤ 4 * P) (hs0 : 1 ≤ s0)
    (hT : 0 ≤ T)
    (h : ∀ n : ℕ, ‖a n‖ ≤ if s0 ∣ n then B * (((n / s0).divisors.card : ℕ) : ℝ) else 0) :
    (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2) ≤
      1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
  have hxpos : 0 < x := by
    have : 0 < 4 * Real.exp 1 * cX := by positivity
    linarith
  have hmv := hMV J a T0 T hT
  have hS := sum_sq_le J s0 a B h
  have hS0 : 0 ≤ ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hs0pos : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hRHS0 : 0 ≤ 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
    positivity
  rcases Nat.eq_zero_or_pos (J / s0) with hk | hk
  · -- No multiple of `s0` lies in `[1, J]`: every coefficient vanishes.
    rw [hk] at hS
    have hI : Finset.Icc 1 0 = (∅ : Finset ℕ) := rfl
    rw [hI, Finset.sum_empty, mul_zero] at hS
    have hS' : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 = 0 := le_antisymm hS hS0
    rw [hS', mul_zero] at hmv
    linarith
  · -- `k = J / s0 ≥ 1`.
    have hsJ : s0 ≤ J := by
      have h1 := (Nat.le_div_iff_mul_le (show 0 < s0 by omega)).1 hk
      omega
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (le_trans hs0 hsJ)
    have hk1 : (1 : ℝ) ≤ ((J / s0 : ℕ) : ℝ) := by exact_mod_cast hk
    have htau := hT2 ((J / s0 : ℕ) : ℝ) hk1
    rw [Nat.floor_natCast] at htau
    have hkJ : ((J / s0 : ℕ) : ℝ) ≤ (J : ℝ) / s0 := Nat.cast_div_le
    have hk4 : ((J / s0 : ℕ) : ℝ) ≤ 4 * P / s0 :=
      le_trans hkJ (div_le_div_of_nonneg_right hJ hs0pos.le)
    -- `J ≤ x · (x / e)`, so `log J ≤ 2L - 1`.
    have hJx : (J : ℝ) ≤ x * (x / Real.exp 1) := by
      have h1 : 4 * cX ≤ x / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        linarith
      calc (J : ℝ) ≤ 4 * P := hJ
        _ ≤ 4 * (cX * x) := by linarith
        _ = x * (4 * cX) := by ring
        _ ≤ x * (x / Real.exp 1) := by gcongr
    have hlogJ : Real.log (J : ℝ) ≤ 2 * Real.log x - 1 := by
      have h1 := Real.log_le_log (by linarith) hJx
      rw [Real.log_mul hxpos.ne' (by positivity),
        Real.log_div hxpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hlogk : Real.log ((J / s0 : ℕ) : ℝ) ≤ Real.log (J : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self J s0)
    have hlogk0 : 0 ≤ Real.log ((J / s0 : ℕ) : ℝ) := Real.log_nonneg hk1
    have hlogJ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ1
    -- Tau2 at `T = k`.
    have hsum : ∑ j ∈ Icc 1 (J / s0), (((j.divisors.card : ℕ) : ℝ)) ^ 2 ≤
        4 * P / s0 * (2 * Real.log x) ^ 3 := by
      calc _ ≤ ((J / s0 : ℕ) : ℝ) * (1 + Real.log ((J / s0 : ℕ) : ℝ)) ^ 3 := htau
        _ ≤ 4 * P / s0 * (2 * Real.log x) ^ 3 := by
          gcongr
          linarith
    -- The length factor of MV.
    have hA : T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ T + 32 * P * Real.log x := by
      have h1 : 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) ≤ 4 * (4 * P) * (2 * Real.log x) := by
        gcongr
        linarith
      linarith
    have hA0 : 0 ≤ T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ)) := by positivity
    have hS2 : ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 ≤ B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3) :=
      le_trans hS (mul_le_mul_of_nonneg_left hsum (sq_nonneg B))
    have hL0 : 0 ≤ Real.log x := by linarith
    calc (∫ t in T0..(T0 + T), ‖dpoly J a t‖ ^ 2)
        ≤ (T + 4 * (J : ℝ) * (1 + Real.log (J : ℝ))) * ∑ n ∈ Icc 1 J, ‖a n‖ ^ 2 := hmv
      _ ≤ (T + 32 * P * Real.log x) * (B ^ 2 * (4 * P / s0 * (2 * Real.log x) ^ 3)) :=
          mul_le_mul hA hS2 hS0 (le_trans hA0 hA)
      _ = 32 * B ^ 2 * Real.log x ^ 3 * P * (T + 32 * P * Real.log x) / s0 := by ring
      _ ≤ 32 * B ^ 2 * Real.log x ^ 3 * P * (32 * Real.log x * (P + T)) / s0 := by
          gcongr
          nlinarith
      _ = 1024 * B ^ 2 * P ^ 2 * Real.log x ^ 4 / (s0 : ℝ) * (1 + T / P) := by
          field_simp
          ring

/-- `L^(2C+4) = (L^C)^2 L^4` for `L > 0`. -/
theorem rpow_split (L C : ℝ) (hL : 0 < L) :
    L ^ (2 * C + 4) = (L ^ C) ^ 2 * L ^ 4 := by
  rw [Real.rpow_add hL, mul_comm 2 C, Real.rpow_mul hL.le]
  norm_num

/-- The bound for an arbitrary function equal to `dpoly ⌊4MN⌋₊ a` with CoefBound's coefficient bound. -/
theorem bound_of_coef (hT2 : Tau2) (hMV : MV) (C x cX M N T0 T : ℝ) (s0 : ℕ) (a : ℕ → ℂ)
    (F : ℝ → ℂ) (hcX : 0 < cX) (hx : 4 * Real.exp 1 * cX ≤ x) (hL : 1 ≤ Real.log x)
    (hM : 0 < M) (hN : 0 < N) (hMN : M * N ≤ cX * x) (hs0 : 1 ≤ s0) (hT : 0 ≤ T)
    (hid : ∀ t : ℝ, F t = dpoly ⌊4 * (M * N)⌋₊ a t)
    (hbd : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) else 0) :
    (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) ≤
      1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
  have hP : 0 < M * N := mul_pos hM hN
  have hJ : ((⌊4 * (M * N)⌋₊ : ℕ) : ℝ) ≤ 4 * (M * N) := Nat.floor_le (by positivity)
  have hbd' : ∀ n : ℕ, ‖a n‖ ≤
      if s0 ∣ n then Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) else 0 := by
    intro n
    have h1 := hbd n
    by_cases hn : s0 ∣ n
    · simp only [hn, ↓reduceIte] at h1 ⊢
      calc ‖a n‖ ≤ Real.log x ^ C * (((n / s0).divisors.card : ℕ) : ℝ) / (M * N) := h1
        _ = Real.log x ^ C / (M * N) * (((n / s0).divisors.card : ℕ) : ℝ) := by ring
    · simp only [hn, ↓reduceIte] at h1 ⊢
      exact h1
  have hint : (∫ t in T0..(T0 + T), ‖F t‖ ^ 2) =
      ∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2 := by
    simp only [hid]
  rw [hint]
  have hcore := core hT2 hMV x cX (M * N) T0 T (Real.log x ^ C / (M * N)) s0
    ⌊4 * (M * N)⌋₊ a hcX hx hL hP hMN hJ hs0 hT hbd'
  have hLpos : 0 < Real.log x := by linarith
  calc (∫ t in T0..(T0 + T), ‖dpoly ⌊4 * (M * N)⌋₊ a t‖ ^ 2)
      ≤ 1024 * (Real.log x ^ C / (M * N)) ^ 2 * (M * N) ^ 2 * Real.log x ^ 4 / (s0 : ℝ) *
          (1 + T / (M * N)) := hcore
    _ = 1024 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
        rw [rpow_split (Real.log x) C hLpos]
        field_simp

/-- **n17** `ArcsALPlan.MvMajFromCoef`: `CoefBound → Tau2 → MV → MvMajBody`,
with `K = 1024` and `x0 = max(e, 4e·cX)`. -/
theorem main : MvMajFromCoef := by
  intro hCB hT2 hMV C cX hC hcX
  refine ⟨1024, max (Real.exp 1) (4 * Real.exp 1 * cX), ?_⟩
  intro x hx M N T0 T q s0 χm χk α β hs0 hM hN hMN hT hαs hαb hβs hβb
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxc : 4 * Real.exp 1 * cX ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxe
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  obtain ⟨hid, hbd⟩ := hCB C x M N hC hL1 hMpos hNpos q s0 χm χk α β hs0 hαs hαb hβs hβb
  exact bound_of_coef hT2 hMV C x cX M N T0 T s0 _
    (fun t => Mal M q s0 χm α t * Nbe N q χk β t) hcX hxc hL1 hMpos hNpos hMN hs0 hT hid hbd

end MvMajProof772
end


-- 原模块 MvMajRoot772
section
/-!
# unit: target root n9 `ArcsAL.MvMaj` (the paper lines 1062-1066)

`MvMaj := MV → MvMajBody`, from the frozen statements of
n15 `ArcsALPlan.CoefBound`, n16 `ArcsALPlan.Tau2` and n17 `ArcsALPlan.MvMajFromCoef`,
taken as hypotheses in that order. MV stays the target's own hypothesis.
-/

namespace MvMajRoot772

/-- **n9** `ArcsAL.MvMaj` from n15 (CoefBound), n16 (Tau2), n17 (MvMajFromCoef). -/
theorem root (h15 : ArcsALPlan.CoefBound) (h16 : ArcsALPlan.Tau2)
    (h17 : ArcsALPlan.MvMajFromCoef) : ArcsAL.MvMaj :=
  fun hMV => h17 h15 h16 hMV

end MvMajRoot772
end


-- 原模块 ArcL2Pins
section
/-!
# Pins of ArcL2, step 1 (the paper lines 214, 821-826, 1055). Statements only; no proofs.

Imports the frozen `ArcL2Targets` and through it `ArcL2Defs` (`ArcsAL.sPart`, `rPart`, `Adm`, `Mal`, `Nbe`),
`MsTargets`, `MsDefs` (`ArcsMS.RZ`), `ZsTargets`, `ZsDefs`, `MvTargets` and `MvDefs` (`ArcsMV.dpoly`).
Every declaration below is a closed `Prop` definition; none is assumed. `Pins` is their conjunction.
Declarations marked (added) are not in the module's list for step 1.

* line 214: `Z = exp(L^{1-κ})`, `U = x^{1/5}`; line 821-826: `m = s(m) r(m)`, admissibility;
 line 1055: `M_α^{(s_0)}` and `N_β`.
-/

namespace ArcsALPins

open ArcsAL

/-- `s(n) r(n) = n` for every real `Z` and every natural `n`, `n = 0` included. -/
def SRProd : Prop := ∀ (Z : ℝ) (n : ℕ), sPart Z n * rPart Z n = n

/-- `R_Z(r(n)) = 1`: every prime factor of `r(n)` exceeds `Z`, for every real `Z` and every natural `n`,
`n = 0` included. -/
def RoughR : Prop := ∀ (Z : ℝ) (n : ℕ), ArcsMS.RZ Z (rPart Z n) = 1

/-- (added) `s(n)` is `Z`-smooth: every prime factor of `sPart Z n` is at most `Z`. With `SRProd` and `RoughR`
this determines `s(n)` and `r(n)` for `n ≥ 1`. -/
def SmoothS : Prop := ∀ (Z : ℝ) (n : ℕ), ∀ p ∈ (sPart Z n).primeFactors, (p : ℝ) ≤ Z

/-- (added) `n = 0`: `sPart Z 0 = 1` (empty product), `rPart Z 0 = 0`, and `RZ Z 0 = 1` (vacuous). -/
def AtZero : Prop := ∀ Z : ℝ, sPart Z 0 = 1 ∧ rPart Z 0 = 0 ∧ ArcsMS.RZ Z 0 = 1

/-- Values. The first five are the module's (`p = Z` is smooth, so `RZ 5 5 = 0`); (added) `sPart 2 12 = 4`,
`rPart 2 12 = 3` (the full prime power `2^2` is taken). -/
def Values : Prop :=
  sPart 5 10 = 10 ∧ rPart 5 10 = 1 ∧ sPart 3 15 = 3 ∧ rPart 3 15 = 5 ∧ ArcsMS.RZ 5 5 = 0 ∧
    sPart 2 12 = 4 ∧ rPart 2 12 = 3

/-- `AdmConj`: the conjugate of an admissible coefficient is admissible (with `-v` and `conj ∘ g0`). -/
def AdmConj : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α → Adm x κ M (fun m : ℤ => starRingEnd ℂ (α m))

/-- (added) An admissible `α` is supported in `(M, 2M]` and bounded by `1`. -/
def AdmSize : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧ (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- `Nbe N q χ β t = N^{-1} dpoly ⌊2N⌋ (k ↦ β_k χ(k)) t`. -/
def NbeDef : Prop :=
  ∀ (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ),
    Nbe N q χ β t = ((N : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

/-- One-term value of `Mal`: `α` supported on one `m0 ∈ [1, 2M]` with `s0 ∣ m0`, `(m0/s0, q) = 1`. -/
def MalOne : Prop :=
  ∀ (M : ℝ) (q s0 m0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    1 ≤ m0 → (m0 : ℝ) ≤ 2 * M → s0 ∣ m0 → Nat.Coprime (m0 / s0) q →
      Mal M q s0 χ (fun m : ℤ => if m = (m0 : ℤ) then c else 0) t =
        ((M : ℂ))⁻¹ * (c * χ ((m0 / s0 : ℕ) : ZMod q) * (m0 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- (added) `Mal` of a one-term `α` at `m0` vanishes when `s0 ∤ m0`. -/
def MalOff : Prop :=
  ∀ (M : ℝ) (q s0 m0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    ¬ s0 ∣ m0 → Mal M q s0 χ (fun m : ℤ => if m = (m0 : ℤ) then c else 0) t = 0

/-- One-term value of `Nbe`: `β` supported on one `k0 ∈ [1, 2N]`. -/
def NbeOne : Prop :=
  ∀ (N : ℝ) (q k0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    1 ≤ k0 → (k0 : ℝ) ≤ 2 * N →
      Nbe N q χ (fun k : ℤ => if k = (k0 : ℤ) then c else 0) t =
        ((N : ℂ))⁻¹ * (c * χ (k0 : ZMod q) * (k0 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- `Mal = 0` when `s0 > 2M`. -/
def MalBig : Prop :=
  ∀ (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ),
    2 * M < (s0 : ℝ) → Mal M q s0 χ α t = 0

/-- (added) For `q = s0 = 1` the guard and the character are trivial: `Mal = M^{-1} dpoly ⌊2M⌋ α t`. -/
def MalTriv : Prop :=
  ∀ (M : ℝ) (χ : DirichletCharacter ℂ 1) (α : ℤ → ℂ) (t : ℝ),
    Mal M 1 1 χ α t = ((M : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * M⌋₊ (fun m : ℕ => α m) t

/-- The pins of step 1. -/
def Pins : Prop :=
  SRProd ∧ RoughR ∧ SmoothS ∧ AtZero ∧ Values ∧ AdmConj ∧ AdmSize ∧ NbeDef ∧ MalOne ∧ MalOff ∧
    NbeOne ∧ MalBig ∧ MalTriv

end ArcsALPins
end


-- 原模块 PinsProof759
section
/-! Proof of `ArcsALPins.Pins` (ArcL2, step 1). Fresh namespace `PinsProof759`. -/

namespace PinsProof759

open ArcsAL ArcsALPins Complex

lemma filt_pos (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = f p := by
  rw [Finsupp.filter_apply, ite_eq_left h]

lemma filt_neg (Z : ℝ) (f : ℕ →₀ ℕ) (p : ℕ) (h : ¬ (p : ℝ) ≤ Z) :
    (f.filter (fun q : ℕ => (q : ℝ) ≤ Z)) p = 0 := by
  rw [Finsupp.filter_apply, ite_eq_right h]

lemma sPart_eq_prod (Z : ℝ) (n : ℕ) :
    sPart Z n = (n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z)).prod (fun p k => p ^ k) := by
  unfold sPart Finsupp.prod
  rw [Finsupp.support_filter, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  simp only [filt_pos Z _ p (Finset.mem_filter.mp hp).2]

lemma sPart_factorization (Z : ℝ) (n : ℕ) :
    (sPart Z n).factorization = n.factorization.filter (fun p : ℕ => (p : ℝ) ≤ Z) := by
  rw [sPart_eq_prod]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

lemma sPart_ne_zero (Z : ℝ) (n : ℕ) : sPart Z n ≠ 0 := by
  unfold sPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

lemma sPart_dvd (Z : ℝ) (n : ℕ) : sPart Z n ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd (sPart_ne_zero Z n) hn.ne', sPart_factorization]
  intro p
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h]
  · rw [filt_neg Z _ p h]; exact Nat.zero_le _

theorem srprod : SRProd := fun Z n => by
  unfold rPart
  exact Nat.mul_div_cancel' (sPart_dvd Z n)

theorem roughr : RoughR := fun Z n => by
  unfold ArcsMS.RZ
  rw [ite_eq_left]
  intro p hp
  by_contra hle
  push_neg at hle
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ rPart Z n := Nat.dvd_of_mem_primeFactors hp
  have hr0 : rPart Z n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hfac : (rPart Z n).factorization p = 0 := by
    unfold rPart
    rw [Nat.factorization_div (sPart_dvd Z n), sPart_factorization, Finsupp.coe_tsub, Pi.sub_apply,
      filt_pos Z _ p hle, Nat.sub_self]
  have := (Nat.Prime.dvd_iff_one_le_factorization hpr hr0).mp hdvd
  omega

theorem smooths : SmoothS := fun Z n p hp => by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : (sPart Z n).factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hpr (sPart_ne_zero Z n)).mp
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [sPart_factorization] at h0
  by_contra h
  exact h0 (filt_neg Z _ p h)

theorem atzero : AtZero := fun Z => by
  refine ⟨?_, ?_, ?_⟩
  · simp [sPart]
  · simp [rPart, sPart]
  · simp [ArcsMS.RZ]

/-- `sPart Z (a * b) = a` when every prime of `a` is `≤ Z` and every prime of `b` is `> Z`. -/
lemma sPart_split (Z : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Z) (hB : ∀ p ∈ b.primeFactors, Z < (p : ℝ)) :
    sPart Z (a * b) = a := by
  apply Nat.eq_of_factorization_eq (sPart_ne_zero Z _) ha
  intro p
  rw [sPart_factorization, Nat.factorization_mul ha hb]
  by_cases h : (p : ℝ) ≤ Z
  · rw [filt_pos Z _ p h, Finsupp.add_apply]
    have : b.factorization p = 0 := by
      by_contra hne
      have hm : p ∈ b.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
      exact absurd (hB p hm) (not_lt.mpr h)
    omega
  · rw [filt_neg Z _ p h]
    by_contra hne
    have hm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (Ne.symm hne)
    exact h (hA p hm)

lemma pf_le {a : ℕ} (ha : a ≠ 0) (p : ℕ) (hp : p ∈ a.primeFactors) : p ≤ a :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.dvd_of_mem_primeFactors hp)

theorem values : Values := by
  have h10 : ∀ p ∈ (10 : ℕ).primeFactors, (p : ℝ) ≤ 5 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h1 : ∀ p ∈ (1 : ℕ).primeFactors, (5 : ℝ) < (p : ℝ) := by simp
  have h3 : ∀ p ∈ (3 : ℕ).primeFactors, (p : ℝ) ≤ 3 := by
    intro p hp
    have hle := pf_le (by norm_num) p hp
    exact_mod_cast hle
  have h5 : ∀ p ∈ (5 : ℕ).primeFactors, (3 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h4 : ∀ p ∈ (4 : ℕ).primeFactors, (p : ℝ) ≤ 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have h3' : ∀ p ∈ (3 : ℕ).primeFactors, (2 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hle := pf_le (by norm_num) p hp
    interval_cases p <;> first | (norm_num; done) | (exfalso; omega) | (exfalso; norm_num at hpr; done) | (exfalso; norm_num at hd; done)
  have s1 : sPart 5 10 = 10 := by
    have := sPart_split 5 10 1 (by norm_num) (by norm_num) h10 h1
    simpa using this
  have s2 : sPart 3 15 = 3 := by
    have := sPart_split 3 3 5 (by norm_num) (by norm_num) h3 h5
    simpa using this
  have s3 : sPart 2 12 = 4 := by
    have := sPart_split 2 4 3 (by norm_num) (by norm_num) h4 h3'
    simpa using this
  refine ⟨s1, ?_, s2, ?_, ?_, s3, ?_⟩
  · simp [rPart, s1]
  · simp [rPart, s2]
  · unfold ArcsMS.RZ
    rw [ite_eq_right]
    intro h
    have h5p : (5 : ℕ) ∈ (5 : ℕ).primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨by norm_num, dvd_refl 5, by norm_num⟩
    have := h 5 h5p
    norm_num at this
  · simp [rPart, s3]

lemma conj_cpow_vI (m : ℤ) (hm : 0 < m) (v : ℝ) :
    starRingEnd ℂ ((m : ℂ) ^ ((v : ℂ) * I)) = (m : ℂ) ^ (((-v : ℝ) : ℂ) * I) := by
  have hm' : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [hm', cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.exp_conj, map_mul, map_mul,
    ← ofReal_log hpos.le, conj_ofReal, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

theorem admconj : AdmConj := by
  intro x κ M α hM ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hα⟩
  refine ⟨-v, M1, M2, fun n => starRingEnd ℂ (g0 n), by rwa [abs_neg], hM1, h12, hM2,
    fun n => by rw [Complex.norm_conj]; exact hg n, fun m => ?_⟩
  show starRingEnd ℂ (α m) = _
  rw [hα m]
  by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
  · have hm : (0 : ℤ) < m := by
      have : (0 : ℝ) < (m : ℝ) := by linarith [hc.1]
      exact_mod_cast this
    rw [ite_eq_left hc, ite_eq_left hc]
    have hind : starRingEnd ℂ (if x ^ (1 / 5 : ℝ) <
        ((rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℕ) : ℝ) then (1 : ℂ) else 0) =
        (if x ^ (1 / 5 : ℝ) < ((rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℕ) : ℝ)
          then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    rw [map_mul, map_mul, map_mul, hind, conj_cpow_vI m hm v, map_intCast]
  · rw [ite_eq_right hc, ite_eq_right hc, map_zero]

theorem admsize : AdmSize := by
  intro x κ M α ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg, hα⟩
  have hM0 : 0 ≤ M := by linarith
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · by_contra hcon
    apply hm
    rw [hα m, ite_eq_right]
    intro hc
    exact hcon ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · rw [hα m]
    split_ifs with hc h1
    · have hpos : (0 : ℝ) < (m : ℝ) := by linarith [hc.1]
      have hm' : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; rfl
      have hn1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [hm', norm_cpow_eq_rpow_re_of_pos hpos]; simp
      have hmu : ‖((ArithmeticFunction.moebius
          (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [norm_mul, norm_mul, norm_mul, hn1, norm_one, mul_one, one_mul]
      calc ‖g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)‖ *
            ‖((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖
          ≤ 1 * 1 := mul_le_mul (hg _) hmu (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp
    · simp

theorem nbedef : NbeDef := fun _ _ _ _ _ => rfl

lemma mem_range_of (M : ℝ) (m0 : ℕ) (h1 : 1 ≤ m0) (h2 : (m0 : ℝ) ≤ 2 * M) :
    m0 ∈ Finset.Icc 1 ⌊2 * M⌋₊ :=
  Finset.mem_Icc.mpr ⟨h1, (Nat.le_floor_iff' (by omega)).mpr h2⟩

theorem malone : MalOne := by
  intro M q s0 m0 χ c t h1 h2 hd hc
  unfold Mal ArcsMV.dpoly
  congr 1
  rw [Finset.sum_eq_single m0]
  · simp [hd, hc]
  · intro b _ hb
    have : ((b : ℤ) = (m0 : ℤ)) = False := by
      apply propext; constructor
      · intro h; exact hb (by exact_mod_cast h)
      · intro h; exact h.elim
    simp [this]
  · intro h; exact absurd (mem_range_of M m0 h1 h2) h

theorem maloff : MalOff := by
  intro M q s0 m0 χ c t hd
  unfold Mal ArcsMV.dpoly
  rw [Finset.sum_eq_zero, mul_zero]
  intro b _
  by_cases hb : s0 ∣ b ∧ (b / s0).Coprime q
  · have hne : (b : ℤ) ≠ (m0 : ℤ) := by
      intro h
      have : b = m0 := by exact_mod_cast h
      exact hd (this ▸ hb.1)
    simp [hb, hne]
  · simp [hb]

theorem nbeone : NbeOne := by
  intro N q k0 χ c t h1 h2
  unfold Nbe ArcsMV.dpoly
  congr 1
  rw [Finset.sum_eq_single k0]
  · simp
  · intro b _ hb
    have hne : (b : ℤ) ≠ (k0 : ℤ) := by
      intro h; exact hb (by exact_mod_cast h)
    simp [hne]
  · intro h; exact absurd (mem_range_of N k0 h1 h2) h

theorem malbig : MalBig := by
  intro M q s0 χ α t hs
  unfold Mal ArcsMV.dpoly
  rw [Finset.sum_eq_zero, mul_zero]
  intro n hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hle : (n : ℝ) ≤ 2 * M := (Nat.le_floor_iff' (by omega)).mp hn2
  have hns : n < s0 := by
    have : (n : ℝ) < (s0 : ℝ) := lt_of_le_of_lt hle hs
    exact_mod_cast this
  have hnd : ¬ s0 ∣ n := fun h => absurd (Nat.le_of_dvd (by omega) h) (not_le.mpr hns)
  simp [hnd]

theorem maltriv : MalTriv := by
  intro M χ α t
  unfold Mal
  congr 2
  funext m
  have hχ : ∀ z : ZMod 1, χ z = 1 := fun z => by
    rw [Subsingleton.elim z 1, map_one]
  simp [hχ]

theorem pins : Pins :=
  ⟨srprod, roughr, smooths, atzero, values, admconj, admsize, nbedef, malone, maloff, nbeone, malbig,
    maltriv⟩

end PinsProof759
end


-- 原模块 Root770
section
/-! Root composite check for n10.
Hypotheses in the order n9, n18, n19, n20, n22, n23, n24. -/

namespace Audit770Root

theorem arcL2_of_parts (h9 : ArcsAL.MvMaj) (h18 : ArcsALPlan.AdmBounds) (h19 : ArcsALPlan.MalPoint)
    (h20 : ArcsALPlan.SmallPart) (h22 : ArcsALPlan.SparsePart) (h23 : ArcsALPlan.BandSplit)
    (h24 : ArcsALPlan.ArcL2FromParts) : ArcsAL.ArcL2 :=
  fun hZ hS2 hMel hMV => h24 h18 (h20 (h9 hMV)) (h22 hS2 (h19 hMel)) h23 hZ

end Audit770Root
end


-- 原模块 SmallProof774
section
/-! SmallPart (n20), the paper line 1077. Adapted from the locally checked
unit proof recorded on n20, under fresh namespace and declaration names.
The only analytic input is the MvMajBody premise of the unchanged frozen target.
The proof uses integrability of the continuous majorant, without assuming
continuity or integrability of the unrestricted Ps cutoff integrand. -/

open ArcsMV ArcsAL MeasureTheory

namespace ArcsALSmall774

lemma dpolyContinuous774 (N : ℕ) (a : ℕ → ℂ) : Continuous (fun t : ℝ => dpoly N a t) := by
  unfold dpoly
  refine continuous_finsetSum _ (fun n hn => ?_)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact continuous_const.mul
    (Continuous.const_cpow (Complex.continuous_ofReal.mul continuous_const) (Or.inl hn0))

theorem smallPart774 : ArcsALPlan.SmallPart := by
  intro hMV As Bt C cX hAs hBt hC hcX
  obtain ⟨K, x0, hK⟩ := hMV C cX hC hcX
  refine ⟨3 * max K 0, max x0 (Real.exp 1), by positivity, ?_, ?_⟩
  · exact le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
  intro x hx M N P u q s0 χm χk Pset w α β hs0 hM hN hMN hαs hαn hβs hβn
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact hxe
  have hLpos : 0 < Real.log x := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hs0pos : (0:ℝ) < s0 := by exact_mod_cast hs0
  set L := Real.log x with hLdef
  have hLBt : 1 ≤ L ^ Bt := Real.one_le_rpow hL hBt.le
  set H := M * N * L ^ Bt with hHdef
  have hHpos : 0 < H := by positivity
  have hmv := hK x hx0 M N (-H) (2 * H) q s0 χm χk α β hs0 hM hN hMN (by linarith)
    hαs hαn hβs hβn
  rw [show -H + 2 * H = H by ring] at hmv
  have hcontMal : Continuous (fun t => Mal M q s0 χm α t) := by
    unfold Mal; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontNbe : Continuous (fun t => Nbe N q χk β t) := by
    unfold Nbe; exact continuous_const.mul (dpolyContinuous774 _ _)
  have hcontG : Continuous
      (fun t => (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) :=
    continuous_const.mul ((hcontMal.mul hcontNbe).norm.pow 2)
  have hle : (∫ t in (-H)..H, if ‖Ps P Pset w (t + u)‖ ≤ L ^ (-As) then
        ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2 else 0)
      ≤ ∫ t in (-H)..H, (L ^ (-As)) ^ 2 * ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only [Pi.zero_apply]
        split_ifs <;> positivity)
    · exact (hcontG.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        split_ifs with h
        · rw [norm_mul, mul_pow]
          have h1 : ‖Ps P Pset w (t + u)‖ ^ 2 ≤ (L ^ (-As)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
          calc ‖Ps P Pset w (t + u)‖ ^ 2 * ‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2
              = ‖Ps P Pset w (t + u)‖ ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by
                ring
            _ ≤ (L ^ (-As)) ^ 2 * (‖Mal M q s0 χm α t‖ ^ 2 * ‖Nbe N q χk β t‖ ^ 2) := by gcongr
        · positivity)
  rw [intervalIntegral.integral_const_mul] at hle
  have hfac : (L ^ (-As)) ^ 2 = L ^ (-2 * As) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hLpos.le]; congr 1; ring
  have h1T : 2 * H / (M * N) = 2 * L ^ Bt := by
    rw [hHdef]; field_simp
  have key : K * (1 + 2 * L ^ Bt) ≤ 3 * max K 0 * L ^ Bt := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left K 0)
      (by positivity : (0:ℝ) ≤ 1 + 2 * L ^ Bt)
    nlinarith [le_max_right K 0, hLBt]
  have hsplit : L ^ (-2 * As + 2 * C + 4 + Bt) = L ^ (-2 * As) * L ^ (2 * C + 4) * L ^ Bt := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
  have hP : 0 ≤ L ^ (-2 * As) * L ^ (2 * C + 4) / s0 := by positivity
  calc _ ≤ _ := hle
    _ ≤ (L ^ (-As)) ^ 2 * (K * L ^ (2 * C + 4) / s0 * (1 + 2 * H / (M * N))) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (K * (1 + 2 * L ^ Bt)) := by
        rw [hfac, h1T]; ring
    _ ≤ (L ^ (-2 * As) * L ^ (2 * C + 4) / s0) * (3 * max K 0 * L ^ Bt) :=
        mul_le_mul_of_nonneg_left key hP
    _ = 3 * max K 0 * L ^ (-2 * As + 2 * C + 4 + Bt) / s0 := by
        rw [hsplit]; ring

end ArcsALSmall774
end


-- 原模块 SparseTools775
section
namespace SparseWork775
open ArcsMV ArcsAL MeasureTheory Set Filter Asymptotics

lemma eventually_sizes (B c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      c * Real.log x ^ B ≤ x ∧ c / 2 ≤ x ^ (1/6 : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop B (by norm_num : 0 < (1 : ℝ))).const_mul_left c
  have he := ho.def (by norm_num : 0 < (1 : ℝ))
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/6 : ℝ))).eventually
    (eventually_ge_atTop (c/2))
  filter_upwards [he, ht, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hh hpow hx hL
  refine ⟨hx, hL, ?_, hpow⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _)),
    Real.rpow_one, abs_of_nonneg (by linarith : 0 ≤ x), one_mul] using hh

lemma dpoly_continuous (J : ℕ) (a : ℕ → ℂ) : Continuous (dpoly J a) := by
  unfold dpoly
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  apply continuous_const.mul
  apply Continuous.const_cpow (by fun_prop)
  left
  exact_mod_cast hn0.ne'

lemma nbe_continuous (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) :
    Continuous (Nbe N q χ β) :=
  continuous_const.mul (dpoly_continuous _ _)

lemma ps_le_two (P : ℝ) (hP : 0 < P) (Pset : Finset ℕ) (w : ℕ → ℂ)
    (hPset : ∀ p ∈ Pset, p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P)
    (hw : ∀ p : ℕ, ‖w p‖ ≤ 1) (v : ℝ) : ‖Ps P Pset w v‖ ≤ 2 := by
  have hsub : Pset ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := by
    intro p hp
    obtain ⟨hpr, -, hlt⟩ := hPset p hp
    rw [Finset.mem_Icc]
    exact ⟨hpr.one_lt.le, Nat.le_floor hlt.le⟩
  have hcard : (Pset.card : ℝ) ≤ 2 * P := by
    have h1 : Pset.card ≤ ⌊2 * P⌋₊ := by
      simpa using Finset.card_le_card hsub
    calc (Pset.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * P := Nat.floor_le (by positivity)
  have hsum : ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ Pset.card := by
    calc ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖
        ≤ ∑ p ∈ Pset, ‖w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : 0 < p := (hPset p hp).1.pos
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
          simpa using hw p
      _ = Pset.card := by simp
  unfold Ps
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
  calc P⁻¹ * ‖∑ p ∈ Pset, w p * (p : ℂ) ^ ((v : ℂ) * Complex.I)‖ ≤ P⁻¹ * (2 * P) := by
        gcongr; exact hsum.trans hcard
    _ = 2 := by field_simp

lemma cell_maxima (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ τ : ℤ → ℝ, ∀ n : ℤ, (n : ℝ) ≤ τ n ∧ τ n ≤ (n : ℝ) + 1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), g t ≤ g (τ n) := by
  have hh : ∀ n : ℤ, ∃ v : ℝ, (n : ℝ) ≤ v ∧ v ≤ (n : ℝ)+1 ∧
      ∀ t ∈ Icc (n : ℝ) ((n : ℝ)+1), g t ≤ g v := by
    intro n
    obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : (n : ℝ) ≤ (n : ℝ)+1)) hg.continuousOn
    exact ⟨v, hv.1, hv.2, hmax⟩
  choose τ hτ using hh
  exact ⟨τ, hτ⟩

lemma cell_integral_bound (R : ℝ) (S : Finset ℤ) (F : ℝ → ℝ) (a : ℤ → ℝ)
    (hR : 0 ≤ R) (hF : ∀ t, 0 ≤ F t) (ha : ∀ n ∈ S, 0 ≤ a n)
    (hcover : ∀ t ∈ Icc (-R) R, F t ≠ 0 →
      ∃ n ∈ S, t ∈ Icc (n : ℝ) ((n : ℝ)+1) ∧ F t ≤ a n) :
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, a n := by
  classical
  let H : ℝ → ℝ := fun t => ∑ n ∈ S, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t
  have hci : ∀ n ∈ S, Integrable ((Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ : ℝ => a n)) := by
    intro n hn
    exact (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have hH : Integrable H := integrable_finsetSum S hci
  have hH0 : ∀ t, 0 ≤ H t := by
    intro t
    apply Finset.sum_nonneg
    intro n hn
    exact indicator_nonneg (fun _ _ => ha n hn) t
  have hle : ∀ t, (Ioc (-R) R).indicator F t ≤ H t := by
    intro t
    by_cases ht : t ∈ Ioc (-R) R
    · rw [indicator_of_mem ht]
      by_cases hz : F t = 0
      · rw [hz]; exact hH0 t
      · obtain ⟨n, hn, htn, hFn⟩ := hcover t ⟨ht.1.le, ht.2⟩ hz
        calc
          F t ≤ a n := hFn
          _ = (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t := (indicator_of_mem htn (fun _ : ℝ => a n)).symm
          _ ≤ H t := by
            apply Finset.single_le_sum (f := fun j : ℤ => (Icc (j : ℝ) ((j : ℝ)+1)).indicator (fun _ => a j) t) _ hn
            intro j hj
            exact indicator_nonneg (fun _ _ => ha j hj) t
    · rw [indicator_of_notMem ht]
      exact hH0 t
  have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => indicator_nonneg (fun t _ => hF t) t))
    hH (Filter.Eventually.of_forall hle)
  rw [integral_indicator measurableSet_Ioc] at hi
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  calc
    (∫ t in Ioc (-R) R, F t) ≤ ∫ t, H t := hi
    _ = ∑ n ∈ S, a n := by
      rw [show (∫ t, H t) = ∑ n ∈ S, ∫ t, (Icc (n : ℝ) ((n : ℝ)+1)).indicator (fun _ => a n) t from
        integral_finsetSum S hci]
      apply Finset.sum_congr rfl
      intro n hn
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [measureReal_def, Real.volume_Icc]

end SparseWork775
end


-- 原模块 SparseProof775
section
namespace SparseWork775
open ArcsMV ArcsAL ArcsALPlan MeasureTheory Set Filter

set_option maxHeartbeats 800000

theorem sparsePart : ArcsALPlan.SparsePart := by
  classical
  intro hS2 hMP cz Cz x1 hcz hZ As A Bq Bt C κ ϑ cX
    hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hflat1 hflat2
  obtain ⟨KM, xM, hKM, hxM, hMP⟩ := hMP Bq A κ hBq hA hκ hκ1
  obtain ⟨KS, xS, hS⟩ := hS2 cz Cz x1 hcz hZ As Bt ϑ C Cflat cX
    hAs hBt hϑ hϑ1 hC hcX hflat1 hflat2
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_sizes Bt cX hcX)
  refine ⟨4 * KM^2 * max KS 0, max (max 1 xM) (max xS xr), by positivity,
    (le_max_left 1 xM).trans (le_max_left _ _), ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq hqb hs0 hs0p hMlow hNlow hMNX
    hPlo hPhi hPset hw hAdm hβsup hβnorm
  have hxm : xM ≤ x := (le_max_right 1 xM).trans ((le_max_left _ _).trans hx)
  have hxs : xS ≤ x := (le_max_left xS xr).trans ((le_max_right _ _).trans hx)
  have hxxr : xr ≤ x := (le_max_right xS xr).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL1, hcLog, hcPow⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hM : 0 < M := (Real.rpow_pos_of_pos hxpos _).trans_le hMlow
  have hN : 0 < N := (Real.rpow_pos_of_pos hxpos _).trans_le hNlow
  have hMx : M ≤ 2*x := by
    have hcN : cX ≤ 2*N := by linarith
    have hh := mul_le_mul_of_nonneg_right hcN hxpos.le
    nlinarith
  let R : ℝ := M*N*Real.log x^Bt
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hM.le hN.le) (Real.rpow_nonneg hLpos.le _)
  have hR2 : R ≤ x^(2 : ℝ) := by
    calc
      R ≤ (cX*x)*Real.log x^Bt := mul_le_mul_of_nonneg_right hMNX (Real.rpow_nonneg hLpos.le _)
      _ = x * (cX*Real.log x^Bt) := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_left hcLog hxpos.le
      _ = x^(2 : ℝ) := by norm_num [pow_two]
  have hs : (0 : ℝ) < s0 := by exact_mod_cast (show 0 < s0 by omega)
  let b : ℝ := KM * Real.log x^(1-A) / (s0 : ℝ)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hKM (Real.rpow_nonneg hLpos.le _)) hs.le
  have hMal : ∀ t ∈ Icc (-R) R, ‖Mal M q s0 χm α t‖ ≤ b := by
    intro t ht
    exact hMP x hxm M t q s0 χm α hM hMx hq hqb hs0 hs0p hAdm
      ((abs_le.mpr ht).trans hR2)
  have hP : 0 < P := by
    have hp := Real.rpow_pos_of_pos hLpos Cflat
    linarith
  have hPs : ∀ t : ℝ, ‖Ps P Pset w (t+u)‖ ≤ 2 := fun t =>
    ps_le_two P hP Pset w hPset hw (t+u)
  let g : ℝ → ℝ := fun t => ‖Nbe N q χk β t‖^2
  have hg0 : ∀ t, 0 ≤ g t := fun t => sq_nonneg _
  have hg : Continuous g := (nbe_continuous N q χk β).norm.pow 2
  obtain ⟨τ, hτ⟩ := cell_maxima g hg
  let S : Finset ℤ := (Finset.Icc ⌊-R⌋ ⌊R⌋).filter (fun n =>
    ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧ |t| ≤ R ∧
      Real.log x^(-As) < ‖Ps P Pset w (t+u)‖)
  have hS_witness : ∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧
      |t| ≤ M*N*Real.log x^Bt ∧ Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hβsup' : ∀ k : ℕ, β (k : ℤ)*χk k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2*N := by
    intro k hk
    have hbne : β (k : ℤ) ≠ 0 := by intro hz; simp [hz] at hk
    simpa using hβsup (k : ℤ) hbne
  have hβnorm' : ∀ k : ℕ, ‖β (k : ℤ)*χk k‖ ≤ Real.log x^C := by
    intro k
    calc
      ‖β (k : ℤ)*χk k‖ = ‖β (k : ℤ)‖*‖χk k‖ := norm_mul _ _
      _ ≤ ‖β (k : ℤ)‖*1 := mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χk _) (norm_nonneg _)
      _ ≤ Real.log x^C := by simpa using hβnorm (k : ℤ)
  have hSum : (∑ n ∈ S, g (τ n)) ≤ max KS 0 * Real.log x^(2*C+1) := by
    have hh := hS x hxs (M*N) P u N Pset w (fun k : ℕ => β (k : ℤ)*χk k) S τ
      (mul_pos hM hN) hMNX hPlo hPhi hPset hw hNlow hβsup' hβnorm' hS_witness
      (fun n hn => ⟨(hτ n).1, (hτ n).2.1⟩)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left KS 0) (Real.rpow_nonneg hLpos.le _))
  let F : ℝ → ℝ := fun t => if Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ then
    ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t else 0
  have hF : ∀ t, 0 ≤ F t := by intro t; dsimp [F]; split_ifs <;> positivity
  have hcell : (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := by
    apply cell_integral_bound R S F (fun n => 4*b^2*g (τ n)) hR hF
      (fun n hn => by positivity)
    intro t ht hFt
    have hgood : Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
      by_contra hh
      simp [F, hh] at hFt
    have hfloor : ⌊t⌋ ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩, ?_⟩
      exact ⟨t, Int.floor_le t, Int.lt_floor_add_one t, abs_le.mpr ht, hgood⟩
    have htcell : t ∈ Icc ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ)+1) :=
      ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    refine ⟨⌊t⌋, hfloor, htcell, ?_⟩
    have hsqPs : ‖Ps P Pset w (t+u)‖^2 ≤ 4 := by nlinarith [hPs t, norm_nonneg (Ps P Pset w (t+u))]
    have hsqMal : ‖Mal M q s0 χm α t‖^2 ≤ b^2 := by
      nlinarith [hMal t ht, norm_nonneg (Mal M q s0 χm α t)]
    have hmaxg : g t ≤ g (τ ⌊t⌋) := (hτ ⌊t⌋).2.2 t htcell
    dsimp [F]
    rw [ite_eq_left hgood]
    calc
      ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t
          ≤ 4 * b^2 * g t := by gcongr
      _ ≤ 4 * b^2 * g (τ ⌊t⌋) := mul_le_mul_of_nonneg_left hmaxg (by positivity)
  calc
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := hcell
    _ = (4*b^2) * ∑ n ∈ S, g (τ n) := by rw [Finset.mul_sum]
    _ ≤ (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (4*KM^2*max KS 0) * Real.log x^(3-2*A+2*C) / (s0 : ℝ)^2 := by
      have hpowers : (Real.log x^(1-A))^2 * Real.log x^(2*C+1) = Real.log x^(3-2*A+2*C) := by
        rw [← Real.rpow_mul_natCast hLpos.le, ← Real.rpow_add hLpos]
        congr 1
        norm_num
        ring
      calc
        (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) =
            (4*KM^2*max KS 0) * ((Real.log x^(1-A))^2 * Real.log x^(2*C+1)) / (s0 : ℝ)^2 := by
          dsimp [b]
          ring
        _ = _ := by rw [hpowers]

end SparseWork775
end


-- 原模块 TauProof766
section
open Finset

namespace ArcsALTau766

/-- Counting step: `∑_{n ≤ N} τ(n)^2 = ∑_{d,e ≤ N} ⌊N / lcm(d,e)⌋`. -/
theorem countPairs766 (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, N / Nat.lcm d e := by
  have h1 : ∀ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (if d ∣ n ∧ e ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
    rw [hdiv, sq, Finset.card_eq_sum_ones, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : d ∣ n
    · simp only [hd, ite_true, true_and, mul_one]
    · simp [hd]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, ← Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d e)]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact Nat.lcm_dvd_iff.symm

/-- `∑_{d,e ≤ N} 1/lcm(d,e) ≤ (H_N)^3`, by the injection `(d,e) ↦ (g, d/g, e/g)`, `g = gcd(d,e)`. -/
theorem reciprocalLcm766 (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) ≤ ((harmonic N : ℚ) : ℝ) ^ 3 := by
  have hH : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  set g : ℕ × ℕ × ℕ → ℝ := fun x => (1 : ℝ) / ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) with hg
  have hcube : ((harmonic N : ℚ) : ℝ) ^ 3 = ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := by
    rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hg]
    ring
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    with hφ
  have hinj : Set.InjOn φ ↑(Icc 1 N ×ˢ Icc 1 N) := by
    rintro ⟨d, e⟩ _ ⟨d', e'⟩ _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hg1, hd, he⟩ := h
    have h1 : d = d' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'),
        hd, hg1]
    have h2 : e = e' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'),
        he, hg1]
    rw [h1, h2]
  have hval : ∀ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) = g (φ p) := by
    rintro ⟨d, e⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hlcm : Nat.lcm d e = Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e) := by
      have hm := Nat.gcd_mul_lcm d e
      have hd : d = Nat.gcd d e * (d / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
      have he : e = Nat.gcd d e * (e / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc Nat.gcd d e * Nat.lcm d e = d * e := hm
        _ = (Nat.gcd d e * (d / Nat.gcd d e)) * (Nat.gcd d e * (e / Nat.gcd d e)) := by
          rw [← hd, ← he]
        _ = Nat.gcd d e * (Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e)) := by ring
    simp only [hg, hφ]
    rw [hlcm]
    push_cast
    ring
  have hsub : (Icc 1 N ×ˢ Icc 1 N).image φ ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨d, e⟩, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hgd : Nat.gcd d e ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
    have hge : Nat.gcd d e ≤ e := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)
    simp only [hφ, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hgpos, by omega⟩, ⟨Nat.div_pos hgd hgpos, (Nat.div_le_self _ _).trans hp.1.2⟩,
      ⟨Nat.div_pos hge hgpos, (Nat.div_le_self _ _).trans hp.2.2⟩⟩
  have hnonneg : ∀ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), x ∉ (Icc 1 N ×ˢ Icc 1 N).image φ → 0 ≤ g x := by
    intro x _ _
    simp only [hg]
    positivity
  rw [← Finset.sum_product' (f := fun d e => (1 : ℝ) / (Nat.lcm d e : ℝ))]
  calc ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
      = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, g (φ p) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).image φ, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = ((harmonic N : ℚ) : ℝ) ^ 3 := hcube.symm

/-- Tau2 with the constant 1: for every real `T ≥ 1`, `∑_{n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`. -/
theorem bound766 (T : ℝ) (hT : 1 ≤ T) :
    ∑ n ∈ Icc 1 ⌊T⌋₊, ((n.divisors.card : ℝ)) ^ 2 ≤ T * (1 + Real.log T) ^ 3 := by
  set N := ⌊T⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff T |>.mpr hT
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hc : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (countPairs766 N)
    push_cast at this
    exact this
  have hHnn : (0 : ℝ) ≤ ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hHle : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log T := by
    calc ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log T := by
        gcongr
  rw [hc]
  calc ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        apply Finset.sum_le_sum; intro d _; apply Finset.sum_le_sum; intro e _
        calc ((N / Nat.lcm d e : ℕ) : ℝ) ≤ (N : ℝ) / (Nat.lcm d e : ℝ) := Nat.cast_div_le
          _ ≤ T / (Nat.lcm d e : ℝ) := by gcongr
          _ = T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by ring
    _ = T * ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _ ≤ T * ((harmonic N : ℚ) : ℝ) ^ 3 := by
        gcongr
        exact reciprocalLcm766 N
    _ ≤ T * (1 + Real.log T) ^ 3 := by
        gcongr

/-- The frozen statement `ArcsALPlan.Tau2`. -/
theorem tau2_766 : ArcsALPlan.Tau2 := fun T hT => by
  have h := bound766 T hT
  simpa using h

end ArcsALTau766
end


-- 原模块 AuditAL
section
/-!
Outside audit of ArcL2. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditAL

theorem n15 : ArcsALPlan.CoefBound := CoefProof771.coefBound771
theorem n16 : ArcsALPlan.Tau2 := ArcsALTau766.tau2_766
theorem n17 : ArcsALPlan.MvMajFromCoef := MvMajProof772.main
theorem n9 : ArcsAL.MvMaj := MvMajRoot772.root n15 n16 n17
theorem n18 : ArcsALPlan.AdmBounds := ArcsALAdm766.admBounds766
theorem n19 : ArcsALPlan.MalPoint := MalWork773.malPoint
theorem n20 : ArcsALPlan.SmallPart := ArcsALSmall774.smallPart774
theorem n22 : ArcsALPlan.SparsePart := SparseWork775.sparsePart
theorem n23 : ArcsALPlan.BandSplit := Audit770Band.bandSplit
theorem n24 : ArcsALPlan.ArcL2FromParts := Audit770FromParts.fromParts
theorem n10 : ArcsAL.ArcL2 := Audit770Root.arcL2_of_parts n9 n18 n19 n20 n22 n23 n24
theorem n14 : ArcsALPins.Pins := PinsProof759.pins

end AuditAL
end


-- 原模块 CheckAL
section
/-!
Audit of ArcL2: shape checks against the target shapes, compositions
with the audited proofs of MeanValue, ZetaSum and Mellin, and a live instance.
-/
namespace CheckAL

open ArcsAL

example : MvMaj = (ArcsMV.MV → MvMajBody) := rfl
example : ArcL2 = (ArcsZS.ZBody → ArcsZS.S2Body → ArcsMS.MellinBody → ArcsMV.MV → ArcL2Body) := rfl

/-- (eq:mvmaj), log form, with no hypothesis left. -/
theorem mvmaj : MvMajBody := AuditAL.n9 AuditMV.n4

/-- The reduced (eq:arcL2) from Ford's Theorem 1 (both inequalities), Khale's zero-free region and
Iwaniec–Kowalski (5.80), and nothing else. -/
theorem arcl2_inputs :
    ArcsZS.FordZeta → ArcsMS.KhaleZF → ArcsMS.FordHurwitz → ArcsMS.SWIK → ArcL2Body :=
  fun hF hk hf hs =>
    AuditAL.n10 (AuditArcs.zbody_of_ford hF) AuditArcs.s2body
      (AuditMS.n9 (AuditMS.n7 hk hf hs (AuditMS.n10 hk hf))) AuditMV.n4

/-- The conjugate of an admissible coefficient is admissible (for `Q_2` in the downstream module). -/
theorem admConj : ArcsALPins.AdmConj := AuditAL.n14.2.2.2.2.2.1

end CheckAL
end

#print axioms CheckAL.arcl2_inputs
