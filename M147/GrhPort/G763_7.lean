module

public import Lib.Base
public import Lib.General.Measure.IntegralOperators
public import Lib.LocalGL.Green.CuspidalFunctions
public import GrhPort.G756_7
public import Lib.General.Algebra.MultivariatePolynomials
public import GrhPort.G744_12
public import GrhPort.G704_11
public import GrhPort.G404_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.UpperBound.ElementaryDivisors.PieriCone
section GrhPort0

/-!
# The Pieri cone, the step map and the slab: interlacing and volume of the cone

Vectors `ν` are real functions on pairs `(b, j)`, with `b` in `Fin k` and `j` a letter (in `ZMod N`
for the final volume formula). The step map `New.permStep` sends `ν` to signed gaps between
consecutive letters, twisted by permutations. The cone `New.pieriCone v P` is cut out by Pieri's
inequalities, one half of the interlacing inequalities between `ν` and `P` times its shift. The slab
`New.degreeSlab k D` is the set of nonnegative vectors whose sum at each letter `j` lies in the unit
interval `[D j - 1, D j]`, a product of slices of orthants.

## Main definitions and results

* `New.detOneSubPerm`: the determinant `det (1 - τ / q)` for a permutation `τ` of coordinates.
* `New.det_interlacing_indicator`: interlacing of two decreasing sequences is the determinant of a
  matrix of indicators.
* `New.volume_real_inter_degreeSlab_eq_signed_sum`, `New.prod_mul_volume_real_inter_degreeSlab`: for
  `P > 1`, a set whose preimage under `New.permStep` (with trivial permutations) is the cone fills a
  fraction of the slab given by a signed sum over permutations, equal to
  `∏ l < k, (q - 1) / (q ^ (l + 1) - 1)` with `q = P ^ N`.

The result serves the dimension bounds mod `p` from flags in
`New.UpperBound.ElementaryDivisors.DefectCount`.

## Notation

The Boolean `v j` selects the sign of the steps at the letter `j`: `+` for true, `-` for false. In
the application `v j` is true for even `j`.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

namespace New

section SignedCount

open Finset Matrix MeasureTheory Measure Equiv Fintype Set Bornology Tuple LinearMap Fin Perm List

variable {k m : ℕ}

section StepMap

variable {T : Type} [Add T] [One T] (v : T → Bool) (P : ℝ)

/-- The step map. For permutations `σ j` of `Fin k`, one for each letter `j`, it is the linear map
`ν ↦ β` with `β (b, j) = ± (P * ν (b, j + 1) - ν (σ j b, j))`, the sign being `+` if `v j` is true
and `-` otherwise. The entries of `β` are the steps of `ν`. -/
def permStep (σ : T → Equiv.Perm (Fin k)) : Module.End ℝ (Fin k × T → ℝ) :=
  LinearMap.pi fun x : Fin k × T ↦
    (if v x.2 then (1 : ℝ) else -1) • (P • .proj (x.1, x.2 + 1) - .proj (σ x.2 x.1, x.2))

@[simp] lemma permStep_apply (σ : T → Equiv.Perm (Fin k)) (ν : Fin k × T → ℝ)
    (x : Fin k × T) :
    permStep v P σ ν x = (if v x.2 then 1 else -1) *
      (P * ν (x.1, x.2 + 1) - ν (σ x.2 x.1, x.2)) := by
  split <;> simp_all [permStep]

/-- The slab: the vectors `β ≥ 0` whose degree `∑ b, β (b, j)` lies in `[D j - 1, D j]` for every
letter `j`. -/
def degreeSlab (k : ℕ) (D : T → ℝ) : Set (Fin k × T → ℝ) :=
  {β : Fin k × T → ℝ | 0 ≤ β ∧ ∀ j : T, ∑ b : Fin k, β (b, j) ∈ Set.Icc (D j - 1) (D j)}

/-- The Pieri cone: the vectors `ν` such that, for all `j` and `b`,
`P * ν (b + 1, j + 1) ≤ ν (b, j)` if `v j` is true, and `ν (b + 1, j) ≤ P * ν (b, j + 1)`
otherwise. -/
def pieriCone : Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    ∀ (j : T) (b b' : Fin k), b.val + 1 = b' →
      permStep v P 1 ν ((if v j then b' else b), j) ≤ ν (b, j) - ν (b', j)}

/-- The set of `ν` whose steps have degrees `∑ b, permStep v P 1 ν (b, j)` in `[D j - 1, D j]` and
such that, after block `j` of `ν` is rearranged by `τ j`, the image under `permStep v P σ` has
positive entries and lies in `Y`. -/
def positiveStepSet (D : T → ℝ) (σ τ : T → Perm (Fin k)) (Y : Set (Fin k × T → ℝ)) :
    Set (Fin k × T → ℝ) :=
  {ν : Fin k × T → ℝ |
    (∀ j : T, ∑ b : Fin k, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)) ∧
      (∀ (j : T) (b : Fin k), 0 < permStep v P σ (ν ∘ prodCongrLeft τ) (b, j)) ∧
        permStep v P σ (ν ∘ prodCongrLeft τ) ∈ Y}

/-- For weakly decreasing `x` and `y` in `ℝ ^ k`, the matrix with `(b, c)` entry `1` if `y c < x b`
and `0` otherwise has determinant `1` if the two interlace, `x 0 > y 0 ≥ x 1 > y 1 ≥ ⋯`, and `0`
otherwise. -/
lemma det_interlacing_indicator {x y : Fin k → ℝ} (hx : Antitone x) (hy : Antitone y) :
    det (of fun b c : Fin k ↦ if y c < x b then (1 : ℝ) else 0) =
      if (∀ b : Fin k, y b < x b) ∧ ∀ b c : Fin k, b.val + 1 = c.val → x c ≤ y b then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨b, hb⟩ | h_none := exists_or_forall_not fun b : Fin k ↦ y 0 < x b.succ
    · -- If `y 0 < x b.succ`, rows `0` and `b.succ` consist of ones, and interlacing fails.
      have h_row_succ (c : Fin (k + 1)) : y c < x b.succ := (hy c.zero_le).trans_lt hb
      have h_row_zero (c : Fin (k + 1)) : y c < x 0 := (h_row_succ c).trans_le (hx b.succ.zero_le)
      rw [ite_eq_right fun ⟨_, h_le⟩ ↦ (h_row_succ b.castSucc).not_ge (h_le b.castSucc b.succ rfl)]
      exact det_zero_of_row_eq b.succ_ne_zero (funext fun c ↦ by simp [h_row_succ, h_row_zero])
    · -- Otherwise column `0` vanishes below the top: expand along it.
      have h_expand : det (of fun b c : Fin (k + 1) ↦ if y c < x b then (1 : ℝ) else 0) =
          (if y 0 < x 0 then 1 else 0) *
            det (of fun b c : Fin k ↦ if y c.succ < x b.succ then (1 : ℝ) else 0) := by
        simp [det_succ_column_zero, sum_univ_succ, h_none]
        rfl
      rw [h_expand, ih (x := fun b ↦ x b.succ) (y := fun b ↦ y b.succ)
        (hx.comp_monotone strictMono_succ.monotone) (hy.comp_monotone strictMono_succ.monotone)]
      -- As every `x b.succ ≤ y 0`, interlacing is `y 0 < x 0` and interlacing of the tails.
      have h_split : ((∀ b : Fin (k + 1), y b < x b) ∧
            ∀ b c : Fin (k + 1), b.val + 1 = c.val → x c ≤ y b) ↔
          y 0 < x 0 ∧ (∀ b : Fin k, y b.succ < x b.succ) ∧
            ∀ b c : Fin k, b.val + 1 = c.val → x c.succ ≤ y b.succ := by
        simp [forall_fin_succ, fun b : Fin k ↦ not_lt.1 (h_none b), and_assoc]
      simp only [h_split, ite_zero_mul_ite_zero, mul_one]

omit [Add T] [One T] in
/-- The slab `degreeSlab k D` is bounded, where `D j` is a real number for each letter `j` of a
finite set `T`. -/
lemma isBounded_degreeSlab [Fintype T] (D : T → ℝ) : IsBounded (degreeSlab k D) := by
  -- A nonnegative entry is at most the degree of its block.
  refine (Metric.isBounded_Icc 0 fun x : Fin k × T ↦ D x.2).subset ?_
  rintro β ⟨h_nonneg, h_deg⟩
  exact ⟨h_nonneg, fun ⟨b, j⟩ ↦
    (single_le_sum (fun b' _ ↦ h_nonneg (b', j)) (Finset.mem_univ b)).trans (h_deg j).2⟩

omit [Add T] [One T] in
/-- The part of any set `Y` that lies in the slab `degreeSlab k D` is bounded. -/
lemma isBounded_inter_degreeSlab [Fintype T] (D : T → ℝ) (Y : Set (Fin k × T → ℝ)) :
    IsBounded (Y ∩ degreeSlab k D) :=
  (isBounded_degreeSlab D).subset inter_subset_right

end StepMap

/-- The determinant `det (1 - τ / q)`, where the permutation `τ` acts on `Fin k → ℝ` by permuting
coordinates, `x ↦ x ∘ τ`. -/
noncomputable def detOneSubPerm (q : ℝ) (τ : Perm (Fin k)) : ℝ :=
  (1 - q⁻¹ • funLeft ℝ ℝ τ : Module.End ℝ (Fin k → ℝ)).det

variable (P : ℝ)

/-- For linear maps `A : ℝ^ι → ℝ^κ` and `B : ℝ^κ → ℝ^ι`, the endomorphisms `1 - A B` and
`1 - B A` have the same determinant. -/
lemma det_one_sub_comp_comm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (B : (κ → ℝ) →ₗ[ℝ] ι → ℝ) :
    (1 - A ∘ₗ B).det = (1 - B ∘ₗ A).det := by
  rw [← det_toMatrix', ← det_toMatrix', map_sub, map_sub, toMatrix'_one, toMatrix'_one,
    toMatrix'_comp, toMatrix'_comp, det_one_sub_mul_comm]

/-- For `P > 1` the step map `permStep v P σ` has nonzero determinant. -/
lemma det_permStep_ne_zero (v : Fin (m + 1) → Bool) (hP : 1 < P)
    (σ : Fin (m + 1) → Equiv.Perm (Fin k)) :
    (permStep v P σ).det ≠ 0 := by
  intro h_det
  obtain ⟨ν, hν, h_ne⟩ := (Submodule.ne_bot_iff _).1 (bot_lt_ker_of_det_eq_zero h_det).ne'
  -- In the kernel `P • ν` only rearranges the entries of `ν`, so `P ‖ν‖ ≤ ‖ν‖`.
  have h_step (b : Fin k) (j : Fin (m + 1)) : P * ν (b, j + 1) = ν (σ j b, j) := by
    have h_entry : permStep v P σ ν (b, j) = 0 := congrFun (mem_ker.1 hν) (b, j)
    rw [permStep_apply] at h_entry; split_ifs at h_entry <;> linarith
  have h_eq : P • ν = ν ∘ fun x : Fin k × Fin (m + 1) ↦ (σ (x.2 - 1) x.1, x.2 - 1) := by
    ext ⟨b, j⟩
    simpa using h_step b (j - 1)
  have h_le : P * ‖ν‖ ≤ ‖ν‖ :=
    calc P * ‖ν‖ = ‖P • ν‖ := by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hP.le)]
      _ ≤ ‖ν‖ := (congrArg norm h_eq).trans_le (pi_norm_comp_le ν _)
  nlinarith [norm_pos_iff.2 h_ne]

/-- Let `P > 1`. The step map `permStep v P σ` takes `ν` to the vector with entries
`± (P * ν (b, j + 1) - ν (σ j b, j))`, with `+` where `v j` is true, `-` where it is false, and
`j + 1` taken in `Fin (m + 1)`. Up to a constant that does not depend on `σ`, its determinant is
`detOneSubPerm (P ^ (m + 1)) σ̄ = det (1 - σ̄ / P ^ (m + 1))`, where `σ̄ = (ofFn σ).prod` is the
product `σ 0 * ⋯ * σ m`, acting by permuting coordinates. -/
lemma exists_det_permStep_eq (v : Fin (m + 1) → Bool) (hP : 1 < P) :
    ∃ c : ℝ, ∀ σ : Fin (m + 1) → Equiv.Perm (Fin k),
      (permStep v P σ).det = c * detOneSubPerm (P ^ (m + 1)) (ofFn σ).prod := by
  -- Factor the step map. `E` is the signed shift `ν_j ↦ ± ν_(j+1)` and `N` the triangular map
  -- `ν_j ↦ P ν_j - ν_(j-1)` with `ν_(-1) = 0`; neither depends on `σ`.
  let E : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) := permStep v 1 1 - permStep v 0 1
  let N : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) :=
    P • 1 - .pi fun x : Fin k × Fin (m + 1) ↦
      Fin.cases 0 (fun j : Fin m ↦ proj (x.1, j.castSucc)) x.2
  refine ⟨E.det * N.det, fun σ ↦ ?_⟩
  -- `G` permutes block `j` by `σ_0 ⋯ σ_(j-1)`, which moves all the twist to the last step. There
  -- `A` reads the last block through `σ̄`, and `N ∘ B` places a vector in block `0`.
  let π : Perm (Fin k × Fin (m + 1)) := prodCongrLeft fun j ↦ partialProd σ j.castSucc
  let G : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) := toLin' (permMatrix ℝ π)
  let A : (Fin k × Fin (m + 1) → ℝ) →ₗ[ℝ] Fin k → ℝ :=
    funLeft ℝ ℝ fun b ↦ (partialProd σ (last (m + 1)) b, last m)
  let B : (Fin k → ℝ) →ₗ[ℝ] Fin k × Fin (m + 1) → ℝ := pi fun x ↦ P⁻¹ ^ x.2.val.succ • proj x.1
  have h_E (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (j : Fin (m + 1)) :
      E ν (b, j) = (if v j then 1 else -1) * ν (b, j + 1) := by
    cases hv : v j <;> simp [E, hv]
  have h_G (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (j : Fin (m + 1)) :
      G ν (b, j) = ν (partialProd σ j.castSucc b, j) := by simp [G, π, permMatrix_mulVec]
  -- After `1 - B ∘ₗ A`, the map `N` subtracts the preceding block, read cyclically through `σ̄`.
  have h_N (ν : Fin k × Fin (m + 1) → ℝ) (b : Fin k) (i : Fin (m + 1)) :
      N ((1 - B ∘ₗ A) ν) (b, i) =
        P * ν (b, i) - Fin.cases (ν (partialProd σ (last (m + 1)) b, last m))
          (fun j : Fin m ↦ ν (b, j.castSucc)) i := by
    cases i using Fin.cases <;>
      simp [N, A, B, mul_sub, (zero_lt_one.trans hP).ne', pow_succ, mul_assoc]
  have h_factor : permStep v P σ * G = E * G * N * (1 - B ∘ₗ A) := by
    refine LinearMap.ext fun ν ↦ funext fun ⟨b, j⟩ ↦ ?_
    simp only [Module.End.mul_apply, permStep_apply, h_E, h_G, h_N]
    -- Compare the entries by `partialProd σ j.succ = partialProd σ j.castSucc * σ j`.
    cases j using lastCases <;> simp [← succ_last, partialProd_succ]
  have h_AB : (P ^ (m + 1))⁻¹ • funLeft ℝ ℝ (ofFn σ).prod = A ∘ₗ B :=
    LinearMap.ext fun x ↦ funext fun b ↦ by simp [A, B, partialProd, take_of_length_le]
  -- Cancel `det G = ± 1` and use `det (1 - B A) = det (1 - A B)`.
  have h_det : (permStep v P σ).det * G.det = E.det * G.det * N.det * (1 - B ∘ₗ A).det := by
    simp only [← map_mul, h_factor]
  rw [detOneSubPerm, h_AB, det_one_sub_comp_comm A B]
  exact mul_right_cancel₀ (show G.det ≠ 0 by simp [G]) (by linear_combination h_det)

/-- Change of variables for `P > 1`. The degree of a vector `β` at a letter `j` is `∑ b, β (b, j)`,
and `degreeSlab k D` is the set of `β ≥ 0` whose degree at each `j` lies in `[D j - 1, D j]`. The
set `positiveStepSet v P D σ τ Y` consists of the `ν` such that `permStep v P 1 ν` has its degrees
in these intervals and `permStep v P σ` sends `ν`, with block `j` rearranged by `τ j`, to a vector
of `Y` with positive entries. Its volume is the volume of `Y ∩ degreeSlab k D` divided by
`|det (permStep v P σ)|`. -/
lemma volume_positiveStepSet (v : Fin (m + 1) → Bool) (hP : 1 < P) (D : Fin (m + 1) → ℝ)
    (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
    volume (positiveStepSet v P D σ τ Y) =
      ENNReal.ofReal |(permStep v P σ).det|⁻¹ * volume (Y ∩ degreeSlab k D) := by
  let L : Module.End ℝ (Fin k × Fin (m + 1) → ℝ) :=
    permStep v P σ * toLin' (permMatrix ℝ (prodCongrLeft τ))
  have hL (ν : Fin k × Fin (m + 1) → ℝ) : L ν = permStep v P σ (ν ∘ prodCongrLeft τ) := by
    simp [L, permMatrix_mulVec]
  have hL_det : L.det ≠ 0 := by simpa [L] using det_permStep_ne_zero P v hP σ
  -- The degrees do not see `σ` and `τ`.
  have h_deg (ν : Fin k × Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
      ∑ b : Fin k, L ν (b, j) = ∑ b : Fin k, permStep v P 1 ν (b, j) := by
    have h_sum (e : Perm (Fin k)) (i : Fin (m + 1)) : ∑ b, ν (e b, i) = ∑ b, ν (b, i) :=
      Equiv.sum_comp e fun b ↦ ν (b, i)
    have h_sum_mul : ∑ b, ν (τ j (σ j b), j) = ∑ b, ν (b, j) := h_sum (τ j * σ j) j
    cases hv : v j <;> simp [hL, hv, ← mul_sum, h_sum, h_sum_mul]
  have h_pre : positiveStepSet v P D σ τ Y = L ⁻¹' (Y ∩ degreeSlab k D ∩ {β | ∀ x, β x ≠ 0}) := by
    ext ν
    simp only [positiveStepSet, degreeSlab, ← hL, ← h_deg, Set.mem_preimage, Set.mem_inter_iff,
      mem_ofPred_eq, Pi.le_def, Pi.zero_apply, Prod.forall]
    exact ⟨fun ⟨h_sum, h_pos, h_mem⟩ ↦
        ⟨⟨h_mem, fun b j ↦ (h_pos j b).le, h_sum⟩, fun b j ↦ (h_pos j b).ne'⟩,
      fun ⟨⟨h_mem, h_nonneg, h_sum⟩, h_ne⟩ ↦
        ⟨h_sum, fun j b ↦ (h_nonneg b j).lt_of_ne' (h_ne b j), h_mem⟩⟩
  -- The walls `β x = 0` are null.
  have h_walls : ∀ᵐ β : Fin k × Fin (m + 1) → ℝ, ∀ x, β x ≠ 0 :=
    ae_all_iff.2 fun x ↦ ae_eval_ne _ x 0
  rw [h_pre, addHaar_preimage_linearMap _ hL_det, measure_inter_conull h_walls]
  simp [L, abs_unit_intCast, abs_inv]

open Classical in
/-- Let `P ≥ 0` and let `τ j` sort block `j` of `ν` decreasingly, giving `ν'`. The step
`permStep v P σ ν (b, j)` is `± (P * ν (b, j + 1) - ν (σ j b, j))`, with `+` where `v j` is true,
`-` where it is false, and `j + 1` taken in `Fin (m + 1)`. The signs of `σ 0 * ⋯ * σ m`, summed over
the `σ` with all these steps positive, add up to `1` if the steps `permStep v P 1 ν'` are positive
and `ν'` lies in `pieriCone v P`, and to `0` otherwise. -/
lemma sum_sign_indicator_pos_eq_indicator_pieriCone (v : Fin (m + 1) → Bool) (hP : 0 ≤ P)
    {ν : Fin k × Fin (m + 1) → ℝ} {τ : Fin (m + 1) → Perm (Fin k)}
    (h_anti : ∀ j : Fin (m + 1), Antitone fun b : Fin k ↦ ν (τ j b, j)) :
    ∑ σ : Fin (m + 1) → Perm (Fin k),
        (if ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) then
          (sign (ofFn σ).prod : ℝ) else 0) =
      if (∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P 1 (ν ∘ prodCongrLeft τ) (b, j)) ∧
        ν ∘ prodCongrLeft τ ∈ pieriCone v P then 1 else 0 := by
  -- Both sides are the product over `j` of the determinants of the indicators of positive steps.
  -- `M j b' b` indicates that the step at `(b, j)` is positive if `σ j b = b'` (the transposition
  -- serves only as some permutation sending `b` to `b'`).
  let M (j : Fin (m + 1)) : Matrix (Fin k) (Fin k) ℝ :=
    of fun b' b ↦ if 0 < permStep v P (fun _ ↦ .swap b b') ν (b, j) then 1 else 0
  trans ∏ j, ((M j).reindex (τ j).symm (τ (j + 1)).symm).det
  · -- Expand the determinants; the signs of the `τ j` occur twice and cancel.
    have h_entries (σ : Fin (m + 1) → Perm (Fin k)) : ∏ j, ∏ b, M j (σ j b) b =
        if ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) then 1 else 0 := by
      simp [M, Fintype.prod_ite_zero]
    have h_sign (σ : Fin (m + 1) → Perm (Fin k)) :
        (sign (ofFn σ).prod : ℝ) = ∏ j, (sign (σ j) : ℝ) := by
      simp [map_list_prod, List.map_ofFn, List.prod_ofFn, prod_univ_succ]
    have h_cancel : ∏ j, (sign (τ j) : ℝ) * sign (τ (j + 1)) = 1 := by
      rw [prod_mul_distrib,
        (AddGroup.addRight_bijective 1).prod_comp fun j ↦ (sign (τ j) : ℝ), ← prod_mul_distrib]
      simp [← Int.cast_mul, ← Units.val_mul]
    calc
      _ = ∑ σ : Fin (m + 1) → Perm (Fin k),
            ∏ j, (sign (σ j) : ℝ) * ∏ b, M j (σ j b) b := by
          simp only [prod_mul_distrib, h_entries, h_sign, mul_ite, mul_one, mul_zero]
      _ = ∏ j, (M j).det := by simp only [det_apply', prod_univ_sum, piFinset_univ]
      _ = ∏ j, ((sign (τ j) : ℝ) * sign (τ (j + 1))) * (M j).det := by
          rw [prod_mul_distrib, h_cancel, one_mul]
      _ = ∏ j, ((M j).reindex (τ j).symm (τ (j + 1)).symm).det := by
          exact prod_congr rfl fun j _ ↦ by rw [Matrix.det_reindex]; simp
  · -- After sorting, each factor is an interlacing determinant.
    let ν' : Fin k × Fin (m + 1) → ℝ := ν ∘ prodCongrLeft τ
    have h_det (j : Fin (m + 1)) : ((M j).reindex (τ j).symm (τ (j + 1)).symm).det =
        if ∀ b : Fin k, 0 < permStep v P 1 ν' (b, j) ∧ ∀ b' : Fin k, b.val + 1 = b' →
            permStep v P 1 ν' ((if v j then b' else b), j) ≤ ν' (b, j) - ν' (b', j) then 1
        else 0 := by
      have h_anti_mul : Antitone fun b ↦ P * ν (τ (j + 1) b, j + 1) := (h_anti (j + 1)).const_mul hP
      by_cases hv : v j
      · have h_matrix : (M j).reindex (τ j).symm (τ (j + 1)).symm =
            (of fun b c : Fin k ↦
              if ν (τ j c, j) < P * ν (τ (j + 1) b, j + 1) then (1 : ℝ) else 0)ᵀ := by
          simp [M, ← ext_iff, hv]
        rw [h_matrix, det_transpose, det_interlacing_indicator h_anti_mul (h_anti j)]
        simp [ν', hv, forall_and]
      · have h_matrix : (M j).reindex (τ j).symm (τ (j + 1)).symm =
            of fun b c : Fin k ↦
              if P * ν (τ (j + 1) c, j + 1) < ν (τ j b, j) then (1 : ℝ) else 0 := by
          simp [M, ← ext_iff, hv]
        rw [h_matrix, det_interlacing_indicator (h_anti j) h_anti_mul]
        simp [ν', hv, forall_and, sub_add]
    simp only [h_det, Fintype.prod_boole]
    congr! 1
    simp only [ν', pieriCone, mem_ofPred_eq, forall_and]

/-- Counting in two ways at a point `ν`, for `P ≥ 0`. The cone `pieriCone v P` requires
`P * ν (b + 1, j + 1) ≤ ν (b, j)` where `v j` is true and `ν (b + 1, j) ≤ P * ν (b, j + 1)`
elsewhere. Let `Ω` pull back to this cone under `permStep v P 1`. The set
`positiveStepSet v P D σ τ Y` consists of the `ν` with `∑ b, permStep v P 1 ν (b, j)` in
`[D j - 1, D j]` for all `j` such that `permStep v P σ` sends `ν`, with each block `j` rearranged by
`τ j`, to a vector of `Y` with positive entries. Then the number of `τ` with `ν` in
`positiveStepSet v P D 1 τ Ω` equals the number of `σ` with `ν` in `positiveStepSet v P D σ 1 univ`,
each `σ` counted with the sign of `σ 0 * ⋯ * σ m`. -/
lemma sum_indicator_positiveStepSet {v : Fin (m + 1) → Bool} (hP : 0 ≤ P) (D : Fin (m + 1) → ℝ)
    {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P)
    (ν : Fin k × Fin (m + 1) → ℝ) :
    ∑ τ : Fin (m + 1) → Perm (Fin k), (positiveStepSet v P D 1 τ Ω).indicator (fun _ ↦ (1 : ℝ)) ν =
      ∑ σ : Fin (m + 1) → Perm (Fin k),
        (positiveStepSet v P D σ 1 univ).indicator (fun _ ↦ (sign (ofFn σ).prod : ℝ)) ν := by
  classical
  -- Only the `τ` that sorts every block of `ν` decreasingly can contribute on the left.
  let τ (j : Fin (m + 1)) : Perm (Fin k) := sort fun b ↦ -ν (b, j)
  have h_anti (j : Fin (m + 1)) : Antitone fun b : Fin k ↦ ν (τ j b, j) := fun b b' h_le ↦
    neg_le_neg_iff.1 (monotone_sort (fun b ↦ -ν (b, j)) h_le)
  have h_sort (τ' : Fin (m + 1) → Perm (Fin k)) (hτ' : ν ∈ positiveStepSet v P D 1 τ' Ω) :
      τ' = τ := by
    obtain ⟨-, h_pos, h_mem⟩ := hτ'
    -- A positive step bounded by `ν (τ' j b, j) - ν (τ' j b', j)` makes that difference positive.
    have h_desc (j : Fin (m + 1)) (b b' : Fin k) (h_succ : b.val + 1 = b') :
        ν (τ' j b', j) < ν (τ' j b, j) :=
      sub_pos.1 ((h_pos j (if v j then b' else b)).trans_le ((hΩ _).1 h_mem j b b' h_succ))
    exact funext fun j ↦ eq_sort_iff'.2 ((strictMono_iff_forall_covBy _).2 fun b b' h_cov ↦
      Prod.Lex.left _ _ (neg_lt_neg (h_desc j b b' h_cov.coe_fin.succ_eq)))
  rw [sum_eq_single τ fun τ' h_ne ↦ indicator_of_notMem (mt (h_sort τ') h_ne) _]
  by_cases h_deg : ∀ j, ∑ b, permStep v P 1 ν (b, j) ∈ Icc (D j - 1) (D j)
  · have h_left : ν ∈ positiveStepSet v P D 1 τ Ω ↔
        (∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P 1 (ν ∘ prodCongrLeft τ) (b, j)) ∧
          ν ∘ prodCongrLeft τ ∈ pieriCone v P := by
      simp only [positiveStepSet, mem_ofPred_eq, h_deg, hΩ, implies_true, true_and]
    have h_right (σ : Fin (m + 1) → Perm (Fin k)) : ν ∈ positiveStepSet v P D σ 1 univ ↔
        ∀ (j : Fin (m + 1)) (b : Fin k), 0 < permStep v P σ ν (b, j) := by
      simp only [positiveStepSet, mem_ofPred_eq, h_deg, implies_true, true_and, Set.mem_univ,
        and_true, show ν ∘ prodCongrLeft (1 : Fin (m + 1) → Perm (Fin k)) = ν from rfl]
    simp only [indicator_apply, h_left, h_right]
    simpa using (sum_sign_indicator_pos_eq_indicator_pieriCone P v hP h_anti).symm
  · simp only [indicator_apply, positiveStepSet, mem_ofPred_eq, h_deg, false_and, ite_false,
      sum_const_zero]

/-- For `f` on permutations of `Fin k`, the sum of `f (σ 0 * ⋯ * σ m)` over all families `σ` is
`k ! ^ m` times the sum of `f`: choose `σ 1, …, σ m` and solve for `σ 0`. -/
lemma sum_comp_prod_ofFn (f : Perm (Fin k) → ℝ) :
    ∑ σ : Fin (m + 1) → Perm (Fin k), f (ofFn σ).prod =
      k.factorial ^ m * ∑ τ : Perm (Fin k), f τ := by
  let e : Perm (Fin k) × (Fin m → Perm (Fin k)) ≃ (Fin (m + 1) → Perm (Fin k)) :=
    (prodCongrLeft fun g ↦ .mulRight (ofFn g).prod⁻¹).trans (consEquiv fun _ ↦ Perm (Fin k))
  rw [← e.sum_comp]
  simp [e, sum_prod_type_right, card_perm]

/-- Let `P > 1` and `q = P ^ (m + 1)`. Let `Ω` be a set whose preimage under the step map is the
cone. Then `Ω` fills the fraction `|det (1 - id / q)| / k ! * ∑ τ, sign τ / |det (1 - τ / q)|` of
the volume of the slab `degreeSlab k D` of vectors `β ≥ 0` with `∑ b, β (b, j)` in `[D j - 1, D j]`
for all `j`. -/
lemma volume_real_inter_degreeSlab_eq_signed_sum {v : Fin (m + 1) → Bool} (hP : 1 < P)
    (D : Fin (m + 1) → ℝ) {Ω : Set (Fin k × Fin (m + 1) → ℝ)}
    (hΩ : ∀ ν : Fin k × Fin (m + 1) → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    volume.real (Ω ∩ degreeSlab k D) =
      |detOneSubPerm (P ^ (m + 1)) (1 : Perm (Fin k))| / k.factorial *
        (∑ τ : Perm (Fin k), τ.sign / |detOneSubPerm (P ^ (m + 1)) τ|) *
          volume.real (degreeSlab k D) := by
  -- Integrate the pointwise count `sum_indicator_positiveStepSet` over `ν`: each set is a linear
  -- preimage of a part of the slab, and the determinants are known up to a common constant.
  let Δ (τ : Perm (Fin k)) : ℝ := |detOneSubPerm (P ^ (m + 1)) τ|
  show _ = Δ 1 / k.factorial * (∑ τ : Perm (Fin k), τ.sign / Δ τ) * volume.real (degreeSlab k D)
  obtain ⟨c, hc⟩ := exists_det_permStep_eq (k := k) P v hP
  obtain ⟨hc_ne, hΔ_ne⟩ : c ≠ 0 ∧ Δ 1 ≠ 0 := by
    simpa [hc, Δ] using det_permStep_ne_zero (k := k) P v hP 1
  have h_fin (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
      volume (positiveStepSet v P D σ τ Y) ≠ ⊤ := by
    rw [volume_positiveStepSet P v hP]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isBounded_inter_degreeSlab D Y).measure_lt_top.ne
  have h_vol (σ τ : Fin (m + 1) → Perm (Fin k)) (Y : Set (Fin k × Fin (m + 1) → ℝ)) :
      volume.real (positiveStepSet v P D σ τ Y) =
        (|c| * Δ (ofFn σ).prod)⁻¹ * volume.real (Y ∩ degreeSlab k D) := by
    simp [Measure.real, volume_positiveStepSet P v hP, hc, abs_mul, Δ, abs_nonneg]
  have h_meas_univ (σ : Fin (m + 1) → Perm (Fin k)) :
      MeasurableSet (positiveStepSet v P D σ 1 univ) := by
    simp only [positiveStepSet, measurableSet_setOfPred, Set.mem_Icc, Set.mem_univ]; fun_prop
  have h_meas_Ω (τ : Fin (m + 1) → Perm (Fin k)) :
      MeasurableSet (positiveStepSet v P D 1 τ Ω) := by
    simp only [positiveStepSet, hΩ, pieriCone, mem_ofPred_eq, measurableSet_setOfPred, Set.mem_Icc]
    fun_prop
  have h_int : ∑ τ : Fin (m + 1) → Perm (Fin k), volume.real (positiveStepSet v P D 1 τ Ω) =
      ∑ σ : Fin (m + 1) → Perm (Fin k),
        volume.real (positiveStepSet v P D σ 1 univ) * sign (ofFn σ).prod := by
    have h_count : ∫ ν, ∑ τ, (positiveStepSet v P D 1 τ Ω).indicator (fun _ ↦ (1 : ℝ)) ν =
        ∫ ν, ∑ σ : Fin (m + 1) → Perm (Fin k),
          (positiveStepSet v P D σ 1 univ).indicator (fun _ ↦ (sign (ofFn σ).prod : ℝ)) ν := by
      simp_rw [sum_indicator_positiveStepSet P (zero_le_one.trans hP.le) D hΩ]
    rw [integral_finsetSum, integral_finsetSum] at h_count
    · simpa [h_meas_univ, h_meas_Ω] using h_count
    · exact fun σ _ ↦ (integrableOn_const (h_fin σ 1 univ)).integrable_indicator (h_meas_univ σ)
    · exact fun τ _ ↦ (integrableOn_const (h_fin 1 τ Ω)).integrable_indicator (h_meas_Ω τ)
  have h_eq : (k.factorial : ℝ) ^ (m + 1) * ((|c| * Δ 1)⁻¹ * volume.real (Ω ∩ degreeSlab k D)) =
      k.factorial ^ m * ∑ τ : Perm (Fin k),
        (|c| * Δ τ)⁻¹ * volume.real (degreeSlab k D) * sign τ := by
    simpa [← sum_comp_prod_ofFn, h_vol, card_perm, Set.univ_inter] using h_int
  have h_sum : ∑ τ : Perm (Fin k), (|c| * Δ τ)⁻¹ * volume.real (degreeSlab k D) * sign τ =
      |c|⁻¹ * (∑ τ : Perm (Fin k), τ.sign / Δ τ) * volume.real (degreeSlab k D) := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun τ _ ↦ by ring
  rw [h_sum, pow_succ] at h_eq
  field_simp at h_eq ⊢
  linear_combination h_eq

end SignedCount

section InterlacingCone

open Finset Matrix MeasureTheory Equiv LinearMap ENNReal

/-- The slab of one letter, the nonnegative vectors of `ℝ ^ k` with sum at most `1`, has positive
volume. -/
lemma volume_real_degreeSlab_one_pos (k : ℕ) : 0 < volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
  let a : Fin k × Fin 1 → ℝ := fun _ ↦ (k : ℝ)⁻¹
  have h_box : Set.Icc 0 a ⊆ degreeSlab k (1 : Fin 1 → ℝ) := fun β ⟨h_low, h_up⟩ ↦
    ⟨h_low, fun j ↦ ⟨by simpa using sum_nonneg fun b _ ↦ h_low (b, j),
      (sum_le_sum fun b _ ↦ h_up (b, j)).trans (by simp [a, mul_inv_le_one])⟩⟩
  have h_box_pos : 0 < volume.real (Set.Icc 0 a) :=
    toReal_pos (by simp [a, Real.volume_Icc_pi]) measure_Icc_lt_top.ne
  exact h_box_pos.trans_le (measureReal_mono h_box (isBounded_degreeSlab 1).measure_lt_top.ne)

/-- The case of one letter, the only element of `Fin 1`, with sign `+` (`⊤` is the constant function
`true`). For `q > 1` the cone `pieriCone ⊤ q` of vectors with `q * β (b + 1) ≤ β b` fills the
fraction `∏ b < k, (q - 1) / (q ^ (b + 1) - 1)` of `degreeSlab k 1`, the simplex of vectors `β ≥ 0`
in `ℝ ^ k` with `∑ b, β b` in `[0, 1]`. -/
lemma volume_real_pieriCone_inter_degreeSlab_one (k : ℕ) {q : ℝ} (hq : 1 < q) :
    volume.real (pieriCone ⊤ q ∩ degreeSlab k (1 : Fin 1 → ℝ)) =
      (∏ b : Fin k, (q ^ (b.val + 1) - 1) / (q - 1))⁻¹ *
        volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
  -- The nonnegative part of the cone is an orthant in the coordinates `β b - q β (b + 1)`. Rescaled
  -- by `d b`, they define a triangular map `F` that keeps the degree `∑ b, β b`.
  let d (i : ℕ) : ℝ := (q ^ (i + 1) - 1) / (q - 1)
  have hd_pos (i : ℕ) : 0 < d i := by simp [d, one_lt_pow₀, hq]
  have hd_zero : d 0 = 1 := by simp [d, sub_ne_zero, hq.ne']
  have hd_succ (i : ℕ) : d (i + 1) - 1 = q * d i := by
    simp only [d]; field_simp [sub_ne_zero.2 hq.ne']; ring
  let coord (b : ℕ) : (Fin k × Fin 1 → ℝ) →ₗ[ℝ] ℝ := if h : b < k then .proj (⟨b, h⟩, 0) else 0
  have h_coord (b : Fin k) (β : Fin k × Fin 1 → ℝ) : coord b β = β (b, 0) := by simp [coord]
  let F : Module.End ℝ (Fin k × Fin 1 → ℝ) := pi fun x ↦ d x.1 • (coord x.1 - q • coord (x.1 + 1))
  have hF (β : Fin k × Fin 1 → ℝ) (b : Fin k) :
      F β (b, 0) = d b * (β (b, 0) - q * coord (b + 1) β) := by simp [F, h_coord]
  have h_det : F.det = ∏ b : Fin k, d b := by
    have h_tri : ((toMatrix' F).reindex (prodUnique _ _) (prodUnique _ _)).IsUpperTriangular := by
      intro b b' h_lt
      have h_ne : b.val ≠ b'.val ∧ b.val + 1 ≠ b'.val :=
        ⟨(Fin.lt_def.1 h_lt).ne', (Nat.lt_succ_of_lt (Fin.lt_def.1 h_lt)).ne'⟩
      simp [Fin.ext_iff, F, coord, DFunLike.dite_apply, h_ne]
    rw [← det_toMatrix', ← det_reindex_self (prodUnique _ _), det_of_isUpperTriangular h_tri]
    simp [Fin.ext_iff, F, coord, DFunLike.dite_apply]
  have h_det_pos : 0 < F.det := by simp [prod_pos, h_det, hd_pos]
  have h_deg (β : Fin k × Fin 1 → ℝ) : ∑ b, F β (b, 0) = ∑ b, β (b, 0) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    calc ∑ b : Fin k, (F β (b, 0) - β (b, 0))
        = ∑ b ∈ range k, ((d b - 1) * coord b β - (d (b + 1) - 1) * coord (b + 1) β) := by
          rw [sum_range]
          exact sum_congr rfl fun b _ ↦ by rw [hF, hd_succ, h_coord]; ring
      _ = 0 := by rw [sum_range_sub' fun b ↦ (d b - 1) * coord b β]; simp [hd_zero, coord]
  have h_pre : pieriCone ⊤ q ∩ degreeSlab k 1 = F ⁻¹' degreeSlab k 1 := by
    ext β
    have h_nonneg : 0 ≤ F β ↔ ∀ b : Fin k, q * coord (b + 1) β ≤ β (b, 0) := by
      simp [Pi.le_def, hF, hd_pos]
    suffices h_orthant :
        (∀ b b' : Fin k, b.val + 1 = b' → q * β (b', 0) ≤ β (b, 0)) ∧ 0 ≤ β ↔ 0 ≤ F β by
      simp [pieriCone, degreeSlab, h_deg, ← and_assoc, ← h_orthant]
    rw [h_nonneg]
    refine ⟨fun ⟨h_step, hβ⟩ b ↦ ?_, fun h_step ↦
      ⟨fun b b' h_succ ↦ by simpa [h_succ, h_coord] using h_step b, fun ⟨b, j⟩ ↦ ?_⟩⟩
    · by_cases hb : b.val + 1 < k
      · simpa [coord, hb] using h_step b ⟨b + 1, hb⟩ rfl
      · simpa [coord, hb] using hβ (b, 0)
    · -- `0 ≤ β b` for the last `b`; descend to all `b`.
      obtain rfl : j = 0 := Subsingleton.elim j 0
      induction b using WellFoundedGT.induction with
      | ind b ih =>
        refine (mul_nonneg (zero_le_one.trans hq.le) ?_).trans (h_step b)
        by_cases hb : b.val + 1 < k
        · simpa [coord, hb] using ih ⟨b + 1, hb⟩ (Nat.lt_succ_self b)
        · simp [coord, hb]
  rw [h_pre, Measure.real, volume.addHaar_preimage_linearMap h_det_pos.ne', toReal_mul,
    toReal_ofReal (abs_nonneg _), abs_inv, abs_of_pos h_det_pos, h_det, Measure.real]

/-- Volume of the image of the cone in a slab. Let `P > 1` and `q = P ^ N`, and let `Ω` be a set
whose preimage under the step map is the cone. Then the volume of `Ω ∩ degreeSlab k D`, multiplied
by `∏ l < k, (q ^ (l + 1) - 1) / (q - 1)`, equals the volume of the slab. -/
theorem prod_mul_volume_real_inter_degreeSlab {k N : ℕ} [NeZero N] {v : ZMod N → Bool} {P : ℝ}
    (hP : 1 < P) (D : ZMod N → ℝ) {Ω : Set (Fin k × ZMod N → ℝ)}
    (hΩ : ∀ ν : Fin k × ZMod N → ℝ, permStep v P 1 ν ∈ Ω ↔ ν ∈ pieriCone v P) :
    (∏ l : Fin k, ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1)) * volume.real (Ω ∩ degreeSlab k D) =
      volume.real (degreeSlab k D) := by
  -- By `volume_real_inter_degreeSlab_eq_signed_sum` the share `c` of `Ω` in the slab depends only
  -- on `k` and `q = P ^ N`. So it can be computed for one letter with the sign `+` and `q` in place
  -- of `P`.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  set q : ℝ := P ^ (m + 1)
  have hq : 1 < q := one_lt_pow₀ hP m.succ_ne_zero
  let c : ℝ := |detOneSubPerm q (1 : Perm (Fin k))| / k.factorial *
    ∑ τ : Perm (Fin k), τ.sign / |detOneSubPerm q τ|
  -- `ZMod (m + 1)` is `Fin (m + 1)` by definition.
  have h_share : volume.real (Ω ∩ degreeSlab k D) = c * volume.real (degreeSlab k D) :=
    volume_real_inter_degreeSlab_eq_signed_sum P hP D hΩ
  have h_block : volume.real (pieriCone ⊤ q ∩ degreeSlab k (1 : Fin 1 → ℝ)) =
      c * volume.real (degreeSlab k (1 : Fin 1 → ℝ)) := by
    -- For one letter the step map is the homothety of ratio `q - 1 > 0`.
    have h_cone (ν : Fin k × Fin 1 → ℝ) :
        permStep ⊤ q 1 ν ∈ pieriCone ⊤ q ↔ ν ∈ pieriCone ⊤ q := by
      have h_pos : 0 < q - 1 := sub_pos.2 hq
      simp [pieriCone, field]
    simpa only [zero_add, pow_one] using volume_real_inter_degreeSlab_eq_signed_sum (m := 0) q hq 1
      h_cone
  have hc : (∏ l : Fin k, (q ^ (l.val + 1) - 1) / (q - 1))⁻¹ = c :=
    mul_right_cancel₀ (volume_real_degreeSlab_one_pos k).ne'
      ((volume_real_pieriCone_inter_degreeSlab_one k hq).symm.trans h_block)
  rw [h_share, ← hc, mul_inv_cancel_left₀ (prod_pos fun l _ ↦ by simp [one_lt_pow₀, hq]).ne']

end InterlacingCone

end New

end GrhPort0

-- New.UpperBound.ElementaryDivisors.DefectCount
section GrhPort1

/-!
# The dimension of the forms of bounded defect

Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) over a field `K` of characteristic `p`, with
`P = T.P` and `q = T.q = P ^ N`. Exponents are indexed by `(b, s) ∈ Fin k × ZMod N`, and `s` is
called the letter. The defect of an exponent `β` at the letter `i` along the root `(a, a')` is the
linear form `∑ x, T.defectWeight i a a' x * β x`. Pieri's inequalities say that the defects along
the simple roots `(b, b + 1)` are at most `0`.

The forms whose translates by a Levi subgroup with two blocks have bounded defect along the root
between the blocks are counted by flags and lattice points. One substitutes `x ^ m` for the
variables, `m` a power of `q`, and multiplies by one monomial for each class of exponents modulo
`m`. Give the variable `(b, s)` the height `b` for even `s` and `-b` for odd `s`. Among the terms of
all translates of the resulting polynomial by the Levi subgroup, one of least height has defect at
most `0` along the other simple roots, and it occurs in the translate by a representative of a flag,
that is, of a coset of the lower Iwahori subgroup. A shift by an integral vector moves its exponent,
divided by `m`, into the cone of Pieri's inequalities. As `m` grows, the count of these exponents
becomes the volume of the cone cut by a slab, and the share of the cone in a slab is the inverse of
the number of all flags.

## Main definitions and results

* `New.FrobeniusCycle.defectCone`: the real vectors of bounded defect along the simple roots.
* `New.powerPacking`: a family of forms in the `m`-th powers of the variables, packed into one
  polynomial.
* `New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: the dimension of the forms of
  bounded defect is at most a number of flags times the volume of the part of a slab in which
  Pieri's inequalities hold.
* `New.FrobeniusCycle.index_mul_finrank_defectConditions_le`: in large degree, the parahoric index
  times the dimension of the forms of bounded defect is at most `1 + θ` times the number of
  exponents.

Notions from other files:
* `New.parahoric`: The parahoric subgroup of a labelling τ: matrices in GL_k(W), W local, whose
  (i,j) entry lies in the maximal ideal whenever τ(i) < τ(j).
* `New.FrobeniusCycle.defectConditions`: The forms F such that, for every g block diagonal with
  blocks of sizes a', k − a' and every β of defect above h along (a, a') at some letter, the
  coefficient of g·F at β lies in a given ideal I. In this file I = ⊥.
* `levi W (twoBlock k r)`: The block diagonal matrices with blocks r and k − r.
* `degreeSlab k D`: The real vectors β ≥ 0 whose degree ∑_b β(b,s) in each letter s lies in [D
  s − 1, D s].

## Notation

In the count, `m = q ^ j` is a power of `q`. As matrices act transposed, the lower Iwahori subgroup
is used.

## Relation to the literature

Volumes of interlacing regions, Frobenius amplification and counting by leading terms along flags
are known in the literature. Related work: Forrester–Zhang, Corank-1 projections and the randomised
Horn problem, 2021 (after Dixon, 1905; Anderson, 1991); Bombieri, Counting points on curves over
finite fields, Sém. Bourbaki 430, 1973; Okounkov, Brunn–Minkowski inequality for multiplicities,
1996.
-/

/-!
## Forms of bounded defect: flags times the volume of a cone

The lower Iwahori subgroup is `parahoric W Fin.val`.
-/

section FlagsAndVolume

open Subgroup MvPolynomial Matrix Finset Module Nat Fintype Finsupp MeasureTheory Set Filter

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- Over a local ring `W` with finite residue field, the parahoric subgroup of `GL_k(W)` of every
labelling `τ` has finite index. -/
instance [Finite (IsLocalRing.ResidueField W)] (τ : Fin k → ℕ) :
    (parahoric (k := k) W τ).FiniteIndex :=
  finiteIndex_of_le (ker_le_comap (GeneralLinearGroup.map (IsLocalRing.residue W)) _)

/-- Bound for the number of full flags over a finite field `K` with `q` elements: the index of the
subgroup of lower triangular matrices in `GL_k(K)` is at most `∏ (q ^ (l + 1) - 1) / (q - 1)` over
`l < k`. -/
lemma index_borel_le [Finite K] :
    (parabolic (R := K) (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index ≤
      ∏ l : Fin k, ((Nat.card K : ℝ) ^ (l.val + 1) - 1) / (Nat.card K - 1) := by
  -- A unit on the diagonal and `i` free entries left of it, in each row `i`, give
  -- `∏ (q - 1) q ^ i` elements of `B`. Divide `#GL = ∏ q ^ i (q ^ (i + 1) - 1)` by this number.
  set B : Subgroup (GL (Fin k) K) := parabolic (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))
  set q : ℝ := (Nat.card K : ℝ)
  let Rows : Type := ∀ i : Fin k, Kˣ × (Set.Iio i → K)
  let low (x : Rows) : Matrix (Fin k) (Fin k) K :=
    of fun i j ↦ if i < j then 0 else if h : j < i then (x i).2 ⟨j, h⟩ else (x i).1
  have det_low (x : Rows) : (low x).det ≠ 0 := by
    simp +contextual [low, BlockTriangular, det_of_isLowerTriangular, univ.prod_eq_zero_iff]
  let f (x : Rows) : B := ⟨.mkOfDetNeZero _ (det_low x), fun _ _ hij ↦ ite_eq_left hij⟩
  have f_inj : f.Injective := by
    intro x y hxy
    have h_low : low x = low y :=
      congrArg (fun g : B ↦ ((g : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)) hxy
    ext i j
    · simpa [low] using congrFun₂ h_low i i
    · simpa [low, Set.mem_Iio.1 j.2, (Set.mem_Iio.1 j.2).not_gt] using congrFun₂ h_low i j
  have h_card : (B.index : ℝ) * Nat.card Rows ≤ Nat.card (GL (Fin k) K) :=
    mod_cast (mul_le_mul_right (card_le_card_of_injective f f_inj) _).trans B.index_mul_card.le
  have hq : 1 < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have h_rows : (Nat.card Rows : ℝ) = ∏ i : Fin k, (q - 1) * q ^ i.val := by
    simp [Rows, q, Nat.card_pi, Nat.card_units]
  have h_GL : (Nat.card (GL (Fin k) K) : ℝ) = ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by
    simp [q, card_GL_eq_prod, prod_range]
  have h_pos : 0 < ∏ i : Fin k, (q - 1) * q ^ i.val :=
    prod_pos fun i _ ↦ mul_pos (sub_pos.2 hq) (pow_pos (one_pos.trans hq) _)
  refine le_of_mul_le_mul_right ?_ h_pos
  calc (B.index : ℝ) * ∏ i : Fin k, (q - 1) * q ^ i.val
      ≤ ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by rwa [h_rows, h_GL] at h_card
    _ = (∏ l : Fin k, (q ^ (l.val + 1) - 1) / (q - 1)) * ∏ i : Fin k, (q - 1) * q ^ i.val := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field [(sub_pos.2 hq).ne']

/-- The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the
root `(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. The set `T.defectCone a h` consists
of the real vectors `β` whose defect, at every letter, is at most `h` along the simple root
`(a, a + 1)` and at most `0` along the other simple roots `(b, b + 1)`. For `h = 0` these are
Pieri's inequalities, see `New.FrobeniusCycle.permStep_mem_defectCone_iff`. The condition `β ≥ 0` is
not part of this set; it comes with the slab. -/
def FrobeniusCycle.defectCone (T : FrobeniusCycle N W K) (a : Fin k) (h : ℝ) :
    Set (Fin k × ZMod N → ℝ) :=
  {β : Fin k × ZMod N → ℝ |
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → T.defectWeight i b b' ⬝ᵥ β ≤
      (if b = a then h else 0)}

/-- The vectors `β ≥ 0` with degree `∑ b, β (b, s)` in `[D s - 1, D s]` for each letter `s`, and
with defect at every letter at most `h` along `(a, a + 1)` and at most `0` along the other simple
roots `(b, b + 1)`, form a convex set. -/
lemma FrobeniusCycle.convex_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) (a : Fin k)
    (h : ℝ) (D : ZMod N → ℝ) :
    Convex ℝ (T.defectCone a h ∩ degreeSlab k D) := by
  rintro x ⟨hx_cone, hx_nonneg, hx_deg⟩ y ⟨hy_cone, hy_nonneg, hy_deg⟩ s t hs ht hst
  refine ⟨fun i b b' hb ↦ ?_, add_nonneg (smul_nonneg hs hx_nonneg) (smul_nonneg ht hy_nonneg),
    fun j ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    exact convex_Iic (if b = a then h else 0) (hx_cone i b b' hb) (hy_cone i b b' hb) hs ht hst
  · simpa [univ.mul_sum, sum_add_distrib] using
      convex_Icc (D j - 1) (D j) (hx_deg j) (hy_deg j) hs ht hst

omit [NeZero N] in
/-- In characteristic `T.p`, the values of the embedding `T.embedding s` of each letter `s` are
fixed by raising to the power `q ^ j`, with `q = T.q = P ^ N`. -/
lemma FrobeniusCycle.embedding_pow_q_pow (T : FrobeniusCycle N W K) [CharP K T.p]
    (s : ZMod N) (y : W) (j : ℕ) :
    T.embedding s y ^ T.q ^ j = T.embedding s y := by
  have h_dvd := T.frobenius_pow_congr (N * j) s y
  rw [show s + (N * j : ℕ) = s by simp [ZMod.natCast_self], CharP.cast_eq_zero K T.p,
    zero_dvd_iff, sub_eq_zero] at h_dvd
  rw [q, ← pow_mul, ← h_dvd]

/-- In characteristic `T.p`, the linear substitution `T.polyAction g` by which a matrix `g` acts on
polynomials over `K` commutes with the substitution `x ↦ x ^ m` of the variables, for every power
`m` of `q = T.q`. -/
lemma FrobeniusCycle.polyAction_commute_expand (T : FrobeniusCycle N W K) [CharP K T.p]
    {m j : ℕ} (hm : m = T.q ^ j) (g : GL (Fin k) W) :
    Commute (T.polyAction g) (expand m) := by
  -- Raising to the power `m` is additive and fixes the entries of the twisted matrices.
  have : Fact (Nat.Prime T.p) := Fact.mk T.prime
  have h_pow : m = T.p ^ (T.frobExp * (N * j)) := by simp [hm, pow_mul]
  have h_fixed (s : ZMod N) (y : W) : T.embedding s y ^ m = T.embedding s y := by
    rw [hm, T.embedding_pow_q_pow]
  subst h_pow
  refine algHom_ext fun y ↦ ?_
  simp [polyAction_X, sum_pow_char_pow, mul_pow, ← C_pow, letterMatrix, h_fixed]

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K`: ring maps `ι s : W → K`,
one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. A matrix
`g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution
`T.polyAction g`, given in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse
transpose of `g` for odd `s`. This action keeps the degree in each letter: if `x ^ ε` occurs in the
translate by `g` of the monomial `x ^ γ`, then `ε` and `γ` have the same degree in the letter
`s`. -/
lemma FrobeniusCycle.sum_eq_of_coeff_polyAction_monomial (T : FrobeniusCycle N W K)
    {g : GL (Fin k) W} {γ ε : Fin k × ZMod N →₀ ℕ}
    (hε : (T.polyAction g (monomial γ 1)).coeff ε ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, ε (b, s) = ∑ b : Fin k, γ (b, s) := by
  -- The translate is a product of powers of linear forms, each in the variables of one letter,
  -- so it is homogeneous for the weight `c` that counts the degree in the letter `s`.
  let c (x : Fin k × ZMod N) : ℕ := if x.2 = s then 1 else 0
  have h_linear (x : Fin k × ZMod N) : IsWeightedHomogeneous c (T.polyAction g (X x)) (c x) := by
    rw [polyAction_X]
    exact .sum _ _ _ fun b _ ↦ (isWeightedHomogeneous_X K c (b, x.2)).C_mul _
  have h_homogeneous : IsWeightedHomogeneous c (T.polyAction g (monomial γ 1))
      (∑ x : Fin k × ZMod N, γ x • c x) := by
    simpa [monomial_eq, Finsupp.prod_pow] using
      IsWeightedHomogeneous.prod univ _ _ fun x _ ↦ (h_linear x).pow (γ x)
  simpa [c, weight_eq_sum, sum_prod_type] using h_homogeneous hε

/-! ### Powers -/

/-- An exponent in the class `u` modulo `m` whose degree in each letter `s` lies in
`[m k, m k + m]`: the number `m (k - ⌊(∑ b, u (b, s)) / m⌋)` is added to the entry of `u` at the
index `(a, s)`. -/
noncomputable def residueExponent (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) :
    Fin k × ZMod N →₀ ℕ :=
  equivFunOnFinite.symm fun x : Fin k × ZMod N ↦
    u x + m * if x.1 = a then k - (∑ b : Fin k, (u (b, x.2)).val) / m else 0

/-- The exponent `New.residueExponent a u` lies in the class `u` modulo `m`. -/
lemma residueExponent_mod (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (x : Fin k × ZMod N) :
    residueExponent a u x % m = u x := by
  rw [residueExponent, equivFunOnFinite_symm_apply_apply, Nat.add_mul_mod_self_left,
    mod_eq_of_lt (u x).is_lt]

/-- The exponent `residueExponent a u` has the entries `u (b, s) < m`, with `m (k - ⌊d / m⌋)` added
where `b = a`, for `d = ∑ b, u (b, s)`. Its degree in each letter `s` lies in `[m k, m k + m]`. -/
lemma sum_residueExponent_mem_Icc (a : Fin k) {m : ℕ} (u : Fin k × ZMod N → Fin m) (s : ZMod N) :
    ∑ b : Fin k, residueExponent a u (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  set d : ℕ := ∑ b : Fin k, (u (b, s)).val with hd
  have h_sum : ∑ b : Fin k, residueExponent a u (b, s) = d + m * (k - d / m) := by
    simp [residueExponent, sum_add_distrib, hd]
  have h_le : d ≤ m * k :=
    calc d ≤ ∑ _b : Fin k, m := sum_le_sum fun b _ ↦ (u (b, s)).is_lt.le
      _ = m * k := by simp [mul_comm]
  have h_split : m * (k - d / m) + m * (d / m) = m * k := by
    rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_of_le_mul h_le)]
  have h_div : m * (d / m) + d % m = d := Nat.div_add_mod d m
  have h_mod : d % m < m := Nat.mod_lt d (u (a, s)).pos
  rw [h_sum, Set.mem_Icc]
  omega

/-- Packing of a family `F` of forms of degree `n` in each letter, one for each class `u` of
exponents modulo `m`, into the polynomial `∑ u, F u (x ^ m) * x ^ γ u`, with
`γ u = New.residueExponent a u`. -/
noncomputable def powerPacking (a : Fin k) (n m : ℕ) :
    ((Fin k × ZMod N → Fin m) → Exponents N k n → K) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
  ∑ u : Fin k × ZMod N → Fin m, .mulRight K (monomial (residueExponent a u) 1) ∘ₗ
    (expand m).toLinearMap ∘ₗ polyOfCoeffs ∘ₗ .proj u

/-- Substituting `x ^ m` for the variables `x` in the form with coefficients `G` multiplies its
exponents by `m`. -/
lemma expand_polyOfCoeffs {n : ℕ} (m : ℕ) (G : Exponents N k n → K) :
    expand m (polyOfCoeffs G) = ∑ δ : Exponents N k n, monomial (m • exponentOf δ) (G δ) := by
  simp [polyOfCoeffs, expand_monomial]

lemma powerPacking_apply {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} :
    powerPacking a n m F = ∑ u : Fin k × ZMod N → Fin m,
      expand m (polyOfCoeffs (F u)) * monomial (residueExponent a u) 1 := by
  simp [powerPacking]

/-- Let `F u` be forms of degree `n` in each letter `s ∈ ℤ/N`, one for each class `u` of exponents
modulo `m`. They are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`. Here
`γ u = residueExponent a u` is `u` with multiples of `m` added at the index `(a, s)` in each letter
`s`. The terms do not interfere: the coefficient of the packed polynomial at
`m • exponentOf β + γ u` is the coefficient of `F u` at `β`. -/
lemma coeff_powerPacking {n m : ℕ} {a : Fin k}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (u : Fin k × ZMod N → Fin m) (β : Exponents N k n) :
    (powerPacking a n m F).coeff (m • exponentOf β + residueExponent a u) = F u β := by
  have h_class (v : Fin k × ZMod N → Fin m) (δ : Exponents N k n)
      (h_eq : m • exponentOf δ + residueExponent a v = m • exponentOf β + residueExponent a u) :
      v = u := by
    ext x
    simpa [Nat.mul_add_mod, residueExponent_mod] using congrArg (· x % m) h_eq
  simp only [powerPacking_apply, expand_polyOfCoeffs, Finset.sum_mul, monomial_mul_monomial,
    mul_one, coeff_sum, coeff_monomial]
  rw [Fintype.sum_eq_single u fun v hv ↦
    sum_eq_zero fun δ _ ↦ ite_eq_right fun h_eq ↦ hv (h_class v δ h_eq)]
  simp [(u (a, 0)).pos.ne']

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
Let `m` be a power of `q`. The forms `F u`, of degree `n` in each letter, are packed into
`powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where `γ u = residueExponent a u` is the vector
`u` of residues modulo `m` with `m (k - ⌊(∑ b, u (b, s)) / m⌋)` added at each index `(a, s)`.
Translating by `g` replaces each monomial `x ^ γ u` by its translate and each `F u` by its
translate, which has the coefficients `T.letterRep n g *ᵥ F u`; here `T.letterRep n g` is the matrix
of the action on such forms. -/
lemma FrobeniusCycle.polyAction_powerPacking (T : FrobeniusCycle N W K) {n m j : ℕ} {a : Fin k}
    {g : GL (Fin k) W} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) :
    T.polyAction g (powerPacking a n m F) =
      ∑ u : Fin k × ZMod N → Fin m, ∑ δ : Exponents N k n,
        monomial (m • exponentOf δ) ((T.letterRep n g *ᵥ F u) δ) *
          T.polyAction g (monomial (residueExponent a u) 1) := by
  have h_comm (f : MvPolynomial (Fin k × ZMod N) K) :
      T.polyAction g (expand m f) = expand m (T.polyAction g f) :=
    AlgHom.congr_fun (T.polyAction_commute_expand hm g).eq f
  simp only [powerPacking_apply, map_sum, map_mul, h_comm, polyAction_polyOfCoeffs,
    expand_polyOfCoeffs (m := m) (G := T.letterRep n g *ᵥ _), Finset.sum_mul]

/-- Let `T` be a Frobenius cycle over a field `K` of characteristic `T.p`, and let `m` be a power of
the number `T.q` of elements of the residue field of `W`. The forms `F u`, of degree `n` in each
letter, are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where the exponent
`γ u` is the class `u` modulo `m` with multiples of `m` added at the index `a`. Each exponent `α` of
the translate of this polynomial by `g ∈ GL_k(W)` is `m δ + ε`, where `δ` is an exponent of the
translate `T.letterRep n g *ᵥ F u` of some `F u` and `ε` has degree in `[m k, m k + m]` in each
letter. -/
lemma FrobeniusCycle.exists_eq_add_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) :
    ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponents N k n) (ε : Fin k × ZMod N →₀ ℕ),
      α = m • exponentOf δ + ε ∧
      (T.letterRep n g *ᵥ F u) δ ≠ 0 ∧
      ∀ s : ZMod N, ∑ b : Fin k, ε (b, s) ∈ Set.Icc (m * k) (m * k + m) := by
  classical
  obtain ⟨u, δ, hδ⟩ : ∃ (u : Fin k × ZMod N → Fin m) (δ : Exponents N k n),
      (monomial (m • exponentOf δ) ((T.letterRep n g *ᵥ F u) δ) *
        T.polyAction g (monomial (residueExponent a u) 1)).coeff α ≠ 0 := by
    by_contra! h_zero
    simp [T.polyAction_powerPacking hm, h_zero] at hα
  obtain ⟨ε, rfl⟩ : ∃ ε, α = m • exponentOf δ + ε := le_iff_exists_add.1 <| by
    by_contra h_not_le
    simp [coeff_monomial_mul', h_not_le] at hδ
  rw [coeff_monomial_mul] at hδ
  refine ⟨u, δ, ε, rfl, left_ne_zero_of_mul hδ, fun s ↦ ?_⟩
  rw [T.sum_eq_of_coeff_polyAction_monomial (right_ne_zero_of_mul hδ) s]
  exact sum_residueExponent_mem_Icc a u s

/-- Let `T` be a Frobenius cycle over a field `K` of characteristic `T.p`, and let `m` be a power of
the number `T.q` of elements of the residue field of `W`. The forms `F u`, of degree `n` in each
letter, are packed into `powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where the exponent
`γ u` is the class `u` modulo `m` with multiples of `m` added at the index `a`. Each exponent `α` of
the translate of this polynomial by `g ∈ GL_k(W)` has degree in `[m (n + k), m (n + k + 1)]` in each
letter `s`. -/
lemma FrobeniusCycle.sum_mem_Icc_of_coeff_polyAction_powerPacking (T : FrobeniusCycle N W K)
    {n m j : ℕ} {a : Fin k} {g : GL (Fin k) W} {α : Fin k × ZMod N →₀ ℕ}
    {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p] (hm : m = T.q ^ j)
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0) (s : ZMod N) :
    ∑ b : Fin k, α (b, s) ∈ Set.Icc (m * (n + k)) (m * (n + k + 1)) := by
  obtain ⟨u, δ, ε, rfl, -, hε⟩ := T.exists_eq_add_of_coeff_polyAction_powerPacking hm hα
  have h_deg : ∑ b : Fin k, exponentOf δ (b, s) = n := by
    simpa [exponentOf, degree_eq_sum] using (δ s).degree_eq
  have h_sum : ∑ b : Fin k, (m • exponentOf δ + ε) (b, s) = m * n + ∑ b : Fin k, ε (b, s) := by
    simp [sum_add_distrib, ← h_deg, Finset.mul_sum]
  have h_range := Set.mem_Icc.1 (hε s)
  rw [h_sum, Set.mem_Icc]
  constructor <;> linarith

/-- Let `m` be a power of `q`, let `L = levi W (twoBlock k a')` be the group of block diagonal
matrices with blocks `a'` and `k - a'`, and let `g ∈ L`. Let the `F u` lie in
`T.defectConditions n a a' ⊥ h`, the space of forms of degree `n` in each letter whose translates by
`L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of defect above `h` along
`(a, a')` at some letter. Then each exponent `α` of the translate by `g` of the packed polynomial
`∑ u, F u (x ^ m) * x ^ residueExponent a u` has defect at most `m (h + 2 (k + 1))` along `(a, a')`,
at every letter `i`. -/
lemma FrobeniusCycle.weight_defectWeight_le_of_coeff_polyAction_powerPacking
    (T : FrobeniusCycle N W K) {n m j : ℕ} {a a' : Fin k} {h : ℝ} {g : GL (Fin k) W}
    {α : Fin k × ZMod N →₀ ℕ} {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K} [CharP K T.p]
    (hm : m = T.q ^ j) (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ h)
    (hg : g ∈ levi W (twoBlock k a')) (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (i : ZMod N) :
    weight (T.defectWeight i a a') α ≤ m * (h + 2 * (k + 1)) := by
  obtain ⟨u, δ, ε, rfl, hδ, hε⟩ := T.exists_eq_add_of_coeff_polyAction_powerPacking hm hα
  have hδ_le : weight (T.defectWeight i a a') (exponentOf δ) ≤ h :=
    not_lt.1 fun h_lt ↦ hδ (hF u g hg δ ⟨i, h_lt⟩)
  have hε_le : |weight (T.defectWeight i a a') ε| ≤ 2 * (m * k + m) :=
    T.abs_weight_defectWeight_le fun s ↦ mod_cast (hε s).2
  rw [map_add, map_nsmul, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hδ_le (cast_nonneg m), le_of_abs_le hε_le]

/-! ### Least height -/

/-- Let the height of a variable be its row index at even letters and minus its row index at odd
letters. In characteristic `T.p`, a matrix `g` that is lower triangular modulo the maximal ideal
sends the variable `u` to a multiple of itself, by a diagonal entry of `T.letterMatrix u.2 g`, plus
a linear combination of variables of height at least `height u + 1`. The latter is stated as
membership in the Gauss filtration for the heights and the powers of the square root
`T.sqrtPrime = 0` of `T.p`. -/
lemma FrobeniusCycle.polyAction_X_sub_mem_gaussFiltration (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    (u : Fin k × ZMod N) :
    T.polyAction g (X u) - C (T.letterMatrix u.2 g u.1 u.1) * X u ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (height u + 1) := by
  rw [polyAction_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ u.1), add_sub_cancel_left]
  simp_rw [C_mul_X_eq_monomial]
  refine sum_mem fun c hc ↦ monomial_mem_gaussFiltration (mem_adicFiltration_of_nonpos ?_)
  intro (h_ne : T.letterMatrix u.2 g c u.1 ≠ 0)
  -- An entry on the wrong side of the diagonal is divisible by `p = 0`.
  have h_not_dvd : ¬(T.p : K) ∣ T.letterMatrix u.2 g c u.1 := by
    simpa [CharP.cast_eq_zero K T.p] using h_ne
  have hc_ne : c.val ≠ u.1.val := Fin.val_ne_of_ne (ne_of_mem_erase hc)
  have h_greater : height u + 1 ≤ height (c, u.2) := by
    cases h_even : T.isEven u.2 with
    | true =>
      have h_side : u.1.val + 1 ≤ c.val := hc_ne.symm.lt_of_le <| not_lt.1 fun h_lt ↦
        h_not_dvd (T.p_dvd_letterMatrix_of_mem_parahoric_of_isEven u.2 hg h_even h_lt)
      simpa [h_height, h_even] using (mod_cast h_side : (u.1.val + 1 : ℝ) ≤ c.val)
    | false =>
      have h_side : c.val + 1 ≤ u.1.val := hc_ne.lt_of_le <| not_lt.1 fun h_lt ↦
        h_not_dvd (T.p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven u.2 hg h_even h_lt)
      simp only [h_height, h_even, Bool.false_eq_true, ite_false]
      linarith [(mod_cast h_side : (c.val + 1 : ℝ) ≤ u.1.val)]
  simpa [weight_single] using h_greater

/-- Let the height of a variable be its row index at even letters and minus its row index at odd
letters, and let all terms of `f` have height at least that of `α`. In characteristic `T.p`, a
matrix `g` that is lower triangular modulo the maximal ideal multiplies the coefficient of `f` at
`α` by a product of diagonal entries, because it sends each monomial to a multiple of itself plus
monomials of greater height. -/
lemma FrobeniusCycle.coeff_polyAction_of_mem_parahoric (T : FrobeniusCycle N W K) [CharP K T.p]
    {g : GL (Fin k) W} (hg : g ∈ parahoric W Fin.val) {height : Fin k × ZMod N → ℝ}
    (h_height : ∀ y : Fin k × ZMod N, height y = if T.isEven y.2 then (y.1 : ℝ) else -y.1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α)) :
    (T.polyAction g f).coeff α =
      (∏ u : Fin k × ZMod N, T.letterMatrix u.2 g u.1 u.1 ^ α u) * f.coeff α := by
  -- Compare `g` with its diagonal part `diag`; the two differ by terms of greater height.
  let d (u : Fin k × ZMod N) : K := T.letterMatrix u.2 g u.1 u.1
  let diag : MvPolynomial (Fin k × ZMod N) K →ₐ[K] MvPolynomial (Fin k × ZMod N) K :=
    aeval fun u ↦ C (d u) * X u
  have h_diag (f' : MvPolynomial (Fin k × ZMod N) K) :
      (diag f').coeff α = (∏ u : Fin k × ZMod N, d u ^ α u) * f'.coeff α := by
    induction f' using MvPolynomial.induction_on' with
    | monomial γ c =>
      have h_monomial : diag (monomial γ c) = monomial γ ((∏ u, d u ^ γ u) * c) := by
        simp [diag, monomial_eq, Finsupp.prod_pow, mul_pow, prod_mul_distrib, mul_comm,
          mul_left_comm]
      rw [h_monomial, coeff_monomial, coeff_monomial]
      split_ifs with h_eq <;> simp [h_eq]
    | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
  have h_level (u : Fin k × ZMod N) :
      diag (X u) ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (height u) := by
    rw [aeval_X, C_mul_X_eq_monomial]
    exact monomial_mem_gaussFiltration
      (mem_adicFiltration_of_nonpos fun _ ↦ by simp [weight_single])
  -- The gain `1` is weakened to the gain `20⁻¹` of `algHom_sub_mem_of_mem_gaussFiltration`.
  have h_higher (u : Fin k × ZMod N) : T.polyAction g (X u) - diag (X u) ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (height u + 20⁻¹) := by
    simpa [diag] using IsRealFiltration.antitone (by linarith)
      (T.polyAction_X_sub_mem_gaussFiltration hg h_height u)
  have h_gain : T.polyAction g f - diag f ∈
      gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α + 20⁻¹) :=
    (algHom_sub_mem_of_mem_gaussFiltration diag _ hf h_level _ h_higher C_mem_gaussFiltration).right
  -- As `T.sqrtPrime = 0`, a coefficient of positive order vanishes.
  have sqrtPrime_eq_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  have h_dvd : T.sqrtPrime ^ ⌈weight height α + 20⁻¹ - weight height α⌉₊ ∣
      (T.polyAction g f - diag f).coeff α :=
    mem_adicFiltration_iff.1 (mem_gaussFiltration_iff.1 h_gain α)
  simpa [sqrtPrime_eq_zero, sub_eq_zero, h_diag] using h_dvd

/-- Let `L = levi W τ` be the group of matrices whose entry `(b, c)` vanishes for `τ b ≠ τ c`, and
let `R` represent the right cosets in `L` of its intersection with the lower Iwahori subgroup
`parahoric W Fin.val` of matrices that are lower triangular modulo the maximal ideal. Some translate
of a polynomial `f ≠ 0` by an element `x` of `R` has an exponent `α` of defect at most `0` along all
simple roots `(b, b + 1)` with `τ b = τ (b + 1)`, at all letters. -/
lemma FrobeniusCycle.exists_coeff_ne_zero_weight_defectWeight_nonpos (T : FrobeniusCycle N W K)
    [CharP K T.p] {τ : Fin k → ℕ} {R : Set (levi W τ)}
    (hR : IsComplement ((parahoric W Fin.val).subgroupOf (levi W τ) : Set (levi W τ)) R)
    {f : MvPolynomial (Fin k × ZMod N) K} (hf : f ≠ 0) :
    ∃ (x : R) (α : Fin k × ZMod N →₀ ℕ), (T.polyAction x f).coeff α ≠ 0 ∧
      ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → τ b = τ b' →
        weight (T.defectWeight i b b') α ≤ 0 := by
  -- Take a term of least height among all translates of `f` by `L`. It occurs at a representative,
  -- and `weight_defectWeight_nonpos_of_least` applies to each simple root inside a block.
  let height (y : Fin k × ZMod N) : ℝ := if T.isEven y.2 then y.1 else -y.1
  let S : Set (Fin k × ZMod N →₀ ℕ) := {α | ∃ g ∈ levi W τ, (T.polyAction g f).coeff α ≠ 0}
  have h_finite : S.Finite := (finite_of_degree_le f.totalDegree).subset fun α ⟨g, _, hα⟩ ↦
    (le_totalDegree (MvPolynomial.mem_support_iff.2 hα)).trans (T.totalDegree_polyAction_le g f)
  have h_nonempty : S.Nonempty :=
    (MvPolynomial.support_nonempty.2 hf).imp fun α hα ↦ ⟨1, one_mem _, by simpa using hα⟩
  obtain ⟨α, ⟨g, hg, hα⟩, h_min⟩ := Set.exists_min_image S (weight height) h_finite h_nonempty
  have h_least (g' : GL (Fin k) W) (hg' : g' ∈ levi W τ) :
      T.polyAction g' f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α) :=
    fun α' ↦ mem_adicFiltration_of_nonpos fun hα' ↦ sub_nonpos.2 (h_min α' ⟨g', hg', hα'⟩)
  -- Write `g = y x` with `y` lower triangular modulo the maximal ideal and `x` in `R`. No term of
  -- the translate by `x` has smaller height, so the coefficient for `g` is a multiple of the one
  -- for `x`.
  obtain ⟨⟨y, x⟩, hyx⟩ := hR.2 ⟨g, hg⟩
  have h_occurs : (T.polyAction x f).coeff α ≠ 0 := by
    rw [show g = y * x from congrArg Subtype.val hyx.symm, map_mul, AlgHom.mul_apply,
      T.coeff_polyAction_of_mem_parahoric (Subgroup.mem_subgroupOf.1 y.2) (fun _ ↦ rfl)
        (h_least x x.val.property)] at hα
    exact right_ne_zero_of_mul hα
  refine ⟨x, α, h_occurs, fun i b b' hb h_block ↦ ?_⟩
  have h_ne : b ≠ b' := fun h_eq ↦ by simp [h_eq] at hb
  have h_step (s : ZMod N) : height (T.rootVar b b' s) - height (T.rootVar b' b s) = 1 := by
    cases h_even : T.isEven s <;> simp [height, rootVar, h_even, ← hb]
  refine T.weight_defectWeight_nonpos_of_least i h_ne h_step (fun g' hg' ↦ ?_) h_occurs
  rw [← AlgHom.mul_apply, ← map_mul]
  exact h_least _ (mul_mem (rootSL_le_levi h_block hg') x.val.property)

/-! ### The shift -/

/-- The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the
root `(a, a')`, is the linear form with coefficients `T.defectWeight i a a'`, namely `β v + ∑ s, ± P
^ ((s - i) mod N) * (β (a', s) - β (a, s)) / (q - 1)`, with the sign `+` at even `s`, where
`v = T.rootVar a a' i` is `(a', i)` for even `i` and `(a, i)` for odd `i`. Let
`β = permStep T.isEven T.P 1 ν`, that is, `β (b, s) = ± (P * ν (b, s + 1) - ν (b, s))` with the same
signs. Then the defect of `β` is `β v - (ν (a, i) - ν (a', i))`. -/
lemma FrobeniusCycle.defectWeight_dotProduct_permStep (T : FrobeniusCycle N W K) {a a' : Fin k}
    (i : ZMod N) (ν : Fin k × ZMod N → ℝ) :
    T.defectWeight i a a' ⬝ᵥ permStep T.isEven T.P 1 ν =
      permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i)) := by
  -- Each letter `s` contributes `telescope (s - 1) - telescope s`, and these terms cancel in the
  -- sum over all letters. The letter `i` contributes the right side in addition.
  have hq : ((T.p : ℝ) ^ T.frobExp) ^ N - 1 ≠ 0 := mod_cast (sub_pos.2 T.one_lt_q).ne'
  let telescope (s : ZMod N) : ℝ :=
    T.P ^ (1 + (s - i).val) * (ν (a, s + 1) - ν (a', s + 1)) / (T.q - 1)
  have h_prev (s : ZMod N) : telescope (s - 1) =
      T.P ^ (if s = i then N else (s - i).val) * (ν (a, s) - ν (a', s)) / (T.q - 1) := by
    simp [telescope, one_add_val_sub_one_sub]
  have h_letter (s : ZMod N) :
      ∑ b : Fin k, T.defectWeight i a a' (b, s) * permStep T.isEven T.P 1 ν (b, s) =
        telescope (s - 1) - telescope s +
        if s = i then permStep T.isEven T.P 1 ν (T.rootVar a a' i) - (ν (a, i) - ν (a', i))
        else 0 := by
    rw [h_prev]
    simp only [telescope, defectWeight, rootVar, one_add_val_sub_one_sub]
    -- Only the rows a and a' contribute; the cases are s = i or not, and the parity of s.
    rcases eq_or_ne s i with rfl | hs <;> by_cases h_even : T.isEven s <;>
      simp [div_eq_mul_inv, sub_mul, *] <;> field
  have h_circle : ∑ s : ZMod N, telescope (s - 1) = ∑ s : ZMod N, telescope s :=
    (Equiv.subRight 1).sum_comp telescope
  rw [dotProduct, Fintype.sum_prod_type_right, sum_congr rfl fun s _ ↦ h_letter s]
  simp [sum_add_distrib, h_circle, -permStep_apply]

/-- There is an integral vector `σ ≥ 0` of degree `∑ b, σ (b, s)` at most `P ^ (2 (a + 1)) - 1` in
each letter `s` that lies in `T.defectCone a (-1)`: its defect, at every letter, is at most `-1`
along `(a, a + 1)` and at most `0` along the other simple roots `(b, b + 1)`. -/
lemma FrobeniusCycle.exists_mem_defectCone_sum_le (T : FrobeniusCycle N W K) (a : Fin k) :
    ∃ σ ∈ T.defectCone a (-1),
      0 ≤ σ ∧
      (∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) ∧
      ∀ s : ZMod N, ∑ b : Fin k, σ (b, s) ≤ (T.P ^ (2 * (a.val + 1)) - 1 : ℝ) := by
  -- Let `μ = (P ^ (2 a), …, P ^ 2, 1, 0, …, 0)`, and let `ν` be `μ` at even and `P μ` at odd
  -- letters. Then `σ = permStep ν` is `(P ^ 2 - 1) μ` at even and `0` at odd letters.
  have hP_sq : (0 : ℝ) ≤ T.P ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ T.one_lt_P.le)
  let μ (b : Fin k) : ℝ := if b ≤ a then (T.P ^ 2) ^ (a.val - b) else 0
  let ν (x : Fin k × ZMod N) : ℝ := (if T.isEven x.2 then 1 else T.P : ℝ) * μ x.1
  have hμ_nonneg (b : Fin k) : 0 ≤ μ b := ite_nonneg (by positivity) le_rfl
  have hμ_sum : ∑ b : Fin k, μ b = ∑ j ∈ range (a.val + 1), (T.P ^ 2 : ℝ) ^ j := by
    simp only [μ, Fin.le_def]
    rw [Fin.sum_univ_eq_sum_range fun j : ℕ ↦ if j ≤ a.val then _ ^ (a.val - j) else (0 : ℝ),
      ← sum_filter, show (range k).filter (· ≤ a.val) = range (a.val + 1) by grind]
    exact sum_range_reflect (fun j : ℕ ↦ (T.P ^ 2 : ℝ) ^ j) (a.val + 1)
  have hμ_succ (b b' : Fin k) (hb : b.val + 1 = b') :
      μ b = T.P ^ 2 * μ b' + if b = a then 1 else 0 := by
    rcases lt_trichotomy b a with h_lt | rfl | h_gt
    · simp only [μ, ite_eq_left h_lt.le, ite_eq_left (show b' ≤ a by omega), ite_eq_right h_lt.ne,
        show a.val - b = (a.val - b') + 1 by omega]
      ring
    · simp [μ, show ¬b' ≤ b by omega]
    · simp [μ, h_gt.ne', show ¬b' ≤ a by omega, h_gt.not_ge]
  have hσ (b : Fin k) (i : ZMod N) :
      permStep T.isEven T.P 1 ν (b, i) = if T.isEven i then (T.P ^ 2 - 1) * μ b else 0 := by
    by_cases h_even : T.isEven i <;> simp [ν, T.isEven_succ, h_even]; ring
  refine ⟨permStep T.isEven T.P 1 ν, fun i b b' hb ↦ ?_, fun (b, i) ↦ ?_, fun (b, i) ↦ ?_,
    fun s ↦ ?_⟩
  · -- The defects are `P ^ 2 μ b' - μ b` at even and `P (μ b' - μ b)` at odd letters.
    have h_gap : 0 ≤ (T.P ^ 2 - 1) * μ b' := mul_nonneg hP_sq (hμ_nonneg b')
    rw [defectWeight_dotProduct_permStep]
    by_cases h_even : T.isEven i
    · simp only [rootVar, hσ, ν, h_even, ite_true, hμ_succ b b' hb]
      split_ifs <;> linarith
    · simp only [rootVar, hσ, ν, h_even, Bool.false_eq_true, ite_false, hμ_succ b b' hb]
      split_ifs <;> nlinarith
  · rw [hσ]
    exact ite_nonneg (mul_nonneg hP_sq (hμ_nonneg b)) le_rfl
  · refine ⟨if T.isEven i ∧ b ≤ a then (T.P ^ 2 - 1) * (T.P ^ 2) ^ (a.val - b) else 0, ?_⟩
    simp only [hσ, μ]
    by_cases h_even : T.isEven i <;> by_cases hb : b ≤ a <;> simp [h_even, hb]
  · simp only [hσ]
    split_ifs
    · rw [← Finset.mul_sum, hμ_sum, mul_geom_sum, pow_mul]
    · rw [sum_const_zero]
      exact sub_nonneg.2 (one_le_pow₀ T.one_lt_P.le)

/-- The slab `degreeSlab k D` is the set of vectors `β ≥ 0` with degree `∑ b, β (b, s)` in
`[D s - 1, D s]` for each letter `s`. Let `h ≥ 0`, and let `σ ≥ 0` lie in `T.defectCone a (-1)`.
Adding `h σ` to a vector `β` of `T.defectCone a h` in the slab of degrees in `[d - 1, d]` gives a
vector of `T.defectCone a 0` in the slab whose degrees are raised by those of `h σ`. -/
lemma FrobeniusCycle.smul_add_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} {σ β : Fin k × ZMod N → ℝ} {h d : ℝ} (h_factor : 0 ≤ h)
    (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hβ : β ∈ T.defectCone a h ∩ degreeSlab k fun _ : ZMod N ↦ d) :
    h • σ + β ∈
      T.defectCone a 0 ∩ degreeSlab k fun s : ZMod N ↦ d + ∑ b : Fin k, (h • σ) (b, s) := by
  obtain ⟨h_cone, h_nonneg, h_deg⟩ := hβ
  refine ⟨fun i b b' hb ↦ ?_, add_nonneg (smul_nonneg h_factor hσ_nonneg) h_nonneg, fun s ↦ ?_⟩
  · have hβ_le : T.defectWeight i b b' ⬝ᵥ β ≤ if b = a then h else 0 := h_cone i b b' hb
    have hσ_le : h * T.defectWeight i b b' ⬝ᵥ σ ≤ h * if b = a then -1 else 0 :=
      mul_le_mul_of_nonneg_left (hσ_cone i b b' hb) h_factor
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ite_self]
    split_ifs at hβ_le hσ_le <;> linarith
  · obtain ⟨h_low, h_up⟩ := h_deg s
    simp only [Pi.add_apply, sum_add_distrib]
    constructor <;> linarith

/-! ### The count -/

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root
`(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `m` be a power of `q`, let
`a' = a + 1` and `2 (k + 1) ≤ t`, let `L = levi W (twoBlock k a')` be the group of block diagonal
matrices with blocks `a'` and `k - a'`, and let `g ∈ L`. Let the `F u` lie in the space of forms of
degree `n` in each letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at
every exponent of defect above `3 t` along `(a, a')` at some letter. Pack them into
`powerPacking a n m F = ∑ u, F u (x ^ m) * x ^ γ u`, where `γ u = residueExponent a u` is the vector
`u` of residues modulo `m` with `m (k - ⌊(∑ b, u (b, s)) / m⌋)` added at each index `(a, s)`. If an
exponent `α` of the translate of this polynomial by `g` has defect at most `0` along the simple
roots `(b, b + 1)` inside the blocks, then `α / m` has degree in `[n + k, n + k + 1]` in each letter
and lies in `T.defectCone a (4 t)`: its defect is at most `4 t` along `(a, a')` and at most `0`
along the other simple roots. -/
lemma FrobeniusCycle.div_mem_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') {n m j : ℕ} (hm : m = T.q ^ j)
    {t : ℝ} (ht : 2 * (k + 1) ≤ t) {F : (Fin k × ZMod N → Fin m) → Exponents N k n → K}
    (hF : ∀ u : Fin k × ZMod N → Fin m, F u ∈ T.defectConditions n a a' ⊥ (3 * t))
    {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k a')) {α : Fin k × ZMod N →₀ ℕ}
    (hα : (T.polyAction g (powerPacking a n m F)).coeff α ≠ 0)
    (h_nonpos : ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' → twoBlock k a' b = twoBlock k a' b' →
      weight (T.defectWeight i b b') α ≤ 0) :
    (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 := by
  have hm_pos : (0 : ℝ) < m := by simpa [hm] using pow_pos (one_pos.trans T.one_lt_q) j
  refine ⟨fun i b b' hb ↦ ?_, fun _ ↦ by positivity, fun s ↦ ?_⟩
  · have h_dot : (T.defectWeight i b b' ⬝ᵥ fun y ↦ (α y : ℝ) / m) =
        weight (T.defectWeight i b b') α / m := by
      simp [dotProduct, weight_eq_sum, sum_div, mul_div_assoc', mul_comm]
    rw [h_dot, div_le_iff₀' hm_pos]
    split_ifs with hba
    · obtain rfl : b' = a' := by omega
      rw [hba]
      calc weight (T.defectWeight i a b') α ≤ m * (3 * t + 2 * (k + 1)) :=
            T.weight_defectWeight_le_of_coeff_polyAction_powerPacking hm hF hg hα i
        _ ≤ m * (4 * t) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    · have h_block : twoBlock k a' b = twoBlock k a' b' := by grind [twoBlock, Fin.val_inj]
      simpa using h_nonpos i b b' hb h_block
  · obtain ⟨h_low, h_up⟩ := T.sum_mem_Icc_of_coeff_polyAction_powerPacking hm hα s
    rw [← sum_div, ← cast_sum, Set.mem_Icc, le_div_iff₀' hm_pos, div_le_iff₀' hm_pos,
      add_sub_cancel_right]
    beta_reduce
    exact ⟨mod_cast h_low, mod_cast h_up⟩

open Pointwise in
/-- Let `T` be a Frobenius cycle (`New.FrobeniusCycle`) from the local ring `W` to the field `K` of
characteristic `T.p`. It consists of ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with
`ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. Here `P = T.P` is a power of `T.p`, the residue field
of `W` has `q = T.q = P ^ N` elements, and the letters are alternately even and odd (`T.isEven`). A
matrix `g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear
substitution `T.polyAction g`. In the letter `s` it is given by `ι s g` for even `s` and by `ι s` of
the inverse transpose of `g` for odd `s`. Let `β` be a vector indexed by `(b, s) ∈ Fin k × ZMod N`.
Its defect at the letter `i` along the root `(b, b')` is the linear form with coefficients
`T.defectWeight i b b'`, namely `β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q -
1)`. The sign is `+` at even `s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `m`
be a power of `q`, let `a' = a + 1` and `t ≥ 2 (k + 1)`. Let `L = levi W (twoBlock k a')` be the
group of block diagonal matrices with blocks `a'` and `k - a'`. Let
`S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each letter whose
translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent whose defect
along `(a, a')` is above `3 t` at some letter. Let `σ ≥ 0` be an integral vector of defect at most
`-1` along `(a, a')` and at most `0` along the other simple roots. Let `D s` be `n + k + 1` plus the
degree of `4 t σ` in the letter `s`. Then `m ^ (k N) * dim S` is at most a product of two factors.
The first is the index in `L` of its intersection with the lower Iwahori subgroup
`parahoric W Fin.val`: the matrices whose `(i, j)` entry lies in the maximal ideal when `i < j`. The
second is the number of points of `m⁻¹ ℤ ^ (k N)` in the cone `T.defectCone a 0` of Pieri's
inequalities, cut by the slab of vectors `β ≥ 0` with degrees in `[D s - 1, D s]`. This cone
consists of the vectors whose defect is at most `0` along all simple roots `(b, b + 1)` at all
letters. -/
lemma FrobeniusCycle.finrank_defectConditions_mul_pow_le (T : FrobeniusCycle N W K) [CharP K T.p]
    {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t)
    {m j : ℕ} (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) {D : ZMod N → ℝ}
    (hD : D = fun s : ZMod N ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)) :
    finrank K (T.defectConditions n a a' ⊥ (3 * t)) * m ^ card (Fin k × ZMod N) ≤
      (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
        Nat.card ↥((T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
            Set (Fin k × ZMod N → ℝ))) := by
  -- Pack `m ^ (k N)` forms into one polynomial and list the coefficients of its translates by
  -- representatives `R` of the flags at the exponents `α` with `4 t σ + α / m` in `Λ`. This linear
  -- map is injective.
  set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
  set Λ : Set (Fin k × ZMod N → ℝ) := Y ∩ (m : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) : Set (Fin k × ZMod N → ℝ))
  set S : Submodule K (Exponents N k n → K) := T.defectConditions n a a' ⊥ (3 * t)
  have : Finite (IsLocalRing.ResidueField W) := T.finite_residueField
  have hm_pos : 0 < m := by simpa [hm] using pow_pos (pos_of_gt (mod_cast T.one_lt_q : 1 < T.q)) j
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨R, hR, -⟩ :=
    ((parahoric W Fin.val).subgroupOf (levi W (twoBlock k a'))).exists_isComplement_right 1
  have : Fintype R := hR.finite_right.fintype
  have : Fintype Λ := ((ZSpan.setFinite_inter _ (isBounded_inter_degreeSlab ..)).subset
    (inf_le_inf_left _ (ZSpan.smul _ (NeZero.ne _)).le)).fintype
  let pack : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
    powerPacking a n m ∘ₗ S.subtype.compLeft _
  -- The exponent `m (y - 4 t σ)` of a point `y` of `Λ`, with negative entries replaced by `0`.
  let expAt (y : Λ) : Fin k × ZMod N →₀ ℕ :=
    equivFunOnFinite.symm fun z ↦ ⌊(y.val z - 4 * t * σ z) * m⌋₊
  let Φ : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] R × Λ → K :=
    LinearMap.pi fun (x, y) ↦ lcoeff K (expAt y) ∘ₗ (T.polyAction x).toLinearMap ∘ₗ pack
  suffices h_ker : ∀ F : (Fin k × ZMod N → Fin m) → S, Φ F = 0 → F = 0 by
    simpa [relIndex, ← hR.card_right, mul_comm, finrank_pi_fintype] using
      Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 h_ker)
  intro F hF
  ext u β
  by_contra hβ
  have h_ne : powerPacking a n m (fun v ↦ (F v).val) ≠ 0 := fun h_zero ↦ hβ <| by
    simpa [h_zero] using (coeff_powerPacking (a := a) (F := fun v ↦ (F v).val) u β).symm
  obtain ⟨x, α, hα, h_nonpos⟩ := T.exists_coeff_ne_zero_weight_defectWeight_nonpos hR h_ne
  have h_cone : (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈
      T.defectCone a (4 * t) ∩ degreeSlab k fun _ : ZMod N ↦ n + k + 1 :=
    T.div_mem_defectCone_inter_degreeSlab ha hm (mod_cast ht) (fun v ↦ (F v).property)
      x.val.property hα h_nonpos
  -- The shifted point lies in `Y`; as the shift is integral it lies in `Λ`, so the coefficient at
  -- `α` is an entry of `Φ F = 0`.
  have h_lattice : (4 * t : ℝ) • σ + (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈ Λ := by
    refine ⟨by simpa only [Y, hD] using
      T.smul_add_mem_defectCone_inter_degreeSlab (by positivity) hσ_cone hσ_nonneg h_cone,
      BoxIntegral.unitPartition.mem_smul_span_iff.2 fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := hσ_int y
    exact ⟨m * (4 * t * z) + α y, by simp [hz, field]⟩
  have h_exp : expAt ⟨_, h_lattice⟩ = α := by ext z; simp [expAt, field]
  have h_entry : (T.polyAction x (pack F)).coeff (expAt ⟨_, h_lattice⟩) = 0 :=
    congrFun hF (x, ⟨_, h_lattice⟩)
  exact hα (by rwa [h_exp] at h_entry)

/-- Let `T` be a Frobenius cycle from the local ring `W` to the field `K` of characteristic `T.p`:
ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with `ι (s + 1) ≡ ι s ^ P` modulo the prime
`T.p`. Here `P = T.P` is a power of `T.p`, the residue field of `W` has `q = T.q = P ^ N` elements,
and the letters are alternately even and odd (`T.isEven`). A matrix `g ∈ GL_k(W)` acts on
polynomials in the variables `x (b, s)`, `b < k`, by the linear substitution `T.polyAction g`, given
in the letter `s` by `ι s g` for even `s` and by `ι s` of the inverse transpose of `g` for odd `s`.
The defect of a vector `β` indexed by `(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root
`(b, b')`, is the linear form with coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `a' = a + 1` and `t ≥ 2 (k + 1)`,
and let `L = levi W (twoBlock k a')` be the group of block diagonal matrices with blocks `a'` and
`k - a'`. Let `S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each
letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of
defect above `3 t` along `(a, a')` at some letter. There are degrees `D s` in
`[1, n + 4 t P ^ (2 a')]` such that `dim S` is at most the index in `L` of its intersection with the
lower Iwahori subgroup `parahoric W Fin.val` of matrices that are lower triangular modulo the
maximal ideal, times the volume of the cone `T.defectCone a 0` of Pieri's inequalities (defect at
most `0` along all simple roots `(b, b + 1)` at all letters) cut by the slab of vectors `β ≥ 0` with
degrees in `[D s - 1, D s]`. -/
lemma FrobeniusCycle.exists_finrank_defectConditions_le_volume (T : FrobeniusCycle N W K)
    [CharP K T.p] {a a' : Fin k} (ha : a.val + 1 = a') (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) :
    ∃ D : ZMod N → ℝ,
      (∀ s : ZMod N, D s ∈ Set.Icc 1 (n + 4 * t * T.P ^ (2 * a'.val) : ℝ)) ∧
      finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
        (parahoric W Fin.val).relIndex (levi W (twoBlock k a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab k D) := by
  obtain ⟨σ, hσ_cone, hσ_nonneg, hσ_int, hσ_le⟩ := T.exists_mem_defectCone_sum_le a
  let D (s : ZMod N) : ℝ := n + k + 1 + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
  refine ⟨D, fun s ↦ ?_, ?_⟩
  · have h_shift : 4 * t * ∑ b : Fin k, σ (b, s) ≤ 4 * t * (T.P ^ (2 * a'.val) - 1) := by
      grw [hσ_le s, ha]
    have h_nonneg : 0 ≤ 4 * t * ∑ b : Fin k, σ (b, s) :=
      mul_nonneg (by positivity) (sum_nonneg fun b _ ↦ hσ_nonneg (b, s))
    have ht_real : (2 * (k + 1) : ℝ) ≤ t := mod_cast ht
    simp only [D, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    constructor <;> linarith
  -- The set `Y` is bounded and convex, so the number of its points in `m⁻¹ ℤ ^ (k N)`, divided
  -- by `m ^ (k N)`, tends to its volume. It suffices to bound the dimension along `m = q ^ j`.
  set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
  have h_meas : MeasurableSet Y := by
    simp only [Y, defectCone, degreeSlab, dotProduct]
    measurability
  have h_frontier : volume (frontier Y) = 0 :=
    (T.convex_defectCone_inter_degreeSlab a 0 D).addHaar_frontier _
  have h_limit := Filter.Tendsto.const_mul
    ((parahoric W Fin.val).relIndex (levi W (twoBlock k a')) : ℝ)
    (tendsto_card_div_pow_atTop_volume Y (isBounded_inter_degreeSlab ..) h_meas h_frontier)
  refine ge_of_tendsto_of_frequently h_limit
    (frequently_atTop'.2 fun j ↦ ⟨T.q ^ j, j.lt_pow_self (mod_cast T.one_lt_q), ?_⟩)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos (mod_cast pow_pos (one_pos.trans T.one_lt_q) j) _),
    ← cast_pow, ← cast_mul, ← cast_mul, cast_le]
  exact T.finrank_defectConditions_mul_pow_le ha n ht rfl hσ_cone hσ_nonneg hσ_int rfl

end New

end FlagsAndVolume

/-! ## The volume of a slab and the dimension of the forms of bounded defect -/

section BoundedDefect

open Finset Module MeasureTheory Measure Real Nat Subgroup Set Matrix

namespace New

variable {N k : ℕ}
  {W K : Type} [NeZero N] [CommRing W] [IsLocalRing W] [Field K]

/-- The slab of nonnegative vectors in `ℝ ^ (n + 1)` with sum in `[d - 1, d]`, where `d ≤ D`, has
volume at most `|Dⁿ / n!|`. -/
lemma volume_sum_mem_Icc_le {n : ℕ} {d D : ℝ} (hd : d ≤ D) :
    volume {y : Fin n.succ → ℝ | (∀ b : Fin n.succ, 0 ≤ y b) ∧ univ.sum y ∈ Set.Icc (d - 1) d} ≤
      ‖D ^ n / n !‖ₑ := by
  -- Slice along the first coordinate `x`. A nonempty slice has `0 ≤ x ≤ D` and lies in the slab
  -- for `d - x ≤ D - x`; integrating `(D - x) ^ n / n !` gives `D ^ (n + 1) / (n + 1)!`.
  induction n generalizing d D with
  | zero =>
    refine (measure_mono (t := Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (d - 1) d) fun y hy ↦ by
      simpa [Set.pi] using hy.right).trans ?_
    simp [volume_pi_pi, -Set.pi_univ_Icc]
  | succ n ih =>
    set S : Set (Fin (n + 1).succ → ℝ) :=
      {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - 1) d}
    let slice (x : ℝ) : Set (Fin n.succ → ℝ) := {y : Fin n.succ → ℝ | Fin.cons x y ∈ S}
    have mem_slice (x : ℝ) (y : Fin n.succ → ℝ) :
        y ∈ slice x ↔ 0 ≤ x ∧ (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - x - 1) (d - x) := by
      simp [slice, S, Fin.sum_cons, Fin.forall_fin_succ (n := n.succ)]
      grind
    have h_support : (fun x ↦ volume (slice x)).support ⊆ .uIcc D 0 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hx
      obtain ⟨hx_nonneg, hy_nonneg, -, h_sum_le⟩ := (mem_slice x y).1 hy
      exact Set.mem_uIcc.2 (.inr ⟨hx_nonneg, by linarith [univ.sum_nonneg fun b _ ↦ hy_nonneg b]⟩)
    calc
      volume S = ∫⁻ x, volume (slice x) := by
        rw [← (volume_preserving_piFinSuccAbove _ 0).symm.measure_preimage_equiv, volume_eq_prod,
          volume.prod_apply (by measurability)]
        simp [slice, Set.preimage, Fin.consEquiv]
      _ = ∫⁻ x in .uIoc D 0, volume (slice x) := by
        rw [setLIntegral_congr uIoc_ae_eq_interval, setLIntegral_eq_of_support_subset h_support]
      _ ≤ ∫⁻ x in .uIoc D 0, ‖(D - x) ^ n / n !‖ₑ := lintegral_mono fun x ↦
        (measure_mono fun y hy ↦ ((mem_slice x y).1 hy).right).trans (ih (sub_le_sub_right hd x))
      _ = ‖D ^ (n + 1) / (n + 1)!‖ₑ := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (Continuous.integrableOn_uIoc (by fun_prop))]
        simp [← ofReal_norm, integral_div, abs_sub_comm D, integral_pow_abs_sub_uIoc, factorial,
          abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity), div_div]

/-- If `D s ≤ B` for all `N` letters `s`, then the slab of nonnegative vectors with `k + 1` entries
in each letter and degree in `[D s - 1, D s]` has volume at most `|B ^ k / k !| ^ N`. -/
lemma volume_degreeSlab_le {k : ℕ} {D : ZMod N → ℝ} {B : ℝ} (h_deg : ∀ s : ZMod N, D s ≤ B) :
    volume (degreeSlab (k + 1) D) ≤ ‖B ^ k / k !‖ₑ ^ N := by
  let block (s : ZMod N) : Set (Fin k.succ → ℝ) :=
    {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (D s - 1) (D s)}
  calc
    volume (degreeSlab (k + 1) D) ≤ volume (Set.univ.pi block) := by
      have h_subset : degreeSlab (k + 1) D ⊆ (fun β s b ↦ β (b, s)) ⁻¹' Set.univ.pi block :=
        fun β ⟨hβ_nonneg, hβ_deg⟩ s _ ↦ ⟨fun b ↦ hβ_nonneg (b, s), hβ_deg s⟩
      exact (measure_mono h_subset).trans
        ((measurePreserving_flip.comp measurePreserving_curry).measure_preimage_le _)
    _ = ∏ s : ZMod N, volume (block s) := volume_pi_pi block
    _ ≤ ∏ _s : ZMod N, ‖B ^ k / k !‖ₑ :=
        prod_le_prod fun s _ ↦ volume_sum_mem_Icc_le (h_deg s)
    _ = ‖B ^ k / k !‖ₑ ^ N := by simp

/-- There are at least `n ^ k / k !` monomials of degree `n` in `k + 1` variables. -/
lemma pow_div_factorial_le_card_monomials (k n : ℕ) :
    (n ^ k / k ! : ℝ) ≤ Fintype.card (Monomials (Fin (k + 1)) n) := by
  calc (n ^ k / k ! : ℝ) ≤ ((n + k + 1 - k : ℕ) : ℝ) ^ k / k ! := by gcongr; lia
    _ ≤ ((n + k).choose k : ℝ) := pow_le_choose k (n + k)
    _ = Fintype.card (Monomials (Fin (k + 1)) n) := by
        simp [card_finsuppAntidiag_nat_eq_choose, ← choose_symm_add, add_comm]

omit [NeZero N] in
/-- Let `q = T.P ^ N` be the number of elements of the residue field of the local ring `W`; the
Frobenius cycle `T` enters only through this number. The index in `GL_k(W)` of the parahoric
subgroup with blocks `r` and `k - r`, times the number of flags of its Levi subgroup `L`, is at most
`∏ (q ^ (l + 1) - 1) / (q - 1)` over `l < k`. -/
lemma FrobeniusCycle.index_mul_relIndex_le (T : FrobeniusCycle N W K) (r : ℕ) :
    ((parahoric W (twoBlock k r)).index *
        (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ) ≤
      ∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1) := by
  have : Finite (IsLocalRing.ResidueField W) := T.finite_residueField
  have h_iff {τ : Fin k → ℕ} {g : GL (Fin k) W} :
      g ∈ parahoric W τ ↔ ∀ ⦃i j : Fin k⦄, τ i < τ j → ¬IsUnit (g i j) := by
    simp [parahoric, parabolic, BlockTriangular]
  -- The entries of the Levi subgroup between the blocks vanish, and
  -- `twoBlock k r i < twoBlock k r j` implies `i < j`.
  have h_levi : levi W (twoBlock k r) ≤ parahoric W (twoBlock k r) :=
    fun g hg ↦ h_iff.2 fun i j h_lt ↦ by simp [show g i j = 0 from hg i j h_lt.ne]
  have h_iwahori_le : parahoric W Fin.val ≤ parahoric W (twoBlock k r) := fun g hg ↦
    h_iff.2 fun i j h_lt ↦ h_iff.1 hg (by grind [twoBlock] : i.val < j.val)
  calc ((parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ)
      ≤ (parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (parahoric W (twoBlock k r)) := by
        gcongr
        exact relIndex_le_of_le_right h_levi index_ne_zero_of_finite
    _ = (parahoric (k := k) W Fin.val).index := by
        rw [mul_comm, ← cast_mul, relIndex_mul_index h_iwahori_le]
    _ ≤ (parabolic (R := IsLocalRing.ResidueField W)
          (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index := by
        grw [parahoric, index_comap, relIndex_le_of_le_right le_top index_ne_zero_of_finite,
          relIndex_top_right]
    _ ≤ ∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1) := by
        grw [index_borel_le, T.card_residueField, cast_pow]

/-- The image of `ν` under `New.permStep` with trivial permutations, that is, the vector
`± (P ν (b, s + 1) - ν (b, s))` with the sign `+` at even letters, has defect at most `0` along all
simple roots if and only if `ν` lies in `New.pieriCone`, the cone of Pieri's inequalities in the
coordinates `ν`. The index `a'` does not matter, as the bound is `0` at every root. -/
lemma FrobeniusCycle.permStep_mem_defectCone_iff (T : FrobeniusCycle N W K) {a' : Fin k}
    (ν : Fin k × ZMod N → ℝ) :
    permStep T.isEven T.P 1 ν ∈ T.defectCone a' 0 ↔ ν ∈ pieriCone T.isEven (T.P : ℝ) := by
  change (∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      T.defectWeight i b b' ⬝ᵥ permStep T.isEven T.P 1 ν ≤ if b = a' then (0 : ℝ) else 0) ↔
    ∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b' →
      permStep T.isEven T.P 1 ν ((if T.isEven i then b' else b), i) ≤ ν (b, i) - ν (b', i)
  refine forall₄_congr fun i b b' hb ↦ ?_
  rw [defectWeight_dotProduct_permStep, ite_self, sub_nonpos, rootVar]

/-- For a Frobenius cycle `T` with `q = T.P ^ N`, the cone `T.defectCone a 0` of Pieri's
inequalities fills the part `∏ (q - 1) / (q ^ (l + 1) - 1)`, over `l < k`, of the volume of every
slab of vectors `β ≥ 0` with degrees in `[D s - 1, D s]`. -/
lemma FrobeniusCycle.prod_mul_volume_defectCone_inter_degreeSlab (T : FrobeniusCycle N W K)
    {a : Fin k} (D : ZMod N → ℝ) :
    (∏ l : Fin k, (((T.P : ℝ) ^ N) ^ (l.val + 1) - 1) / (T.P ^ N - 1)) *
      volume.real (T.defectCone a 0 ∩ degreeSlab k D) = volume.real (degreeSlab k D) :=
  prod_mul_volume_real_inter_degreeSlab T.one_lt_P D T.permStep_mem_defectCone_iff

/-- Few forms have bounded defect. Let `T` be a Frobenius cycle from the local ring `W` to the field
`K` of characteristic `T.p`: ring maps `ι s : W → K`, one for each letter `s ∈ ℤ/N`, with
`ι (s + 1) ≡ ι s ^ P` modulo the prime `T.p`. Here `P = T.P` is a power of `T.p`, the residue field
of `W` has `q = T.q = P ^ N` elements, and the letters are alternately even and odd (`T.isEven`). A
matrix `g ∈ GL_k(W)` acts on polynomials in the variables `x (b, s)`, `b < k`, by the linear
substitution `T.polyAction g`, given in the letter `s` by `ι s g` for even `s` and by `ι s` of the
inverse transpose of `g` for odd `s`. The defect of a vector `β` indexed by
`(b, s) ∈ Fin k × ZMod N`, at the letter `i` along the root `(b, b')`, is the linear form with
coefficients `T.defectWeight i b b'`, namely
`β v + ∑ s, ± P ^ ((s - i) mod N) * (β (b', s) - β (b, s)) / (q - 1)`, with the sign `+` at even
`s`, and `v = (b', i)` for even `i`, `v = (b, i)` for odd `i`. Let `a' = a + 1` and `t ≥ 2 (k + 1)`,
and let `L = levi W (twoBlock k a')` be the group of block diagonal matrices with blocks `a'` and
`k - a'`. Let `S = T.defectConditions n a a' ⊥ (3 t)` be the space of forms of degree `n` in each
letter whose translates by `L` have coefficient in the ideal `⊥`, that is `0`, at every exponent of
defect above `3 t` along `(a, a')` at some letter. Let `θ ≤ 1`, and let `n > 0` satisfy
`8 N k t P ^ (2 a') ≤ θ n`. Then the index in `GL_k(W)` of the parahoric subgroup of these blocks
(upper right block in the maximal ideal) times `dim S` is at most `1 + θ` times the number of
`N`-tuples of monomials of degree `n` in `k` variables. -/
lemma FrobeniusCycle.index_mul_finrank_defectConditions_le (T : FrobeniusCycle N W K) {a a' : Fin k}
    [CharP K T.p] (ha : a.val + 1 = a') {n t : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 2 * (k + 1) ≤ t)
    (hθ : θ ≤ 1) (h_large : 8 * N * k * t * T.P ^ (2 * a'.val) ≤ θ * n) :
    (parahoric W (twoBlock k a')).index * finrank K (T.defectConditions n a a' ⊥ (3 * t)) ≤
      (1 + θ) * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- The index times the number of flags of the Levi subgroup is at most the number of all flags,
  -- which cancels the share of the cone in the slab. The degrees of the slab are at most `n + E`.
  obtain ⟨D, hD, h_flags⟩ := T.exists_finrank_defectConditions_le_volume ha n ht
  set E : ℝ := 4 * t * T.P ^ (2 * a'.val) with hE_def
  have hE_le : 2 * N * k * E ≤ θ * n := by linarith
  have hE : 0 ≤ E := by positivity
  have hn_real : (0 : ℝ) < n := cast_pos.2 hn
  have h_deg (s : ZMod N) : D s ≤ rexp (E / n) * n :=
    calc D s ≤ (E / n + 1) * n := (hD s).2.trans_eq (by field)
      _ ≤ rexp (E / n) * n := mul_le_mul_of_nonneg_right (add_one_le_exp _) hn_real.le
  clear_value E -- the estimates below treat `E` as an atom
  obtain _ | k' := k
  · exact a.elim0
  let x : ℝ := N * (k' * (E / n))
  have h_exp : rexp x ≤ 1 + θ := by
    have hx_le : 2 * x ≤ θ :=
      calc 2 * x = 2 * N * k' * E / n := by ring
        _ ≤ 2 * N * (k' + 1 : ℕ) * E / n := by gcongr; exact k'.le_succ
        _ ≤ θ := (div_le_iff₀ hn_real).2 hE_le
    have h_bound : rexp x ≤ 1 + x * 2 := by
      simpa [one_add_one_eq_two] using
        exp_bound' (show 0 ≤ x by positivity) (show x ≤ 1 by linarith) one_pos
    linarith
  calc ((parahoric W (twoBlock (k' + 1) a')).index *
          finrank K (T.defectConditions n a a' ⊥ (3 * t)) : ℝ)
      ≤ (parahoric W (twoBlock (k' + 1) a')).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock (k' + 1) a')) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by grw [h_flags, mul_assoc]
    _ ≤ volume.real (degreeSlab (k' + 1) D) := by
        grw [T.index_mul_relIndex_le, T.prod_mul_volume_defectCone_inter_degreeSlab]
    _ ≤ rexp x * (n ^ k' / k' !) ^ N := by
        refine (ENNReal.toReal_le_of_le_ofReal (b := ((rexp (E / n) * n) ^ k' / k' !) ^ N)
          (by positivity) ?_).trans_eq ?_
        · rw [ENNReal.ofReal_pow (by positivity), ← enorm_of_nonneg (by positivity)]
          exact volume_degreeSlab_le h_deg
        · rw [mul_pow, mul_div_assoc, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    _ ≤ (1 + θ) * Fintype.card (Monomials (Fin (k' + 1)) n) ^ N := by
        gcongr
        · exact (exp_pos _).le.trans h_exp
        · exact pow_div_factorial_le_card_monomials k' n

end New

end BoundedDefect

end GrhPort1

-- New.UpperBound.ElementaryDivisors.Depth
section GrhPort2

/-!
# Few forms have only deep translates

Let `T` be a Frobenius cycle over a field `K` of characteristic `p`. The space
`New.FrobeniusCycle.deepForms` consists of the forms all of whose translates have only monomials of
depth at least `δ`. Such a form vanishes to order `δ` at many points, which are cut out by equations
with small leading powers, so it has a monomial of large weighted degree. The sum of the weighted
degrees of all monomials therefore bounds the sum of the dimensions of these spaces. With
`New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`, the bound leads to the theorem on
elementary divisors, `New.FrobeniusCycle.elementary_divisors`.

Notions from other files:
* `New.FrobeniusCycle N W K`: a prime `p` with a power `P`, ring maps `embedding s : W → K` for the
  letters `s` in `ZMod N`, which are alternately even and odd, and a residue field of `W` with
  `q = P ^ N` elements.
* `New.FrobeniusCycle.deepIndicator`: the indicator of the variables `(b, s)` that are deep for `r`,
  that is, `s` is even and `r ≤ b`, or `s` is odd and `b < r`.
* `New.Exponents N k n`, `New.polyOfCoeffs`: the exponents of the monomials in the variables
  `(b, s)` of degree `n` in each letter, and the polynomial with given coefficients at them.
* `New.FrobeniusCycle.polyAction`: the action of `GL_k(W)` on polynomials in the variables `(b, s)`.

## Main definitions and results

* `New.FrobeniusCycle.entryRow`, `New.FrobeniusCycle.entryCol`: for `k = 2 r + m`, the row `< r` and
  the column `≥ r` of the position in a `k × k` matrix named by `t` in `Fin r × Fin (m + 1)`.
* `New.FrobeniusCycle.entryFormValue`: the point attached to residues `y t` at the positions. Its
  coordinates are linear forms in lifts of the `y t`, with coefficients
  `New.FrobeniusCycle.entryCoeff`, each zero or a variable up to sign.
* `New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`: a non-zero form in
  `New.FrobeniusCycle.deepForms` has a monomial of large weight.
* `New.FrobeniusCycle.sum_finrank_deepForms_le`: the dimensions of the spaces of forms all of whose
  translates have depth at least `1, 2, …, M` add up to at most `New.FrobeniusCycle.divisorConstant`
  times the number of exponents.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

noncomputable section

/-! ## Deep forms have a monomial of large weight -/

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finset Finsupp IsLocalRing Fintype Ideal

section DeepForms

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

theorem deepIndicator_eq_zero_or_eq_one (r : ℕ) (v : Fin k × ZMod N) :
    T.deepIndicator r v = 0 ∨ T.deepIndicator r v = 1 :=
  (ite_eq_or_eq _ 1 0).symm

/-- For every `r` and every index `b`, the variable `(b, s)` is deep for half of the letters `s` in
`ZMod N`: even and odd letters (`T.isEven`) alternate, and `T.deepIndicator r (b, s)` is `1` if `s`
is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise. -/
theorem sum_deepIndicator [NeZero N]
    (r : ℕ) (b : Fin k) : ∑ s : ZMod N, T.deepIndicator r (b, s) = N / 2 := by
  -- Shifting `s` by one swaps deep and shallow, so twice the sum is `N`.
  have h_pair (s : ZMod N) : T.deepIndicator r (b, s + 1) + T.deepIndicator r (b, s) = 1 := by
    cases h_even : T.isEven s <;> by_cases hb : r ≤ b <;>
      simp [deepIndicator, T.isEven_succ, h_even, hb]
  have h_shift : ∑ s : ZMod N, T.deepIndicator r (b, s + 1) = ∑ s, T.deepIndicator r (b, s) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun s ↦ T.deepIndicator r (b, s)
  have h_twice : ∑ s : ZMod N, (T.deepIndicator r (b, s + 1) + T.deepIndicator r (b, s)) = N := by
    simp [h_pair]
  simp only [sum_add_distrib, h_shift] at h_twice
  lia

/-- Even and odd letters alternate, so for every `b` the letter `i - j` is even for one of
`j = 2 b` and `j = 2 b + 1`. -/
theorem exists_div_two_eq_and_isEven_sub (i : ZMod N) (b : ℕ) :
    ∃ j : ℕ, j / 2 = b ∧ T.isEven (i - j) := by
  have h_succ : T.isEven (i - (2 * b : ℕ)) = !T.isEven (i - (2 * b + 1 : ℕ)) := by
    rw [← T.isEven_succ, Nat.cast_succ, sub_add_eq_sub_sub, sub_add_cancel]
  cases h_even : T.isEven (i - (2 * b : ℕ))
  · exact ⟨2 * b + 1, by lia, by rwa [h_even, eq_comm, Bool.not_eq_false'] at h_succ⟩
  · exact ⟨2 * b, by lia, h_even⟩

/-- Elements of the local ring `W` with the same image under the ring map `T.embedding s` to the
field `K` have the same residue. -/
theorem residue_eq_of_embedding_eq {s : ZMod N} {u v : W}
    (huv : T.embedding s u = T.embedding s v) :
    residue W u = residue W v := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h_unit ↦ (h_unit.map (T.embedding s)).ne_zero (by rw [map_sub, huv, sub_self])

variable [NeZero N]

/-- The degree given to the variable `v = (b, s)` in the count of common zeros behind
`New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`, a power of `P = T.P`: it is `P ^ (2 r)` if
`v` is deep for `r` (`T.deepIndicator r v = 1`) and `2 r ≤ b`, `P` if `v` is deep and `b < 2 r`, and
`1` if `v` is not deep. -/
def deepOrder (r : ℕ) (v : Fin k × ZMod N) : ℕ :=
  T.P ^ (T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1)

/-- For `k = 2 r + m`, the product of the degrees `T.deepOrder r v` over all variables is at most
`q ^ (r (m + 1))`, the number of families of `r (m + 1)` residues of `W`, whose residue field has
`q = T.q = P ^ N` elements. -/
theorem prod_deepOrder_le {r m : ℕ} (hm : 2 * r + m = k) :
    ∏ v : Fin k × ZMod N, T.deepOrder r v ≤ T.q ^ (r * (m + 1)) := by
  subst hm
  -- Each index `b` has `N / 2` deep variables; `2 r` indices are below `2 r`, and `m` are not.
  have h_sum : ∑ v : Fin (2 * r + m) × ZMod N,
      (T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1) =
        2 * r * (N / 2) + m * (N / 2 * (2 * r)) := by
    rw [sum_prod_type, Fin.sum_univ_add]
    simp [← Finset.sum_mul, sum_deepIndicator, Nat.not_le_of_lt (Fin.is_lt _)]
  calc ∏ v : Fin (2 * r + m) × ZMod N, T.deepOrder r v
      = T.P ^ (N / 2 * 2 * (r * (m + 1))) := by
        simp only [deepOrder, prod_pow_eq_pow_sum, h_sum]
        ring
    _ ≤ T.P ^ (N * (r * (m + 1))) := by
        gcongr
        exacts [mod_cast T.one_lt_P.le, N.div_mul_le_self 2]
    _ = T.q ^ (r * (m + 1)) := by rw [q, pow_mul T.P]

/-- If `F` lies in `T.deepForms k n r τ`, the coefficient of its translate by `g` (the matrix of `g`
on coefficient vectors is `T.letterRep n g`) vanishes at every monomial `β` whose degree in the
variables that are deep for `r` is below `τ`. -/
theorem letterRep_mulVec_eq_zero_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) (g : GL (Fin k) W) {β : Exponents N k n}
    (hβ : T.depth k n r β < τ) : (T.letterRep n g *ᵥ F) β = 0 := by
  -- With a single block, the Levi subgroup is all of `GL_k(W)`.
  exact Ideal.mem_bot.1 (hF g (fun i j hij ↦ absurd rfl hij) β hβ)

/-- Let `F` lie in `T.deepForms k n r τ`. If a ring map `ψ` sends the translates by `g⁻¹` of the
deep variables into an ideal `𝔪`, then it sends the form with coefficients `F` into `𝔪 ^ τ`. -/
theorem map_polyOfCoeffs_mem_pow_of_mem_deepForms {n r τ : ℕ} {F : Exponents N k n → K}
    (hF : F ∈ T.deepForms k n r τ) {L : Type} [CommRing L]
    (ψ : MvPolynomial (Fin k × ZMod N) K →+* L) (𝔪 : Ideal L) (g : GL (Fin k) W)
    (h_var : ∀ v : Fin k × ZMod N, ψ (T.polyAction g⁻¹ (X v)) ∈ 𝔪 ^ T.deepIndicator r v) :
    ψ (polyOfCoeffs F) ∈ 𝔪 ^ τ := by
  -- `F` is the translate by `g⁻¹` of its translate `G` by `g`, whose monomials are deep.
  let G : Exponents N k n → K := T.letterRep n g *ᵥ F
  have hF_eq : F = T.letterRep n g⁻¹ *ᵥ G := by simp [G, ← map_mul]
  have h_expand : ψ (polyOfCoeffs F) = ∑ β : Exponents N k n,
      ψ (C (G β)) * ∏ v : Fin k × ZMod N, ψ (T.polyAction g⁻¹ (X v)) ^ exponentOf β v := by
    rw [hF_eq, ← polyAction_polyOfCoeffs]
    simp [polyOfCoeffs, monomial_eq]
  rw [h_expand]
  refine sum_mem fun β _ ↦ ?_
  obtain h_deep | h_shallow := le_or_gt τ (T.depth k n r β)
  · have h_pow : 𝔪 ^ T.depth k n r β =
        ∏ v : Fin k × ZMod N, (𝔪 ^ T.deepIndicator r v) ^ exponentOf β v := by
      simp [depth, weight_eq_sum, ← prod_pow_eq_pow_sum, pow_mul']
    refine pow_le_pow_right h_deep (mul_mem_left _ _ ?_)
    rw [h_pow]
    exact prod_mem_prod fun v _ ↦ pow_mem_pow (h_var v) _
  · simp [show G β = 0 from T.letterRep_mulVec_eq_zero_of_mem_deepForms hF g h_shallow]

/-- For a ring map `x` from the polynomials to `L`, the ring map to polynomials over `L` that keeps
the variables that are deep for `r` and sends the constants and the other variables to their images
under `x`. -/
def specializeShallow {L : Type} [CommRing L] (r : ℕ) (x : MvPolynomial (Fin k × ZMod N) K →+* L) :
    MvPolynomial (Fin k × ZMod N) K →+* MvPolynomial (Fin k × ZMod N) L :=
  eval₂Hom (C.comp (x.comp C)) fun v : Fin k × ZMod N ↦
    if T.deepIndicator r v = 0 then C (x (X v)) else X v

omit [NeZero N] in
/-- If `x` is injective, so is `T.specializeShallow r x`. This is the ring map that keeps the
variables deep for `r` and reads the constants and the other variables in `L` through `x`. A
variable `X (b, s)` is deep for `r` if `T.isEven s` and `r ≤ b`, or if `s` is odd and `b < r`. -/
theorem specializeShallow_injective {L : Type} [CommRing L] (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) :
    Function.Injective (T.specializeShallow r x) := by
  have h_factor : x = (eval (x ∘ X)).comp (T.specializeShallow r x) := by
    ext <;> simp [specializeShallow, apply_ite]
  rw [h_factor, RingHom.coe_comp] at hx
  exact hx.of_comp

/-- If `x` is injective, the ring map `T.specializeShallow r x` does not send the polynomial with
coefficients `F ≠ 0` to zero. -/
theorem specializeShallow_polyOfCoeffs_ne_zero {L : Type} [CommRing L] {n : ℕ} (r : ℕ)
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x)
    {F : Exponents N k n → K} (hF_ne : F ≠ 0) : T.specializeShallow r x (polyOfCoeffs F) ≠ 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : Exponents N k n, F β ≠ 0 := Function.ne_iff.1 hF_ne
  have h_coeff : (polyOfCoeffs F).coeff (exponentOf β) = F β := by simp [polyOfCoeffs]
  rw [map_ne_zero_iff _ (T.specializeShallow_injective r hx), MvPolynomial.ne_zero_iff]
  exact ⟨exponentOf β, h_coeff.trans_ne hβ⟩

/-- The ring map `T.specializeShallow r x` keeps the deep variables and reads the others in `L`
through `x`. Each monomial `α` of its value at the polynomial with coefficients `F` is the deep part
(the exponents at the variables with `T.deepIndicator r v ≠ 0`) of the exponent vector
`exponentOf β` of a monomial `β` with `F β ≠ 0`. -/
theorem exists_eq_of_mem_support_specializeShallow {L : Type} [CommRing L] {n r : ℕ}
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} {F : Exponents N k n → K}
    {α : Fin k × ZMod N →₀ ℕ} (hα : α ∈ (T.specializeShallow r x (polyOfCoeffs F)).support) :
    ∃ β : Exponents N k n, F β ≠ 0 ∧
      ∀ v : Fin k × ZMod N, α v = if T.deepIndicator r v = 0 then 0 else exponentOf β v := by
  let deep : Finset (Fin k × ZMod N) := {v | ¬T.deepIndicator r v = 0}
  let deepPart (β : Exponents N k n) : Fin k × ZMod N →₀ ℕ :=
    Finsupp.indicator deep fun v _ ↦ exponentOf β v
  let c (β : Exponents N k n) : L :=
    x (C (F β)) * x (∏ v with T.deepIndicator r v = 0, X v ^ exponentOf β v)
  have h_expand : T.specializeShallow r x (polyOfCoeffs F) =
      ∑ β : Exponents N k n, C (c β) * ∏ v ∈ deep, X v ^ exponentOf β v := by
    simp [polyOfCoeffs, specializeShallow, prod_fintype, prod_ite, c, deep, mul_assoc]
  have h_coeff : ∑ β : Exponents N k n, (if α = deepPart β then c β else 0) ≠ 0 := by
    simpa [h_expand, coeff_sum, coeff_prod_X_pow] using hα
  obtain ⟨β, h_eq, hc⟩ : ∃ β : Exponents N k n, α = deepPart β ∧ c β ≠ 0 := by
    simpa using exists_ne_zero_of_sum_ne_zero h_coeff
  exact ⟨β, fun h_zero ↦ by simp [c, h_zero] at hc,
    fun v ↦ by simp [h_eq, deepPart, deep, Finsupp.indicator_apply]⟩

/-- Let the variable `v u b` determine `b`, and let the exponents `e u` be positive and distinct.
The determinant of the matrix of the powers `X (v u b) ^ e u` is a signed sum of distinct
monomials, so it is not zero. -/
lemma _root_.New.det_X_pow_ne_zero {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Nontrivial R] {v : ι → ι → σ} (hv_index : ∀ u u' b b' : ι, v u b = v u' b' → b = b')
    {e : ι → ℕ} (he_inj : Function.Injective e) (he_pos : ∀ u : ι, e u ≠ 0) :
    (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det ≠ 0 := by
  classical
  -- `d π` is the exponent of the monomial of the permutation `π`.
  let d (π : Equiv.Perm ι) : σ →₀ ℕ := ∑ b : ι, Finsupp.single (v (π b) b) (e (π b))
  have d_apply (π : Equiv.Perm ι) (b : ι) :
      d π (v b b) = if v (π b) b = v b b then e (π b) else 0 := by
    simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_single b (fun b' _ hb' ↦ ite_eq_right (mt (hv_index (π b') b b' b) hb'))
      (by simp)
  have h_distinct (π : Equiv.Perm ι) (hπ : d π = d 1) : π = 1 := by
    ext b
    have h_exponent : (if v (π b) b = v b b then e (π b) else 0) = e b := by
      simpa [d_apply] using DFunLike.congr_fun hπ (v b b)
    grind [he_inj.eq_iff]
  have h_coeff : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det.coeff (d 1) = 1 := by
    have h_expand : (of fun u b : ι ↦ (X (v u b) : MvPolynomial σ R) ^ e u).det =
        ∑ π : Equiv.Perm ι, π.sign • monomial (d π) 1 := by
      simp [det_apply, d, X_pow_eq_monomial, monomial_sum_one]
    rw [h_expand, coeff_sum, Finset.sum_eq_single 1 (fun π _ hπ ↦ by
      simp [coeff_monomial, mt (h_distinct π) hπ]) (by simp)]
    simp
  exact fun h_zero ↦ by simp [h_zero] at h_coeff

end DeepForms

section Points

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-!
The pairs in `Fin r × Fin (m + 1)` name the positions where a `k × k` matrix `A` over `W` may have
non-zero entries.
-/

/-- For `k = 2 r + m`, the pair `t = (a, l)` with `a < r` and `l ≤ m` names a position of a `k × k`
matrix in the row `a`. -/
def entryRow {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k := ⟨t.1, by lia⟩

/-- For `k = 2 r + m`, the pair `t = (a, l)` names a position of a `k × k` matrix in the column
`a + r` if `l = 0`, and in the column `k - l ≥ 2 r` otherwise. -/
def entryCol {r m : ℕ} (hm : 2 * r + m = k) (t : Fin r × Fin (m + 1)) : Fin k :=
  ⟨if t.2 = 0 then t.1 + r else k - t.2, by lia⟩

/-- Let the position `t = (a, l)` lie in the row `a` and the column `c`, which is `a + r` if
`l = 0` and `k - l` otherwise
(`entryRow`, `entryCol`), and let `s` be the letter (second component) of `v`. This polynomial is
`X (a, s)` if `s` is even and `v = (c, s)`, it is `-X (c, s)` if `s` is odd and `v = (a, s)`, and it
is `0` otherwise; `T.rootVar` picks the index by the parity of `s`. For a matrix `A` over `W`
supported on the positions, the translate of `X v` by `(1 + A)⁻¹` is `X v` minus a linear form in
the entries of `ι_s(A)`, where `ι_s = T.embedding s`, and this is its coefficient at `t`. -/
noncomputable def entryCoeff {r m : ℕ} (hm : 2 * r + m = k) (v : Fin k × ZMod N)
    (t : Fin r × Fin (m + 1)) : MvPolynomial (Fin k × ZMod N) K :=
  (if T.rootVar (entryRow hm t) (entryCol hm t) v.2 = v then
    X (T.rootVar (entryCol hm t) (entryRow hm t) v.2) else 0) * if T.isEven v.2 then 1 else -1

/-- The span over `L` of the vectors `t ↦ x (T.entryCoeff hm v t) ^ P ^ j`, for the variables
`v = (b, s)` and the `j` with `s + j = i` and `P ^ j < T.deepOrder r v`. Let `A` be a matrix over
`W` supported on the positions `t`, and `ι_s = T.embedding s`. In characteristic `p`, the `P ^ j`-th
power of the linear form with coefficients `T.entryCoeff hm v` in the entries of `ι_s(A)` is a
linear form in the entries of `ι_i(A)`, and such a vector holds its coefficients, read in `L`
through `x`. -/
noncomputable def lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (i : ZMod N) :
    Submodule L (Fin r × Fin (m + 1) → L) :=
  .span L {u : Fin r × Fin (m + 1) → L | ∃ (v : Fin k × ZMod N) (j : ℕ),
    v.2 + j = i ∧ T.P ^ j < T.deepOrder r v ∧ (x ∘ T.entryCoeff hm v) ^ T.P ^ j = u}

/-- If `x` embeds the polynomials over `K` in a field `L` and `l ≠ 0`, the space
`T.lowPowerForms hm x i` contains the unit vector at `(b, l)`. -/
lemma single_mem_lowPowerForms_of_ne_zero {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) {l : Fin (m + 1)} (hl : l ≠ 0) : Pi.single (b, l) 1 ∈ T.lowPowerForms hm x i := by
  -- The positions `(b', l)` give an `r × r` system, with one equation for each of the `r` integers
  -- `j = J u < 2 r` such that the letter `i - j` is even.
  choose J hJ_div hJ_even using T.exists_div_two_eq_and_isEven_sub i
  have hP : 1 < T.P := mod_cast T.one_lt_P
  -- The matrix of the system is invertible over `L`, so `Pi.single b 1` is in its row span.
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k × ZMod N) K) :=
    of fun u b' ↦ X (entryRow hm (b', l), i - J u) ^ T.P ^ J u
  have h_det : M.det ≠ 0 := by
    have h_inj : Function.Injective fun u : Fin r ↦ T.P ^ J u := fun u u' h_eq ↦
      Fin.ext (by rw [← hJ_div u, Nat.pow_right_injective hP h_eq, hJ_div u'])
    refine det_X_pow_ne_zero (fun u u' b₁ b₂ h_var ↦ ?_) h_inj fun u ↦ by positivity
    simpa [entryRow, Fin.ext_iff] using congrArg Prod.fst h_var
  have h_unit : IsUnit (x.mapMatrix M) := by
    rw [isUnit_iff_isUnit_det, ← x.map_det]
    exact ((map_ne_zero_iff x hx).2 h_det).isUnit
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → L, μ ᵥ* x.mapMatrix M = Pi.single b 1 :=
    vecMul_surjective_iff_isUnit.2 h_unit _
  let row (u : Fin r) : Fin r × Fin (m + 1) → L :=
    (x ∘ T.entryCoeff hm (entryCol hm (b, l), i - J u)) ^ T.P ^ J u
  have row_mem (u : Fin r) : row u ∈ T.lowPowerForms hm x i := by
    have h_col : 2 * r ≤ entryCol hm (b, l) := by grind [entryCol]
    have h_order : T.deepOrder r (entryCol hm (b, l), i - J u) = T.P ^ (2 * r) := by
      simp [deepOrder, deepIndicator, hJ_even, h_col, show r ≤ entryCol hm (b, l) by lia]
    refine Submodule.subset_span ⟨(entryCol hm (b, l), i - J u), J u, by simp, ?_, rfl⟩
    rw [h_order]
    exact Nat.pow_lt_pow_right hP (by grind [hJ_div u])
  have row_apply (u : Fin r) (t : Fin r × Fin (m + 1)) :
      row u t = if t.2 = l then x (M u t.1) else 0 := by
    have h_same_col : entryCol hm t = entryCol hm (b, l) ↔ t.2 = l := by grind [entryCol]
    split_ifs with ht <;>
      simp [row, entryCoeff, M, rootVar, hJ_even, h_same_col, ht, entryRow, T.prime.ne_zero]
  have h_comb : Pi.single (b, l) 1 = ∑ u : Fin r, μ u • row u := by
    ext ⟨b', l'⟩
    by_cases hl' : l' = l
    · simpa [row_apply, hl', vecMul, dotProduct, Pi.single_apply] using (congrFun hμ b').symm
    · simp [row_apply, hl']
  rw [h_comb]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (row_mem u)

/-- If `x` embeds the polynomials over `K` in a field `L`, the space `T.lowPowerForms hm x i`
contains the unit vector at `(b, 0)`. -/
lemma single_zero_mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (b : Fin r) : Pi.single (b, 0) 1 ∈ T.lowPowerForms hm x i := by
  -- Take `j = 0` and one deep variable `v` of the letter `i`: its vector is non-zero at `(b, 0)`,
  -- and its other non-zero entries lie at positions `(b', l)` with `l ≠ 0`.
  let v : Fin k × ZMod N := T.rootVar (entryRow hm (b, 0)) (entryCol hm (b, 0)) i
  let row : Fin r × Fin (m + 1) → L := x ∘ T.entryCoeff hm v
  have row_mem : row ∈ T.lowPowerForms hm x i := by
    have h_deep : T.deepIndicator r v = 1 := by grind [deepIndicator, rootVar, entryRow, entryCol]
    refine Submodule.subset_span ⟨v, 0, by simp [v], ?_, by simp [row]⟩
    rw [deepOrder, h_deep, one_mul]
    exact Nat.pow_lt_pow_right (mod_cast T.one_lt_P) (by grind [b.pos])
  have h_pivot : row (b, 0) ≠ 0 := by
    cases h_even : T.isEven i <;> simp [row, entryCoeff, v, h_even, map_eq_zero_iff x hx]
  have h_other (b' : Fin r) (hb' : b' ≠ b) : row (b', 0) = 0 := by
    suffices h_var : T.rootVar (entryRow hm (b', 0)) (entryCol hm (b', 0)) v.2 ≠ v by
      simp [row, entryCoeff, h_var]
    grind [rootVar, entryRow, entryCol]
  have h_solve : row (b, 0) • (Pi.single (b, 0) 1 : Fin r × Fin (m + 1) → L) =
      row - ∑ t : Fin r × Fin (m + 1) with t.2 ≠ 0, row t • Pi.single t 1 := by
    ext ⟨b', l⟩
    obtain rfl | hl := eq_or_ne l 0
    · by_cases hb : b' = b <;> simp [hb, h_other, Pi.single_apply]
    · simp [hl, Pi.single_apply]
  rw [← Submodule.smul_mem_iff _ h_pivot, h_solve]
  refine sub_mem row_mem (Submodule.sum_mem _ fun ⟨b', l⟩ h_mem ↦ Submodule.smul_mem _ _ ?_)
  exact T.single_mem_lowPowerForms_of_ne_zero hm hx i b' (by simpa using h_mem)

/-- If `x` embeds the polynomials over `K` in a field `L`, the space `T.lowPowerForms hm x i`
contains every vector. -/
lemma mem_lowPowerForms {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (hx : Function.Injective x) (i : ZMod N)
    (u : Fin r × Fin (m + 1) → L) : u ∈ T.lowPowerForms hm x i := by
  rw [pi_eq_sum_univ' u]
  refine Submodule.sum_mem _ fun ⟨b, l⟩ _ ↦ Submodule.smul_mem _ _ ?_
  obtain rfl | hl := eq_or_ne l 0
  exacts [T.single_zero_mem_lowPowerForms hm hx i b,
    T.single_mem_lowPowerForms_of_ne_zero hm hx i b hl]

/-- The point attached to the matrix `A` whose entries `(y t).out` at the positions `t` lift the
residues `y t`: its coordinate `v = (b, s)` is the linear form with coefficients `T.entryCoeff hm v`
in the entries of `ι_s(A)`, where `ι_s = T.embedding s`, read in `L` through `x`. -/
noncomputable def entryFormValue {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    (x : MvPolynomial (Fin k × ZMod N) K →+* L) (y : Fin r × Fin (m + 1) → ResidueField W)
    (v : Fin k × ZMod N) : L :=
  (fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding v.2 (y t).out))) ⬝ᵥ x ∘ T.entryCoeff hm v

/-- In characteristic `p`, raising a coordinate of the point `T.entryFormValue hm x y` to the power
`P ^ j` raises its coefficients to that power and moves its letter `s` to `s + j`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. For `k = 2 r + m`, a pair `t = (a, l)` in
`Fin r × Fin (m + 1)` names the position of a `k × k` matrix in the row `a` and the column `a + r`
if `l = 0` and `k - l` otherwise. -/
lemma entryFormValue_pow {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} [CharP K T.p] [CharP L T.p]
    (y : Fin r × Fin (m + 1) → ResidueField W) (v : Fin k × ZMod N) (j : ℕ) :
    T.entryFormValue hm x y v ^ T.P ^ j =
      (x ∘ T.entryCoeff hm v) ^ T.P ^ j ⬝ᵥ
        fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding (v.2 + j) (y t).out)) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have h_frob (u : W) : T.embedding (v.2 + j) u = T.embedding v.2 u ^ T.P ^ j := by
    simpa [CharP.cast_eq_zero, sub_eq_zero] using T.frobenius_pow_congr j v.2 u
  -- `T.P ^ j` is a power of `p`, so raising to it commutes with the sum and with the products.
  rw [entryFormValue, dotProduct_comm, dotProduct, ← pow_mul, sum_pow_char_pow]
  simp [dotProduct, pow_mul, mul_pow, h_frob]

/-- There is `g` in `GL_k(W)` such that the ring map `T.specializeShallow r x`, which keeps the deep
variables and reads the constants and the other variables in `L` through `x`, sends the translate by
`g⁻¹` of each deep variable `X v` to `X v - z v`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. An element `g` of `GL_k(W)` translates polynomials by the
substitution `T.polyAction g`, which sends `X (b, s)` to `∑ c, g_s c b * X (c, s)`, where `g_s` is
`ι_s` applied to the entries of `g` for even `s` and of its inverse transpose for odd `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_specializeShallow_polyAction_X_eq_sub [NeZero N]
    {r m : ℕ} (hm : 2 * r + m = k) {L : Type} [Field L]
    {x : MvPolynomial (Fin k × ZMod N) K →+* L} (y : Fin r × Fin (m + 1) → ResidueField W) :
    ∃ g : GL (Fin k) W, ∀ v : Fin k × ZMod N, T.deepIndicator r v ≠ 0 →
      T.specializeShallow r x (T.polyAction g⁻¹ (X v)) = X v - C (T.entryFormValue hm x y v) := by
  -- Take `g = 1 + A`, where `A` has the entry `(y t).out` at each position `t`.
  let A : Matrix (Fin k) (Fin k) W :=
    ∑ t : Fin r × Fin (m + 1), Matrix.single (entryRow hm t) (entryCol hm t) (y t).out
  have A_apply (a b : Fin k) : A a b = ∑ t : Fin r × Fin (m + 1),
      if entryRow hm t = a ∧ entryCol hm t = b then (y t).out else 0 := by
    simp [A, Matrix.sum_apply, Matrix.single]
  -- The positions lie in rows `< r` and columns `≥ r`, so `A ^ 2 = 0` and `1 - A` inverts `1 + A`.
  have h_row (t : Fin r × Fin (m + 1)) : entryRow hm t < r := by simp [entryRow]
  have h_col (t : Fin r × Fin (m + 1)) : r ≤ entryCol hm t := by grind [entryCol]
  have h_sq : A * A = 0 := by
    simp [A, univ.sum_mul_sum, fun t t' ↦ (Fin.lt_def.2 ((h_row t').trans_le (h_col t))).ne']
  let g : GL (Fin k) W :=
    ⟨1 + A, 1 - A, by simp [add_mul, mul_sub, h_sq], by simp [sub_mul, mul_add, h_sq]⟩
  have h_matrix (s : ZMod N) :
      T.letterMatrix s g⁻¹ = (if T.isEven s then 1 - A else 1 + Aᵀ).map (T.embedding s) := by
    simp [letterMatrix_apply, g]
  refine ⟨g, fun v hv ↦ ?_⟩
  have h_image : T.polyAction g⁻¹ (X v) =
      X v - ∑ t : Fin r × Fin (m + 1), C (T.embedding v.2 (y t).out) * T.entryCoeff hm v t := by
    have h_sum : ∑ t : Fin r × Fin (m + 1), C (T.embedding v.2 (y t).out) * T.entryCoeff hm v t =
        if T.isEven v.2 then ∑ b : Fin k, C (T.embedding v.2 (A b v.1)) * X (b, v.2)
          else -∑ b : Fin k, C (T.embedding v.2 (A v.1 b)) * X (b, v.2) := by
      cases h_even : T.isEven v.2 <;>
        simp [A_apply, entryCoeff, rootVar, h_even, univ.sum_mul, ite_and, Prod.ext_iff,
          Finset.sum_comm (α := Fin r × Fin (m + 1)), apply_ite (DFunLike.coe _)]
    rw [polyAction_X, h_matrix, h_sum]
    cases h_even : T.isEven v.2 <;>
      simp [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, Matrix.one_apply,
        apply_ite (DFunLike.coe _)]
  -- The coefficients involve only variables that are not deep.
  have h_coeff (t : Fin r × Fin (m + 1)) :
      T.specializeShallow r x (T.entryCoeff hm v t) = C (x (T.entryCoeff hm v t)) := by
    have h_zero : T.deepIndicator r (T.rootVar (entryCol hm t) (entryRow hm t) v.2) = 0 := by
      cases h_even : T.isEven v.2 <;> simp [deepIndicator, rootVar, h_even, h_row t, h_col t]
    rw [entryCoeff]
    split_ifs <;> simp [specializeShallow, h_zero]
  have h_X : T.specializeShallow r x (X v) = X v := by simp [specializeShallow, hv]
  have h_C (a : K) : T.specializeShallow r x (C a) = C (x (C a)) := by simp [specializeShallow]
  simp [h_image, h_coeff, h_X, h_C, entryFormValue, dotProduct]

end Points

section Weight

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-- Suppose that for each `u` in `S` there are `v` and `e < o v` with `u ⬝ᵥ a y = z y v ^ e` for
all `y`. Then for each `u` in the span of `S` one polynomial has the value `u ⬝ᵥ a y` at `z y` for
all `y`, and its monomials have cost below `1`, where the variable `v` costs `1 / o v`. -/
lemma _root_.New.exists_eval_eq_dotProduct_of_mem_span {σ I Y L : Type*} [Fintype I] [Field L]
    {o : σ → ℕ} {z : Y → σ → L} {a : Y → I → L} {S : Set (I → L)}
    (hS : ∀ u ∈ S, ∃ (v : σ) (e : ℕ), e < o v ∧ ∀ y : Y, u ⬝ᵥ a y = z y v ^ e) {u : I → L}
    (hu : u ∈ Submodule.span L S) :
    ∃ g : MvPolynomial σ L,
      (∀ α ∈ g.support, weight (fun v : σ ↦ (o v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Y, eval (z y) g = u ⬝ᵥ a y := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, e, h_lt, h_eval⟩ := hS u hu
    refine ⟨X v ^ e, fun α hα ↦ ?_, fun y ↦ by rw [h_eval, map_pow, eval_X]⟩
    obtain rfl : Finsupp.single v e = α := by simpa [X_pow_eq_monomial] using hα
    have h_cast : (e : ℝ) < o v := Nat.cast_lt.2 h_lt
    calc weight (fun v : σ ↦ (o v : ℝ))⁻¹ (Finsupp.single v e) = e / o v := by
          simp [weight_single, div_eq_mul_inv]
      _ < 1 := (div_lt_one (h_cast.trans_le' e.cast_nonneg)).2 h_cast
  | zero => exact ⟨0, by simp, by simp⟩
  | add u u' _ _ ih ih' =>
    obtain ⟨g, hg_cost, hg_eval⟩ := ih
    obtain ⟨g', hg'_cost, hg'_eval⟩ := ih'
    refine ⟨g + g', fun α hα ↦ ?_, fun y ↦ by simp [hg_eval, hg'_eval]⟩
    exact (mem_union.1 (MvPolynomial.support_add hα)).elim (hg_cost α) (hg'_cost α)
  | smul s u _ ih =>
    obtain ⟨g, hg_cost, hg_eval⟩ := ih
    exact ⟨s • g, fun α hα ↦ hg_cost α (MvPolynomial.support_smul hα), fun y ↦ by simp [hg_eval]⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. Each
linear form `∑ t, u t * x (C (ι_i (y t).out))` is the value at the point `z` of a polynomial that
does not depend on `y` and whose monomials cost less than `1`, where the variable `v` costs
`1 / T.deepOrder r v`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_eval_entryFormValue_eq_dotProduct [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (i : ZMod N) (u : Fin r × Fin (m + 1) → L) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun v : Fin k × ZMod N ↦ (T.deepOrder r v : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W, eval (T.entryFormValue hm x y) g =
        u ⬝ᵥ fun t : Fin r × Fin (m + 1) ↦ x (C (T.embedding i (y t).out)) := by
  refine exists_eval_eq_dotProduct_of_mem_span ?_ (T.mem_lowPowerForms hm hx i u)
  -- A generator is the entrywise power of the vector of some variable `v` by some small `P ^ j`.
  rintro _ ⟨v, j, rfl, (h_lt : T.P ^ j < T.deepOrder r v), rfl⟩
  exact ⟨v, T.P ^ j, h_lt, fun y ↦ (T.entryFormValue_pow hm y v j).symm⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. For
each variable `v` there is a polynomial that does not depend on `y`, has the value
`z v ^ T.deepOrder r v` at the point `z`, and whose monomials cost less than `1`, where the variable
`w` costs `1 / T.deepOrder r w`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `a + r` if `l = 0` and `k - l` otherwise. For residues `y t` of
`W` with lifts `(y t).out`, the point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma exists_eval_entryFormValue_eq_pow_deepOrder [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) (v : Fin k × ZMod N) :
    ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, weight (fun w : Fin k × ZMod N ↦ (T.deepOrder r w : ℝ))⁻¹ α < 1) ∧
      ∀ y : Fin r × Fin (m + 1) → ResidueField W,
        eval (T.entryFormValue hm x y) g = T.entryFormValue hm x y v ^ T.deepOrder r v := by
  -- `T.deepOrder r v` is a power `P ^ j`, so the value is a linear form in the `ι_i (y t).out`,
  -- where `i` is the letter of `v` plus `j`.
  let j : ℕ := T.deepIndicator r v * if 2 * r ≤ v.1 then 2 * r else 1
  have h_pow (y : Fin r × Fin (m + 1) → ResidueField W) :
      T.entryFormValue hm x y v ^ T.deepOrder r v =
        (x ∘ T.entryCoeff hm v) ^ T.P ^ j ⬝ᵥ fun t ↦ x (C (T.embedding (v.2 + j) (y t).out)) :=
    T.entryFormValue_pow hm y v j
  obtain ⟨g, hg_cost, hg_eval⟩ := T.exists_eval_entryFormValue_eq_dotProduct hm hx (v.2 + j) _
  exact ⟨g, hg_cost, fun y ↦ (hg_eval y).trans (h_pow y).symm⟩

/-- Let `x` embed the polynomials over `K` in a field `L`, both fields of characteristic `p`. Then
the point `z` determines the residues `y t`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. For `k = 2 r + m`, a pair `t = (a, l)` in
`Fin r × Fin (m + 1)` names the position of a `k × k` matrix in the row `a` and the column `a + r`
if `l = 0` and `k - l` otherwise. For residues `y t` of `W` with lifts `(y t).out`, the point
`z = T.entryFormValue hm x y` has the coordinate `x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)`
at `v = (b, s)`. -/
lemma entryFormValue_injective [CharP K T.p] {r m : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] [CharP L T.p] {x : MvPolynomial (Fin k × ZMod N) K →+* L}
    (hx : Function.Injective x) : Function.Injective (T.entryFormValue hm x) := by
  intro y y' h_point
  ext t
  -- The entry at `t` is the value of one polynomial at the point.
  obtain ⟨g, -, hg⟩ := T.exists_eval_entryFormValue_eq_dotProduct hm hx 0 (Pi.single t 1)
  have h_entry (y : Fin r × Fin (m + 1) → ResidueField W) :
      eval (T.entryFormValue hm x y) g = x (C (T.embedding 0 (y t).out)) := by simp [hg]
  have h_eq : T.embedding 0 (y t).out = T.embedding 0 (y' t).out :=
    C_injective (Fin k × ZMod N) K (hx (by rw [← h_entry, ← h_entry, h_point]))
  rw [← (y t).out_eq, ← (y' t).out_eq]
  exact T.residue_eq_of_embedding_eq h_eq

variable [NeZero N]

/-- If `F` lies in `T.deepForms k n r τ`, its form vanishes to order `τ` at the point `z` once
`T.specializeShallow r x` keeps the deep variables and reads the constants and the other variables
in `L` through `x`.

The Frobenius cycle `T` gives a power `P = T.P` of the prime `p = T.p`, ring maps
`ι_s = T.embedding s : W → K` on the local ring `W` for the letters `s` in `ZMod N`, and a parity
`T.isEven s` that alternates with `s`. The variable `X (b, s)`, of index `b < k` and letter `s`, is
deep for `r` if `s` is even and `r ≤ b`, or `s` is odd and `b < r`; `T.deepIndicator r` is the
indicator of these `(b, s)`. An element `g` of `GL_k(W)` translates polynomials by the substitution
`T.polyAction g`, which sends `X (b, s)` to `∑ c, g_s c b * X (c, s)`, where `g_s` is `ι_s` applied
to the entries of `g` for even `s` and of its inverse transpose for odd `s`. A function `F` on
`Exponents N k n` is the coefficient vector of the form `polyOfCoeffs F` over `K`, of degree `n` in
the `k` variables of each letter. It lies in `T.deepForms k n r τ` if all translates of the form
have only monomials of degree at least `τ` in the deep variables.

For `k = 2 r + m`, a pair `t = (a, l)` in `Fin r × Fin (m + 1)` names the position of a `k × k`
matrix in the row `a` and the column `c`, where `c = a + r` if `l = 0` and `c = k - l` otherwise.
The polynomial `T.entryCoeff hm v t` is `X (a, s)` if `v = (c, s)` with `s` even, `-X (c, s)` if
`v = (a, s)` with `s` odd, and `0` otherwise. For residues `y t` of `W` with lifts `(y t).out`, the
point `z = T.entryFormValue hm x y` has the coordinate
`x (∑ t, C (ι_s (y t).out) * T.entryCoeff hm v t)` at `v = (b, s)`. -/
lemma specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow {n r m τ : ℕ} (hm : 2 * r + m = k)
    {L : Type} [Field L] (x : MvPolynomial (Fin k × ZMod N) K →+* L)
    {F : Exponents N k n → K} (hF : F ∈ T.deepForms k n r τ)
    (y : Fin r × Fin (m + 1) → ResidueField W) :
    T.specializeShallow r x (polyOfCoeffs F) ∈ vanishingIdeal L {T.entryFormValue hm x y} ^ τ := by
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin k) W, ∀ v : Fin k × ZMod N, T.deepIndicator r v ≠ 0 →
      T.specializeShallow r x (T.polyAction g⁻¹ (X v)) = X v - C (T.entryFormValue hm x y v) :=
    T.exists_specializeShallow_polyAction_X_eq_sub hm y
  refine T.map_polyOfCoeffs_mem_pow_of_mem_deepForms hF _ _ g fun v ↦ ?_
  obtain h_shallow | h_deep := T.deepIndicator_eq_zero_or_eq_one r v
  · simp [h_shallow]
  · simp [hg v (h_deep.trans_ne one_ne_zero), h_deep]

/-- Let `K` have characteristic `p` and `2 r ≤ k`. A non-zero `F` in `T.deepForms k n r τ` has
`F β ≠ 0` for a monomial `β` of weight at least `τ`. The weight is the sum over the variables of the
exponent (`exponentOf β`) times `P ^ (-2 r)` for a deep variable with `2 r ≤ b`, `1 / P` for a deep
one with `b < 2 r`, and `0` for the others. -/
theorem exists_le_weight_of_mem_deepForms [CharP K T.p] {n r τ : ℕ}
    {F : Exponents N k n → K} (hk : 2 * r ≤ k)
    (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponents N k n,
      F β ≠ 0 ∧
      τ ≤ (exponentOf β).weight fun v : Fin k × ZMod N ↦
          (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by
  -- Read `F` as a polynomial `f` in the deep variables over the field of rational functions. Each
  -- `1 + A`, with `A` in rows `< r` and columns `≥ r`, gives a zero of order `≥ τ`, and
  -- `exists_le_weight_of_mem_vanishingIdeal_pow` turns these zeros into a costly monomial. The
  -- variables that are not deep are carried along with degree `1`.
  have : Finite (ResidueField W) := T.finite_residueField
  have : Fintype (ResidueField W) := ofFinite (ResidueField W)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * r + m = k := hk.dest
  let L : Type := FractionRing (MvPolynomial (Fin k × ZMod N) K)
  let x : MvPolynomial (Fin k × ZMod N) K →+* L := algebraMap _ L
  have hx : Function.Injective x := IsFractionRing.injective _ _
  -- The variable `v` costs `1 / κ v`.
  let κ : Fin k × ZMod N → ℕ := T.deepOrder r
  have hκ (v : Fin k × ZMod N) : 0 < κ v := pow_pos (pow_pos T.prime.pos _) _
  let point : (Fin r × Fin (m + 1) → ResidueField W) → Fin k × ZMod N → L := T.entryFormValue hm x
  let cost : (Fin k × ZMod N →₀ ℕ) →+ ℝ := weight (fun v : Fin k × ZMod N ↦ (κ v : ℝ))⁻¹
  have h_eqs (v : Fin k × ZMod N) : ∃ g : MvPolynomial (Fin k × ZMod N) L,
      (∀ α ∈ g.support, cost α < 1) ∧ ∀ y, eval (point y) g = point y v ^ κ v :=
    T.exists_eval_entryFormValue_eq_pow_deepOrder hm hx v
  choose g hg_cost hg_eval using h_eqs
  have h_card : ∏ v, κ v ≤ Fintype.card (Fin r × Fin (m + 1) → ResidueField W) := by
    rw [card_fun, card_eq_nat_card, T.card_residueField]
    simpa [κ] using T.prod_deepOrder_le hm
  let f : MvPolynomial (Fin k × ZMod N) L := T.specializeShallow r x (polyOfCoeffs F)
  have h_ne : f ≠ 0 := T.specializeShallow_polyOfCoeffs_ne_zero r hx hF_ne
  have h_order (y : Fin r × Fin (m + 1) → ResidueField W) :
      f ∈ vanishingIdeal L {point y} ^ τ :=
    T.specializeShallow_polyOfCoeffs_mem_vanishingIdeal_pow hm x hF y
  obtain ⟨α, hα, h_cost⟩ : ∃ α ∈ f.support, τ ≤ cost α :=
    exists_le_weight_of_mem_vanishingIdeal_pow κ hκ point (T.entryFormValue_injective hm hx) h_card
      g hg_cost hg_eval τ f h_ne h_order
  obtain ⟨β, hβ, hαβ⟩ : ∃ β : Exponents N k n, F β ≠ 0 ∧
      ∀ v : Fin k × ZMod N, α v = if T.deepIndicator r v = 0 then 0 else exponentOf β v :=
    T.exists_eq_of_mem_support_specializeShallow hα
  -- `α` is the deep part of `exponentOf β`, so its cost is the weight of `β`.
  have h_term (v : Fin k × ZMod N) : (α v : ℝ) * (κ v : ℝ)⁻¹ =
      exponentOf β v * (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by
    obtain h_shallow | h_deep := T.deepIndicator_eq_zero_or_eq_one r v
    · simp [hαβ, h_shallow]
    · simp [hαβ, κ, deepOrder, h_deep]
  refine ⟨β, hβ, h_cost.trans_eq ?_⟩
  simp only [cost, weight_eq_sum, nsmul_eq_mul, Pi.inv_apply, h_term]

end Weight

end New.FrobeniusCycle

/-! ## Dimension counts for forms of large depth -/

section DepthCount

open Finset Module Finsupp Nat

/-- The number `N n (P ^ (-2 r) + r ^ 2 / (k P))`, for `N` letters, `k` variables and degree `n` in
each letter, the prime power `P = T.P`, and the index `r` at which deep and shallow variables change
places. In `New.FrobeniusCycle.sum_finrank_deepForms_le`, over a field of characteristic `p` and for
`0 < 2 r ≤ k`, it bounds, up to the factor of the number of exponents, the sum of the dimensions of
the spaces of forms all of whose translates are deep. -/
def New.FrobeniusCycle.divisorConstant {N : ℕ} {W R : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] (T : FrobeniusCycle N W R) (k n r : ℕ) : ℝ :=
  N * n * (1 / T.P ^ (2 * r) + r ^ 2 / (k * T.P))

/-- `T.divisorConstant k n r` depends on `T` only through `P`, so it is unchanged when the Frobenius
cycle is pushed forward along a ring map. -/
lemma New.FrobeniusCycle.divisorConstant_map {N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] [CommRing R'] (f : R →+* R') (T : FrobeniusCycle N W R) (k n r : ℕ) :
    (T.map f).divisorConstant k n r = T.divisorConstant k n r :=
  rfl

/-- By symmetry in the variables, the entry at any variable `x = (b, s)` has the mean `n / k` over
all exponents (`New.Exponents`: `N`-tuples of exponents of monomials of degree `n` in `k` variables,
read at `x` by `New.exponentOf`). -/
lemma New.mul_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponents N k n, (exponentOf β x : ℝ) =
      Fintype.card (Monomials (Fin k) n) ^ N * n := by
  -- Swapping two rows permutes the monomials.
  have h_symm (a b : Fin k) (s : ZMod N) : ∑ β : Exponents N k n, (exponentOf β (a, s) : ℝ) =
      ∑ β : Exponents N k n, (exponentOf β (b, s) : ℝ) := by
    let swapRows : Equiv.Perm (Monomials (Fin k) n) :=
      Equiv.Perm.subtypePerm (equivCongrLeft (Equiv.swap a b)).symm fun α ↦ by
        simp only [mem_finsuppAntidiag']
        simp
    have h_swap (β : Exponents N k n) : exponentOf (swapRows ∘ β) (a, s) = exponentOf β (b, s) := by
      simp [swapRows, exponentOf]
    rw [← swapRows.bijective.comp_left.sum_comp]
    simp only [h_swap]
  calc k * ∑ β : Exponents N k n, (exponentOf β x : ℝ)
      = ∑ b : Fin k, ∑ β : Exponents N k n, (exponentOf β (b, x.2) : ℝ) := by
        simp [h_symm _ x.1]
    _ = ∑ β : Exponents N k n, (n : ℝ) := by
        simp [Finset.sum_comm (γ := Fin k), exponentOf, ← cast_sum, ← degree_eq_sum,
          Monomials.degree_eq]
    _ = Fintype.card (Monomials (Fin k) n) ^ N * n := by simp

/-- If every nonzero vector of a subspace `S` of functions on `ι` is nonzero at some point of a
finite set `s`, then `dim S ≤ #s`. -/
lemma New.finrank_le_card_of_forall_exists_ne_zero {K ι : Type*} [Field K]
    {S : Submodule K (ι → K)} {s : Finset ι} (hS : ∀ F ∈ S, F ≠ 0 → ∃ β ∈ s, F β ≠ 0) :
    finrank K S ≤ #s := by
  rw [← Fintype.card_coe, ← finrank_fintype_fun_eq_card K]
  let res : S →ₗ[K] s → K := (LinearMap.funLeft K K ((↑) : s → ι)).domRestrict S
  refine res.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero res).2 fun F hF ↦ Subtype.ext ?_)
  by_contra h_ne
  obtain ⟨β, hβ, h_value⟩ := hS F F.property h_ne
  exact h_value (by simpa [res] using congrFun hF ⟨β, hβ⟩)

variable {N k : ℕ} [NeZero N] {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

/-- The variable `x = (b, s)` is deep if `s` is even and `r ≤ b`, or `s` is odd and `b < r`. Give a
deep variable the cost `1 / P ^ (2 r)` if `2 r ≤ b` and `1 / P` otherwise, and the other variables
the cost `0`. For `0 < 2 r ≤ k` the costs add up to at most `N (k / P ^ (2 r) + r ^ 2 / P)`. -/
lemma New.FrobeniusCycle.sum_deepIndicator_div_le (T : FrobeniusCycle N W K) {r : ℕ} (hr : 0 < r)
    (hk : 2 * r ≤ k) :
    ∑ x : Fin k × ZMod N, (T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1) : ℝ) ≤
      N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by
  -- Each index `b` is deep in `N / 2` letters; at most `k` indices have `2 r ≤ b`, and `2 r`
  -- indices have `b < 2 r`.
  have h_row (b : Fin k) :
      ∑ s : ZMod N, (T.deepIndicator r (b, s) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) : ℝ) =
        (N / 2 : ℕ) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) := by
    rw [← T.sum_deepIndicator r b, cast_sum, Finset.sum_div]
  have hr_sq : (r : ℝ) ≤ r ^ 2 := mod_cast Nat.le_self_pow two_ne_zero r
  calc _ = #{b : Fin k | 2 * r ≤ b.val} * ((N / 2 : ℕ) / (T.P : ℝ) ^ (2 * r)) +
          2 * r * ((N / 2 : ℕ) / T.P) := by
        simp only [Fintype.sum_prod_type, h_row]
        simp [apply_ite, sum_ite, Fin.card_filter_val_lt, hk]
    _ ≤ k * (N / 2 / T.P ^ (2 * r)) + 2 * r * (N / 2 / T.P) := by
        grw [card_finset_fin_le, cast_div_le]
        norm_num
    _ = N * (k / T.P ^ (2 * r) / 2 + r / T.P) := by ring
    _ ≤ N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by
        grw [← hr_sq, half_le_self (by positivity : (0 : ℝ) ≤ k / T.P ^ (2 * r))]

/-- Let `K` have characteristic `p` and `0 < 2 r ≤ k`. For every `M` the dimensions of the spaces
`T.deepForms k n r δ` for `1 ≤ δ ≤ M` add up to at most `T.divisorConstant k n r = N n (P ^ (-2
r) + r ^ 2 / (k P))` times the number of `N`-tuples of monomials of degree `n` in `k` variables. -/
lemma New.FrobeniusCycle.sum_finrank_deepForms_le (T : FrobeniusCycle N W K) [CharP K T.p] (n : ℕ)
    {r : ℕ} (hr : 0 < r) (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- Give a deep variable `x` (`T.deepIndicator r x = 1`) the cost `1 / P ^ (2 r)` or `1 / P`. A
  -- monomial of cost `t` is counted for at most `t` depths, and the mean cost is at most
  -- `T.divisorConstant k n r`.
  have hk_pos : (0 : ℝ) < k := cast_pos.2 (by lia)
  let c (x : Fin k × ZMod N) : ℝ :=
    T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1)
  let cost (β : Exponents N k n) : ℝ := (exponentOf β).weight c
  set total : ℝ := Fintype.card (Monomials (Fin k) n) ^ N
  have h_rank (d : ℕ) :
      finrank K (T.deepForms k n r (d + 1)) ≤ #{β : Exponents N k n | d < ⌊cost β⌋₊} := by
    refine finrank_le_card_of_forall_exists_ne_zero fun F hF hF_ne ↦ ?_
    obtain ⟨β, hβ, h_cost⟩ : ∃ β : Exponents N k n, F β ≠ 0 ∧ (d + 1 : ℕ) ≤ cost β :=
      T.exists_le_weight_of_mem_deepForms hk hF hF_ne
    exact ⟨β, mem_filter.2 ⟨mem_univ β, le_floor h_cost⟩, hβ⟩
  have h_count (β : Exponents N k n) : (#{d ∈ range M | d < ⌊cost β⌋₊} : ℝ) ≤ cost β := by
    have h_nonneg : 0 ≤ cost β := by
      simp only [cost, weight_eq_sum]
      positivity
    have h_subset : {d ∈ range M | d < ⌊cost β⌋₊} ⊆ range ⌊cost β⌋₊ := by grind
    exact (cast_le.2 ((card_le_card h_subset).trans_eq (card_range _))).trans (floor_le h_nonneg)
  have h_mean (x : Fin k × ZMod N) :
      ∑ β : Exponents N k n, (exponentOf β x : ℝ) = total * n / k := by
    rw [eq_div_iff hk_pos.ne', mul_comm, mul_sum_exponentOf]
  calc (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ)
      ≤ ∑ d ∈ range M, (#{β : Exponents N k n | d < ⌊cost β⌋₊} : ℝ) :=
        sum_le_sum fun d _ ↦ cast_le.2 (h_rank d)
    _ = ∑ β : Exponents N k n, (#{d ∈ range M | d < ⌊cost β⌋₊} : ℝ) := by
        simp only [card_filter, cast_sum, Finset.sum_comm (s := range M)]
    _ ≤ ∑ β : Exponents N k n, cost β := sum_le_sum fun β _ ↦ h_count β
    _ = total * n / k * ∑ x : Fin k × ZMod N, c x := by
        simp only [cost, weight_eq_sum, nsmul_eq_mul, Finset.sum_comm (γ := Exponents N k n),
          ← Finset.sum_mul, h_mean, ← Finset.mul_sum]
    _ ≤ total * n / k * (N * (k / T.P ^ (2 * r) + r ^ 2 / T.P)) := by
        grw [T.sum_deepIndicator_div_le hr hk]
    _ = T.divisorConstant k n r * total := by
        rw [divisorConstant]
        field

end DepthCount

end

end GrhPort2

-- New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem
section GrhPort3

/-!
# Elementary divisors of the edge Hecke operator

The main result `New.FrobeniusCycle.elementary_divisors` bounds the mean exponent of the elementary
divisors of an edge Hecke operator `A`, outside a small proportion of them, under the size
conditions `New.FrobeniusCycle.IsLargeDegree`. Colengths in the sense of `New.ColengthDvd` take
the place of lengths, because the ring of coefficients need not be discrete;
`New.FrobeniusCycle.elementary_divisors_length` is the statement in lengths.

Let `w ^ 2 = p`, let `N` be the number of letters of the Frobenius cycle `T` and
`c₀ = T.multinomialExponent k`. Write `M` for the integral functions on lattices, `M_all` for the
functions on edges that depend only on the origin (`New.FrobeniusCycle.originFunctions`) and
`M_edge` for all functions on edges. The operator `A` acts on `M°`, the functions whose value at `L`
is dual to the integral forms on the dual lattice `L*`. Let `𝒩 ⊆ M°` consist of the functions whose
value at `L` is dual to the forms in the halfway lattices of all edges from `L*`. The map
`Add : M_edge → 𝒩` (`New.pairingMap`) adds the values at the edges into `L`. It is written in
coordinates dual to these forms, with one basis for all lattices `L` at once. Then, on vectors
multiplied by the pairing `b`, `A` is the composite `M ⊆ M_all ⊆ M_edge → 𝒩 ⊆ M°`
(`New.FrobeniusCycle.IsEdgePairing.edgeHeckeOperator_regroup`), and the image of `Add` contains
`p ^ (N c₀) 𝒩` (`New.FrobeniusCycle.IsEdgePairing.pairingMap_mul_nearInverse_one`). At each edge
there are conditions modulo `w ^ c`, with the precision `c = T.congruencePrecision k`
(`New.FrobeniusCycle.exists_isEdgeCondition`).

1. The functions that satisfy the conditions have nearly the full image: `Add` has a near inverse
   `Inv` (`New.nearInverse`, `New.FrobeniusCycle.IsEdgeCondition.pow_dvd_mul_sub_smul_one`) whose
   values satisfy them.
2. The conditions hold on `M_all` and leave room for few further generators. By Nakayama's lemma the
   span of `Add M_all` and these generators contains `p ^ (2 N c₀) 𝒩`
   (`New.exists_finset_card_le_smul_top_le_sup_span`).
3. Both ends have small colength (`New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd`, used
   twice), and the colengths add along the chain (`New.colengthDvd_mul_mul_of_smul_top_le`).

The three steps are put together in
`New.FrobeniusCycle.exists_colengthDvd_range_pairingMap_mul_edgeRestriction`.

Notions from other files:
* `New.FrobeniusCycle N W O`: a prime `p` with a square root `w` in `O`, a power `P` of `p` such
  that the residue field of `W` has `q = P ^ N` elements, and `N` maps `W → O` (the letters), each
  the `P`-th power of the one before modulo `p`.
* `New.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from a
  lattice; `New.FrobeniusCycle.IsEdgePairing`: the pairing of an edge with its dual.
* `New.FrobeniusCycle.divisorConstant`: the bound `c_div` for the mean depth of the forms that are
  deep for all edges.
-/

noncomputable section

namespace New

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

/-! ### Linear algebra of a near inverse -/

/-- Let `O` be a valuation domain, let the matrix `Q` have the left inverse `R`, so that its image
is a direct summand of `O ^ K`, and let `A` be a matrix of the same shape as `Q`. There are an
invertible matrix `U` and scalars `t j` such that the images of `Q` and `A` span the same module as
the image of `Q` and the vectors `t j • U.col j`, and `R` kills the columns of `U` with
`t j ≠ 0`. -/
lemma exists_elementary_divisors_mod_summand {O E : Type*} [CommRing O] [IsDomain O]
    [ValuationRing O] [Fintype E] [DecidableEq E] {K : Type*} [Fintype K] [DecidableEq K]
    {Q : Matrix K E O} {R : Matrix E K O} (hR : R * Q = 1) (A : Matrix K E O) :
    ∃ (U : GL K O) (t : K → O),
      (∀ j : K, t j ≠ 0 → R *ᵥ U.val.col j = 0) ∧
      Q.mulVecLin.range ⊔ A.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : K ↦ t j • U.val.col j) := by
  -- `A - Q * R * A` is the part of `A` in the complement `ker R`. It has the same image as the
  -- square matrix `(A - Q * R * A) * R`, of which we take a Smith form.
  obtain ⟨U, -, P, -, t, h_smith : (A - Q * R * A) * R = U.val * diagonal t * P.val⟩ :=
    isValuationPair_top.smith_normal_form ((A - Q * R * A) * R)
  have h_left : U.val * diagonal t = (A - Q * R * A) * R * P⁻¹.val :=
    (P.mul_inv_eq_iff_eq_mul.2 h_smith).symm
  have h_right : A = Q * (R * A) + U.val * diagonal t * (P.val * Q) := by
    rw [← Matrix.mul_assoc _ P.val, ← h_smith, Matrix.mul_assoc _ R Q, hR, Matrix.mul_one,
      ← Matrix.mul_assoc, add_sub_cancel]
  have h_col (j : K) : t j • U.val.col j = (U.val * diagonal t) *ᵥ Pi.single j 1 := by
    simp [funext_iff, mul_comm]
  refine ⟨U, t, fun j hj ↦ ?_, le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)⟩
  · have h_zero : R * (U.val * diagonal t) = 0 := by
      simp [h_left, ← Matrix.mul_assoc, Matrix.mul_sub, hR]
    rw [← smul_eq_zero_iff_right hj, ← mulVec_smul, h_col, mulVec_mulVec, h_zero, zero_mulVec]
  · rintro _ ⟨η, rfl⟩
    have h_sum : (U.val * diagonal t * (P.val * Q)) *ᵥ η =
        ∑ j : K, ((P.val * Q) *ᵥ η) j • t j • U.val.col j := by
      rw [← mulVec_mulVec, mulVec_eq_sum]
      simp [funext_iff, mul_left_comm]
    rw [mulVecLin_apply, h_right, add_mulVec, h_sum, ← mulVec_mulVec]
    exact add_mem_sup ⟨_, rfl⟩ (Submodule.sum_mem _ fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩))
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    let η : E → O := (R * P⁻¹.val) *ᵥ Pi.single j 1
    have h_diff : t j • U.val.col j = A *ᵥ η - Q *ᵥ (R * A) *ᵥ η := by
      simp only [h_col, h_left, η, mulVec_mulVec, Matrix.sub_mul, sub_mulVec, Matrix.mul_assoc]
    exact Set.mem_of_eq_of_mem h_diff (sub_mem (mem_sup_right ⟨η, rfl⟩) (mem_sup_left ⟨_, rfl⟩))

section LinearAlgebra

variable {O X I E : Type*} [CommRing O]

variable (X) in
/-- The functions on `X × I` whose values `i ↦ φ (x, i)` lie in `C` for every `x`. -/
def valuedIn (C : Submodule O (I → O)) : Submodule O (X × I → O) :=
  ⨅ x : X, C.comap (LinearMap.funLeft O O (Prod.mk x))

lemma mem_valuedIn {C : Submodule O (I → O)} {φ : X × I → O} :
    φ ∈ valuedIn X C ↔ ∀ x : X, (fun i : I ↦ φ (x, i)) ∈ C := mem_iInf _

variable [IsDomain O] [ValuationRing O] [Fintype E] [DecidableEq E]

/-- Let `Q` have the left inverse `R`, and let `R` kill the columns `j ∈ J` of an invertible matrix
`U`. If the columns of `Q` and these columns of `U` have all their values in `S` modulo the maximal
ideal, then `#E + #J ≤ #X * dim S`, because they are independent modulo the maximal ideal. -/
lemma card_add_card_le_mul_finrank [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {Q : Matrix (X × I) E O} {R : Matrix E (X × I) O} {U : GL (X × I) O} {J : Finset (X × I)}
    {S : Submodule (ResidueField O) (I → ResidueField O)} (hR : R * Q = 1)
    (h_ker : ∀ j ∈ J, R *ᵥ U.val.col j = 0)
    (hQ : ∀ (j : E) (x : X), (fun i : I ↦ residue O (Q (x, i) j)) ∈ S)
    (hU : ∀ j ∈ J, ∀ x : X, (fun i : I ↦ residue O (U.val (x, i) j)) ∈ S) :
    Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S := by
  -- The rows of `R` and of `U⁻¹ - U⁻¹ * Q * R` are dual to these columns.
  have h_blocks : R.fromRows (U⁻¹.val - U⁻¹.val * Q * R) * Q.fromCols U.val =
      fromBlocks 1 (R * U.val) 0 (1 - U⁻¹.val * Q * (R * U.val)) := by
    simp [Matrix.sub_mul, Matrix.mul_assoc, hR]
  have hRU (i : E) {j : X × I} (hj : j ∈ J) : (R * U.val) i j = 0 := congrFun (h_ker j hj) i
  rw [← card_univ, ← card_disjSum]
  refine card_le_mul_finrank_of_dual_rows (Q.fromCols U.val)
    (R.fromRows (U⁻¹.val - U⁻¹.val * Q * R)) ?_ ?_
  · rw [h_blocks]
    rintro (j | j) hj (i | i)
    · simp [Matrix.one_apply]
    · simp
    · simp [hRU i (inr_mem_disjSum.1 hj)]
    · simp [Matrix.one_apply, Matrix.mul_apply (N := R * U.val), hRU _ (inr_mem_disjSum.1 hj)]
  · rintro (j | j) hj
    exacts [hQ j, hU j (inr_mem_disjSum.1 hj)]

omit [DecidableEq E] in
/-- If `u` is a multiple of `a * w` with `w` in the maximal ideal and `a • O ^ E` lies in
`G + u • O ^ E`, then `a • O ^ E` lies in `G`, by Nakayama's lemma. -/
lemma smul_top_le_of_le_sup_smul_top {a u w : O} {G : Submodule O (E → O)}
    (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G := by
  have h_small : u • ⊤ ≤ maximalIdeal O • a • (⊤ : Submodule O (E → O)) := by
    obtain ⟨v, rfl : u = a * w * v⟩ := hu
    rintro _ ⟨η, -, rfl⟩
    have h_assoc : (a * w * v) • η = w • a • v • η := by rw [mul_comm a w, mul_smul, mul_smul]
    exact Set.mem_of_eq_of_mem h_assoc (smul_mem_smul hw (smul_mem_pointwise_smul _ a ⊤ mem_top))
  exact le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top.map _)
    (maximalIdeal_le_jacobson ⊥) (h_le.trans (sup_le_sup_left h_small G))

/-- Let `O` be a valuation domain. Let the matrix `Q` have the left inverse `R`, so that its columns
are a basis of a direct summand of `O ^ (X × I)`, and let `B` be a near inverse of `A`: `A * B ≡ a`
modulo `u`, where `u` is a multiple of `a` times a non-unit `w`. Let every vector `φ` in the images
of `Q` and `B` have all its values `φ (x, ·)` in `C`, and let `h` reduce into `S` modulo the maximal
ideal whenever `u • h ∈ C`. Then `a • O ^ E` lies in the span of the image of `A * Q` and of at most
`#X * dim S - #E` further vectors. -/
lemma exists_finset_card_le_smul_top_le_sup_span [Fintype X] [Fintype I] [DecidableEq X]
    [DecidableEq I] {Q B : Matrix (X × I) E O} {R A : Matrix E (X × I) O}
    {a u w : O} {C : Submodule O (I → O)} {S : Submodule (ResidueField O) (I → ResidueField O)}
    (hR : R * Q = 1) (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (hQ : Q.mulVecLin.range ≤ valuedIn X C) (hB : B.mulVecLin.range ≤ valuedIn X C)
    (hS : ∀ h : I → O, u • h ∈ C → (fun i : I ↦ residue O (h i)) ∈ S) :
    ∃ s : Finset (E → O),
      Fintype.card E + #s ≤ Fintype.card X * finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (E → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (E → O)) := by
  classical
  obtain ⟨U, t, h_ker : ∀ j : X × I, t j ≠ 0 → R *ᵥ U.val.col j = 0,
      h_span : Q.mulVecLin.range ⊔ B.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : X × I ↦ t j • U.val.col j)⟩ :=
    exists_elementary_divisors_mod_summand hR B
  -- The exceptional indices are those with `0 ≠ t j ∣ u`; at the others `u ∣ t j`.
  let J : Finset (X × I) := {j | t j ∣ u ∧ t j ≠ 0}
  have hJ {j : X × I} : j ∈ J ↔ t j ∣ u ∧ t j ≠ 0 := mem_filter_univ _
  have h_dvd (j : X × I) (hj : j ∉ J) : u ∣ t j := by
    grind [ValuationRing.dvd_total u (t j), dvd_zero]
  refine ⟨J.image fun j ↦ A *ᵥ U.val.col j, ?_, ?_⟩
  · -- The columns of `Q` and the exceptional columns of `U` reduce into `S`.
    have h_reduce {φ : X × I → O} (hφ : u • φ ∈ valuedIn X C) (x : X) :
        (fun i : I ↦ residue O (φ (x, i))) ∈ S :=
      hS _ (mem_valuedIn.1 hφ x)
    have hQ_col (j : E) : u • Q.col j ∈ valuedIn X C :=
      smul_mem _ u (hQ ⟨Pi.single j 1, by simp⟩)
    have hU_col (j : X × I) (hj : j ∈ J) : u • U.val.col j ∈ valuedIn X C := by
      obtain ⟨⟨v, hv : u = t j * v⟩, -⟩ := hJ.1 hj
      have h_mem : t j • U.val.col j ∈ valuedIn X C :=
        (h_span.ge.trans (sup_le hQ hB)) (mem_sup_right (subset_span ⟨j, rfl⟩))
      rw [hv, mul_comm, mul_smul]
      exact smul_mem _ v h_mem
    have h_count : Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S :=
      card_add_card_le_mul_finrank hR (fun j hj ↦ h_ker j (hJ.1 hj).right)
        (fun j ↦ h_reduce (hQ_col j)) fun j hj ↦ h_reduce (hU_col j hj)
    exact (Nat.add_le_add_left card_image_le _).trans h_count
  · set G : Submodule O (E → O) :=
      (A * Q).mulVecLin.range ⊔ span O (J.image fun j ↦ A *ᵥ U.val.col j : Finset (E → O))
    -- Apply `A` to the module spanned by the images of `Q` and `B`.
    have h_map : Submodule.map A.mulVecLin (Q.mulVecLin.range ⊔ B.mulVecLin.range) ≤
        G ⊔ u • ⊤ := by
      rw [h_span, Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_span, sup_le_iff,
        span_le]
      refine ⟨le_sup_of_le_left le_sup_left, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, map_smul, mulVecLin_apply]
      by_cases hj : j ∈ J
      · exact mem_sup_left (smul_mem _ _ (mem_sup_right (subset_span (mem_image_of_mem _ hj))))
      · obtain ⟨v, hv : t j = u * v⟩ := h_dvd j hj
        rw [hv, mul_smul]
        exact mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top)
    have h_mod : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤ := by
      rintro _ ⟨η, -, rfl⟩
      choose Y hY using h_near
      have h_matrix : u • of Y = A * B - a • (1 : Matrix E E O) :=
        Matrix.ext fun i j ↦ (hY i j).symm
      have h_eq : a • η = A *ᵥ B *ᵥ η - u • of Y *ᵥ η := by
        rw [mulVec_mulVec, ← smul_mulVec, ← sub_mulVec, h_matrix, sub_sub_cancel, smul_mulVec,
          one_mulVec]
      change a • η ∈ G ⊔ u • ⊤
      rw [h_eq]
      have h_image : A *ᵥ B *ᵥ η ∈ G ⊔ u • ⊤ :=
        h_map (mem_map_of_mem (mem_sup_right (LinearMap.mem_range_self _ η)))
      exact sub_mem h_image (mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top))
    exact smul_top_le_of_le_sup_smul_top hw hu h_mod

/-- The colengths add along a product. If `a • O ^ E` lies in the span of the image of `A` and of a
finite set `s`, then the colength of the image of `d' * A * d` plus `z • O ^ E` in `O ^ E` divides
`det d' * a ^ #E * det d * z ^ #s`. -/
lemma colengthDvd_mul_mul_of_smul_top_le (d' A d : Matrix E E O) {a : O} {s : Finset (E → O)}
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ A.mulVecLin.range ⊔ span O (s : Set (E → O))) (z : O) :
    ColengthDvd ⊤ ((d' * A * d).mulVecLin.range ⊔ z • ⊤)
      (d'.det * (a ^ Fintype.card E * (d.det * z ^ #s))) := by
  set G : Submodule O (E → O) := span O (s : Set (E → O))
  have h_det (B : Matrix E E O) : ColengthDvd ⊤ B.mulVecLin.range B.det :=
    .of_det_dvd dvd_rfl le_rfl
  have h_middle : ColengthDvd ⊤ (A.mulVecLin.range ⊔ G) (a ^ Fintype.card E) := by
    simpa only [mul_one] using (colengthDvd_top_smul_top a).trans (ColengthDvd.of_le (z := 1) h_le)
  have h_origin : ColengthDvd (A.mulVecLin.range ⊔ G) ((A * d).mulVecLin.range ⊔ G) d.det :=
    (h_det d).map A.mulVecLin (by simp [le_sup_of_le_right]) (by simp [LinearMap.range_comp])
  have h_chain : ColengthDvd ⊤ ((A * d).mulVecLin.range ⊔ z • ⊤)
      (a ^ Fintype.card E * (d.det * z ^ #s)) :=
    h_middle.trans (h_origin.trans (colengthDvd_sup_span _ s z))
  refine (h_det d').trans (h_chain.map d'.mulVecLin (by simp) ?_)
  rw [Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_pointwise_smul,
    Matrix.mul_assoc]
  exact sup_le_sup_left (smul_mono_right z le_top) _

end LinearAlgebra

/-! ### Coordinates for edges -/

section Edgewise

variable {O X H Ed I L : Type*} [CommRing O] [DecidableEq Ed]

/-- A vector indexed by `(H × X) × L`, read as a function `X → I → O` through `I ≃ L × H`. -/
def regroup (J : I ≃ L × H) : ((H × X) × L → O) →ₗ[O] X → I → O :=
  LinearMap.pi fun x : X ↦ LinearMap.funLeft O O fun i : I ↦ (((J i).2, x), (J i).1)

lemma regroup_apply (J : I ≃ L × H) (F : (H × X) × L → O) (x : X) (i : I) :
    regroup J F x i = F (((J i).2, x), (J i).1) := rfl

lemma regroup_surjective (J : I ≃ L × H) :
    Surjective (regroup J : ((H × X) × L → O) → X → I → O) :=
  fun G ↦ ⟨fun ((h, x), l) ↦ G x (J.symm (l, h)), by simp [funext_iff, regroup_apply]⟩

/-- The map on functions of edges with values in `O ^ H ⊗ O ^ L` that acts on the value at the edge
`e` by `u e ⊗ A`. -/
def edgewise (u : Ed → Matrix H H O) (A : Matrix L L O) :
    Matrix ((H × Ed) × L) ((H × Ed) × L) O := blockDiagonal u ⊗ₖ A

variable [Fintype H] [Fintype Ed] [Fintype L]

lemma edgewise_mul (u u' : Ed → Matrix H H O) (A A' : Matrix L L O) :
    edgewise u A * edgewise u' A' = edgewise (fun e : Ed ↦ u e * u' e) (A * A') := by
  simp only [edgewise, ← mul_kronecker_mul, ← blockDiagonal_mul]

/-- The value of `edgewise u A *ᵥ ψ` at `x = (h', e)` is `A` applied to the combination of the
values `ψ ((h, e), ·)` with the coefficients `u e h' h`. -/
lemma edgewise_mulVec (u : Ed → Matrix H H O) (A : Matrix L L O) (ψ : (H × Ed) × L → O)
    (x : H × Ed) :
    (fun l : L ↦ (edgewise u A *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : H, u x.2 x.1 h • fun l : L ↦ ψ ((h, x.2), l) := by
  ext l
  simp [edgewise, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, mul_sum,
    sum_comm (γ := L), mul_left_comm, mul_assoc]

variable {E : Type*} [DecidableEq H] [DecidableEq L]

/-- The map `Add` that sends a function on edges to its pairings with the columns of `Q'`, which
are functions on the dual edges. At the edge `e` the pairing is by `u e` on the factor `O ^ H` and
by `(h, h') ↦ h' ⬝ᵥ (b * h)` on the factor `O ^ L`. -/
def pairingMap (u : Ed → GL H O) (b : L → O) (Q' : Matrix ((H × Ed) × L) E O) :
    Matrix E ((H × Ed) × L) O :=
  Q'ᵀ * edgewise (fun e : Ed ↦ (u e).val) (diagonal b)

/-- The map `Inv` in the direction opposite to `New.pairingMap`. It applies `R'ᵀ`, and then at the
edge `e` it applies `(u e)⁻¹` on the factor `O ^ H` and multiplication by `b'` followed by `Av` on
the factor `O ^ L`. -/
def nearInverse (u : Ed → GL H O) (Av : Matrix L L O) (b' : L → O)
    (R' : Matrix E ((H × Ed) × L) O) : Matrix ((H × Ed) × L) E O :=
  edgewise (fun e : Ed ↦ (u e)⁻¹.val) (Av * diagonal b') * R'ᵀ

/-- Let `Ed` be the set of edges, so that a vector indexed by `(H × Ed) × L` is a function on edges
with values in `O ^ H ⊗ O ^ L`, and let `E` index the columns of `Q'` and the rows of `R'`. The
entry `(i, j)` of `Add * Inv`, for `Add = pairingMap u b Q'` and `Inv = nearInverse u Av b' R'`, is
a sum over `x ∈ H × Ed`: the vector `Av` of `b'` times the part at `x` of row `j` of `R'` is paired,
with the weights `b`, with the part at `x` of column `i` of `Q'`. -/
lemma pairingMap_mul_nearInverse_apply (u : Ed → GL H O) (Av : Matrix L L O) (b b' : L → O)
    (Q' : Matrix ((H × Ed) × L) E O) (R' : Matrix E ((H × Ed) × L) O) (i j : E) :
    (pairingMap u b Q' * nearInverse u Av b' R') i j =
      ∑ x : H × Ed, (fun l : L ↦ Q' (x, l) i) ⬝ᵥ (b * Av *ᵥ (b' * fun l : L ↦ R' j (x, l))) := by
  let B : Matrix L L O := diagonal b * (Av * diagonal b')
  have h_cancel : edgewise (fun e : Ed ↦ (u e).val) (diagonal b) *
      edgewise (fun e : Ed ↦ (u e)⁻¹.val) (Av * diagonal b') =
        (1 : Matrix (H × Ed) (H × Ed) O) ⊗ₖ B := by
    have h_units : (fun e : Ed ↦ (u e).val * (u e)⁻¹.val) = 1 := funext fun e ↦ (u e).mul_inv
    rw [edgewise_mul, h_units, edgewise, blockDiagonal_one]
  have h_product : pairingMap u b Q' * nearInverse u Av b' R' =
      Q'ᵀ * ((1 : Matrix (H × Ed) (H × Ed) O) ⊗ₖ B * R'ᵀ) := by
    simp only [pairingMap, nearInverse, ← h_cancel, Matrix.mul_assoc]
  have hB (v : L → O) : B *ᵥ v = b * Av *ᵥ (b' * v) := by
    have h_diagonal (d w : L → O) : diagonal d *ᵥ w = d * w := funext (mulVec_diagonal d w)
    simp only [B, ← mulVec_mulVec, h_diagonal]
  calc (pairingMap u b Q' * nearInverse u Av b' R') i j
      = ∑ x : H × Ed, (fun l : L ↦ Q' (x, l) i) ⬝ᵥ (B *ᵥ fun l : L ↦ R' j (x, l)) := by
        -- The matrix `1 ⊗ₖ B` is block diagonal over `H × Ed`.
        rw [h_product]
        simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := H × Ed), Matrix.one_apply, dotProduct, mulVec]
    _ = _ := by simp only [hB]

end Edgewise

/-- The edges of a Hecke operator in coordinates. The situation in mind is this: `p` is a
uniformizer of `W`, and a group `Γ` acts freely, with finitely many orbits, on pairs of a
`W`-lattice of rank `k` and a free `O`-module with a basis indexed by `H`. The points of `X` are
representatives of the orbits, each with a basis of its lattice and of its module, and
`e = (x, b)` is the edge `b` into `x`. The origin of `e` is `δ` times the representative
`origin e` for one `δ ∈ Γ`. In the chosen bases
`δ⁻¹ = originBasisChange e * diag(p⁻¹, …, p⁻¹, 1, …, 1) * terminusBasisChange b`, with `r` entries
`p⁻¹`. Only coordinates are recorded: `p`, `Γ` and `δ` are no part of the structure. -/
structure EdgeCoordinates (W O : Type) [CommRing W] [IsLocalRing W] [CommRing O] (k r : ℕ)
    (X H : Type*) [Fintype H] [DecidableEq H] where
  /-- The representative of the origin of an edge. -/
  origin : X × ParahoricCosets W k r → X
  /-- The matrix whose columns are a basis of the lattice of `origin e` adapted to `δ⁻¹ e`. -/
  originBasisChange : X × ParahoricCosets W k r → GL (Fin k) W
  /-- The change of basis at the terminus of an edge. -/
  terminusBasisChange : ParahoricCosets W k r → GL (Fin k) W
  /-- The matrix of `δ` from the module at `origin e` to the module at `x`. -/
  transition : X × ParahoricCosets W k r → GL H O
  /-- The inverse of `terminusBasisChange b` represents the coset `b`. -/
  mk_terminusBasisChange_inv : ∀ b : ParahoricCosets W k r,
    QuotientGroup.mk (terminusBasisChange b)⁻¹ = b
  /-- An edge is determined by its origin and the coset of its transposed change of basis there;
  this is where the action of `Γ` has to be free. -/
  eq_of_origin_eq : ∀ e e' : X × ParahoricCosets W k r, origin e = origin e' →
    transposeGL (originBasisChange e) * (transposeGL (originBasisChange e'))⁻¹ ∈ parahoric W
      (twoBlock k r) →
      e = e'

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

/-! ### The standing assumptions and the sizes that follow -/

section Sizes

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The size conditions in the theorem on elementary divisors, for the rank `k`, the degree `n`,
the size `r` of the first block and the proportion `θ` of exceptional elementary divisors. -/
structure IsLargeDegree (k n r : ℕ) (θ : ℝ) : Prop where
  /-- The first block is not empty. -/
  block_pos : 0 < r
  /-- The first block is at most half of the rank. -/
  two_mul_block_le : 2 * r ≤ k
  /-- The proportion `θ` is positive. -/
  proportion_pos : 0 < θ
  /-- The proportion `θ` is at most `1`. -/
  proportion_le_one : θ ≤ 1
  /-- The residue field is large against the degree. -/
  degree_pow_le : n ^ 4 ≤ T.q
  /-- The degree is large against `N k log q / θ` and `P ^ r`. -/
  le_degree : (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) ≤ n

/-- Half of the letters are even. -/
lemma card_isEven_add_self : #{s : ZMod N | T.isEven s} + #{s : ZMod N | T.isEven s} = N := by
  have h_shift : #({s | T.isEven s} : Finset (ZMod N))ᶜ = #{s | T.isEven s} :=
    card_equiv (.addRight 1) (by simp [T.isEven_succ])
  simpa only [h_shift, ZMod.card] using card_add_card_compl {s | T.isEven s}

include T in
/-- The number of letters is positive and even, hence at least `2`. -/
lemma two_le_card_letters : 2 ≤ N :=
  Nat.le_of_dvd (NeZero.pos N) (even_iff_two_dvd.1 ⟨_, T.card_isEven_add_self.symm⟩)

/-- The precision `c = 5 N c₀`, with `c₀ = T.multinomialExponent k`, of the congruences modulo
`w ^ c` that are imposed on the value of a function at an edge. -/
def congruencePrecision (k : ℕ) : ℕ := 5 * (N * T.multinomialExponent k)

/-- For rank `k ≥ 2` one has `N c₀ ≥ 2`, where `N` is the number of letters and
`c₀ = T.multinomialExponent k = k ^ 2 * (frobExp * N)` with `P = p ^ frobExp`. -/
lemma two_le_mul_multinomialExponent (hk : 2 ≤ k) : 2 ≤ N * T.multinomialExponent k := by
  have h_frobExp : 0 < T.frobExp := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using T.five_le_P
  have hN : 0 < N := NeZero.pos N
  calc 2 ≤ k ^ 2 := hk.trans (Nat.le_self_pow two_ne_zero k)
    _ ≤ k ^ 2 * (T.frobExp * N) := Nat.le_mul_of_pos_right _ (Nat.mul_pos h_frobExp hN)
    _ ≤ N * T.multinomialExponent k := Nat.le_mul_of_pos_left _ hN

omit [NeZero N] in
/-- Let `T` be a Frobenius cycle with `N` letters and prime `p = T.p`, and let
`q = T.q = p ^ (T.frobExp * N)` be the size of the residue field of `W`. Then the number
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` is at most `3 / 2 * k ^ 2 * log q`, because
`log p ≥ log 2 ≥ 2 / 3`. -/
lemma multinomialExponent_le_mul_log (k : ℕ) :
    (T.multinomialExponent k : ℝ) ≤ 3 / 2 * k ^ 2 * Real.log T.q := by
  have h_p : Real.log 2 ≤ Real.log T.p := Real.log_le_log two_pos (by exact_mod_cast T.prime.two_le)
  have h_eq : Real.log T.q = T.frobExp * N * Real.log T.p := by
    rw [FrobeniusCycle.q, FrobeniusCycle.P, ← pow_mul, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have h_log : (T.frobExp * N : ℝ) ≤ 3 / 2 * Real.log T.q := by
    nlinarith [Real.log_two_gt_d9, show (0 : ℝ) ≤ T.frobExp * N by positivity]
  calc (T.multinomialExponent k : ℝ) = k ^ 2 * (T.frobExp * N) := by simp [multinomialExponent]
    _ ≤ k ^ 2 * (3 / 2 * Real.log T.q) := by gcongr
    _ = 3 / 2 * k ^ 2 * Real.log T.q := by ring

omit [NeZero N] in
lemma congruencePrecision_le_mul_log (k : ℕ) :
    (T.congruencePrecision k : ℝ) ≤ 15 / 2 * k ^ 2 * N * Real.log T.q := by
  grw [congruencePrecision, Nat.cast_mul, Nat.cast_mul, T.multinomialExponent_le_mul_log k]
  exact le_of_eq (by ring)

namespace IsLargeDegree

variable {T : FrobeniusCycle N W O} {r : ℕ} {θ : ℝ}

omit [NeZero N] in
/-- Large degree (`New.FrobeniusCycle.IsLargeDegree`) forces the rank `k ≥ 2 r` to be at least
`2`. -/
lemma two_le_rank (h_large : T.IsLargeDegree k n r θ) : 2 ≤ k := by
  linarith [h_large.block_pos, h_large.two_mul_block_le]

lemma four_le_mul (h_large : T.IsLargeDegree k n r θ) : 4 ≤ N * k :=
  Nat.mul_le_mul T.two_le_card_letters h_large.two_le_rank

omit [NeZero N] in
/-- Dividing `N k log q` by the proportion `θ ∈ (0, 1]` of exceptional elementary divisors does not
make it smaller; here `q = P ^ N` is the size of the residue field. -/
lemma mul_log_le_div (h_large : T.IsLargeDegree k n r θ) :
    N * k * Real.log T.q ≤ N * k * Real.log T.q / θ :=
  le_div_self (by positivity) h_large.proportion_pos h_large.proportion_le_one

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `(N k) ^ 5 ≤ n`, because `log q ≥ 1`. -/
lemma mul_pow_le_degree (h_large : T.IsLargeDegree k n r θ) : (N * k) ^ 5 ≤ n := by
  have h_log : 1 ≤ Real.log T.q := by
    have h_five : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have hθ : 0 < θ := h_large.proportion_pos
  have h_base : (N * k : ℝ) ≤ N * k * Real.log T.q / θ :=
    (le_mul_of_one_le_right (by positivity) h_log).trans h_large.mul_log_le_div
  rify
  calc ((N : ℝ) * k) ^ 5 ≤ (N * k * Real.log T.q / θ) ^ 5 := by gcongr
    _ ≤ (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ T.one_lt_P.le)
    _ ≤ n := h_large.le_degree

/-- Under the size conditions `h_large`, `27 ≤ log T.q`: from `T.q ≥ n ^ 4` and
`n ≥ (N k) ^ 5 ≥ 4 ^ 5` follows `log T.q ≥ 40 log 2 ≥ 27`. -/
lemma twenty_seven_le_log_q (h_large : T.IsLargeDegree k n r θ) : 27 ≤ Real.log T.q := by
  have h_two : 2 ^ 40 ≤ T.q :=
    calc 2 ^ 40 = (4 ^ 5) ^ 4 := by norm_num
      _ ≤ ((N * k) ^ 5) ^ 4 := by grw [← h_large.four_le_mul]
      _ ≤ T.q := (Nat.pow_le_pow_left h_large.mul_pow_le_degree 4).trans h_large.degree_pow_le
  calc (27 : ℝ) ≤ 40 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log (2 ^ 40) := by simp
    _ ≤ Real.log T.q := Real.log_le_log (by positivity) (mod_cast h_two)

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. For `2 ℓ = N` one has `N k (ℓ + 2) n + n + k < P ^ ℓ`, because
`P ^ ℓ = √q ≥ n ^ 2` and `n ≥ (N k) ^ 2 + 2`. -/
lemma mul_degree_add_lt_P_pow (h_large : T.IsLargeDegree k n r θ) {ℓ : ℕ} (hℓ : ℓ + ℓ = N) :
    N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ := by
  have hN : 2 ≤ N := T.two_le_card_letters
  have hk : 2 ≤ k := h_large.two_le_rank
  have h_sqrt : n ^ 2 ≤ T.P ^ ℓ := by
    rw [← Nat.pow_le_pow_iff_left two_ne_zero, ← pow_mul, ← pow_mul, mul_two ℓ, hℓ]
    exact h_large.degree_pow_le
  have hℓ_le : ℓ + 2 ≤ N * k := by nlinarith
  have h_sq : (N * k) ^ 2 + 2 ≤ n :=
    calc (N * k) ^ 2 + 2 ≤ (N * k) ^ 2 * 4 ^ 3 := by nlinarith
      _ ≤ (N * k) ^ 2 * (N * k) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_large.four_le_mul 3)
      _ = (N * k) ^ 5 := by ring
      _ ≤ n := h_large.mul_pow_le_degree
  have hk_lt : k < n := by nlinarith
  calc N * k * (ℓ + 2) * n + n + k ≤ N * k * (N * k) * n + n + k := by gcongr
    _ < ((N * k) ^ 2 + 2) * n := by linarith
    _ ≤ n ^ 2 := by grw [h_sq, sq n]
    _ ≤ T.P ^ ℓ := h_sqrt

/-- A large degree `n` is greater than `1`, because `n ≥ (N k) ^ 5`. -/
lemma one_lt_degree (h_large : T.IsLargeDegree k n r θ) : 1 < n :=
  h_large.mul_pow_le_degree.trans_lt' (one_lt_pow₀ (by linarith [h_large.four_le_mul]) (by simp))

/-- A large degree `n` is less than the size `q` of the residue field, because `n ^ 4 ≤ q`. -/
lemma degree_lt_q (h_large : T.IsLargeDegree k n r θ) : n < T.q :=
  (lt_self_pow₀ h_large.one_lt_degree (by norm_num)).trans_le h_large.degree_pow_le

omit [NeZero N] in
/-- Under the size conditions `h_large`, `(N k log T.q) ^ 5 T.P ^ (3 r) ≤ θ n`: clear the
denominator in the degree condition `(N k log T.q / θ) ^ 5 T.P ^ (3 r) ≤ n` and use `θ ^ 5 ≤ θ`. -/
lemma mul_log_pow_mul_le (h_large : T.IsLargeDegree k n r θ) :
    (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r) ≤ θ * n := by
  have hθ : 0 < θ := h_large.proportion_pos
  calc (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r)
      = θ ^ 5 * ((N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r)) := by field_simp
    _ ≤ θ ^ 5 * n := by grw [h_large.le_degree]
    _ ≤ θ * n := by grw [pow_le_of_le_one hθ.le h_large.proportion_le_one (by norm_num)]

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `c₀ P ^ (2 r) ≤ n`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` for the prime `p = T.p` of which `P` is a power. -/
lemma multinomialExponent_mul_le_degree (h_large : T.IsLargeDegree k n r θ) :
    (T.multinomialExponent k : ℝ) * T.P ^ (2 * r) ≤ n := by
  set L : ℝ := Real.log T.q
  have hL : 27 ≤ L := h_large.twenty_seven_le_log_q
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_card_letters
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h_large.two_le_rank
  have hP : (1 : ℝ) ≤ T.P := T.one_lt_P.le
  have hNL : 2 ≤ N * L := by nlinarith
  have h_one_le : 1 ≤ N * k * L := by nlinarith
  have h_const : (3 / 2 : ℝ) ≤ N * (N * L) := by nlinarith
  calc (T.multinomialExponent k : ℝ) * T.P ^ (2 * r)
      ≤ 3 / 2 * k ^ 2 * L * T.P ^ (2 * r) := by grw [T.multinomialExponent_le_mul_log k]
    _ ≤ N * (N * L) * k ^ 2 * L * T.P ^ (2 * r) := by gcongr
    _ = (N * k * L) ^ 2 * T.P ^ (2 * r) := by ring
    _ ≤ (N * k * L) ^ 5 * T.P ^ (3 * r) := by gcongr <;> norm_num
    _ ≤ θ * n := h_large.mul_log_pow_mul_le
    _ ≤ n := mul_le_of_le_one_left n.cast_nonneg h_large.proportion_le_one

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `N c₀ ≤ c_div`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` with `p = T.p`, and `c_div = T.divisorConstant k n
r = N n (1 / P ^ (2 r) + r ^ 2 / (k P))`. -/
lemma mul_multinomialExponent_le_divisorConstant (h_large : T.IsLargeDegree k n r θ) :
    (N * T.multinomialExponent k : ℝ) ≤ T.divisorConstant k n r := by
  have hP : (1 : ℝ) ≤ T.P := T.one_lt_P.le
  have h_div : (T.multinomialExponent k : ℝ) ≤ n / (T.P : ℝ) ^ (2 * r) :=
    (le_div_iff₀ (by positivity)).2 h_large.multinomialExponent_mul_le_degree
  calc (N * T.multinomialExponent k : ℝ) ≤ N * (n / (T.P : ℝ) ^ (2 * r)) := by gcongr
    _ = N * n * (1 / (T.P : ℝ) ^ (2 * r)) := by ring
    _ ≤ N * n * (1 / (T.P : ℝ) ^ (2 * r) + r ^ 2 / (k * T.P)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = T.divisorConstant k n r := by rw [divisorConstant]

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `8 N k c* P ^ (2 r) ≤ θ n`, where
`c* = defectThreshold k c = 3 k c` for the precision
`c = T.congruencePrecision k = 5 N k ^ 2 log_p q`, `p = T.p`. -/
lemma mul_defectThreshold_le_mul_degree (h_large : T.IsLargeDegree k n r θ) :
    8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) ≤ θ * n := by
  -- With `u = N k log q ≥ 27 N k` the left side is at most `180 N k ^ 3 u P ^ (2 r)`.
  set L : ℝ := Real.log T.q
  set u : ℝ := N * k * L
  have hL : 27 ≤ L := h_large.twenty_seven_le_log_q
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_card_letters
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h_large.two_le_rank
  have hu : 27 * (N * k) ≤ u :=
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hL (by positivity))
  have hc : (T.congruencePrecision k : ℝ) ≤ 15 / 2 * (k * u) :=
    (T.congruencePrecision_le_mul_log k).trans_eq (by ring)
  have h_const : (180 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k := by
    nlinarith [pow_le_pow_left₀ zero_le_two hN 3]
  have h_power : (180 * N * k ^ 3 : ℝ) ≤ u ^ 4 :=
    calc (180 * N * k ^ 3 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k * N * k ^ 3 := by gcongr
      _ = (27 * (N * k)) ^ 4 := by ring
      _ ≤ u ^ 4 := by gcongr
  calc (8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) : ℝ)
      = 24 * N * k ^ 2 * T.congruencePrecision k * T.P ^ (2 * r) := by
        simp only [defectThreshold, Nat.cast_mul, Nat.cast_ofNat]
        ring
    _ ≤ 24 * N * k ^ 2 * (15 / 2 * (k * u)) * T.P ^ (2 * r) := by gcongr
    _ = 180 * N * k ^ 3 * u * T.P ^ (2 * r) := by ring
    _ ≤ u ^ 4 * u * T.P ^ (3 * r) := by
        gcongr
        exacts [T.one_lt_P.le, by norm_num]
    _ = u ^ 5 * T.P ^ (3 * r) := by ring
    _ ≤ θ * n := h_large.mul_log_pow_mul_le

end IsLargeDegree

end Sizes

/-! ### Conditions on an edge -/

/-- Conditions modulo `w ^ c` on the value of a function at an edge. Vectors are coefficients in the
normalized monomials, and `(h, h') ↦ h' ⬝ᵥ (b * h)` is the pairing with the dual edge. The module
`C` consists of the values that satisfy the conditions, `Av` is the averaging map, and `S` contains
the reductions of the vectors `h` with `w ^ (c - 1) • h ∈ C`. -/
structure IsEdgeCondition {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] (T : FrobeniusCycle N W O) (r c : ℕ) (θ : ℝ)
    (b : Exponents N k n → O)
    (C : Submodule O (Exponents N k n → O))
    (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
    (Av : Matrix (Exponents N k n) (Exponents N k n) O) : Prop where
  /-- The conditions hold for the forms in the halfway lattices of all edges from the origin. -/
  allEdgesForms_le : T.allEdgesForms k n r ≤ C
  /-- The conditions are congruences modulo `w ^ c`: multiples of `w ^ c` satisfy them. -/
  pow_smul_mem : ∀ h : Exponents N k n → O, T.sqrtPrime ^ c • h ∈ C
  /-- The values of `Av` satisfy the conditions. -/
  average_mem : ∀ h : Exponents N k n → O, Av *ᵥ h ∈ C
  /-- Against the forms in the halfway lattices of all edges from the origin of the dual edge, `Av`
  is multiplication by `p ^ (N c₀)` modulo `w ^ c`, with `c₀ = T.multinomialExponent k`. -/
  pow_dvd_pairing_average : ∀ h : Exponents N k n → O, ∀ h' ∈ T.allEdgesForms k n r,
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) - (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ
      (b * h)
  /-- If `w ^ (c - 1) • h` satisfies the conditions, then `h` reduces into `S`. -/
  residue_mem : ∀ h : Exponents N k n → O,
    T.sqrtPrime ^ (c - 1) • h ∈ C → (fun β : Exponents N k n ↦ residue O (h β)) ∈ S
  /-- The number of edges into a lattice times `dim S` is at most `1 + θ` times the number of
  monomials. -/
  index_mul_finrank_le : ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S : ℝ) ≤
    (1 + θ) * Fintype.card (Exponents N k n)

omit [ValuationRing O] in
/-- The module `T.translatesIn n τ J B` consists of the vectors whose translates by the Levi
subgroup of `τ` have their coefficients at `B` in the ideal `J`. Let `0 < c`. If
`T.sqrtPrime ^ (c - 1) • h` lies in this module for the ideal `(T.sqrtPrime ^ c)`, then `h` lies in
it for every ideal `J` that contains `T.sqrtPrime`. -/
lemma mem_translatesIn_of_pow_smul_mem {τ : Fin k → ℕ} {B : Set (Exponents N k n)} {c : ℕ}
    (hc : 0 < c) {J : Ideal O} (hw : T.sqrtPrime ∈ J) {h : Exponents N k n → O}
    (h_mem : T.sqrtPrime ^ (c - 1) • h ∈ T.translatesIn n τ (span {T.sqrtPrime ^ c}) B) :
    h ∈ T.translatesIn n τ J B := by
  intro g hg β hβ
  have h_dvd : T.sqrtPrime ^ (c - 1) * T.sqrtPrime ∣ T.sqrtPrime ^ (c - 1) * (T.letterRep n g *ᵥ h)
    β := by
    simpa [pow_sub_one_mul hc.ne', mulVec_smul] using Ideal.mem_span_singleton.1 (h_mem g hg β hβ)
  exact mem_of_dvd J ((mul_dvd_mul_iff_left (pow_ne_zero _ T.sqrtPrime_ne_zero)).1 h_dvd) hw

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in
/-- If the prime `T.p` is not a unit of the local ring `O`, then its square root `T.sqrtPrime` (with
`T.sqrtPrime ^ 2 = T.p`) lies in the maximal ideal `maximalIdeal O`. -/
lemma sqrtPrime_mem_maximalIdeal [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    T.sqrtPrime ∈ maximalIdeal O :=
  fun hw ↦ hp (by simpa only [T.sqrtPrime_sq] using hw.pow 2)

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in
/-- If `p` is not a unit of `O`, then the residue field of `O` has characteristic `p`, the prime of
the reduced Frobenius cycle. -/
lemma charP_residueField [IsLocalRing O] (hp : ¬IsUnit (T.p : O)) :
    CharP (ResidueField O) (T.map (residue O)).p := by
  refine (CharP.charP_iff_prime_eq_zero T.prime).2 ?_
  simpa only [map_natCast] using (residue_eq_zero_iff (T.p : O)).2 hp

/-- Let `W` be a local ring, `O` a valuation domain of characteristic zero and `T` a Frobenius cycle
with `N` letters (ring maps `W → O`). Its prime `p = T.p = w ^ 2`, `w = T.sqrtPrime`, is not a unit
of `O`, and the residue field of `W` has `q = P ^ N` elements for the power `P = T.P` of `p`. Forms
have `k` variables and degree `n` in each letter and are given by their coefficients, and
`g ∈ GL_k(W)` acts on them by the matrix `ρ(g) = T.letterRep n g`. Let `0 < r ≤ k / 2`, `0 < θ ≤ 1`,
`n ^ 4 ≤ q` and `(N k log q / θ) ^ 5 P ^ (3 r) ≤ n` (`h_large`). Let `b` be weights such that `ρ(g)`
and `ρ(gᵀ)` are adjoint for `(h, h') ↦ h' ⬝ᵥ (b * h)`, with `b * b' = p ^ (N c₀)` for
`c₀ = T.multinomialExponent k` (`hb`). Put `c = T.congruencePrecision k = 5 N c₀`, and let
`M = T.allEdgesForms k n r` be the module of forms that lie in the halfway lattices of all edges
from a lattice. Then there are
* a module `C` of forms that contains `M` and the multiples of `w ^ c`,
* a matrix `Av` with values in `C` that, paired against `M`, is multiplication by `p ^ (N c₀)`
  modulo `w ^ c`,
* a space `S` over the residue field of `O` that contains the reductions of the `h` with
  `w ^ (c - 1) • h ∈ C`, such that `dim S` times the index in `GL_k(W)` of the parahoric subgroup
  with blocks `r` and `k - r` is at most `1 + θ` times the number of monomials. -/
theorem exists_isEdgeCondition (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') :
    ∃ (C : Submodule O (Exponents N k n → O))
      (S : Submodule (ResidueField O) (Exponents N k n → ResidueField O))
      (Av : Matrix (Exponents N k n) (Exponents N k n) O),
      T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av := by
  -- `C` and `S` are the defect conditions over `O` modulo `w ^ c` and over the residue field;
  -- `Av` is the averaging map, and `dim S` is bounded by counting monomials of small defect.
  set c : ℕ := T.congruencePrecision k
  have hr_pos : 0 < r := h_large.block_pos
  have h_two : 2 ≤ N * T.multinomialExponent k :=
    T.two_le_mul_multinomialExponent h_large.two_le_rank
  have hc : 0 < c := Nat.mul_pos (by norm_num) (zero_lt_two.trans_le h_two)
  lift r to Fin k using by linarith [h_large.two_mul_block_le]
  obtain ⟨a, ha⟩ : ∃ a : Fin k, a + 1 = r.val := ⟨⟨r - 1, by lia⟩, by lia⟩
  have h_char : CharP (ResidueField O) (T.map (residue O)).p := T.charP_residueField hp
  let C : Submodule O (Exponents N k n → O) :=
    T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c)
  let S : Submodule (ResidueField O) (Exponents N k n → ResidueField O) :=
    (T.map (residue O)).defectConditions n a r ⊥ (3 * defectThreshold k c)
  obtain ⟨Av, h_mem : ∀ h : Exponents N k n → O, Av *ᵥ h ∈ C, h_pairing⟩ :=
    T.exists_average_mem_defectConditions_and_dvd_sub hp ha T.card_isEven_add_self
      (h_large.mul_degree_add_lt_P_pow T.card_isEven_add_self) hb c
  have h_index : ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S : ℝ) ≤
      (1 + θ) * Fintype.card (Exponents N k n) := by
    have h_rank : 2 * (k + 1) ≤ defectThreshold k c :=
      (by lia : 2 * (k + 1) ≤ 3 * k).trans (Nat.le_mul_of_pos_right _ hc)
    simpa only [Fintype.card_fun, ZMod.card, Nat.cast_pow] using
      (T.map (residue O)).index_mul_finrank_defectConditions_le ha h_large.one_lt_degree.le h_rank
        h_large.proportion_le_one h_large.mul_defectThreshold_le_mul_degree
  exact ⟨C, S, Av,
    { allEdgesForms_le := T.allEdgesForms_le_defectConditions ha.le c
      pow_smul_mem := fun h g _ β _ ↦ by simp [mulVec_smul, Ideal.mem_span_singleton]
      average_mem := h_mem
      pow_dvd_pairing_average := h_pairing
      residue_mem := fun h h_cond ↦ T.residue_mem_translatesIn
        (T.mem_translatesIn_of_pow_smul_mem hc (T.sqrtPrime_mem_maximalIdeal hp) h_cond)
      index_mul_finrank_le := h_index }⟩

/-! ### The operator and its factorization -/

section Operator

variable {r : ℕ} {X H I : Type*} [Fintype (ParahoricCosets W k r)] [Fintype H] [DecidableEq H]
  [Fintype I]

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The diagonal matrix that multiplies the coefficient of a monomial by `p ^ depth`. -/
abbrev depthPower (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ (T.p : O) ^ T.depth k n r β

/-- The edge Hecke operator on functions `F : X → O ^ I`, in coordinates. Here `J` identifies `I`
with (exponents) × `H`, and the values of `F` are coefficients in the basis `(n! ^ N / β!) z ^ β`,
in which the substitution `h ↦ h ∘ g` has the matrix `ρ(g)ᵀ`, `ρ = T.letterRep n`. The value at `x`
is the sum over the edges `e = (x, b)` into `x` of the matrix `(ρ(originBasisChange e) p ^ depth
ρ(terminusBasisChange b))ᵀ ⊗ transition e` applied to `F (origin e)`. In terms of forms this is
`p ^ (N n / 2)` times the sum of the values at the origins of the edges, each carried to `x` by the
element `δ` of its edge. -/
def edgeHeckeOperator (n : ℕ) (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) :
    End O (X → I → O) :=
  LinearMap.pi fun x : X ↦ ∑ b : ParahoricCosets W k r,
    (((T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
        T.letterRep n (𝓔.terminusBasisChange b))ᵀ ⊗ₖ
      (𝓔.transition (x, b)).val).submatrix J J).mulVecLin ∘ₗ LinearMap.proj (𝓔.origin (x, b))

/-- The edge Hecke operator entry by entry: at `x`, `i` it is the sum over `b`, `j` of
`𝓔.transition (x, b)` at `(J i).2`, `(J j).2`, times the `((J j).1, (J i).1)` entry of the matrix
product, times `F (𝓔.origin (x, b)) j`. -/
lemma edgeHeckeOperator_apply (n : ℕ) (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) (F : X → I → O) :
    T.edgeHeckeOperator n J 𝓔 F = fun (x : X) (i : I) ↦ ∑ b : ParahoricCosets W k r, ∑ j : I,
      𝓔.transition (x, b) (J i).2 (J j).2 *
        (T.letterRep n (𝓔.originBasisChange (x, b)) * T.depthPower k n r *
          T.letterRep n (𝓔.terminusBasisChange b)) (J j).1 (J i).1 * F (𝓔.origin (x, b)) j := by
  ext x i
  -- `-transpose_mul` keeps the product of the three matrices under one transpose.
  simp [edgeHeckeOperator, mul_comm (𝓔.transition _ _ _), -transpose_mul, mulVec, dotProduct]

variable {T} in
omit [Fintype (ParahoricCosets W k r)] in
/-- Let `T` be a Frobenius cycle with `N` letters (ring maps `W → O`) and prime `p = w ^ 2`,
`w = T.sqrtPrime`. Let `ρ = T.letterRep n` be the representation of `GL_k(W)` on the forms with `k`
variables and degree `n` in each letter, and let `ρ(g)` and `ρ(gᵀ)` be adjoint for the pairing with
weights `b` (`hb`). Let `D = T.depthScaling k n r` be diagonal with entries `w ^ depth β`, where
`depth β` is the degree of the monomial `β` in the deep variables: those after the first `r` in an
even letter, and the first `r` in an odd letter. So `D ^ 2 = T.depthPower k n r` has entries
`p ^ depth β`. Then `(D ρ(γ))ᵀ diag(b) D ρ(gᵀ) = (ρ(g) D ^ 2 ρ(γ))ᵀ diag(b)`. -/
lemma IsEdgePairing.transpose_mul_diagonal_mul {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (g γ : GL (Fin k) W) :
    (T.depthScaling k n r * T.letterRep n γ)ᵀ * diagonal b *
        (T.depthScaling k n r * T.letterRep n (transposeGL g)) =
      (T.letterRep n g * T.depthPower k n r * T.letterRep n γ)ᵀ * diagonal b := by
  set D : Matrix (Exponents N k n) (Exponents N k n) O := T.depthScaling k n r
  have h_adjoint : diagonal b * T.letterRep n (transposeGL g) =
      (T.letterRep n g)ᵀ * diagonal b := by
    ext β α
    rw [diagonal_mul, mul_diagonal, transpose_apply, hb.adjoint, mul_comm]
  have h_square : D * diagonal b * D = T.depthPower k n r * diagonal b := by
    simp [D, depthScaling, ← T.sqrtPrime_sq, ← pow_mul, two_mul, pow_add, mul_right_comm]
  calc (D * T.letterRep n γ)ᵀ * diagonal b * (D * T.letterRep n (transposeGL g))
      = (T.letterRep n γ)ᵀ * (D * diagonal b * D) * T.letterRep n (transposeGL g) := by
        simp only [D, depthScaling, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = (T.letterRep n g * T.depthPower k n r * T.letterRep n γ)ᵀ * diagonal b := by
        simp only [h_square, h_adjoint, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

variable {T} in
/-- Let `T` be a Frobenius cycle with `N` letters, and let forms have `k` variables and degree `n`
in each letter. The points of `X` represent lattices of rank `k`, each with a free `O`-module with
basis indexed by `H`. An edge is a pair `e = (x, q)` of its terminus `x ∈ X` and a coset `q` of the
parahoric subgroup of `GL_k(W)` with blocks `r` and `k - r`. The coordinates `𝓔` give the origin of
`e`, bases adapted to `e` at both ends, and the matrix `𝓔.transition e` on `O ^ H`. The bijection
`J` splits the index set `I` into exponents and `H`, and `regroup J` reads a vector indexed by
`(H × X) × exponents` as a function `X → I → O`. The operator sums, over the edges into `x`, the
values at their origins carried to `x`. Let `b` be the weights of a pairing of forms for which `g`
and `gᵀ` act adjointly (`hb`). On vectors multiplied by `b` the operator is the restriction to
edges, which gives an edge the value at its origin in the adapted basis (`T.edgeRestriction`),
followed by the pairing with the functions restricted to the dual edges from their origins, which
are dual to the termini of the edges. -/
lemma IsEdgePairing.edgeHeckeOperator_regroup [Fintype X] [DecidableEq X]
    [DecidableEq (ParahoricCosets W k r)] {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (F : (H × X) × Exponents N k n → O) :
    T.edgeHeckeOperator n J 𝓔 (regroup J fun y : (H × X) × Exponents N k n ↦ b y.2 * F y) =
      regroup J
        ((pairingMap 𝓔.transition b (T.edgeRestriction n r (Prod.map id Prod.fst)
            (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd)) *
          T.edgeRestriction n r (Prod.map id 𝓔.origin)
            fun e : H × X × ParahoricCosets W k r ↦
              transposeGL (𝓔.originBasisChange e.2)) *ᵥ F) := by
  -- At `(x, i)` both sides are sums over the edges `(x, q)` into `x`, and they agree term by term
  -- because `ρ(g)` and `ρ(gᵀ)` are adjoint for the pairing.
  ext x i
  let ψ : (H × X × ParahoricCosets W k r) × Exponents N k n → O :=
    T.edgeRestriction n r (Prod.map id 𝓔.origin)
      (fun e : H × X × ParahoricCosets W k r ↦ transposeGL (𝓔.originBasisChange e.2)) *ᵥ F
  let φ : (H × X × ParahoricCosets W k r) × Exponents N k n → O :=
    edgewise (fun e : X × ParahoricCosets W k r ↦ (𝓔.transition e).val) (diagonal b) *ᵥ ψ
  let A (q : ParahoricCosets W k r) : Matrix (Exponents N k n) (Exponents N k n) O :=
    T.letterRep n (𝓔.originBasisChange (x, q)) * T.depthPower k n r *
      T.letterRep n (𝓔.terminusBasisChange q)
  have hψ_value (h : H) (q : ParahoricCosets W k r) :
      (fun β : Exponents N k n ↦ ψ ((h, x, q), β)) =
        (T.depthScaling k n r * T.letterRep n (transposeGL (𝓔.originBasisChange (x, q)))) *ᵥ
          fun α : Exponents N k n ↦ F ((h, 𝓔.origin (x, q)), α) := by
    simp only [ψ, edgeRestriction_mulVec_apply, mulVec_mulVec, Prod.map_apply, id_eq]
  have h_term (h : H) (q : ParahoricCosets W k r) :
      (T.depthScaling k n r * T.letterRep n (𝓔.terminusBasisChange q))ᵀ *ᵥ
          (fun β : Exponents N k n ↦ φ ((h, x, q), β)) =
        ∑ h' : H, 𝓔.transition (x, q) h h' • ((A q)ᵀ * diagonal b) *ᵥ
          fun α : Exponents N k n ↦ F ((h', 𝓔.origin (x, q)), α) := by
    simp only [φ, A, edgewise_mulVec, hψ_value, mulVec_sum, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc _ (diagonal b), hb.transpose_mul_diagonal_mul]
  -- The edges whose dual has the origin `(h, x)` are the `(h, x, q)`.
  have h_edges (h : H) (f : H × X × ParahoricCosets W k r → O) :
      ∑ e : H × X × ParahoricCosets W k r with Prod.map id Prod.fst e = (h, x), f e =
        ∑ q : ParahoricCosets W k r, f (h, x, q) := by
    simp [sum_filter, Fintype.sum_prod_type, ite_and, sum_comm (γ := X)]
  calc T.edgeHeckeOperator n J 𝓔 (regroup J fun y ↦ b y.2 * F y) x i
      = ∑ q : ParahoricCosets W k r, ∑ h' : H, ∑ α : Exponents N k n,
          𝓔.transition (x, q) (J i).2 h' * A q α (J i).1 *
            (b α * F ((h', 𝓔.origin (x, q)), α)) := by
        rw [edgeHeckeOperator_apply]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← J.symm.sum_comp, Fintype.sum_prod_type_right]
        simp only [A, regroup_apply, Equiv.apply_symm_apply]
    _ = ∑ q : ParahoricCosets W k r,
          ((T.depthScaling k n r * T.letterRep n (𝓔.terminusBasisChange q))ᵀ *ᵥ
            fun β : Exponents N k n ↦ φ (((J i).2, x, q), β)) (J i).1 := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [h_term]
        simp [mulVec, dotProduct, mul_sum, mul_assoc]
    _ = ((T.edgeRestriction n r (Prod.map id Prod.fst)
          (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd))ᵀ *ᵥ φ) (((J i).2, x), (J i).1) := by
        simp only [transpose_edgeRestriction_mulVec, h_edges, Function.comp_apply]
    _ = _ := by simp only [regroup_apply, pairingMap, ← mulVec_mulVec, φ, ψ]

end Operator

/-! ### The proof of the theorem -/

omit [IsDomain O] [ValuationRing O] [CharZero O] [NeZero N] in
/-- The constant `T.divisorConstant k n r = N n (1 / P ^ (2 r) + r ^ 2 / (k P))` is nonnegative. -/
lemma divisorConstant_nonneg (k n r : ℕ) : 0 ≤ T.divisorConstant k n r := by
  rw [divisorConstant]
  positivity

variable {T} in
/-- Let `T` be a Frobenius cycle with `N` letters (ring maps `W → O`) whose prime `p = w ^ 2`,
`w = T.sqrtPrime`, is not a unit of `O`. Forms have `k` variables and degree `n` in each letter, and
their monomials are indexed by `Exponents N k n`. Let `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n` for `P = T.P` and `q = P ^ N` (`h_large`). The edge `e ∈ E` has
the origin `src e ∈ X` and the basis change `g e`, and every edge from every origin occurs: each
pair of a point of `X` and a coset of the parahoric subgroup of `GL_k(W)` with blocks `r` and
`k - r` is `(src e, (g e)⁻¹)` for some `e`. The functions on edges that depend only on the origin
(`T.originFunctions`) are the image of a matrix `Q` with a left inverse, so its columns are a basis,
and the inclusion `T.edgeRestriction` of the integral functions on origins is `Q * d`, where `det d`
divides `w ^ l` and `l` is at most `c_div = T.divisorConstant k n r` times the rank. -/
lemma IsLargeDegree.exists_basis_det_dvd {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
    (hp : ¬IsUnit (T.p : O)) {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r)) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      Q.mulVecLin.range = T.originFunctions n r src g ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ⌊T.divisorConstant k n r * Fintype.card
        (Exponents N k n)⌋₊) := by
  have h_char : CharP (ResidueField O) (T.map (residue O)).p := T.charP_residueField hp
  obtain ⟨x, hx : ∀ β : Exponents N k n, T.depth k n r β ≤ x⟩ := Finite.exists_le (T.depth k n r)
  obtain ⟨Q, R, d, hQ : ∀ φ : X × Exponents N k n → O, Q *ᵥ φ ∈ T.originFunctions n r src g,
      hR, hQd, hd : d.det ∣ T.sqrtPrime ^ (Fintype.card X * ∑ δ ∈ range x,
        finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)))⟩ :=
    T.exists_originFunctions_factorization_det_dvd h_surj hx
  have h_count :
      ∑ δ ∈ range x, finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)) ≤
        ⌊T.divisorConstant k n r * Fintype.card (Exponents N k n)⌋₊ :=
    Nat.le_floor <| by
      simpa only [Nat.cast_sum, Fintype.card_fun, ZMod.card, Nat.cast_pow, divisorConstant_map]
        using
        (T.map (residue O)).sum_finrank_deepForms_le n h_large.block_pos h_large.two_mul_block_le x
  have h_range : Q.mulVecLin.range = T.originFunctions n r src g :=
    le_antisymm (Set.range_subset_iff.2 hQ)
      fun ψ hψ ↦ ⟨R *ᵥ ψ, T.mulVec_mulVec_eq_self_of_mem_originFunctions hR hQd hψ⟩
  exact ⟨Q, R, d, h_range, hR, hQd, hd.trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ h_count))⟩

omit [IsDomain O] [ValuationRing O] [CharZero O] in
variable {T} in
/-- The sums over the edges nearly fill the target of `Add = pairingMap u b Q'`. Let `T` be a
Frobenius cycle with `N` letters and prime `p`, and `c₀ = T.multinomialExponent k`. Forms are given
by their coefficients, indexed by `Exponents N k n`, and the weights `b` pair forms, with
`b * b' = p ^ (N c₀)` (`hb`). Let `Ed` be the set of edges and `u e` an invertible matrix on `O ^ H`
for each edge `e`. The columns of `Q'`, indexed by `ι`, are functions from `H × Ed` to forms, and
`R'` is a left inverse of `Q'`. The map `nearInverse u 1 b' R'` applies `R'ᵀ` and then, at each
edge, `(u e)⁻¹` on `O ^ H` and multiplication by `b'` on forms. It is a right inverse of `Add` up to
the factor `p ^ (N c₀)`. -/
lemma IsEdgePairing.pairingMap_mul_nearInverse_one {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [DecidableEq ι] {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1) :
    pairingMap u b Q' * nearInverse u 1 b' R' =
      (T.p : O) ^ (N * T.multinomialExponent k) • (1 : Matrix ι ι O) := by
  ext i j
  set a : O := (T.p : O) ^ (N * T.multinomialExponent k)
  calc (pairingMap u b Q' * nearInverse u 1 b' R') i j
      = ∑ x : H × Ed, (fun β : Exponents N k n ↦ Q' (x, β) i) ⬝ᵥ
          (b * (b' * fun β : Exponents N k n ↦ R' j (x, β))) := by
        simp only [pairingMap_mul_nearInverse_apply, one_mulVec]
    _ = ∑ x : H × Ed, a * ∑ β : Exponents N k n, R' j (x, β) * Q' (x, β) i := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hb.pairing_mul_eq_pow_mul_dotProduct, dotProduct_comm, dotProduct]
    _ = a * (R' * Q') j i := by rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := H × Ed), mul_sum]
    _ = (a • (1 : Matrix ι ι O)) i j := by simp [hR', Matrix.one_apply, eq_comm]

/-- A near inverse. Let `T` be a Frobenius cycle with `N` letters and prime `p = w ^ 2`, `k` the
rank, `n` the degree and `c₀ = T.multinomialExponent k`. The weights `b` pair forms, with
`b * b' = p ^ (N c₀)` (`hb`). Let `M = T.allEdgesForms k n r` be the module of forms that lie in the
halfway lattices of all edges from a lattice, where `r` is the size of the first block of the
parahoric subgroup. Let `C, S, Av` be conditions on an edge of precision `c` (`hC`). Only one of
their properties is used, which involves neither `C`, `S` nor `θ`: the matrix `Av`, paired against
`M`, is multiplication by `p ^ (N c₀)` modulo `w ^ c`. Let `Ed` be the set of edges and `u e` an
invertible matrix on `O ^ H` for each edge `e`. Let the columns of `Q'`, indexed by `ι`, be
functions from `H × Ed` to forms with all values in `M` (`hQ'`), and let `R'` be a left inverse of
`Q'`.
The map `Add = pairingMap u b Q'` sends a function on edges to its pairings with these columns, by
`u e` on `O ^ H` and by `b` on forms. The map `Inv = nearInverse u Av b' R'` applies `R'ᵀ` and then,
at each edge, `(u e)⁻¹` on `O ^ H` and multiplication by `b'` followed by `Av` on forms. Then
`Add * Inv ≡ p ^ (2 N c₀)` modulo `w ^ c`, entry by entry. -/
lemma IsEdgeCondition.pow_dvd_mul_sub_smul_one {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W]
    [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] {T : FrobeniusCycle N W O}
    {H Ed ι : Type*} [Fintype H] [DecidableEq H]
    [Fintype Ed] [DecidableEq Ed] [Fintype ι] [DecidableEq ι] {r c : ℕ} {θ : ℝ}
    {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O} (hC : T.IsEdgeCondition r c θ b C S Av)
    (hb : T.IsEdgePairing b b') (u : Ed → GL H O) {Q' : Matrix ((H × Ed) × Exponents N k n) ι O}
    {R' : Matrix ι ((H × Ed) × Exponents N k n) O} (hR' : R' * Q' = 1)
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r)) (i j : ι) :
    T.sqrtPrime ^ c ∣ (pairingMap u b Q' * nearInverse u Av b' R' -
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) • (1 : Matrix ι ι O)) i j := by
  -- Write `p ^ (2 N c₀)` as `a = p ^ (N c₀)` times the product with `1` in place of `Av`. Both
  -- terms are sums over the edges; at each edge the congruence is that of `Av`.
  let a : O := (T.p : O) ^ (N * T.multinomialExponent k)
  let col (x : H × Ed) : Exponents N k n → O := fun β ↦ Q' (x, β) i
  let row (x : H × Ed) : Exponents N k n → O := b' * fun β ↦ R' j (x, β)
  have h_scalar : (T.p : O) ^ (2 * (N * T.multinomialExponent k)) • (1 : Matrix ι ι O) =
      a • (pairingMap u b Q' * nearInverse u 1 b' R') := by
    rw [hb.pairingMap_mul_nearInverse_one u hR', two_mul, pow_add, mul_smul]
  have h_entry : (pairingMap u b Q' * nearInverse u Av b' R' -
        a • (pairingMap u b Q' * nearInverse u 1 b' R')) i j =
      ∑ x : H × Ed, (col x ⬝ᵥ (b * Av *ᵥ row x) - a * col x ⬝ᵥ (b * row x)) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, pairingMap_mul_nearInverse_apply, one_mulVec,
      smul_eq_mul, mul_sum, sum_sub_distrib, col, row]
  have h_col : Q'.col i ∈ valuedIn (H × Ed) (T.allEdgesForms k n r) :=
    hQ' ⟨Pi.single i 1, by simp⟩
  rw [h_scalar, h_entry]
  exact dvd_sum fun x _ ↦ hC.pow_dvd_pairing_average (row x) (col x) (mem_valuedIn.1 h_col x)

end ValuationRing

/-- Few further generators for the image of a pairing matrix. Let `O` be a valuation domain of
characteristic zero and `T` a Frobenius cycle with `N` letters for `W` and `O`, whose prime
`p = w ^ 2`, `w = T.sqrtPrime`, is not a unit of `O`. Let `k ≥ 2` be the rank, `n` the degree and
`c₀ = T.multinomialExponent k`. A form is given by its coefficients, which are indexed by
`New.Exponents N k n`. The data are the following.
* The weights `b` pair forms by `(h, h') ↦ h' ⬝ᵥ (b * h)`, and `b * b' = p ^ (N c₀)` (`hb`).
* The module `C` of forms describes conditions modulo `w ^ c`, `c = 5 N c₀`, on the value of a
  function at an edge, and the averaging map `Av` has values in `C`. The space `S` over the residue
  field contains the reductions of the `h` with `w ^ (c - 1) • h ∈ C`, and `θ` bounds its dimension
  (`hC`, see `New.FrobeniusCycle.IsEdgeCondition`).
* A vector indexed by `(H × Ed) × exponents` is a function from `H × Ed` to forms, where `Ed` is
  the set of edges and `H` indexes a basis of the coefficient module. The columns of `Q` and `Q'`
  are such functions, indexed by `V × exponents` for a finite set `V` (the origins of the edges).
  Both matrices have left inverses, and their images have values in `T.allEdgesForms k n r`, the
  forms in the halfway lattices of all edges from a lattice.
* The number `|H × Ed|` is `|V|` times the index of the parahoric subgroup with blocks `r` and
  `k - r`.

The matrix `pairingMap u b Q' * Q` pairs the columns of `Q` with those of `Q'`, by `u e` on `O ^ H`
at the edge `e` and by `b` on forms. Then `p ^ (2 N c₀) O ^ (V × exponents)` lies in the span of its
image and of at most `θ |V × exponents|` further vectors. -/
lemma IsEdgeCondition.exists_finset_smul_top_le_range_sup_span {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    {T : FrobeniusCycle N W O} (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (hk : 2 ≤ k) {b b' : Exponents N k n → O} {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O}
    (hC : T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av) (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] (u : Ed → GL H O)
    {Q Q' : Matrix ((H × Ed) × Exponents N k n) (V × Exponents N k n) O}
    {R R' : Matrix (V × Exponents N k n) ((H × Ed) × Exponents N k n) O}
    (hR : R * Q = 1) (hR' : R' * Q' = 1)
    (hQ : Q.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (hQ' : Q'.mulVecLin.range ≤ valuedIn (H × Ed) (T.allEdgesForms k n r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) :
    ∃ s : Finset (V × Exponents N k n → O),
      (#s : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      (T.p : O) ^ (2 * (N * T.multinomialExponent k)) •
          (⊤ : Submodule O (V × Exponents N k n → O)) ≤
        (pairingMap u b Q' * Q).mulVecLin.range ⊔ span O (s : Set (V × Exponents N k n → O)) := by
  -- Apply `exists_finset_card_le_smul_top_le_sup_span` to the pairing map and its near inverse, and
  -- bound the number of generators by the dimension of `S`.
  let c : ℕ := T.congruencePrecision k
  let c₂ : ℕ := 2 * (N * T.multinomialExponent k)
  -- `O` need not be discrete, so the threshold is `w ^ (c - 1)`; it has to exceed `p ^ c₂`.
  have h_precision : (T.p : O) ^ c₂ * T.sqrtPrime ∣ T.sqrtPrime ^ (c - 1) := by
    have hc : 2 * c₂ + 1 ≤ c - 1 := by
      have h_two : 2 ≤ N * T.multinomialExponent k := T.two_le_mul_multinomialExponent hk
      grind [congruencePrecision]
    rw [← T.sqrtPrime_sq, ← pow_mul, ← pow_succ]
    exact pow_dvd_pow _ hc
  have h_near (i j : V × Exponents N k n) :
      T.sqrtPrime ^ (c - 1) ∣ (pairingMap u b Q' * nearInverse u Av b' R' - (T.p : O) ^ c₂ •
        (1 : Matrix (V × Exponents N k n) (V × Exponents N k n) O)) i j :=
    (pow_dvd_pow _ (Nat.sub_le c 1)).trans (hC.pow_dvd_mul_sub_smul_one hb u hR' hQ' i j)
  have hQ_cond : Q.mulVecLin.range ≤ valuedIn (H × Ed) C :=
    hQ.trans (iInf_mono fun _ ↦ Submodule.comap_mono hC.allEdgesForms_le)
  have hInv_cond : (nearInverse u Av b' R').mulVecLin.range ≤ valuedIn (H × Ed) C := by
    rintro _ ⟨η, rfl⟩
    refine mem_valuedIn.2 fun e ↦ ?_
    rw [mulVecLin_apply, nearInverse, ← mulVec_mulVec, edgewise_mulVec, ← mulVec_mulVec]
    exact hC.average_mem _
  obtain ⟨s, hs_card : Fintype.card (V × Exponents N k n) + #s ≤
        Fintype.card (H × Ed) * finrank (ResidueField O) S,
      hs_span⟩ :=
    exists_finset_card_le_smul_top_le_sup_span hR (T.sqrtPrime_mem_maximalIdeal hp) h_precision
      h_near hQ_cond hInv_cond hC.residue_mem
  refine ⟨s, ?_, hs_span⟩
  have h_count : (Fintype.card V * Fintype.card (Exponents N k n) + #s : ℝ) ≤
      Fintype.card V * ((parahoric W (twoBlock k r)).index * finrank (ResidueField O) S) := by
    rw [h_card, Fintype.card_prod, mul_assoc] at hs_card
    exact_mod_cast hs_card
  -- `dim S` times the index is at most `1 + θ` times the number of monomials.
  linarith [mul_le_mul_of_nonneg_left hC.index_mul_finrank_le (Fintype.card V).cast_nonneg]

/-- The elementary divisors of the operator factored through the functions on edges. Let `T` be a
Frobenius cycle with `N` letters whose prime `p = T.p` is not a unit of `O`. Forms have `k`
variables and degree `n` in each letter, and their monomials are indexed by `Exponents N k n`. Let
the degree be large for the size `r` of the first block and the proportion `θ ∈ (0, 1]` of
exceptional elementary divisors. Let `Ed` be a finite set of edges, let `H` index a basis of the
free module `O ^ H` of coefficients, and let `V` be a finite set of origins. A pair `e ∈ H × Ed` has
the origin `src e ∈ V` with basis change `g e`, and for the dual edge the origin `src' e ∈ V` with
basis change `g' e`. On both sides every pair of a point of `V` and a coset of the parahoric
subgroup of `GL_k(W)` with blocks `r` and `k - r` occurs, and there are no more pairs than that. The
weights `b` pair forms, with `b * b' = p ^ (N c₀)` for `c₀ = T.multinomialExponent k` (`hb`), and
`u` assigns to each edge an invertible matrix on `O ^ H`. Let `A` be the restriction to edges,
followed by the pairing with the functions restricted to the dual edges. Then the image of `A` plus
`p ^ m O ^ (V × exponents)` has colength dividing `p ^ l` (`New.ColengthDvd`) with `l` at most
`3 c_div + θ m` times `|V × exponents|`, where `c_div = T.divisorConstant k n r`. -/
lemma exists_colengthDvd_range_pairingMap_mul_edgeRestriction {N k n : ℕ} {W O : Type} [NeZero N]
    [CommRing W] [IsLocalRing W] [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    (T : FrobeniusCycle N W O) (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b')
    {V H Ed : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] [Fintype Ed]
    [DecidableEq Ed] {src src' : H × Ed → V} {g g' : H × Ed → GL (Fin k) W} (u : Ed → GL H O)
    (h_origin : Surjective fun e : H × Ed ↦ ((src e, ↑(g e)⁻¹) : V × ParahoricCosets W k r))
    (h_dual : Surjective fun e : H × Ed ↦ ((src' e, ↑(g' e)⁻¹) : V × ParahoricCosets W k r))
    (h_card : Fintype.card (H × Ed) = Fintype.card V * (parahoric W (twoBlock k r)).index) (m : ℕ) :
    ∃ l : ℕ,
      l ≤ (3 * T.divisorConstant k n r + θ * m) *
        (Fintype.card V * Fintype.card (Exponents N k n)) ∧
      ColengthDvd ⊤
        ((pairingMap u b (T.edgeRestriction n r src' g') *
          T.edgeRestriction n r src g).mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ l) := by
  let c₂ : ℕ := 2 * (N * T.multinomialExponent k)
  obtain ⟨C, S, Av, hC : T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av⟩ :=
    T.exists_isEdgeCondition hp h_large hb
  -- The two ends have small colength: the columns of `Q` and `Q'` are bases of the functions that
  -- depend only on the origin, for the edges and for the dual edges. Between them lie few further
  -- generators, and the colengths add along `d'ᵀ * (pairingMap u b Q' * Q) * d`.
  let D : ℕ := ⌊T.divisorConstant k n r * Fintype.card (Exponents N k n)⌋₊
  have hD : (D : ℝ) ≤ T.divisorConstant k n r * Fintype.card (Exponents N k n) :=
    Nat.floor_le (mul_nonneg (T.divisorConstant_nonneg k n r) (Nat.cast_nonneg _))
  obtain ⟨Q, R, d, hQ : Q.mulVecLin.range = T.originFunctions n r src g, hR : R * Q = 1,
      hQd : Q * d = T.edgeRestriction n r src g,
      hd : d.det ∣ T.sqrtPrime ^ (Fintype.card V * D)⟩ := h_large.exists_basis_det_dvd hp h_origin
  obtain ⟨Q', R', d', hQ' : Q'.mulVecLin.range = T.originFunctions n r src' g', hR' : R' * Q' = 1,
      hQd' : Q' * d' = T.edgeRestriction n r src' g',
      hd' : d'.det ∣ T.sqrtPrime ^ (Fintype.card V * D)⟩ := h_large.exists_basis_det_dvd hp h_dual
  have h_ends : d'ᵀ.det * d.det ∣ (T.p : O) ^ (Fintype.card V * D) := by
    rw [det_transpose, ← T.sqrtPrime_sq, ← pow_mul, two_mul, pow_add]
    exact mul_dvd_mul hd' hd
  obtain ⟨s, hs : (#s : ℝ) ≤ θ * (Fintype.card V * Fintype.card (Exponents N k n)), hs_span⟩ :=
    hC.exists_finset_smul_top_le_range_sup_span hp h_large.two_le_rank hb u hR hR'
      (fun ψ hψ ↦ mem_valuedIn.2 (T.apply_mem_allEdgesForms h_origin (hQ.le hψ)))
      (fun ψ hψ ↦ mem_valuedIn.2 (T.apply_mem_allEdgesForms h_dual (hQ'.le hψ))) h_card
  have h_loss : (c₂ : ℝ) ≤ 2 * T.divisorConstant k n r := by
    simpa [c₂] using h_large.mul_multinomialExponent_le_divisorConstant
  refine ⟨Fintype.card V * D + (c₂ * Fintype.card (V × Exponents N k n) + m * #s), ?_, ?_⟩
  · push_cast [Fintype.card_prod]
    calc (Fintype.card V * D +
          (c₂ * (Fintype.card V * Fintype.card (Exponents N k n)) + m * #s) : ℝ)
        ≤ Fintype.card V * (T.divisorConstant k n r * Fintype.card (Exponents N k n)) +
            (2 * T.divisorConstant k n r * (Fintype.card V * Fintype.card (Exponents N k n)) +
              m * (θ * (Fintype.card V * Fintype.card (Exponents N k n)))) := by gcongr
      _ = (3 * T.divisorConstant k n r + θ * m) *
            (Fintype.card V * Fintype.card (Exponents N k n)) := by ring
  · have h_factor :
        pairingMap u b (T.edgeRestriction n r src' g') * T.edgeRestriction n r src g =
          d'ᵀ * (pairingMap u b Q' * Q) * d := by
      simp only [pairingMap, ← hQd, ← hQd', transpose_mul, Matrix.mul_assoc]
    rw [h_factor]
    refine (colengthDvd_mul_mul_of_smul_top_le d'ᵀ _ d hs_span (T.p ^ m)).of_dvd ?_
    -- The bound is the product of two determinants, `p ^ c₂` for each dimension and `p ^ m` for
    -- each element of `s`.
    rw [pow_add _ (Fintype.card V * D)]
    calc d'ᵀ.det * (((T.p : O) ^ c₂) ^ Fintype.card (V × Exponents N k n) *
          (d.det * ((T.p : O) ^ m) ^ #s))
        = d'ᵀ.det * d.det * (T.p : O) ^ (c₂ * Fintype.card (V × Exponents N k n) + m * #s) := by
          ring
      _ ∣ _ := mul_dvd_mul_right h_ends _

/-! ### The theorem -/

/-- Every pair of a representative `x` and a coset of the parahoric subgroup is the origin and the
coset of the inverse transposed basis change of an edge of `𝓔`: this map is injective on a finite
set, hence onto. -/
lemma _root_.New.EdgeCoordinates.surjective_origin_originBasisChange {k : ℕ} {W O : Type}
    [CommRing W]
    [IsLocalRing W] [CommRing O] {r : ℕ} {X H : Type*} [Finite X] [Fintype H] [DecidableEq H]
    [Finite (ParahoricCosets W k r)] (𝓔 : EdgeCoordinates W O k r X H) :
    Surjective fun e : X × ParahoricCosets W k r ↦
      ((𝓔.origin e, ↑(transposeGL (𝓔.originBasisChange e))⁻¹) : X × ParahoricCosets W k r) := by
  refine Finite.surjective_of_injective fun e e' h ↦ ?_
  obtain ⟨h_origin, h_coset⟩ := Prod.mk.inj h
  exact 𝓔.eq_of_origin_eq e e' h_origin (by simpa only [inv_inv] using QuotientGroup.eq.1 h_coset)

/-- The theorem on elementary divisors. Let `O` be a valuation domain of characteristic zero and `T`
a Frobenius cycle with `N` letters, prime `p = T.p` and power `P = T.P` of `p`, so that the residue
field of `W` has `q = T.q = P ^ N` elements. Let `k` be the rank and `n` the degree in each letter,
and let `J` split the index set `I` into exponents and `H`. Let `p` be a non-unit of `O`, and let
`Y ∘ f = f ∘ A` for the edge Hecke operator `A` of the edges `𝓔` between the representatives `X`.
Let `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `q ≥ n ^ 4` and `n ≥ (N k log q / θ) ^ 5 P ^ (3 r)`. Then `Y`
keeps the image `L` of `f`, and for every `m` the colength of `Y L + p ^ m L` in `L` divides `p ^ l`
for some `l ≤ (3 c_div + θ m) |X| |I|`, with `c_div = T.divisorConstant k n r`. -/
theorem elementary_divisors {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)
    {X : Type*} [Fintype X] (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {H : Type*} {I M : Type} [Fintype H] [DecidableEq H]
    [Fintype (ParahoricCosets W k r)] [Fintype I] [AddCommGroup M] [Module O M]
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (f : (X → I → O) →ₗ[O] M)
    {Y : End O M} (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) :
    IsOntoUpToColength (T.p : O) f.range m Y
      ((3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I)) := by
  classical
  have hY_apply (F : X → I → O) : Y (f F) = f (T.edgeHeckeOperator n J 𝓔 F) :=
    LinearMap.congr_fun hY F
  obtain ⟨b, b', hb⟩ := T.exists_isEdgePairing (k := k) hp h_large.degree_lt_q
  -- Every pair of a point of `H × X` and a coset occurs among the edges, and by construction
  -- also among the dual edges.
  have h_origin : Surjective fun e : H × X × ParahoricCosets W k r ↦
      ((Prod.map id 𝓔.origin e, ↑(transposeGL (𝓔.originBasisChange e.2))⁻¹) :
        (H × X) × ParahoricCosets W k r) :=
    (Equiv.prodAssoc H X _).symm.surjective.comp
      (surjective_id.prodMap 𝓔.surjective_origin_originBasisChange)
  have h_dual : Surjective fun e : H × X × ParahoricCosets W k r ↦
      ((Prod.map id Prod.fst e, ↑(𝓔.terminusBasisChange e.2.2)⁻¹) :
        (H × X) × ParahoricCosets W k r) :=
    fun q ↦ ⟨Equiv.prodAssoc H X _ q, Prod.ext rfl (𝓔.mk_terminusBasisChange_inv q.2)⟩
  let A : Matrix ((H × X) × Exponents N k n) ((H × X) × Exponents N k n) O :=
    pairingMap 𝓔.transition b (T.edgeRestriction n r (Prod.map id Prod.fst)
        (𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd)) *
      T.edgeRestriction n r (Prod.map id 𝓔.origin)
        fun e : H × X × ParahoricCosets W k r ↦ transposeGL (𝓔.originBasisChange e.2)
  obtain ⟨l, hl,
      h_colength : ColengthDvd ⊤ (A.mulVecLin.range ⊔ (T.p : O) ^ m • ⊤) ((T.p : O) ^ l)⟩ :=
    T.exists_colengthDvd_range_pairingMap_mul_edgeRestriction hp h_large hb 𝓔.transition h_origin
      h_dual
      (by simp only [Fintype.card_prod, Subgroup.index, Nat.card_eq_fintype_card, mul_assoc]) m
  -- Carry the colength along `f`; the factored operator is `Y` on vectors multiplied by `b`.
  let π : ((H × X) × Exponents N k n → O) →ₗ[O] M := f ∘ₗ regroup J
  have h_range : Submodule.map π ⊤ = f.range := by
    simp [π, LinearMap.range_comp, LinearMap.range_eq_top.2 (regroup_surjective J)]
  refine ⟨?_, l, hl.trans_eq ?_, h_colength.map π (le_sup_of_le_left h_range.ge) ?_⟩
  · rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨T.edgeHeckeOperator n J 𝓔 F, (hY_apply F).symm⟩
  · simp only [Nat.card_eq_fintype_card, Fintype.card_congr J, Fintype.card_prod, Nat.cast_mul]
    ring
  · rw [Submodule.map_sup, Submodule.map_pointwise_smul, h_range]
    refine sup_le_sup_right ?_ _
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    refine ⟨_, ⟨regroup J fun y ↦ b y.2 * F y, rfl⟩, ?_⟩
    rw [hY_apply, hb.edgeHeckeOperator_regroup]
    simp only [π, A, LinearMap.comp_apply, mulVecLin_apply]

/-- The theorem on elementary divisors in terms of lengths. Let `O` be a discrete valuation ring of
characteristic zero and `T` a Frobenius cycle: a prime `p = T.p`, not a unit of `O`, a power
`P = T.P` of `p` and `N` ring maps `W → O` (the letters), where the residue field of `W` has
`q = P ^ N` elements. The points of `X` represent `W`-lattices of rank `k`, each with a free
`O`-module with basis indexed by `H`. The edges into `x ∈ X` are indexed by the cosets of the
parahoric subgroup of `GL_k(W)` with blocks `r` and `k - r`, and `𝓔` records their origins and basis
changes. The bijection `J` splits `I` into `H` and the exponents of the monomials with `k` variables
and degree `n` in each letter. The edge Hecke operator `A` on functions `X → O ^ I` sums, over the
edges into `x`, the values at their origins carried to `x`. Let `Y ∘ f = f ∘ A`, and let
`0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and `(N k log q / θ) ^ 5 P ^ (3 r) ≤ n` (`h_large`). Then
`Y` keeps the image `L` of `f`, and the length of `L / (Y L + p ^ m L)` (`New.relLength`) is at most
`l` times the length of `O / p`, for a natural number `l ≤ (3 c_div + θ m) |X| |I|` with
`c_div = T.divisorConstant k n r = N n (1 / P ^ (2 r) + r ^ 2 / (k P))`. This is a corollary of
`New.FrobeniusCycle.elementary_divisors`. -/
theorem elementary_divisors_length {N k n : ℕ} {W : Type} [NeZero N] [CommRing W] [IsLocalRing W]
    {X : Type*} [Fintype X] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (T : FrobeniusCycle N W O) (hp : ¬IsUnit (T.p : O)) {r : ℕ} {θ : ℝ}
    (h_large : T.IsLargeDegree k n r θ) {H : Type*} {I M : Type} [Fintype H] [DecidableEq H]
    [Fintype (ParahoricCosets W k r)] [Fintype I] [AddCommGroup M] [Module O M]
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (f : (X → I → O) →ₗ[O] M)
    {Y : End O M} (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) :
    f.range.map Y ≤ f.range ∧
    ∃ l : ℕ, l ≤ (3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I) ∧
      relLength f.range (f.range.map Y ⊔ (T.p : O) ^ m • f.range) ≤
        l * length O (O ⧸ span {(T.p : O)}) := by
  have h_onto : IsOntoUpToColength (T.p : O) f.range m Y
      ((3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I)) :=
    T.elementary_divisors hp h_large J 𝓔 f hY m
  exact ⟨h_onto.left, h_onto.exists_relLength_le (Submodule.fg_range f)⟩

end FrobeniusCycle

end New

end

end GrhPort3

-- New.UpperBound.Divisibility.HeckeEdges
section GrhPort4

/-!
# Elementary divisor bound for the scaled Hecke operator via edges

Let `l` be a place of a marked set `Λ` above a prime `p`. This file carries the theorem on
elementary divisors, `New.FrobeniusCycle.elementary_divisors`, for the edge Hecke operator over
to the normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`. It assumes a
Frobenius cycle that matches the places above `l`. The proof identifies the two operators in
four steps:
* The edges: the cosets of the Hecke operator at `l` are indexed by edges. An edge is determined
  by its origin and its basis change there, because the rational points act freely on the cosets
  of the level (`New.Columns.HeckeEdges.eq_of_origin_eq_of_mem_parahoric`).
* The variables: at an a-place that induces `l` or its conjugate, an edge acts by letter matrices
  and powers of `p` (`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`).
* The weight space splits into monomials at these a-places and a factor on which the edges act
  integrally (`New.Columns.exists_weylIndex_equiv`, `New.Columns.exists_schur_eq_map`).
* The module: integral source forms are families of integral vectors indexed by the classes
  (`New.Columns.range_sourceFormOfValues`).

## Main definitions and results

* `New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`: given a Frobenius cycle
  that matches the places above `l`, the operator is an edge Hecke operator, so the bound of the
  theorem holds for it.
* `New.Columns.HeckeEdges.heckeSplit_apply_rep`: The Hecke operator as a sum over edges.

Notions from other files:
* `New.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `New.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.integralSourceForms`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `New.FrobeniusCycle`: ring maps `ι s : W → R` for `s` in `ℤ/N`, alternately even and odd, with
  `ι (s + 1) ≡ ι s ^ P` modulo `p`, where `P = p ^ frobExp` and the residue field of `W` has
  `P ^ N` elements.

## Relation to the literature

See `New.UpperBound.Divisibility.MarkOperator` for related work.
-/

noncomputable section TwistedHeckeType

namespace New.Columns

open Matrix Finset FrobeniusCycle Gf Data ComplexConjugate WithZero NumberField

/-! ### Lattices at a finite place -/

section Lattices

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k : ℕ}

/-- The valuation ring in `E` of the finite place `v`. -/
abbrev valuationRingAt (v : FinPlace E) : ValuationSubring E := (v.valuation E).valuationSubring

/-- An invertible matrix over `E`, read over the completion of `E` at `v`. -/
def localGL (v : FinPlace E) : GL n E →* GL n (LocField v) :=
  GeneralLinearGroup.map (algebraMap E (LocField v))

/-- A rational matrix lies in the maximal compact subgroup at `v` exactly if it is invertible over
the valuation ring of `v`. -/
lemma localGL_mem_localIntGL_iff {v : FinPlace E} {x : GL n E} :
    localGL v x ∈ localIntGL n v ↔ x ∈ intGL n (valuationRingAt v).toSubring := by
  have h_entry (y : E) :
      algebraMap E (LocField v) y ∈ (LocInt v).toSubring ↔ y ∈ (valuationRingAt v).toSubring := by
    change Valued.v (algebraMap E (LocField v) y) ≤ 1 ↔ v.valuation E y ≤ 1
    rw [v_algebraMap_eq_valuation]
  simp only [mem_intGL, ← map_inv, ← h_entry]
  rfl

/-- The component at `v` of the finite adelic point of a rational point `γ` of the unitary group is
`γ`, read over the completion at `v`. -/
lemma atPlace_embFin (v : FinPlace E) (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).atPlace v = localGL v γ :=
  congrArg (GeneralLinearGroup.map (evalAt v)) (stdSpace_embFin γ)

/-- The group `GL_k(W)` over the valuation ring `W` of `v`, embedded in `GL_n(E)` by numbering the
coordinates with `q`. -/
def latticeGL (q : n ≃ Fin k) (v : FinPlace E) : GL (Fin k) (valuationRingAt v) →* GL n E :=
  (GeneralLinearGroup.map (valuationRingAt v).subtype).comp (reindexGL q.symm).toMonoidHom

lemma latticeGL_apply (q : n ≃ Fin k) (v : FinPlace E) (g : GL (Fin k) (valuationRingAt v))
    (i j : n) : latticeGL q v g i j = g (q i) (q j) := rfl

/-- A rational matrix lies in the maximal compact subgroup at `v` exactly if it comes from `GL_k`
over the valuation ring of `v`, in the numbering `q` of the coordinates. -/
lemma localGL_mem_localIntGL_iff_mem_range (q : n ≃ Fin k) {v : FinPlace E} {x : GL n E} :
    localGL v x ∈ localIntGL n v ↔ x ∈ (latticeGL q v).range := by
  have h_onto : (reindexGL (R := valuationRingAt v) q.symm).toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.2 (reindexGL q.symm).surjective
  rw [localGL_mem_localIntGL_iff, latticeGL, MonoidHom.range_comp, h_onto, ← MonoidHom.range_eq_map]
  rfl

/-- The image of `GL_k` over the valuation ring of `v` lies in the maximal compact subgroup at
`v`. -/
lemma localGL_latticeGL_mem_localIntGL (q : n ≃ Fin k) (v : FinPlace E)
    (g : GL (Fin k) (valuationRingAt v)) : localGL v (latticeGL q v g) ∈ localIntGL n v :=
  (localGL_mem_localIntGL_iff_mem_range q).2 ⟨g, rfl⟩

variable (E) in
/-- The matrix `diag(p, …, p, 1, …, 1)` with `p` at the first `r` coordinates in the numbering
`q`. -/
def blockScaling (q : n ≃ Fin k) (p r : ℕ) [Fact p.Prime] : GL n E :=
  diagGL fun i : n ↦ if q i < r then Units.mk0 (p : E) NeZero.out else 1

variable {p r : ℕ} [Fact p.Prime] {l : FinPlace E}

lemma coe_blockScaling (q : n ≃ Fin k) :
    (blockScaling E q p r).val = diagonal fun i : n ↦ if q i < r then (p : E) else 1 := by
  simp [blockScaling, apply_ite Units.val]

lemma coe_blockScaling_inv (q : n ≃ Fin k) :
    (blockScaling E q p r)⁻¹.val = diagonal fun i : n ↦ if q i < r then (p : E)⁻¹ else 1 := by
  simp [blockScaling, ← map_inv, apply_ite Units.val, apply_ite Inv.inv]

/-- Let `p` be a uniformizer at `l`, let `q` number the `k` coordinates, and let `r < k`. The matrix
`blockScaling E q p r = diag(p, …, p, 1, …, 1)`, with `p` at the first `r` coordinates, lies over
the completion at `l` in the double coset `basicDoubleCoset n l r` of the Hecke operator of index
`r`. -/
lemma blockScaling_mem_basicDoubleCoset (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    (hr : r < k) : localGL l (blockScaling E q p r) ∈ basicDoubleCoset n l r := by
  let ϖ : (LocField l)ˣ := (Units.mk0 (p : E) NeZero.out).map (algebraMap E (LocField l))
  let s : Finset n := (Iio (⟨r, hr⟩ : Fin k)).map q.symm.toEmbedding
  have h_diag : localGL l (blockScaling E q p r) = diagGL fun i : n ↦ if i ∈ s then ϖ else 1 := by
    ext i j
    simp [localGL, coe_blockScaling, s, ϖ, Fin.lt_def, diagonal_apply, apply_ite Units.val,
      apply_ite (algebraMap E (LocField l))]
  simpa [h_diag, s] using
    (diagGL_mem_basicDoubleCoset (ϖ := ϖ) ((v_algebraMap_eq_valuation (p : E)).trans hp) s).1

/-- Over a local ring `W`, a matrix is parahoric for the blocks of sizes `r` and `k - r` exactly if
its entries at `(i, j)` with `i < r ≤ j` lie in the maximal ideal. -/
lemma mem_parahoric_twoBlock_iff {W : Type} [CommRing W] [IsLocalRing W] {β : GL (Fin k) W} :
    β ∈ parahoric W (twoBlock k r) ↔
      ∀ i j : Fin k, i < r → r ≤ j → β i j ∈ IsLocalRing.maximalIdeal W := by
  refine forall₂_congr fun i j ↦ ?_
  have h_blocks : twoBlock k r i < twoBlock k r j ↔ i < r ∧ r ≤ j := by grind [twoBlock]
  change (twoBlock k r i < twoBlock k r j → IsLocalRing.residue W (β i j) = 0) ↔ _
  rw [h_blocks, and_imp, IsLocalRing.residue_eq_zero_iff]

/-- Let `p` be a uniformizer at `l`, with valuation ring `W`, and let `d = diag(p, …, p, 1, …, 1)`
have `r` entries `p`. For `β` in `GL_k(W)`, the conjugate `d⁻¹ β d` is integral at `l`, together
with its inverse, exactly if `β` is parahoric for the blocks of sizes `r` and `k - r`, that is, if
its entries at `(i, j)` with `i < r ≤ j` lie in the maximal ideal of `W`. -/
lemma conj_blockScaling_mem_localIntGL_iff (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    {β : GL (Fin k) (valuationRingAt l)} :
    localGL l ((blockScaling E q p r)⁻¹ * latticeGL q l β * blockScaling E q p r) ∈ localIntGL n l ↔
      β ∈ parahoric (valuationRingAt l) (twoBlock k r) := by
  set d : GL n E := blockScaling E q p r
  have h_entries (x : GL (Fin k) (valuationRingAt l)) :
      (∀ i j : n, (d⁻¹ * latticeGL q l x * d) i j ∈ (valuationRingAt l).toSubring) ↔
        x ∈ parahoric (valuationRingAt l) (twoBlock k r) := by
    -- Conjugation divides one off-diagonal block by `p`, multiplies the other by `p` and fixes
    -- the diagonal blocks.
    rw [mem_parahoric_twoBlock_iff]
    refine q.forall₂_congr q fun {i j} ↦ ?_
    have h_entry : l.valuation E ((d⁻¹ * latticeGL q l x * d) i j) =
        (if q i < r then exp 1 else 1) * l.valuation E (x (q i) (q j)) *
          if q j < r then exp (-1) else 1 := by
      -- `-coe_units_inv`: the inverse stays that of a unit, so that `coe_blockScaling_inv` applies
      simp [d, -coe_units_inv, coe_blockScaling, coe_blockScaling_inv, latticeGL_apply, hp,
        apply_ite (l.valuation E)]
    change l.valuation E _ ≤ 1 ↔ _
    rw [h_entry, Valuation.mem_maximalIdeal_iff]
    have h_int : l.valuation E (x (q i) (q j)) ≤ 1 := (x (q i) (q j)).2
    split_ifs with hi hj hj
    · simpa [mul_right_comm, ← exp_add, hj.not_ge] using h_int
    · -- the block that is divided by `p`
      rw [mul_one, ← le_inv_mul_iff₀ exp_pos, ← WithZero.exp_neg, ← lt_mul_exp_iff_le (by simp)]
      simp [hi, not_lt.1 hj, ← exp_add]
    · simpa [hi] using mul_le_one' h_int (exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0))
    · simpa [hi] using h_int
  have h_inv : (d⁻¹ * latticeGL q l β * d)⁻¹ = d⁻¹ * latticeGL q l β⁻¹ * d := by simp [mul_assoc]
  rw [localGL_mem_localIntGL_iff, mem_intGL, h_inv, h_entries, h_entries, inv_mem_iff, and_self]

/-- Let `p` be a uniformizer at `l` and let `d = diag(p, …, p, 1, …, 1)` have `r` entries `p`. If
`gᵀ g'ᵀ⁻¹` is parahoric for the blocks of sizes `r` and `k - r`, then `d g⁻¹ g' d⁻¹` is integral
at `l`: the inverse transpose keeps integrality and exchanges `d` with `d⁻¹`. -/
lemma conj_mem_localIntGL_of_transposeGL_mem_parahoric (q : n ≃ Fin k)
    (hp : l.valuation E p = exp (-1)) {g g' : GL (Fin k) (valuationRingAt l)}
    (h_parahoric :
      transposeGL g * (transposeGL g')⁻¹ ∈ parahoric (valuationRingAt l) (twoBlock k r)) :
    localGL l (blockScaling E q p r * latticeGL q l (g⁻¹ * g') * (blockScaling E q p r)⁻¹) ∈
      localIntGL n l := by
  set d : GL n E := blockScaling E q p r
  have hd : invTransposeGL d = d⁻¹ := GeneralLinearGroup.ext fun i j ↦ by
    change (d⁻¹.val)ᵀ i j = d⁻¹.val i j
    rw [coe_blockScaling_inv, diagonal_transpose]
  have h_lattice (x : GL (Fin k) (valuationRingAt l)) :
      invTransposeGL (latticeGL q l (transposeGL x)) = latticeGL q l x⁻¹ := rfl
  have h_eq : d * latticeGL q l (g⁻¹ * g') * d⁻¹ =
      invTransposeGL (d⁻¹ * latticeGL q l (transposeGL g * (transposeGL g')⁻¹) * d) := by
    simp only [map_mul, map_inv, hd, h_lattice, inv_inv]
  rwa [h_eq, localGL_mem_localIntGL_iff, invTransposeGL_mem_intGL, ← localGL_mem_localIntGL_iff,
    conj_blockScaling_mem_localIntGL_iff q hp]

end Lattices

/-! ### The cosets of the Hecke operator as origins of edges -/

section Edges

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k : ℕ}

/-- The element `g_l⁻¹ β d` of `GL_n` over the completion at `l`, where `g_l` is the `l`-component
of `g` and `d = diag(p, …, p, 1, …, 1)`. Multiplying `g_l` by it on the right gives `β d`. -/
def edgeStep (q : n ≃ Fin k) (p r : ℕ) [Fact p.Prime] {l : FinPlace E} (g : Gf E n)
    (β : GL (Fin k) (valuationRingAt l)) : GL n (LocField l) :=
  (g.atPlace l)⁻¹ * localGL l (latticeGL q l β * blockScaling E q p r)

variable {p r : ℕ} [Fact p.Prime] {l : FinPlace E}

omit [Fact p.Prime] in
lemma natCast_mem_of_valuation_eq (hp : l.valuation E p = exp (-1)) : (p : 𝓞 E) ∈ l.asIdeal :=
  (l.valuation_lt_one_iff_mem (K := E) p).1 (hp.trans_lt (exp_lt_exp.2 (by norm_num)))

/-- Let `p` be a uniformizer at `l`, let `q` number the `k` coordinates, and let `r < k`. Let the
component `g_l` of `g` at `l` be invertible over the local integers, let `β` lie in `GL_k` over the
valuation ring of `l`, and let `d = diag(p, …, p, 1, …, 1)` have `p` at the first `r` coordinates.
Then `edgeStep q p r g β = g_l⁻¹ β d` lies in the double coset `basicDoubleCoset n l r` of the Hecke
operator of index `r` at `l`. -/
lemma edgeStep_mem_basicDoubleCoset (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1)) (hr : r < k)
    {g : Gf E n} (hg : g.atPlace l ∈ localIntGL n l) (β : GL (Fin k) (valuationRingAt l)) :
    edgeStep q p r g β ∈ basicDoubleCoset n l r := by
  have h_left : (g.atPlace l)⁻¹ * localGL l (latticeGL q l β) ∈ localIntGL n l :=
    mul_mem (inv_mem hg) (localGL_latticeGL_mem_localIntGL q l β)
  rw [basicDoubleCoset_eq (blockScaling_mem_basicDoubleCoset q hp hr), edgeStep, map_mul,
    ← mul_assoc]
  exact DoubleCoset.mem_doubleCoset.2 ⟨_, h_left, 1, one_mem _, (mul_one _).symm⟩

/-- Let `p` be a uniformizer at `l`, and recall that `edgeStep q p r g β = g_l⁻¹ β d`. These
elements for `β` and `β'` lie in the same coset of the maximal compact subgroup at `l` exactly if
`β⁻¹ β'` is parahoric for the blocks of sizes `r` and `k - r`. -/
lemma edgeStep_inv_mul_mem_localIntGL_iff (q : n ≃ Fin k) (hp : l.valuation E p = exp (-1))
    (g : Gf E n) (β β' : GL (Fin k) (valuationRingAt l)) :
    (edgeStep q p r g β)⁻¹ * edgeStep q p r g β' ∈ localIntGL n l ↔
      β⁻¹ * β' ∈ parahoric (valuationRingAt l) (twoBlock k r) := by
  rw [← conj_blockScaling_mem_localIntGL_iff q hp]
  simp [edgeStep, mul_assoc]

/-- Let `p` be a uniformizer at the split place `l` and let `g` be integral above `p`. Every coset
in the double coset of the Hecke operator of index `r < k` at `l` is the coset of
`edgeStep q p r g β = g_l⁻¹ β d` for some `β` over the valuation ring of `l`, where `g_l` is the
component of `g` at `l` and `d = diag(p, …, p, 1, …, 1)` has `p` at the first `r` coordinates. -/
lemma exists_edgeStep_eq (q : n ≃ Fin k) (hl : l.IsSplit) (hp : l.valuation E p = exp (-1))
    (hr : r < k) {g : Gf E n} (hg : g ∈ integralAbove n p) {z : GL n (LocField l)}
    (hz : z ∈ basicDoubleCoset n l r) :
    ∃ β : GL (Fin k) (valuationRingAt l),
      (edgeStep q p r g β : GL n (LocField l) ⧸ localIntGL n l) = z := by
  set d : GL n (LocField l) := localGL l (blockScaling E q p r)
  have hpl : (p : 𝓞 E) ∈ l.asIdeal := natCast_mem_of_valuation_eq hp
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ : ∃ u₁ ∈ localIntGL n l, ∃ u₂ ∈ localIntGL n l,
    z = u₁ * d * u₂ := by
    rwa [basicDoubleCoset_eq (blockScaling_mem_basicDoubleCoset q hp hr),
      DoubleCoset.mem_doubleCoset] at hz
  -- By weak approximation above `p`, a rational `η` makes `η g u₁` and its conjugate by `d`
  -- integral. Then `η` is integral at `l`, so it comes from some `β`, and `β⁻¹` is as required.
  obtain ⟨η, hη, hη_conj⟩ := exists_mul_mem_integralAbove p (g * ofSplitPlace hl u₁)
    (ofSplitPlace hl d⁻¹)
  have hη_l : localGL l η * (g.atPlace l * u₁) ∈ localIntGL n l := by
    simpa [atPlace_embFin] using hη l hpl
  have hη_conj_l : d⁻¹ * (localGL l η * (g.atPlace l * u₁)) * d ∈ localIntGL n l := by
    simpa [atPlace_embFin] using hη_conj l hpl
  obtain ⟨β, hβ⟩ : η.val ∈ (latticeGL q l).range :=
    (localGL_mem_localIntGL_iff_mem_range q).1
      ((mul_mem_cancel_right (mul_mem (hg l hpl) hu₁)).1 hη_l)
  have h_eq : (edgeStep q p r g β⁻¹)⁻¹ * (u₁ * d * u₂) =
      d⁻¹ * (localGL l η * (g.atPlace l * u₁)) * d * u₂ := by
    simp [edgeStep, hβ, d, mul_assoc]
  exact ⟨β⁻¹, QuotientGroup.eq.2 (by simpa only [h_eq] using mul_mem hη_conj_l hu₂)⟩

/-- The edges at `l` and level `K`: pairs of a class at level `K`, the terminus of the edge, and a
coset in `GL_k(W)` of the parahoric subgroup with blocks of sizes `r` and `k - r`, where `W` is the
valuation ring of `l`. -/
abbrev ClassEdges (K : Subgroup (Gf E n)) (l : FinPlace E) (k r : ℕ) : Type :=
  StdClasses K × ParahoricCosets (valuationRingAt l) k r

variable (p k r) in
/-- Coordinates for the cosets of the Hecke operator of index `r` at a split place `l`, at
level `K`. Write `W` for the valuation ring of `l` and `d = diag(p, …, p, 1, …, 1)`. The origin
of the edge `(x, b)` is the point obtained from the representative of `x` by replacing its
`l`-component with `β d` (and the component at the conjugate place accordingly), where `β = b.out`
represents the coset `b`. -/
structure HeckeEdges (K : Subgroup (Gf E n)) (hl : l.IsSplit) where
  /-- The numbering of the coordinates. -/
  numbering : n ≃ Fin k
  /-- The representative of a class. -/
  rep : StdClasses K → Gf E n
  /-- The point `rep x` lies in the class `x`. -/
  mk_rep : ∀ x : StdClasses K, DoubleCoset.mk stdRatPoints K (rep x) = x
  /-- The representatives are integral above `p`. -/
  rep_mem_integralAbove : ∀ x : StdClasses K, rep x ∈ integralAbove n p
  /-- The class of the origin of an edge. -/
  origin : ClassEdges K l k r → StdClasses K
  /-- The rational part: a rational point that takes the representative of the class `origin e` to
  the origin of `e`, up to right multiplication by `K`. -/
  rationalPart : ClassEdges K l k r → U (stdSpace E n).J
  /-- The remaining factor in `K`. -/
  levelPart : ClassEdges K l k r → K
  /-- The change of basis at the origin. -/
  originBasisChange : ClassEdges K l k r → GL (Fin k) (valuationRingAt l)
  /-- The origin is the rational part times the representative of its class times `levelPart`. -/
  rep_mul_edgeStep_eq : ∀ (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r),
    rep x * ofSplitPlace hl (edgeStep numbering p r (rep x) b.out) =
      (stdSpace E n).embFin (rationalPart (x, b)) * rep (origin (x, b)) * levelPart (x, b)
  /-- The inverse of the rational part is `g d⁻¹ β⁻¹`, with `g` the change of basis at the
  origin. -/
  rationalPart_inv : ∀ (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r),
    (rationalPart (x, b)).val⁻¹ = latticeGL numbering l (originBasisChange (x, b)) *
      (blockScaling E numbering p r)⁻¹ * latticeGL numbering l b.out⁻¹

variable {K : Subgroup (Gf E n)} [IsLevel K] {hl : l.IsSplit}

/-- The component at any place of an element of a level is integral. -/
lemma atPlace_mem_localIntGL_of_isLevel (u : K) (v : FinPlace E) :
    u.val.atPlace v ∈ localIntGL n v :=
  mem_stdLevel_iff.1 (IsLevel.le u.2) v

variable (r K hl) in
/-- Let `l` be a split finite place above `p`, let `K` be a level and let `q` number the
coordinates. A class is a double coset of the rational points and `K`. An edge is a pair `(x, b)` of
a class `x`, its terminus, and a coset `b` of the parahoric subgroup with blocks of sizes `r` and
`k - r`. Then there is a choice of the data `New.Columns.HeckeEdges`: for each class a
representative that is integral above `p`, and for each edge a factorisation of its origin (the
representative of `x` moved at `l` to `β d`, with `β = b.out` and `d = diag(p, …, p, 1, …, 1)`) as a
rational matrix (the rational part) times the representative of the class of the origin times an
element of `K`, and a matrix in `GL_k` over the valuation ring of `l` by which the rational part
differs from `β d`. -/
lemma nonempty_heckeEdges (q : n ≃ Fin k) (hpl : (p : 𝓞 E) ∈ l.asIdeal) :
    Nonempty (HeckeEdges k p r K hl) := by
  obtain ⟨ρ, hρ, hρ_int⟩ := exists_reps_integralAbove (K := K) p
  have h_origin (e : ClassEdges K l k r) :
      ∃ (y : StdClasses K) (γ : U (stdSpace E n).J) (u : K),
        ρ e.1 * ofSplitPlace hl (edgeStep q p r (ρ e.1) e.2.out) = (stdSpace E n).embFin γ * ρ y *
          u :=
    exists_eq_map_mul_rep_mul _ K hρ _
  choose origin γ u h_eq using h_origin
  -- At `l` the origin is `β d`, so `γ⁻¹ β d` is integral at `l`.
  have h_basisChange (e : ClassEdges K l k r) :
      (γ e).val⁻¹ * (latticeGL q l e.2.out * blockScaling E q p r) ∈ (latticeGL q l).range := by
    have h_at : localGL l (latticeGL q l e.2.out) * localGL l (blockScaling E q p r) =
        localGL l (γ e) * ((ρ (origin e)).atPlace l * (u e).val.atPlace l) := by
      simpa [edgeStep, atPlace_embFin, mul_assoc] using congrArg (atPlace l) (h_eq e)
    rw [← localGL_mem_localIntGL_iff_mem_range, map_mul, map_mul, h_at, map_inv,
      inv_mul_cancel_left]
    exact mul_mem (hρ_int _ l hpl) (atPlace_mem_localIntGL_of_isLevel (u e) l)
  choose g hg using h_basisChange
  exact ⟨{
    numbering := q, rep := ρ, mk_rep := hρ, rep_mem_integralAbove := hρ_int
    origin := origin, rationalPart := γ, levelPart := u, originBasisChange := g
    rep_mul_edgeStep_eq x b := h_eq (x, b)
    rationalPart_inv x b := by simp [hg, mul_assoc] }⟩

namespace HeckeEdges

variable (C : HeckeEdges k p r K hl)

omit [IsLevel K] in
/-- The rational part of the edge `(x, b)` as a finite adelic point: the origin of the edge, times
the inverse of its factor in `K`, times the inverse of the representative of the class of the
origin. -/
lemma embFin_rationalPart (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) :
    (stdSpace E n).embFin (C.rationalPart (x, b)) =
      C.rep x * ofSplitPlace hl (edgeStep C.numbering p r (C.rep x) b.out) *
        (C.levelPart (x, b)).val⁻¹ * (C.rep (C.origin (x, b)))⁻¹ := by
  simp [C.rep_mul_edgeStep_eq]

omit [IsLevel K] in
/-- The rational part of the edge `(x, b)` is `β d g⁻¹`, with `β = b.out`,
`d = diag(p, …, p, 1, …, 1)` and `g` the change of basis at the origin. -/
lemma rationalPart_eq (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) :
    (C.rationalPart (x, b)).val = latticeGL C.numbering l b.out * blockScaling E C.numbering p r *
      latticeGL C.numbering l (C.originBasisChange (x, b))⁻¹ := by
  simp [inv_eq_iff_eq_inv.1 (C.rationalPart_inv x b), mul_assoc]

/-- For coordinates `C` of the edges at `l`, the rational part `C.rationalPart e` is integral at
every place `v` above `p` other than `l` and its conjugate `star l`. -/
lemma localGL_rationalPart_mem_localIntGL (e : ClassEdges K l k r) {v : FinPlace E}
    (hpv : (p : 𝓞 E) ∈ v.asIdeal) (hv : v ≠ l) (hv_star : star v ≠ l) :
    localGL v (C.rationalPart e) ∈ localIntGL n v := by
  obtain ⟨x, b⟩ := e
  have h_atPlace : localGL v (C.rationalPart (x, b)) = (C.rep x).atPlace v *
      ((C.levelPart (x, b)).val.atPlace v)⁻¹ * ((C.rep (C.origin (x, b))).atPlace v)⁻¹ := by
    simp [← atPlace_embFin, C.embFin_rationalPart, atPlace_ofSplitPlace_of_ne hl _ hv hv_star]
  rw [h_atPlace]
  exact mul_mem (mul_mem (C.rep_mem_integralAbove x v hpv)
    (inv_mem (atPlace_mem_localIntGL_of_isLevel _ v))) (inv_mem (C.rep_mem_integralAbove _ v hpv))

/-- Let `p` be a uniformizer at the split place `l`, let the level `K` be maximal at `l`, and let
the rational points act freely on the cosets of `K`. An edge is a pair `(x, b)` of a class `x` at
level `K`, its terminus, and a coset `b` of the parahoric subgroup. Its origin is the representative
of `x` moved at `l` to `β d`, with `β = b.out` and `d = diag(p, …, p, 1, …, 1)`. The data
`C : HeckeEdges k p r K hl` give the class `C.origin e` of the origin and the matrix
`g = C.originBasisChange e` in `GL_k` over the valuation ring of `l` for which the rational point
moving the representative of that class to the origin is `β d g⁻¹`. Then an edge `e` is determined
by `C.origin e` and by the parahoric coset of the transpose of `g`. -/
lemma eq_of_origin_eq_of_mem_parahoric (hp : l.valuation E p = exp (-1)) (hK : maxCompactAt n l ≤ K)
    (h_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) (e e' : ClassEdges K l k r)
    (h_origin : C.origin e = C.origin e')
    (h_basisChange :
      transposeGL (C.originBasisChange e) * (transposeGL (C.originBasisChange e'))⁻¹ ∈
        parahoric (valuationRingAt l) (twoBlock k r)) : e = e' := by
  -- The quotient `η` of the two rational parts takes the representative of one terminus to that of
  -- the other modulo `K`. So the termini agree and `η = 1` by freeness; then the cosets agree.
  obtain ⟨⟨x, b⟩, ⟨x', b'⟩⟩ := e, e'
  let q : n ≃ Fin k := C.numbering
  let d : GL n E := blockScaling E q p r
  let g : GL n E := latticeGL q l ((C.originBasisChange (x, b))⁻¹ * C.originBasisChange (x', b'))
  let η : U (stdSpace E n).J := C.rationalPart (x, b) * (C.rationalPart (x', b'))⁻¹
  let u : K := (C.levelPart (x', b'))⁻¹ * C.levelPart (x, b)
  have hη : η.val = latticeGL q l b.out * (d * g * d⁻¹) * latticeGL q l b'.out⁻¹ := by
    simp [η, d, g, q, C.rationalPart_eq, mul_assoc]
  have hη_l : localGL l η ∈ localIntGL n l := by
    rw [hη, map_mul, map_mul]
    exact mul_mem (mul_mem (localGL_latticeGL_mem_localIntGL q l _)
      (conj_mem_localIntGL_of_transposeGL_mem_parahoric q hp h_basisChange))
        (localGL_latticeGL_mem_localIntGL q l _)
  -- The element `y u` is trivial away from `l` and `star l`, because the representatives of the
  -- origins cancel, and it is integral at `l`.
  let y : Gf E n := (C.rep x)⁻¹ * (stdSpace E n).embFin η * C.rep x'
  have h_support : y * u ∈ supportedOn n {l} := by
    have h_eq : y * u = ofSplitPlace hl (edgeStep q p r (C.rep x) b.out) *
        (u.val⁻¹ * (ofSplitPlace hl (edgeStep q p r (C.rep x') b'.out))⁻¹ * u) := by
      simp [y, η, u, q, C.embFin_rationalPart, h_origin, mul_assoc]
    simp +contextual [h_eq, atPlace_ofSplitPlace_of_ne]
  have h_int : (y * u).atPlace l ∈ localIntGL n l := by
    have h_rep (z : StdClasses K) := C.rep_mem_integralAbove z l (natCast_mem_of_valuation_eq hp)
    simpa [y, atPlace_embFin] using mul_mem (mul_mem (mul_mem (inv_mem (h_rep x)) hη_l) (h_rep x'))
      (atPlace_mem_localIntGL_of_isLevel u l)
  have h_level : y ∈ K := (mul_mem_cancel_right u.2).1
    (hK ⟨(mem_stdLevel_iff_of_supportedOn h_support).2 (by simpa using h_int), h_support⟩)
  have h_stabilizer (γ : U (stdSpace E n).J)
      (hγ : (C.rep x')⁻¹ * (stdSpace E n).embFin γ * C.rep x' ∈ K) : γ = 1 :=
    (map_eq_one_iff _ Fact.out).1 ((h_free (C.rep x')).le ⟨⟨γ, rfl⟩, hγ⟩)
  obtain ⟨rfl, hη_one⟩ : x = x' ∧ η = 1 :=
    eq_and_eq_one_of_doubleCoset_rep C.mk_rep h_stabilizer η h_level
  have h_coset : b.out⁻¹ * b'.out ∈ parahoric (valuationRingAt l) (twoBlock k r) := by
    have h_one : latticeGL q l b.out * (d * g * d⁻¹) = latticeGL q l b'.out := by
      rw [← mul_inv_eq_one, ← map_inv, ← hη, hη_one, OneMemClass.coe_one]
    have h_conj : d⁻¹ * latticeGL q l (b.out⁻¹ * b'.out) * d = g := by simp [← h_one, mul_assoc]
    rw [← conj_blockScaling_mem_localIntGL_iff q hp, h_conj]
    exact localGL_latticeGL_mem_localIntGL q l _
  rw [← QuotientGroup.out_eq' b, ← QuotientGroup.out_eq' b', QuotientGroup.eq.2 h_coset]

omit [IsLevel K] in
/-- Let `p` be a uniformizer at the split place `l`, let the level `K` be maximal at `l`, let `φ` be
an algebraic form of level `K`, and let `T_r` be the Hecke operator of index `r < k` at `l`. The
classes (`StdClasses K`) are the double cosets of the rational points and `K`, and `C.rep x` is the
representative of the class `x` chosen in the data `C : HeckeEdges k p r K hl`. An edge into `x` is
a pair `(x, b)` with `b` a coset of the parahoric subgroup with blocks of sizes `r` and `k - r`.
Then the value of `T_r φ` at `C.rep x` is the sum over `b` of `C.rationalPart (x, b)`, acting in the
weight representation, applied to `φ (C.rep (C.origin (x, b)))`. -/
lemma heckeSplit_apply_rep [Fintype (ParahoricCosets (valuationRingAt l) k r)]
    (hp : l.valuation E p = exp (-1)) (hr : r < k) (hK : maxCompactAt n l ≤ K)
    {κ : InfinitePlace E → ℕ → ℕ} {c : InfinitePlace E → ℤ} {φ : AlgForm n κ c}
    (hφ : φ ∈ levelSpace (algFormRep κ c) K) (x : StdClasses K) :
    (heckeSplit (algFormRep κ c) hl r φ).val (C.rep x) =
      ∑ b : ParahoricCosets (valuationRingAt l) k r,
        (stdSpace E n).weightRep κ c (C.rationalPart (x, b)) (φ.val (C.rep (C.origin (x, b)))) := by
  -- The cosets in the double coset of `T_r` are those of the `δ b.out`.
  let δ (β : GL (Fin k) (valuationRingAt l)) := edgeStep C.numbering p r (C.rep x) β
  let f : GL n (LocField l) → ℂ := (basicDoubleCoset n l r).indicator 1
  have hf (β : GL (Fin k) (valuationRingAt l)) : f (δ β) = 1 :=
    Set.indicator_of_mem (edgeStep_mem_basicDoubleCoset _ hp hr
      (C.rep_mem_integralAbove x l (natCast_mem_of_valuation_eq hp)) β) 1
  have h_cover (z : GL n (LocField l)) (hz : f z ≠ 0) :
      ∃ β : GL (Fin k) (valuationRingAt l), (δ β : GL n (LocField l) ⧸ localIntGL n l) = z :=
    exists_edgeStep_eq _ hl hp hr (C.rep_mem_integralAbove x) (Set.mem_of_indicator_ne_zero hz)
  have h_sum : heckeSplit (algFormRep κ c) hl r φ =
      ∑ b : ParahoricCosets (valuationRingAt l) k r,
        algFormRep κ c (ofSplitPlace hl (δ b.out)) φ := by
    -- By definition, `heckeSplit` is the operator of the indicator `f` of the double coset.
    change heckeFun ((algFormRep κ c).comp (ofSplitPlace hl)) (localIntGL n l) f φ = _
    have hφ_l : φ ∈ sphericalAt (algFormRep κ c) l := levelSpace_anti hK hφ
    have h_inv := edgeStep_inv_mul_mem_localIntGL_iff (r := r) C.numbering hp (C.rep x)
    obtain ⟨-, h_eq⟩ := heckeFun_eq_sum_pullback (f := f) (by simp [f])
      ((mem_sphericalAt_iff hl).1 hφ_l) univ δ h_cover h_inv (by simp)
    simpa only [hf, one_smul, MonoidHom.comp_apply] using h_eq
  simp only [h_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  change φ.val (C.rep x * ofSplitPlace hl (δ b.out)) = _
  rw [C.rep_mul_edgeStep_eq, levelSpace_smoothFormRep_apply hφ, MonoidHom.one_apply, one_smul]

end HeckeEdges

end Edges

/-! ### The variables -/

section Variables

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {k N p r : ℕ}
  [Fact p.Prime] {l : FinPlace E} {O : ValuationSubring ℂ}

/-- The action on the variables of one letter `s`. Let `T` be a Frobenius cycle for `p` on the
valuation ring `W` of `l`: it assigns to each letter a ring map `T.embedding s` from `W` to `O` and
a parity. Let `T.embedding s` be the embedding `φ` if `s` is even and `φ ∘ conj` if `s` is odd. Let
`γ` be unitary with `γ⁻¹ = g d⁻¹ β`, where `g` and `β` lie in `GL_k(W)` and
`d = diag(p, …, p, 1, …, 1)` has `p` at the coordinates that `q` numbers below `r`. Here
`latticeGL q l` reads a matrix over `W` in the basis numbered by `q`, and the letter matrix of `g`
is `g` under `T.embedding s`, inverted and transposed for odd `s`. The variable `(i, s)` is deep if
`r ≤ i` for even `s` and if `i < r` for odd `s`; `T.deepIndicator r (i, s)` is `1` for deep
variables and `0` for the others. Apply `φ ∘ conj` to the entries of `γ`, transpose, and multiply by
`p` if `s` is even. The result is the letter matrix of `g`, times the diagonal matrix with `p` at
the deep variables and `1` elsewhere, times the letter matrix of `β`. -/
lemma smul_transpose_map_eq_letterMatrix (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ x : valuationRingAt l, T.embedding s x = (if T.isEven s then φ else φ.comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map (φ.comp conj))ᵀ.submatrix q.symm q.symm =
      (T.letterMatrix s g * diagonal (fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)) *
        T.letterMatrix s β).map O.subtype := by
  -- `F` applies the embedding of the letter to the entries of a matrix and numbers the coordinates.
  let ψ : E →+* ℂ := if T.isEven s then φ else φ.comp conj
  let F : Matrix n n E →+* Matrix (Fin k) (Fin k) ℂ :=
    (reindexRingEquiv ℂ q).toRingHom.comp ψ.mapMatrix
  have hF (x : GL (Fin k) (valuationRingAt l)) :
      F (latticeGL q l x).val = (x.val.map (T.embedding s)).map O.subtype :=
    Matrix.ext fun i j ↦ by simp [F, ψ, latticeGL_apply, hι]
  have hF_diagonal (v : n → E) : F (diagonal v) = diagonal fun i : Fin k ↦ ψ (v (q.symm i)) :=
    Matrix.ext fun i j ↦ by simp [F, diagonal_apply]
  rw [Matrix.map_mul, Matrix.map_mul]
  cases hs : T.isEven s
  · -- Odd letter: transpose `γ = β⁻¹ d g⁻¹`.
    have hγ_eq : γ.val = latticeGL q l β⁻¹ * blockScaling E q p r * latticeGL q l g⁻¹ := by
      simp [inv_eq_iff_eq_inv.1 hγ, mul_assoc]
    have hd : (F (blockScaling E q p r).val)ᵀ =
        (diagonal fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)).map O.subtype := by
      rw [coe_blockScaling, hF_diagonal, diagonal_transpose, diagonal_map (map_zero _)]
      congr with i
      by_cases hi : i < r <;> simp [deepIndicator, hs, hTp, hi]
    have h_letter (x : GL (Fin k) (valuationRingAt l)) :
        (F (latticeGL q l x⁻¹).val)ᵀ = (T.letterMatrix s x).map O.subtype := by
      simp [hF, letterMatrix, hs, transpose_map, -map_inv]
    calc _ = (F γ.val.val)ᵀ := Matrix.ext fun i j ↦ by simp [F, ψ, hs]
      _ = _ := by
          simp only [hγ_eq, Units.val_mul, map_mul, transpose_mul, hd, h_letter, Matrix.mul_assoc]
  · -- Even letter: `γ` is unitary, so its conjugate transpose is `γ⁻¹ = g d⁻¹ β`.
    have h_unitary : γ.val⁻¹.val = γ.val.valᴴ := U.inv_val_eq_conjTranspose γ
    have hd : (p : ℂ) • F (blockScaling E q p r)⁻¹.val =
        (diagonal fun i : Fin k ↦ (T.p : O) ^ T.deepIndicator r (i, s)).map O.subtype := by
      rw [coe_blockScaling_inv, hF_diagonal, ← diagonal_smul, diagonal_map (map_zero _)]
      congr with i
      by_cases hi : i < r <;> simp [deepIndicator, hs, hTp, hi, ← not_lt, NeZero.ne p]
    have h_letter (x : GL (Fin k) (valuationRingAt l)) : F (latticeGL q l x).val =
        (T.letterMatrix s x).map O.subtype := by simp [hF, letterMatrix, hs]
    calc _ = (p : ℂ) • F γ.val⁻¹.val := by
          simp only [h_unitary, F, ψ, hs, ite_true]
          rfl
      _ = _ := by
          simp only [hγ, Units.val_mul, map_mul, ← hd, h_letter, Matrix.mul_smul, Matrix.smul_mul]

/-- Let `γ` be unitary with `γ⁻¹ = g d⁻¹ β` (`g`, `β` in `GL_k` over the valuation ring of `l`,
`d = diag(p, …, p, 1, …, 1)` with `r` entries `p`), and let the Frobenius cycle `T` embed that ring
by `φ s` at even letters `s` and by `φ s ∘ conj` at odd ones. Apply `φ s ∘ conj` to `γ`, transpose,
multiply by `p` for even `s`, and take the tensor product over `s` of the `a`-th symmetric powers.
The result is `T.letterRep a g * T.depthPower k a r * T.letterRep a β`. Here `T.letterRep a` is the
representation on the monomials, and `T.depthPower k a r` is the diagonal matrix whose entry at a
monomial is `p` to its total degree in the deep variables. -/
lemma kroneckerPi_symPowMatrix_eq_letterRep [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) O)
    (hTp : T.p = p) (q : n ≃ Fin k) (a : ℕ) (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (s : ZMod N) (x : valuationRingAt l),
      T.embedding s x = (if T.isEven s then φ s else (φ s).comp conj) x)
    {γ : U (stdSpace E n).J} {g β : GL (Fin k) (valuationRingAt l)}
    (hγ : (γ : GL n E)⁻¹ = latticeGL q l g * (blockScaling E q p r)⁻¹ * latticeGL q l β) :
    (kroneckerPi fun s : ZMod N ↦ symPowMatrix a ((if T.isEven s then (p : ℂ) else 1) •
        ((γ : GL n E).val.map ((φ s).comp conj))ᵀ.submatrix q.symm q.symm)) =
      (T.letterRep a g * T.depthPower k a r * T.letterRep a β).map O.subtype := by
  -- Symmetric powers and tensor products are multiplicative.
  simp only [smul_transpose_map_eq_letterMatrix T hTp q _ _ (hι _) hγ, symPowMatrix_map,
    kroneckerPi_map, letterRep_apply, depthPower, diagonal_pow_depth, ← kroneckerPi_mul, ← map_mul]

end Variables

/-! ### The weight space and the module of integral source forms -/

/-- On the `k` coordinates `D.X 0`, numbered by `q`, the weight `D.columnCount τ` has one row, of
length `b = a` if the infinite place `τ` is an a-place (in `D.aPlaces`) and `b = 0` otherwise. So
there is a matching `ψ` of the basis with the monomials of degree `b` such that, for all `c` and
`z`, `c ^ b` times the Schur matrix of `z` is the transpose of the `b`-th symmetric power of `c zᵀ`,
with coordinates renumbered by `q`. -/
lemma exists_schur_eq_symPowMatrix {P : Parameters} {D : Data P} (q : D.X 0 ≃ Fin D.k)
    {τ : D.Φ} {b : ℕ} (hb : (if τ ∈ D.aPlaces then D.a else 0) = b) :
    ∃ ψ : WeylIndex (D.X 0) (fun _ : Unit ↦ D.columnCount τ) ≃ Monomials (Fin D.k) b,
      ∀ (c : ℂ) (z : Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount τ),
        c ^ b * schur (fun _ : Unit ↦ D.columnCount τ) (fun _ : Unit ↦ z) i j =
          symPowMatrix b (c • zᵀ.submatrix q.symm q.symm) (ψ j) (ψ i) := by
  have h_card : Fintype.card (D.X 0) = D.k := by simpa using Fintype.card_congr q
  have h_row : ∀ i > 0, i < Fintype.card (D.X 0) → D.columnCount τ i = if i = 1 then b else 0 := by
    -- by the definition of the weight `D.columnCount`, given the value `hb` of `b`
    grind only [columnCount]
  exact exists_equiv_schur_one_row_eq_symPowMatrix q.symm
    (D.nat_le_of_hasLogBound.trans_eq h_card.symm) h_row

/-- Let `q` number the `D.k` coordinates `D.X 0`, and let `t` number a set `Q` of a-places among the
infinite places `D.Φ` of `D.E`. At an a-place the weight `D.columnCount` is one row of length
`a = D.a`. So a basis index of the weight space splits, by `J`, into monomials of degree `a` at the
places `t s` and an index for the places outside `Q`. Let `z` be a family of matrices, one for each
place, which acts on the weight space by its Schur matrix (`schur`), and let `c s` be scalars. Then
`(∏ s, c s) ^ a` times this matrix is the tensor product of the transposed `a`-th symmetric powers
of the `c s • (z (t s))ᵀ`, in the numbering `q`, and the Schur matrix of `z` outside `Q`. -/
lemma exists_weylIndex_equiv {P : Parameters} {D : Data P} {N : ℕ} [NeZero N] {Q : D.Φ → Prop}
    [DecidablePred Q] (q : D.X 0 ≃ Fin D.k) (t : ZMod N ≃ Subtype Q)
    (h_aPlace : ∀ s : ZMod N, (t s).val ∈ D.aPlaces) :
    ∃ J : WeylIndex (D.X 0) D.columnCount ≃
        Exponents N D.k D.a × WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ,
      ∀ (c : ZMod N → ℂ) (z : D.Φ → Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) D.columnCount),
        (∏ s : ZMod N, c s) ^ D.a * schur D.columnCount z i j =
          schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ) (fun τ : {τ : D.Φ // ¬Q τ} ↦ z τ)
              (J i).2 (J j).2 *
            kroneckerPi
              (fun s : ZMod N ↦ symPowMatrix D.a (c s • (z (t s))ᵀ.submatrix q.symm q.symm))
              (J j).1 (J i).1 := by
  have h_place (s : ZMod N) :
      ∃ ψ : WeylIndex (D.X 0) (fun _ : Unit ↦ D.columnCount (t s).val) ≃ Monomials (Fin D.k) D.a,
        ∀ (c : ℂ) (z : Matrix (D.X 0) (D.X 0) ℂ)
          (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount (t s).val),
          c ^ D.a * schur (fun _ : Unit ↦ D.columnCount (t s).val) (fun _ : Unit ↦ z) i j =
            symPowMatrix D.a (c • zᵀ.submatrix q.symm q.symm) (ψ j) (ψ i) :=
    exists_schur_eq_symPowMatrix q (ite_eq_left (h_aPlace s))
  choose ψ hψ using h_place
  let J : WeylIndex (D.X 0) D.columnCount ≃
      Exponents N D.k D.a × WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ :=
    (Equiv.piEquivPiSubtypeProd Q _).trans
      ((t.piCongr fun s ↦ (ψ s).symm.trans (Equiv.piUnique _)).symm.prodCongr (Equiv.refl _))
  have hJ_fst (i : WeylIndex (D.X 0) D.columnCount) (s : ZMod N) : (J i).1 s = ψ s fun _ ↦
    i (t s) := rfl
  have hJ_snd (i : WeylIndex (D.X 0) D.columnCount) (τ : {τ : D.Φ // ¬Q τ}) : (J i).2 τ = i τ := rfl
  refine ⟨J, fun c z i j ↦ ?_⟩
  -- Both Schur matrices are products over places; split the places into `Q` and the others.
  rw [schur_apply_eq_prod .refl, schur_apply_eq_prod .refl,
    ← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_assoc, ← prod_pow,
    ← prod_mul_distrib, mul_comm]
  simp only [hψ, kroneckerPi, Matrix.of_apply, hJ_fst, hJ_snd]

/-- Let `S` be a set of infinite places of `E = D.E`. A place `τ` has a chosen complex embedding
`Φ τ`, and with `ιₚ : ℂ → ℂ_p` it induces a prime `inducedPlace τ` above `p`. Let `γ` be an
invertible matrix over `E` that lies in `GL(O_v)` for the conjugate `v` of each prime induced by an
a-place (`D.aPlaces`) in `S`. Embed `γ` by `Φ τ ∘ conj` at `τ`. Then its Schur matrix (`schur`), the
action on the factor at `S` of the weight space of weight `D.columnCount`, is an invertible matrix
over `embValRing`, the ring of complex numbers that are integral under `ιₚ`. -/
lemma exists_schur_eq_map {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Prop} [DecidablePred S] {γ : GL (D.X 0) D.E}
    (hγ : ∀ τ ∈ D.aPlaces, S τ →
      localGL (star (inducedPlace τ)) γ ∈ localIntGL (D.X 0) (star (inducedPlace τ))) :
    ∃ m : GL (WeylIndex (D.X 0) fun τ : Subtype S ↦ D.columnCount τ) embValRing,
      schur (fun τ : Subtype S ↦ D.columnCount τ)
          (fun τ : Subtype S ↦ γ.val.map ((Φ τ.val).comp conj)) =
        m.val.map embValRing.subtype := by
  have h_place (τ : Subtype S) : ∃ m : GL (D.X 0) embValRing,
      schur (fun _ : Unit ↦ D.columnCount τ) (fun _ ↦ γ.val.map ((Φ τ.val).comp conj)) =
        schur (fun _ : Unit ↦ D.columnCount τ) fun _ ↦ m.val.map embValRing.subtype := by
    by_cases hτ : τ.val ∈ D.aPlaces
    · -- The embedding `Φ τ ∘ conj` maps the valuation ring of its prime `v` into `embValRing`.
      let v : FinPlace D.E := placeOfEmb (weightEmbedding ιₚ τ.val)
      have h_star : star (inducedPlace τ.val) = v := (placeOfEmb_comp_star _).symm
      obtain ⟨m, hm⟩ : γ ∈ intGL (D.X 0) (valuationRingAt v).toSubring := by
        rw [← localGL_mem_localIntGL_iff, ← h_star]
        exact hγ τ hτ τ.2
      let ι : valuationRingAt v →+* embValRing :=
        ((Φ τ.val).comp conj).restrict _ _ fun _ ↦ (isEquiv_placeOfEmb _).le_one_iff_le_one.2
      refine ⟨GeneralLinearGroup.map ι m, ?_⟩
      rw [← hm]
      rfl
    · -- In degree `0` the Schur matrix does not depend on its argument: take the scalar `0`.
      have q : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0, Data.n])
      obtain ⟨ψ, hψ⟩ := exists_schur_eq_symPowMatrix q (ite_eq_right hτ)
      have h_const (z : Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) fun _ : Unit ↦ D.columnCount τ) :
          schur (fun _ : Unit ↦ D.columnCount τ) (fun _ ↦ z) i j = symPowMatrix 0 0 (ψ j)
            (ψ i) := by
        simpa using hψ 0 z i j
      exact ⟨1, Matrix.ext fun i j ↦ (h_const _ i j).trans (h_const _ i j).symm⟩
  choose m hm using h_place
  obtain ⟨M, hM⟩ : IsUnit (schur (fun τ : Subtype S ↦ D.columnCount τ) fun τ ↦ (m τ).val) := by
    simpa [weylRep] using (Group.isUnit m).map (weylRep (fun τ : Subtype S ↦ D.columnCount τ) 0)
  refine ⟨M, Matrix.ext fun i j ↦ ?_⟩
  rw [hM, ← schur_map .refl, schur_apply_eq_prod .refl, schur_apply_eq_prod .refl]
  simp only [hm]

section Columns

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]

omit [Fact p.Prime] [PadicPlace p] in
/-- On the definite space `D.X 0` the weight `(D.columnCount, D.lastEntry 0)` has no determinant
twist, so `weightRep` sends `γ` to the Schur matrix `schur D.columnCount` of the matrices `γ` with
entries mapped by `Φ τ ∘ conj`, applied to `v`. -/
lemma weightRep_column_apply (γ : U (stdSpace D.E (D.X 0)).J)
    (v : WeylIndex (D.X 0) D.columnCount → ℂ) :
    (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) γ v =
      schur D.columnCount (fun τ : D.Φ ↦ (γ : GL (D.X 0) D.E).val.map ((Φ τ).comp conj)) *ᵥ v := by
  simp [stdSpace_weightRep_apply, weylRep, lastEntry]

/-- The source form with given values in `embValRing`, the `p`-integral complex numbers, at the
representatives `ρ x` of the classes. -/
def sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x) :
    (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing) →ₗ[embValRing]
      D.SourceForm :=
  (freeLevelEquiv _ _ 1 D.classAut_levelX_zero_eq_bot hρ).symm.toLinearMap.restrictScalars _ ∘ₗ
    ((Algebra.linearMap embValRing ℂ).compLeft _).compLeft _

/-- The source form with values `F` takes the value `F x` at the representative of the class `x`. -/
lemma sourceFormOfValues_apply_rep {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (F : StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing)
    (x : StdClasses (D.levelX 0)) :
    (sourceFormOfValues hρ F).val.val (ρ x) = fun i : WeylIndex (D.X 0) D.columnCount ↦
      (F x i : ℂ) :=
  congrFun ((freeLevelEquiv _ _ 1 D.classAut_levelX_zero_eq_bot hρ).apply_symm_apply _) x

/-- Let `ρ` pick a matrix `ρ x` in each class `x`, a double coset for the rational points and the
level. The map `sourceFormOfValues hρ` sends a family of vectors over `embValRing` to the source
form with these values at the `ρ x`. If every `ρ x` is integral at the primes above `p`, then its
range is the module of integral source forms. -/
lemma range_sourceFormOfValues {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0),
      DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x)
    (hρ_int : ∀ x : StdClasses (D.levelX 0), ρ x ∈ integralAbove (D.X 0) p) :
    (sourceFormOfValues hρ).range = D.integralSourceForms := by
  have h_mem (φ : D.SourceForm) : φ ∈ D.integralSourceForms ↔
      ∀ g : Gf D.E (D.X 0), weylGauge D.columnCount (D.lastEntry 0) g (φ.val.val g) ≤ 1 := by
    change φ.val ∈ D.SourceForm ∧ GaugeLe 1 1 φ.val ↔ _
    simp [GaugeLe]
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · -- The gauge of a source form at `η * ρ x * u` equals its gauge at `ρ x`.
    rintro _ ⟨F, rfl⟩
    refine (h_mem _).2 fun g ↦ ?_
    obtain ⟨x, η, u, rfl⟩ := exists_eq_map_mul_rep_mul _ _ hρ g
    rw [levelSpace_smoothFormRep_apply (sourceFormOfValues hρ F).2, MonoidHom.one_apply, one_smul,
      weylGauge_mul_of_mem_integralAbove _ (stdLevel_le_localLevel (IsLevel.le u.2)),
        weylGauge_embFin,
      weylGauge_le_one_iff _ (hρ_int x), sourceFormOfValues_apply_rep]
    exact fun i ↦ (F x i).2
  · let F (x : StdClasses (D.levelX 0)) (i : WeylIndex (D.X 0) D.columnCount) : embValRing :=
      ⟨φ.val.val (ρ x) i, (weylGauge_le_one_iff _ (hρ_int x)).1 ((h_mem φ).1 hφ (ρ x)) i⟩
    exact ⟨F, levelSpace_ext_doubleCosets hρ (sourceFormOfValues_apply_rep hρ F)⟩

end Columns

/-! ### The bound for the scaled Hecke operator -/

/-- Let `Λ` be a marked set of primes above `p` and `l ∈ Λ`. Let `T` be a Frobenius cycle on the
valuation ring `W` of `l`: ring maps `T.embedding i` to `embValRing` for `i` modulo `N`, alternately
even and odd, each congruent modulo `p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp` and `P ^ N` the size of the residue field. Assume that `T.p = p` is not a unit,
that `t` numbers the a-places that induce `l` or `star l`, that `T.embedding i` is the embedding
`Φ (t i)`, composed with conjugation unless `i` is even, and that `heckeScalingExponent l` is `a`
times the number of even letters. With `k = D.k`, `a = D.a` and `r` the least natural number with
`D.m ≤ p ^ r` (`D.ceilLogLifts p`), assume the size conditions `IsLargeDegree`: `0 < r`, `2 r ≤ k`,
`0 < θ ≤ 1`, `a ^ 4 ≤ q` and `(N k log q / θ) ^ 5 P ^ (3 r) ≤ a`, where `q = P ^ N`. Let `Y` be the
scaled Hecke operator at `l`. Then `Y` preserves the module `M` of integral source forms, and for
every natural `j₀` the index of `Y M + p ^ j₀ M` in `M` divides `p ^ e` for a natural
`e ≤ (3 c + θ j₀) * dim`. Here `c = T.divisorConstant k a r = N a (P ^ (-2 r) + r ^ 2 / (k P))`, and
`dim` is the complex dimension of `D.SourceForm`. -/
lemma isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E} {N : ℕ} {W : ValuationSubring D.E} {θ : ℝ}
    {Q : D.Φ → Prop} [NeZero N] (hΛ : D.IsMarked Λ) (hlΛ : l ∈ Λ)
    (hW : W = (l.valuation D.E).valuationSubring) (T : FrobeniusCycle N W embValRing)
    (hp_nonunit : ¬IsUnit (T.p : embValRing)) (hTp : T.p = p) (t : ZMod N ≃ Subtype Q)
    (hQ : ∀ σ : D.Φ, Q σ ↔ σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l))
    (hι : ∀ (i : ZMod N) (x : W),
      T.embedding i x = (if T.isEven i then Φ (t i).val else (Φ (t i)).comp conj) x)
    (h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i})
    (h_size : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) θ) (j₀ : ℕ) :
    IsOntoUpToColength (T.p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hlΛ⟩)
      ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + θ * j₀) * Module.finrank ℂ
        D.SourceForm) := by
  -- Evaluation at representatives of the classes turns integral source forms into families of
  -- integral vectors, and the scaled Hecke operator into the edge Hecke operator of the edges at
  -- `l`.
  classical
  subst hW
  set r : ℕ := D.ceilLogLifts p
  have hr : r < D.k := by linarith [h_size.block_pos, h_size.two_mul_block_le]
  have hl : l.IsSplit := hΛ.isSplit hlΛ
  have hp_val : l.valuation D.E p = exp (-1) := hΛ.valuation_natCast_eq_exp_neg_one hlΛ
  have hK : maxCompactAt (D.X 0) l ≤ D.levelX 0 := hΛ.maxCompactAt_le_levelX hlΛ
  have := T.finite_residueField
  have : Fintype (ParahoricCosets (valuationRingAt l) D.k r) := .ofFinite _
  -- The edges, the splitting `J` of the weight space, and the integral matrices `m e` by which the
  -- rational parts of the edges act outside `Q`.
  have q : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0, Data.n])
  obtain ⟨C⟩ : Nonempty (HeckeEdges D.k p r (D.levelX 0) hl) :=
    nonempty_heckeEdges r (D.levelX 0) hl q (hΛ.natCast_mem_asIdeal hlΛ)
  have h_aPlace (i : ZMod N) : (t i).val ∈ D.aPlaces := ((hQ (t i)).1 (t i).2).1
  let H : Type := WeylIndex (D.X 0) fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ
  obtain ⟨J, hJ⟩ : ∃ J : WeylIndex (D.X 0) D.columnCount ≃ Exponents N D.k D.a × H,
      ∀ (c : ZMod N → ℂ) (z : D.Φ → Matrix (D.X 0) (D.X 0) ℂ)
        (i j : WeylIndex (D.X 0) D.columnCount),
        (∏ s : ZMod N, c s) ^ D.a * schur D.columnCount z i j =
          schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ) (fun τ ↦ z τ) (J i).2 (J j).2 *
            kroneckerPi (fun s : ZMod N ↦
              symPowMatrix D.a (c s • (z (t s))ᵀ.submatrix C.numbering.symm C.numbering.symm))
              (J j).1 (J i).1 :=
    exists_weylIndex_equiv C.numbering t h_aPlace
  have h_off (e : ClassEdges (D.levelX 0) l D.k r) :
      ∃ m : GL H embValRing,
        schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
          (fun τ ↦ (C.rationalPart e).val.val.map ((Φ τ.val).comp conj)) =
            m.val.map embValRing.subtype := by
    refine exists_schur_eq_map fun τ hτ hτQ ↦ ?_
    obtain ⟨h_ne, h_ne_star⟩ : inducedPlace τ ≠ l ∧ inducedPlace τ ≠ star l := by
      simpa [hQ, hτ] using hτQ
    exact C.localGL_rationalPart_mem_localIntGL e (by simpa using D.p_mem_inducedPlace τ)
      (star_involutive.eq_iff.not.2 h_ne_star) (by rwa [star_star])
  choose m hm using h_off
  let 𝓔 : EdgeCoordinates (valuationRingAt l) embValRing D.k r (StdClasses (D.levelX 0)) H :=
    { origin := C.origin
      originBasisChange := C.originBasisChange
      terminusBasisChange b := b.out⁻¹
      transition := m
      mk_terminusBasisChange_inv b := by rw [inv_inv, QuotientGroup.out_eq']
      eq_of_origin_eq := C.eq_of_origin_eq_of_mem_parahoric hp_val hK
        D.classAut_levelX_zero_eq_bot }
  let f : (StdClasses (D.levelX 0) → WeylIndex (D.X 0) D.columnCount → embValRing)
      →ₗ[embValRing] D.SourceForm := sourceFormOfValues C.mk_rep
  -- The matrix of a rational part on the weight space, times `p ^ heckeScalingExponent l`, is the
  -- term of its edge in the edge Hecke operator.
  have h_edge (x : StdClasses (D.levelX 0)) (b : ParahoricCosets (valuationRingAt l) D.k r)
      (i j : WeylIndex (D.X 0) D.columnCount) :
      (p : ℂ) ^ heckeScalingExponent l *
          schur D.columnCount (fun τ ↦ (C.rationalPart (x, b)).val.val.map ((Φ τ).comp conj)) i j =
        𝓔.transition (x, b) (J i).2 (J j).2 *
          (T.letterRep D.a (𝓔.originBasisChange (x, b)) * T.depthPower D.k D.a r *
            T.letterRep D.a (𝓔.terminusBasisChange b)) (J j).1 (J i).1 := by
    rw [h_exponent, pow_mul', ← prod_const, prod_filter, hJ, hm,
      kroneckerPi_symPowMatrix_eq_letterRep T hTp C.numbering D.a (fun i : ZMod N ↦ Φ (t i).val) hι
        (C.rationalPart_inv x b)]
    -- it remains to unfold the fields of `𝓔`
    rfl
  -- At the representative of `x` both operators are sums over the edges into `x`.
  have h_lift : hΛ.scaledHeckeOperator ⟨l, hlΛ⟩ ∘ₗ f = f ∘ₗ T.edgeHeckeOperator D.a J 𝓔 := by
    refine LinearMap.ext fun F ↦ levelSpace_ext_doubleCosets C.mk_rep fun x ↦ ?_
    change (p : ℂ) ^ heckeScalingExponent l •
        (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl r (f F).val).val (C.rep x) =
      (f (T.edgeHeckeOperator D.a J 𝓔 F)).val.val (C.rep x)
    have h_origin : C.origin = 𝓔.origin := rfl
    rw [C.heckeSplit_apply_rep hp_val hr hK (f F).2, sourceFormOfValues_apply_rep,
      edgeHeckeOperator_apply]
    -- In each coordinate, `h_edge` identifies the two matrix coefficients of every edge.
    ext i
    push_cast
    simp only [f, sourceFormOfValues_apply_rep, weightRep_column_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, mulVec, dotProduct, mul_sum, ← mul_assoc, h_edge, h_origin]
  have h_dim : (Module.finrank ℂ D.SourceForm : ℝ) =
      Nat.card (StdClasses (D.levelX 0)) * Nat.card (WeylIndex (D.X 0) D.columnCount) := by
    simp [finrank_levelSpace_smoothFormRep D.classAut_levelX_zero_eq_bot]
  rw [h_dim, ← range_sourceFormOfValues C.mk_rep C.rep_mem_integralAbove]
  exact T.elementary_divisors hp_nonunit h_size J 𝓔 f h_lift j₀

end New.Columns

end TwistedHeckeType

end GrhPort4

-- New.UpperBound.Divisibility.MarkOperator
section GrhPort5

/-!
# Elementary divisors of one scaled Hecke operator on the integral source forms

Let `l` be a place of a marked set `Λ` above a prime `p`, and write `o₀ = D.o₀ p`. This file
applies the theorem on elementary divisors, `New.FrobeniusCycle.elementary_divisors`, to the
normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`, acting on the integral
source forms `New.Data.integralSourceForms`. The a-places that induce `l` or its conjugate form one
orbit under the place named by `-p ^ o₀` (`New.Data.exists_orbit_of_mem_aPlaces`), where the place
named by an integer acts on infinite places by multiplication. This orbit gives a Frobenius cycle.

## Main definitions and results

* `New.Data.IsMarked.exists_frobeniusCycle`: such a Frobenius cycle exists.
* `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator`: the operator keeps the integral source
  forms and is onto modulo `p ^ j₀` up to a bounded colength.

Notions from other files:
* `New.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `New.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.integralSourceForms`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `New.FrobeniusCycle`: ring maps `T.embedding i : W → R` for `i` in `ℤ/N`, alternately even and
  odd, with `T.embedding (i + 1) ≡ T.embedding i ^ P` modulo `p`, where `P = p ^ frobExp` and the
  residue field of `W` has `P ^ N` elements.

## Relation to the literature

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

namespace New.Data

open Finset ZMod Nat Columns Parameters RingHom Module Real IsLocalization AtPrime NumberField

/-- Let `T` be a Frobenius cycle with `N` letters: a cycle of `N` ring maps from a local ring `W`,
each congruent modulo the prime `p = T.p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp`; put `q = P ^ N`, the size of the residue field. Let `13 ≤ p < D.x₁`, let
`0 < T.frobExp ≤ r`, where `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`,
let `N` be at most the number of infinite places, and let `D.m ≤ T.frobExp * N`. With `k = D.k`,
`a = D.a` and `θ = 1 / (m ^ 2 f)` for the numerical parameters `m = D.m`, `f = D.f` of the data, the
size conditions `IsLargeDegree` then hold: `0 < r`, `2 r ≤ k`, `0 < θ ≤ 1`, `a ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ a`. -/
theorem isLargeDegree_of_le_card {P : Parameters} (D : Data P) {N : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O) (h13 : 13 ≤ T.p)
    (hp : T.p < D.x₁) (hfrobExp_pos : 0 < T.frobExp)
    (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p)
    (hN_le : N ≤ Fintype.card D.Φ) (hm_le : D.m ≤ T.frobExp * N) :
    T.IsLargeDegree D.k D.a (D.ceilLogLifts T.p) (1 / (D.m ^ 2 * D.f)) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hq : T.q = T.p ^ (T.frobExp * N) := (pow_mul _ _ _).symm
  refine
    { block_pos := hfrobExp_pos.trans_le hfrobExp_le
      two_mul_block_le := D.nat_le_of_hasLogBound
      proportion_pos := one_div_pos.2 (HasLogBound.pos D)
      proportion_le_one := D.le_of_hasLogBound
      degree_pow_le := ?_
      le_degree := ?_ }
  · -- `q = p ^ (frobExp * N) ≥ 3 ^ m ≥ exp m ≥ exp (logB * 5)`
    have h_three : 3 ^ D.m ≤ T.q := by
      rw [hq]
      exact (Nat.pow_le_pow_right (by norm_num) hm_le).trans (Nat.pow_le_pow_left (by lia) _)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    calc (D.a : ℝ) ^ 4 ≤ exp (D.logB * 5) := D.le_of_hasLogBound
      _ ≤ exp 1 ^ D.m := (exp_le_exp.2 D.le_of_hasLogBound).trans_eq (exp_one_pow _).symm
      _ ≤ 3 ^ D.m := by grw [exp_one_lt_three.le]
      _ ≤ T.q := mod_cast h_three
  · -- `log q ≤ frobExp N log x₁` and `T.P ^ (3 * ceilLogLifts p) ≤ √b`, since `p < x₁`.
    -- The final bound compares magnitudes; it uses `hfrobExp_upper` and `hN_upper`.
    have hfrobExp_upper : D.HasLogUpper T.frobExp (Real.log D.logX₁) :=
      D.hasLogUpper_of_le hfrobExp_le
    have hN_upper : D.HasLogUpper N (11 * D.logX + (Real.log D.logB / 5 + P.constantBound)) :=
      D.hasLogUpper_of_le hN_le
    have h_logX₁ : 0 < D.logX₁ := HasLogBound.pos D
    have h_log : Real.log T.q ≤ T.frobExp * N * D.logX₁ := by
      rw [hq, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      gcongr
      exact (log_le_iff_le_exp (by positivity)).2 hp.le
    have h_pow : (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) ≤ √D.b := by
      have h_exp : T.frobExp * (3 * D.ceilLogLifts T.p) ≤ 3 * l₀ D.towerExp ^ 2 := by
        grw [hfrobExp_le, (ceilLogLifts_le_l₀ : D.ceilLogLifts T.p ≤ l₀ D.towerExp), sq,
          mul_left_comm]
      calc (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) = D.x₁ ^
             (T.frobExp * (3 * D.ceilLogLifts T.p)) :=
            (pow_mul _ _ _).symm
        _ ≤ D.x₁ ^ (3 * l₀ D.towerExp ^ 2) := pow_le_pow_right₀ (one_le_exp h_logX₁.le) h_exp
        _ ≤ √D.b := D.x₁_pow_le_sqrt_b
    calc ((N : ℝ) * D.k * Real.log T.q / (1 / (D.m ^ 2 * D.f))) ^ 5 *
          (T.P : ℝ) ^ (3 * D.ceilLogLifts T.p)
        ≤ ((N : ℝ) * D.k * (T.frobExp * N * D.logX₁) / (1 / (D.m ^ 2 * D.f))) ^ 5 * √D.b := by
          grw [h_log, T.p.cast_pow, hp, h_pow]
      _ ≤ (D.a : ℝ) := D.le_of_hasLogBound

/-- For a Frobenius cycle with `N = ℓ + ℓ` letters, prime `p = T.p` and `P = p ^ T.frobExp`, where
`0 < T.frobExp ≤ r` and `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`, the
divisor constant `c = T.divisorConstant D.k a r = N a (P ^ (-2 r) + r ^ 2 / (k P))` for `k = D.k`
and `a = D.a` satisfies `3 c ≤ 12 a ℓ / (m p)`, with `m = D.m`. -/
theorem three_mul_divisorConstant_le {P : Parameters} (D : Data P) {N ℓ : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O)
    (hfrobExp_pos : 0 < T.frobExp) (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p) (hℓ : ℓ + ℓ = N) :
    3 * T.divisorConstant D.k D.a (D.ceilLogLifts T.p) ≤ 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
  -- Each of the two terms of the bracket in `T.divisorConstant` is at most `1 / (m p)`.
  have : Fact T.p.Prime := ⟨T.prime⟩
  set r : ℕ := D.ceilLogLifts T.p
  have hp_pos : (0 : ℝ) < T.p := mod_cast T.prime.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk_pos : (0 : ℝ) < D.k := HasLogBound.pos D
  have hp_le : T.p ≤ T.P := Nat.le_self_pow hfrobExp_pos.ne' T.p
  have hP_pos : (0 : ℝ) < T.P := hp_pos.trans_le (mod_cast hp_le)
  have h_first : D.m * T.p ≤ T.P ^ (2 * r) :=
    calc D.m * T.p ≤ T.p ^ r * T.p ^ r :=
          Nat.mul_le_mul (le_pow_clog T.prime.one_lt D.m)
            (Nat.le_self_pow (hfrobExp_pos.trans_le hfrobExp_le).ne' T.p)
      _ = T.p ^ (2 * r) := by rw [two_mul, pow_add]
      _ ≤ T.P ^ (2 * r) := Nat.pow_le_pow_left hp_le _
  have h_second : (r ^ 2 / (D.k * T.P) : ℝ) ≤ 1 / (D.m * T.p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul (D.le_of_hasLogBound : (r ^ 2 * D.m : ℝ) ≤ D.k) (mod_cast hp_le) hp_pos.le
      hk_pos.le
  calc 3 * T.divisorConstant D.k D.a r
      = 3 * (N * D.a * (1 / T.P ^ (2 * r) + r ^ 2 / (D.k * T.P))) := by
        rw [FrobeniusCycle.divisorConstant]
    _ ≤ 3 * (N * D.a * (1 / (D.m * T.p) + 1 / (D.m * T.p))) := by
      gcongr
      exact_mod_cast h_first
    _ = 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
      rw [show (N : ℝ) = ℓ + ℓ by exact_mod_cast hℓ.symm]
      push_cast
      ring

/-- Let `p` be inert in the imaginary quadratic field of discriminant datum `P.d`
(`chiK P.d p = -1`), let `o₀` be odd, let `τ` be an a-place and let `N` be the order of the `o₀`-th
power of the place named by `-p`. Then some injective family `t` of places, indexed modulo `N`, goes
from each member to the next by multiplication with the place named by `-p ^ o₀` and consists of
exactly the a-places that induce the same prime as `τ` or its conjugate prime. -/
theorem exists_orbit_of_mem_aPlaces {P : Parameters} {p : ℕ} (D : Data P) [Fact p.Prime]
    [PadicPlace p]
    (h_inert : chiK P.d p = -1) (ho₀_odd : Odd (D.o₀ p)) {τ : D.Φ} (hτ : τ ∈ D.aPlaces)
    [NeZero (orderOf (D.placeOfInt (-p) ^ D.o₀ p))] :
    ∃ t : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p)) → D.Φ,
      t.Injective ∧
      (∀ i : ZMod (orderOf (D.placeOfInt (-p) ^ D.o₀ p)),
        t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ)) := by
  set o : ℕ := D.o₀ p
  let c : D.Φ := D.placeOfInt (-p) ^ o
  refine ⟨fun i ↦ c ^ i.val * τ, fun _ _ ↦ ?_, fun i ↦ ?_, fun σ ↦ ?_⟩
  · simp [c, pow_inj_mod, ← natCast_eq_natCast_iff']
  · simp [← ho₀_odd.neg_pow, ← placeOfInt_pow, c, _root_.pow_succ', val_add, val_one_eq_one_mod,
      mul_assoc]
  · -- The places inducing `inducedPlace τ` or its conjugate are the `placeOfInt (-p) ^ i * τ`, and
    -- such a place is an a-place exactly if `o ∣ i`.
    have h_aPlace_iff (i : ℕ) : D.placeOfInt (-p) ^ i * τ ∈ D.aPlaces ↔ o ∣ i := by
      simp_all [o, aPlaces, o₀, orderOf_dvd_iff_pow_eq_one]
    have h_range : σ ∈ Set.range (fun i : ZMod (orderOf c) ↦ c ^ i.val * τ) ↔
        ∃ k : ℕ, D.placeOfInt (-p) ^ (o * k) * τ = σ := by
      simp [natCast_zmod_surjective.exists, c, pow_mul]
    rw [h_range, inducedPlace_eq_or_star_iff h_inert]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(h_aPlace_iff _).2 (dvd_mul_right o k), o * k, rfl⟩
    · rintro ⟨h_mem, i, rfl⟩
      obtain ⟨k, rfl⟩ := (h_aPlace_iff i).1 h_mem
      exact ⟨k, rfl⟩

section Ring

open ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

open scoped Classical in
/-- The embedding at the infinite place `σ`, composed with conjugation if `σ` does not induce the
prime `l`. -/
noncomputable def embeddingToward (l : FinPlace D.E) (σ : D.Φ) : D.E →+* ℂ :=
  if inducedPlace σ = l then Φ σ else (Φ σ).comp conj

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` induces `l`. -/
lemma placeOfEmb_embeddingToward {σ : D.Φ} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    placeOfEmb (ιₚ.comp (embeddingToward l σ)) = l := by
  rw [embeddingToward]
  split_ifs with h
  · exact h
  · rw [← comp_assoc, placeOfEmb_comp_star]
    exact star_eq_iff_star_eq.1 (hσ.resolve_left h).symm

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` maps the valuation ring of `l`
into `embValRing`. -/
lemma embeddingToward_mem_embValRing {σ : D.Φ} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    {x : D.E} (hx : x ∈ l.valuationSubringAtPrime D.E) : embeddingToward l σ x ∈ embValRing := by
  rw [l.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← placeOfEmb_embeddingToward hσ] at hx
  exact (isEquiv_placeOfEmb (ιₚ.comp (embeddingToward l σ))).le_one_iff_le_one.2 hx

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. -/
noncomputable def letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    l.valuationSubringAtPrime D.E →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

lemma coe_letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (x : l.valuationSubringAtPrime D.E) : (letterEmbedding σ hσ x : ℂ) = embeddingToward l σ x :=
  rfl

lemma not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using norm_p_lt_one

/-- Let `D` be data for the parameters `P`, let `p` be inert in the imaginary quadratic field, let
`l` be a split finite place of `D.E` and let `e` be odd. The infinite places form a group `(ℤ/q₁)ˣ`,
in which an integer prime to `q₁` names its class; let `σ'` be the product of `σ` and the place
named by `-p ^ e`, and let the primes induced by both through `ιₚ : ℂ → ℂ_p` be `l` or its
conjugate. For every `x` in the valuation ring of `l`, the image of `x` under `letterEmbedding σ'`
is congruent modulo `p` to the `p ^ e`-th power of its image under `letterEmbedding σ`. -/
lemma dvd_letterEmbedding_sub_pow {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : D.Φ} (h_next : σ' = D.placeOfInt (-p ^ e) * σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime D.E) :
    (p : embValRing) ∣ letterEmbedding σ' hσ' x - letterEmbedding σ hσ x ^ p ^ e := by
  -- Reduce modulo `p`. It is enough to compare the two ring maps on the integers of `E`. There
  -- the automorphism `g` named by `-p ^ e` satisfies `g a ≡ (star a) ^ p ^ e`.
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 D.E →+* l.valuationSubringAtPrime D.E := algebraMap _ _
  let ψ : 𝓞 D.E →+* embValRing ⧸ Ideal.span {(p : embValRing)} :=
    (red.comp (letterEmbedding σ hσ)).comp j
  let g : 𝓞 D.E →+* 𝓞 D.E := galOfPlaceInt (P.placeOfInt D.towerExp (-p ^ e))
  have h_frob (a : 𝓞 D.E) : ψ (g a) = ψ (star a) ^ p ^ e := by
    have h_dvd : ψ p ∣ ψ (star a ^ p ^ e - g (star (star a))) :=
      map_dvd ψ (natCast_dvd_pow_sub_galOfPlaceInt_star h_inert he (star a))
    have hp_zero : ψ p = 0 := (map_natCast ψ p).trans (CharP.cast_eq_zero _ p)
    rwa [hp_zero, zero_dvd_iff, map_sub, map_pow, star_star, sub_eq_zero, eq_comm] at h_dvd
  -- Exactly one of `σ` and `σ'` induces `l`, so exactly one embedding is conjugated.
  have h_shift (a : 𝓞 D.E) :
      letterEmbedding σ' hσ' (j (star a)) = letterEmbedding σ hσ (j (g a)) := by
    have hl_ne : star l ≠ l := hl
    have h_conj : inducedPlace σ' = star (inducedPlace σ) := by
      rw [h_next, D.inducedPlace_neg_pow_mul_of_odd h_inert he]
    have h_emb : Φ σ (g a : D.E) = Φ σ' a := by
      rw [h_next, mul_comm _ σ, phi_mul]
      rfl
    ext
    rw [coe_letterEmbedding, coe_letterEmbedding, embeddingToward, embeddingToward, h_conj]
    obtain h | h := hσ
    · rw [h, ite_eq_right hl_ne, ite_eq_left rfl]
      change Φ σ' (star (star (a : D.E))) = Φ σ (g a : D.E)
      rw [star_star, h_emb]
    · rw [h, star_star, ite_eq_left rfl, ite_eq_right hl_ne]
      change Φ σ' (star (a : D.E)) = Φ σ (star (g a : D.E))
      rw [map_star_complex, map_star_complex, h_emb]
  have h_hom : red.comp (letterEmbedding σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (letterEmbedding σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    obtain ⟨b, rfl⟩ : ∃ b : 𝓞 D.E, star b = a := star_involutive.surjective a
    change red (letterEmbedding σ' hσ' (j (star b))) = ψ (star b) ^ p ^ e
    rw [h_shift, ← h_frob b]
    rfl
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

omit [PadicPlace p] in
/-- Let `p` be exceptional: inert in the imaginary quadratic field, not `±1` modulo the number `D.m`
of lifts, and with `D.o₀ p` odd and at most `D.ceilLogLifts p`. Then the residue field of a prime
`l` of `D.E` above `p` has `p ^ o` elements, where `o = orderOf (D.placeOfInt (-p))` is the order of
the infinite place named by `-p`. -/
lemma IsExceptional.card_residueField (h_served : D.IsExceptional p)
    (hpl : (p : 𝓞 D.E) ∈ l.asIdeal) :
    Nat.card (IsLocalRing.ResidueField (l.valuationSubringAtPrime D.E)) =
      p ^ orderOf (D.placeOfInt (-p)) := by
  have h_even : 2 ∣ orderOf (D.placeOfInt (-p)) := D.m_even.two_dvd.trans h_served.m_dvd_orderOf
  calc Nat.card (IsLocalRing.ResidueField (l.valuationSubringAtPrime D.E))
      = l.q := by
        rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
        exact (Nat.card_congr
          (equivQuotMaximalIdeal l.asIdeal (l.valuationSubringAtPrime D.E)).toEquiv).symm
    _ = p ^ (orderOf (D.placeOfInt (-p))).lcm 2 :=
      q_eq_pow_lcm_of_inert hpl h_served.chiK_eq_neg_one
    _ = p ^ orderOf (D.placeOfInt (-p)) := by rw [Nat.lcm_eq_left h_even]

/-- Let `Λ` be a marked set for `p`, let `l ∈ Λ`, and let `o₀ = D.o₀ p`, the order modulo `q₀` of
the place named by the integer `-p`. Let `o₀ N` be the order of this place itself, and let `t i`,
for `i` modulo `N`, be infinite places that induce `l` or its conjugate, with `t (i + 1)` the place
named by `-p ^ o₀` times `t i`. Then the maps `New.Data.letterEmbedding (t i)` from the valuation
ring of `l` to the ring `embValRing` of `p`-integral complex numbers form a Frobenius cycle for the
prime `p` and the exponent `o₀`: each is congruent modulo `p` to the `p ^ o₀`-th power of the one
before, and a letter `i` is flagged as even (`isEven`) exactly if `t i` induces `l`, so parities
alternate. -/
theorem IsMarked.exists_frobeniusCycle {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    {N : ℕ} (h_order : orderOf (D.placeOfInt (-p)) = D.o₀ p * N) {t : ZMod N → D.Φ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i)
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
      T.p = p ∧
      T.frobExp = D.o₀ p ∧
      (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
      ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) := by
  classical
  obtain ⟨h_inert, -, h_odd, -⟩ : D.IsExceptional p := hΛ.isExceptional
  have h_split : l.IsSplit := hΛ.isSplit hl
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out hΛ.isSmallNonsplit.2
  obtain ⟨w, hw⟩ : ∃ w : ℂ, p = w ^ 2 := (Complex.isSquare p).exists_sq
  have hw_mem : w ∈ embValRing := by simpa [hw, pow_le_one_iff] using natCast_mem embValRing p
  refine ⟨{
    p := p
    frobExp := D.o₀ p
    embedding i := letterEmbedding (t i) (ht_ind i)
    isEven i := decide (inducedPlace (t i) = l)
    sqrtPrime := ⟨w, hw_mem⟩
    prime := Fact.out
    five_le_P := (by lia : 5 ≤ p).trans (Nat.le_self_pow h_odd.pos.ne' p)
    sqrtPrime_sq := Subtype.ext hw.symm
    frobenius_congr i := dvd_letterEmbedding_sub_pow h_inert h_split h_odd (ht_succ i) _ _
    isEven_succ i := ?_
    card_residueField := ?_ }, rfl, rfl, fun i ↦ decide_eq_true_iff, fun i ↦ rfl⟩
  · -- Multiplication with the place named by `-p ^ o₀` exchanges `l` and `star l`.
    rw [ht_succ, D.inducedPlace_neg_pow_mul_of_odd h_inert h_odd]
    obtain h | h := ht_ind i <;> simp [h, h_split]
  · rw [hΛ.isExceptional.card_residueField (hΛ.natCast_mem_asIdeal hl), h_order, pow_mul]

end Ring

/-- Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural
number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `D.columnCount`
and level `D.levelX 0`; it is `p ^ A` times the Hecke operator of index `r` at `l`, where
`A = D.heckeScalingExponent l` is `D.a` times the number of a-places inducing `l` and
`r = D.ceilLogLifts p` is least with `m ≤ p ^ r`. It maps the module of integral source forms (gauge
at most `1`) to itself, and it is onto modulo `p ^ j₀` up to an index dividing `p ^ i` for some
natural `i ≤ (12 A / (m p) + j₀ / (m ^ 2 f)) * dim`, the divisions being those of real numbers. Here
`m = D.m` and `f = D.f` are the numerical parameters of `D`, and `dim` is the complex dimension of
`D.SourceForm`. -/
theorem IsMarked.isOntoUpToColength_scaledHeckeOperator {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j₀ : ℕ)
    {l : FinPlace D.E} (hl : l ∈ Λ) :
    IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
      ((12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * j₀) *
        finrank ℂ D.SourceForm) := by
  classical
  -- The a-places that induce `l` or `star l` form one orbit `t` under the place named by `-p ^ o₀`.
  -- Apply the bound for the edge Hecke operator to the Frobenius cycle of this orbit.
  have h_orbits : D.HasExceptionalOrbits p := hΛ.isExceptional.hasExceptionalOrbits
  have h_odd : Odd (D.o₀ p) := h_orbits.odd_o₀
  obtain ⟨hp_lt, h_nonsplit⟩ : D.IsSmallNonsplit p := hΛ.isSmallNonsplit
  obtain ⟨τ, hτ, hτl⟩ : ∃ τ ∈ D.aPlaces, inducedPlace τ = l := hΛ.induced_by_aPlace l hl
  set N : ℕ := orderOf (D.placeOfInt (-p) ^ D.o₀ p) with hN_def
  have hN : orderOf (D.placeOfInt (-p)) = D.o₀ p * N := by
    have h_dvd : D.o₀ p ∣ orderOf (D.placeOfInt (-p)) := orderOf_map_dvd _ _
    rw [hN_def, orderOf_pow_of_dvd h_odd.pos.ne' h_dvd, Nat.mul_div_cancel' h_dvd]
  have : NeZero N := .of_pos (orderOf_pos _)
  obtain ⟨t, ht_inj, ht_succ, ht_range⟩ : ∃ t : ZMod N → D.Φ, t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ, σ ∈ Set.range t ↔
        σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l) := by
    simpa only [hτl] using D.exists_orbit_of_mem_aPlaces hΛ.isExceptional.chiK_eq_neg_one h_odd hτ
  have ht_ind (i : ZMod N) : inducedPlace (t i) = l ∨ inducedPlace (t i) = star l :=
    ((ht_range _).1 ⟨i, rfl⟩).2
  obtain ⟨T, hT_p, hT_o₀, hT_even, hT_ι⟩ :
      ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
        T.p = p ∧ T.frobExp = D.o₀ p ∧
        (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
        ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) :=
    hΛ.exists_frobeniusCycle hl hN ht_succ ht_ind
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using not_isUnit_natCast_embValRing
  have hι (i : ZMod N) (x : l.valuationSubringAtPrime D.E) :
      T.embedding i x = (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd D.E)) x := by
    simp only [hT_ι, hT_even, coe_letterEmbedding, embeddingToward]
  have h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} := by
    have h_image : {σ ∈ D.aPlaces | inducedPlace σ = l} = image t {i : ZMod N | T.isEven i} := by
      ext σ
      simp only [mem_filter, mem_image, mem_univ, true_and, hT_even]
      constructor
      · rintro ⟨hσ_top, hσ_ind⟩
        obtain ⟨i, rfl⟩ : σ ∈ Set.range t := (ht_range σ).2 ⟨hσ_top, .inl hσ_ind⟩
        exact ⟨i, hσ_ind, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨((ht_range (t i)).1 ⟨i, rfl⟩).1, hi⟩
    rw [heckeScalingExponent, h_image, card_image_of_injective _ ht_inj]
  have hfrobExp_pos : 0 < T.frobExp := h_odd.pos.trans_eq hT_o₀.symm
  have hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p := by
    simpa only [hT_o₀, hT_p] using h_orbits.o₀_le_ceilLogLifts
  have h_large : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f)) := by
    have hm : D.m ≤ T.frobExp * N :=
      (le_of_dvd (orderOf_pos _) h_orbits.m_dvd_orderOf).trans_eq (by rw [hN, hT_o₀])
    have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out h_nonsplit
    rw [← hT_p] at h13 hp_lt
    simpa only [hT_p] using
      D.isLargeDegree_of_le_card T h13 hp_lt hfrobExp_pos hfrobExp_le orderOf_le_card_univ hm
  have h_cost : 3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤
      12 * D.heckeScalingExponent l / (D.m * p) := by
    simpa only [hT_p, h_exponent] using
      D.three_mul_divisorConstant_le T hfrobExp_pos hfrobExp_le T.card_isEven_add_self
  -- The constant of the Frobenius cycle is at most the stated one.
  obtain ⟨h_stable, i, hi, h_index⟩ :
      IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
        ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + 1 / (D.m ^ 2 * D.f) * j₀) *
          finrank ℂ D.SourceForm) := by
    simpa only [hT_p] using Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle hΛ hl
      l.valuationSubringAtPrime_eq_valuationSubring T h_nonunit hT_p (.ofInjective t ht_inj)
      ht_range hι h_exponent h_large j₀
  exact ⟨h_stable, i, hi.trans (by grw [h_cost]), h_index⟩

end New.Data

end GrhPort5

-- New.UpperBound.Objects.CharactersAtLevel
section GrhPort6

/-!
# Characters of the lifts of the chain above the level N

This file shows that the characters of the lifts of the chain are unramified above the level `N`.
It identifies the character given by `New.rankTwist` and `New.AutChar.spaceChar` with a base
change. It also moves scalings at the primes dividing π, which lie above `N`, through chains of
lifts. A chain whose data at one lift are fixed by such a scaling annihilates the forms `ψ - z ψ`.

## Main definitions and results

* `New.Data.spaceChar_rankTwist`: `New.rankTwist` followed by `New.AutChar.spaceChar` gives the base
  change of the character of a lift.
* `New.Data.tensorChainLift_eq_zero_of_ramified`: for the chosen scaling `z_w` at a prime `w`
  dividing `π` and a tensor `t` of the data of the first `m` lifts, take `j < m` such that
  `ω(1, z_w)` on the factor of the lift from stage `j` to stage `j + 1` fixes `t`. Then the chain
  with the data `t` vanishes on the ramified source forms (`New.Data.ramifiedSourceForms`).

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

namespace New.Data

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ)

/-- Let `ν_j = D.chainChar ϑ j` be the character of `U(1)(𝔸)` used, for `j ≥ 1`, by the lift from
`X_{j-1}` to `X_j`. At a place `w` of `E` above the level `N`, the twist `rankTwist ν_j n`
(`ν_j` times `upsilonU1 ^ ⌊#n / 2⌋`) has a base change whose finite part is trivial on the local
units at `w`. -/
lemma charUnramifiedAt_rankTwist_of_N_mem (n : Type*) [Fintype n] (w : FinPlace D.E)
    (hw_N : ↑D.N ∈ w.asIdeal) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) n).baseChange.finPart w := by
  -- The tame part `D.liftTamePart` is trivial at `w` and `star w`, as places above `N` are neither
  -- chosen places (`not_isChosen_of_N_mem`) nor in `ϑ.Q`.
  have hQ (v : FinPlace D.E) (hv : ↑D.N ∈ v.asIdeal) : v ∉ ϑ.Q := fun hvQ ↦
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hvQ)).right.right hv
  apply D.hasWeight_liftChar.hasWeight_rankTwist.charUnramifiedAt <;>
    simp [liftTamePart, not_isChosen_of_N_mem, ϑ.tamePart_eq_one, hQ, hw_N, TameChar.pow]

/-- Let ν = `D.chainChar ϑ i` be the character of U(1)(𝔸) used, for i ≥ 1, by the lift from X_{i-1}
to X_i with the twist ϑ. Applying `New.rankTwist` for X_j and then `New.AutChar.spaceChar` in rank
|X_j| to ν gives the Hecke character x ↦ ν(x/x̄), as |X_j| is even. -/
lemma spaceChar_rankTwist (i : ℕ) :
    (rankTwist (D.chainChar ϑ i) (D.X j)).spaceChar (Fintype.card (D.X j)) =
      (D.chainChar ϑ i).baseChange := by
  have h_even : Even (Fintype.card (D.X j)) := by grind [card_X, n]
  exact Exchange.spaceChar_rankTwist h_even.two_dvd

section Scalings

open TensorProduct

variable (w : D.piNPlaces)

/-- The finite adelic unitary groups of the definite spaces `X_j` and `X_{j+1}` act by the twisted
Weil action `ω` on the data of the theta lift `D.liftKernel ϑ j` from forms on `X_j` to forms on
`X_{j+1}`, twisted by the tame character `ϑ`. Let `w` be a prime dividing `π = D.piN`, the integer
of `E` with `π π̄ = N` for the level `N = D.N`, and `z` a scaling at `w`. Then the pair of scalars
`(z, z)` acts trivially. -/
lemma liftKernel_omega_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    (D.liftKernel ϑ j).ω (scalarFin (D.X j) z, scalarFin (D.X (j + 1)) z) = 1 := by
  -- The pair fixes every linear map from `X_j` to `X_{j+1}`, and the characters of the lift are
  -- unramified above `N`.
  have h_split : star w.val ≠ w.val :=
    (ne_of_mem_of_not_mem w.property (D.isSplitLevel_piNPlaces.star_notMem _ w.property)).symm
  have hN_mem : ↑D.N ∈ w.val.asIdeal := D.isSplitLevel_piNPlaces.natCast_level_mem _ w.property
  have h_det (n m : Type) [Fintype n] [Fintype m] [DecidableEq m] (s : m → ℤˣ) :
      (rankTwist (D.chainChar ϑ (j + 1)) n).val (detFin s (scalarFin m z)) = 1 :=
    (D.charUnramifiedAt_rankTwist_of_N_mem ϑ (j + 1) n w hN_mem).det_maxCompactAt_eq_one h_split
      (D.scalarFin_mem_maxCompactAt_of_isScalingAt w m hz)
  simp [liftKernel_ω, Seesaw.pairWeilFinite_scalarFin, Prod.mk_one_one, h_det]

/-- Each lift of the chain commutes with the scalings at a prime `w` dividing `π`: for a scaling `z`
at `w`, a datum `Φ` of the lift from stage `j` to stage `j + 1` and a form `φ` of stage `j`, the
lift of the translate of `φ` by `z` is the translate by `z` of the lift of `φ`. -/
theorem liftKernel_lift_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    (Φ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) φ) =
      algFormRep D.columnCount (D.lastEntry (j + 1)) (scalarFin (D.X (j + 1)) z)
        ((D.liftKernel ϑ j).lift Φ φ) := by
  rw [← (D.liftKernel ϑ j).lift_equivariant (scalarFin (D.X j) z),
    D.liftKernel_omega_scaling ϑ j w hz, Module.End.one_apply]

/-- The lift from stage `j` to stage `j + 1` takes forms `ψ - z ψ`, for a scaling `z` at a prime
`w` dividing `π`, to forms of the same kind: the lift of `ψ - z ψ` is `χ - z χ` for the lift `χ`
of `ψ`. -/
theorem liftKernel_lift_sub_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    (Φ : (D.homX j).finitePart) (ψ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (ψ - algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) ψ)
      =
      (D.liftKernel ϑ j).lift Φ ψ -
        algFormRep D.columnCount (D.lastEntry (j + 1)) (scalarFin (D.X (j + 1)) z)
          ((D.liftKernel ϑ j).lift Φ ψ) := by
  rw [map_sub, D.liftKernel_lift_scaling ϑ j w hz]

/-- Let `z` be a scaling at a prime `w` dividing `π`, and let `Φ` be a datum fixed by `ω(1, z)`.
Then the lift from stage `j` to stage `j + 1` with datum `Φ` sends `ψ - z ψ` to `0` for every form
`ψ` of stage `j`, where `z ψ` is the right translate of `ψ` by `z`. -/
theorem liftKernel_lift_sub_scaling_eq_zero {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    {Φ : (D.homX j).finitePart}
    (h_fix : (D.liftKernel ϑ j).ω (1, scalarFin (D.X (j + 1)) z) Φ = Φ) (ψ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (ψ - algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) ψ)
      =
      0 := by
  -- `ω(1, z)` on the datum translates the lift by `z`; as it fixes `Φ`, `z` fixes the lift of `ψ`.
  have h_lift_fixed : (D.liftKernel ϑ j).lift Φ ψ = algFormRep D.columnCount (D.lastEntry (j + 1))
      (scalarFin (D.X (j + 1)) z) ((D.liftKernel ϑ j).lift Φ ψ) := by
    simpa [h_fix] using (D.liftKernel ϑ j).lift_equivariant 1 (scalarFin (D.X (j + 1)) z) Φ ψ
  rw [D.liftKernel_lift_sub_scaling ϑ j w hz, ← h_lift_fixed, sub_self]

/-- Let `t` be a tensor of data of the first `m` lifts, so that `TensorChain.lift` is the composite
of these lifts, extended linearly in `t`. Let `z` be a scaling at a prime `w` dividing `π = D.piN`,
the integer of `E` with `π π̄ = N` for the level `N = D.N`, and let `j < m`. If `ω(1, z)`, acting on
factor `j` alone, fixes `t`, then the chain with data `t` sends `ψ - z ψ` to `0` for every algebraic
form `ψ` on `X_0`. -/
theorem tensorChainLift_sub_scaling_eq_zero {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m) {z : unitary (𝔸f D.E)}
    (hz : D.IsScalingAt w z)
    (h_fix : TensorChain.map (fun i : ℕ ↦
      if i = j then (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) z) else 1) m t = t)
    (ψ : D.FormX 0) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift)
      (ψ - algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) ψ) m t = 0 := by
  -- `ω(1, z)` on factor `j` inserts `z` after lift `j`; move it to the source.
  have h_moved : TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift)
        (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) ψ) m t =
      TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift) ψ m t :=
    TensorChain.lift_algFormRep_of_map_eq (D.liftKernel ϑ)
      (z := fun i : ℕ ↦ scalarFin (D.X i) z) (fun i ↦ D.liftKernel_omega_scaling ϑ i w hz) hj h_fix
        ψ
  rw [TensorChain.lift_sub, h_moved, sub_self]

/-- Let `w` be a prime dividing `π = D.piN`, the integer of `E` with `π π̄ = N` for the level
`N = D.N`, let `t` be a tensor of data of the first `m` lifts, and let `j < m`. If `ω(1, z_w)`,
acting on factor `j` alone, fixes `t`, then the chain of lifts with data `t` annihilates the
ramified source forms: the forms on `X_0` of level `D.levelX 0` whose translates by `z_v ^ k`,
`0 ≤ k < N - 1`, have sum `0` for each prime `v` dividing `π`, where `z_v = D.scalingGenerator v` is
the chosen scaling at `v` (integral, `1` off `v` and `v̄`, of order `N - 1` modulo `v`). -/
theorem tensorChainLift_eq_zero_of_ramified {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m)
    (h_fix : TensorChain.map (fun i : ℕ ↦ if i = j then
      (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) (D.scalingGenerator w)) else 1) m t = t)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift) φ.val m t = 0 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.SourceForm, φ.val =
      ψ.val - algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator w))
        ψ.val :=
    D.exists_eq_sub_scalingGenerator w hφ
  rw [hψ]
  exact D.tensorChainLift_sub_scaling_eq_zero ϑ w hj t (D.isScalingAt_scalingGenerator w) h_fix ψ

/-- For each `l`, the finite adelic unitary groups of the definite spaces `X_l` and `X_{l+1}` act
by the twisted Weil action `ω` on the data (Schwartz functions in `(D.homX l).finitePart`) of the
theta lift `D.liftKernel ϑ l` from forms on `X_l` to forms on `X_{l+1}`, twisted by the tame
character `ϑ`.
Let `τ i` lie in the tensor product of the data for `l = 2 i` and `l = 2 i + 1`, so that it gives a
map from forms on `X_{2i}` to forms on `X_{2i+2}`; `doubleLiftChain` is the composite of the first
`p` of these maps. Let `w` be a prime dividing `π = D.piN`, the integer of `E` with `π π̄ = N` for
the level `N = D.N`. If for some `i < p` the operator `ω(1, z_w)` on the second tensor factor fixes
`τ i`, then the composite annihilates the ramified source forms: the forms on `X_0` of level
`D.levelX 0` whose translates by `z_v ^ k`, `0 ≤ k < N - 1`, have sum `0` for each prime `v`
dividing `π`, where `z_v = D.scalingGenerator v` is the chosen scaling at `v` (integral, `1` off
`v` and `v̄`, of order `N - 1` modulo `v`). -/
theorem doubleLiftChain_eq_zero_of_ramified
    {τ : ∀ i : ℕ, (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart} {i p : ℕ}
    (hi : i < p)
    (h_fix : map LinearMap.id ((D.liftKernel ϑ (2 * i + 1)).ω
      (1, scalarFin (D.X (2 * i + 1 + 1)) (D.scalingGenerator w))) (τ i) = τ i)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    doubleLiftChain (D.liftKernel ϑ) τ p φ.val = 0 := by
  -- Regroup the data into `2 * p` single factors; `ω(1, z_w)` on factor `2 * i + 1` fixes them.
  have h_regrouped : TensorChain.map (fun l : ℕ ↦ if l = 2 * i + 1 then
        (D.liftKernel ϑ l).ω (1, scalarFin (D.X (l + 1)) (D.scalingGenerator w)) else 1) (2 * p)
      (TensorChain.ofPairs τ p) = TensorChain.ofPairs τ p := by
    rw [TensorChain.map_ofPairs]
    congr! with l
    obtain rfl | h_ne := eq_or_ne l i
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      exact h_fix
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), TensorProduct.map_one,
        Module.End.one_apply]
  rw [doubleLiftChain, ← TensorChain.lift_ofPairs]
  exact D.tensorChainLift_eq_zero_of_ramified ϑ w (by omega) _ h_regrouped hφ

end Scalings

end New.Data

end GrhPort6
