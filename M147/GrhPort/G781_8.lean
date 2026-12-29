module

public import GrhPort.G770_11
public import GrhPort.G404_7
public import GrhPort.G222_8
public import GrhPort.G763_7
public import GrhPort.G715_8
public import GrhPort.G723_7
public import GrhPort.G631_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.UpperBound.Seesaw.StandardLines
section GrhPort0

/-!
# The standard lattice of a graded space, line by line

Let `Y` grade the hermitian space `V` by an index set `X ⊕ Unit` of grade `0` and a string of `s`
basis vectors, and let the finite frame of `V` span the same lattice `Λ` as the standard basis
`New.gradedLatticeBasis`. The intersection `Λ⁻` of `Λ` with the span of the string and its
projection `Λ⁺` to this span are sums of lines.

* `New.Grading.SpansLattice.isGraded`: `Λ` is graded.
* `New.Grading.SpansLattice.mem_latticeMinus_iff`, `New.Grading.SpansLattice.mem_latticePlus_iff`:
  the generators of the lines; they differ only by `N⁻¹` at the middle vector of the string.
* `New.Grading.SpansLattice.mem_lattice_and_stringProj_eq_zero_iff`: for odd `s`, the
  intersection of `Λ` with the span of `X ⊕ Unit`.
* `New.Grading.SpansLattice.stringSum_mem_latticeMinus_iff`,
  `New.Grading.SpansLattice.stringSum_mem_latticePlus_iff`: the generators on the lines of the
  vectors `𝔢 ^ i`, for the scale `u = (a / ā) ^ ⌊(s + 2) / 2⌋` and when the constant `c` of `Y`
  has the valuations of `a ā`.
* `New.Grading.SpansLattice.map_stringMapFin_latticePlus`: under the same conditions, the shift to
  a space with a string of `s - 1` vectors and the same constant `c` takes `Λ⁺` onto `a Λ'⁻`.
* `New.Grading.SpansLattice.odd_of_notMem_latticeMinus`: a vector of `Λ⁺` outside `Λ⁻` exists
  only for odd `s`.
* `New.Grading.SpansLattice.exists_place_generates_of_notMem_latticeMinus`: such a vector
  generates `Λ⁺` over `Λ⁻` at some place above `N`.

The results on `Λ⁺` and on the span of `X ⊕ Unit` assume that `N` is split and squarefree
(`IsSplitSquarefree P N π`).

Notions from other files:
* `Y.SpansLattice a π u`: the lattice `Λ = V.lattice 1` has the standard basis
  `New.gradedLatticeBasis Y.indexEquiv a π u` over the integral finite adeles `Ô E`. This basis
  consists of the vectors of `X`, the multiples of the string vectors `b` by `lineIdele a u b`, and
  the last vector `e₀` of `X ⊕ Unit`, replaced for odd `s` by `e₀ / π̄ + u z / (π π̄)`, where `z`
  is the middle vector of the string.
* `IsSplitSquarefree P N π`: `N = π π̄`, where `π` is a uniformiser at the places of `P`, a unit
  elsewhere, and no place of `P` has its conjugate in `P`.
* `Y.stringSum t`: the vector `∑ t i • 𝔢 ^ i`, where `𝔢 ^ i = Y.stringPower i` is a multiple of
  the string vector `i` by an element of `E`.
* `Y.genericConst`: the constant `c` of the grading, a nonzero element of `E` fixed by conjugation.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open Matrix Pointwise Valued

noncomputable section

namespace New

open Seesaw

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N (X ⊕ Unit) s} {Y' : Grading V' N (X' ⊕ Unit) (s - 1)} {a π : (𝔸f E)ˣ}
  {u : unitary (𝔸f E)} {P : Finset (FinPlace E)}

/-- The diagonal entry of `New.gradedLatticeBasis` at the string vector `b`, as an idele: `u` for
odd `s`; for even `s` it is `u a⁻¹` on the first half of the string and `u ā` on the second half.
It generates the part of `Λ⁻` on the line of this vector. -/
def lineIdele (a : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (b : Fin s) : (𝔸f E)ˣ :=
  Unitary.toUnits u * if Odd s then 1 else if 2 * b.val < s then a⁻¹ else star a

/-- The idele `a ^ (s - i) ā ^ (-1 - i)`. The docstrings of the membership criteria below write
`𝔩_i` for the fractional ideal that it generates. -/
def powerIdele (a : (𝔸f E)ˣ) (s i : ℕ) : (𝔸f E)ˣ := a ^ (s - i : ℤ) * star a ^ (-1 - i : ℤ)

lemma powerIdele_eq_mul (hs : 0 < s) (i : ℕ) : powerIdele a s i = a * powerIdele a (s - 1) i := by
  rw [powerIdele, powerIdele, show (s - i : ℤ) = 1 + ((s - 1 : ℕ) - i : ℤ) by omega,
    _root_.zpow_one_add, mul_assoc]

/-- Multiplying `powerIdele a s i = a ^ (s - i) ā ^ (-1 - i)` by `(a ā) ^ n` adds `n` to both
exponents. -/
lemma powerIdele_mul_zpow (i : ℕ) (n : ℤ) : powerIdele a s i * (a * star a) ^ n =
    a ^ (s - i + n : ℤ) * star a ^ (-1 - i + n : ℤ) := by
  rw [powerIdele, mul_zpow, mul_mul_mul_comm, ← _root_.zpow_add, ← _root_.zpow_add]

lemma toUnits_divStar_pow (k : ℕ) :
    Unitary.toUnits (divStar a ^ k) = a ^ (k : ℤ) * star a ^ (-k : ℤ) := by
  rw [map_pow, show Unitary.toUnits (divStar a) = a * (star a)⁻¹ from Units.ext (coe_divStar a),
    ← zpow_natCast, mul_zpow, _root_.inv_zpow']

/-- Let `s` be the number of vectors in a string, indexed by `b : Fin s`, and `a` a finite idele.
For the scale `u = (a / ā) ^ ⌊(s + 2) / 2⌋`, where `divStar a = a / ā`, the idele `lineIdele a u b`
(which is `u` for odd `s`, and `u a⁻¹` or `u ā` on the two halves of the string for even `s`) is
`powerIdele a s b = a ^ (s - b) ā ^ (-1 - b)` times a power of `a ā`. -/
lemma lineIdele_divStar_pow (b : Fin s) :
    lineIdele a (divStar a ^ ((s + 2) / 2)) b = powerIdele a s b *
      (a * star a) ^ (b - (if 2 * b.val < s then s else s - 1 : ℤ) / 2 : ℤ) := by
  set k : ℕ := (s + 2) / 2 with hk
  set n : ℤ := b - (if 2 * b.val < s then s else s - 1 : ℤ) / 2 with hn
  -- Both sides are a power of `a` times a power of `ā`; compare the exponents in each case.
  rw [lineIdele, toUnits_divStar_pow, powerIdele_mul_zpow]
  by_cases hs : Odd s
  · have hs_mod : s % 2 = 1 := Nat.odd_iff.1 hs
    obtain ⟨h_left, h_right⟩ : (s - b + n : ℤ) = k ∧ (-1 - b + n : ℤ) = -k := by omega
    rw [ite_eq_left hs, h_left, h_right, mul_one]
  have hs_mod : s % 2 = 0 := Nat.not_odd_iff.1 hs
  by_cases hb : 2 * b.val < s
  · obtain ⟨h_left, h_right⟩ : (s - b + n : ℤ) = k - 1 ∧ (-1 - b + n : ℤ) = -k := by omega
    simp [hs, hb, h_left, h_right, _root_.zpow_sub_one, mul_right_comm]
  · obtain ⟨h_left, h_right⟩ : (s - b + n : ℤ) = k ∧ (-1 - b + n : ℤ) = -k + 1 := by omega
    simp [hs, hb, h_left, h_right, _root_.zpow_add_one, mul_assoc]

lemma eq_rev_iff (b : Fin s) : b = b.rev ↔ 2 * b.val + 1 = s := by
  rw [Fin.ext_iff, Fin.val_rev]
  omega

lemma odd_of_eq_rev {b : Fin s} (hb : b = b.rev) : Odd s :=
  ⟨b.val, ((eq_rev_iff b).1 hb).symm⟩

lemma eq_of_eq_rev {b b' : Fin s} (hb : b = b.rev) (hb' : b' = b'.rev) : b = b' := by
  rw [eq_rev_iff] at hb hb'
  exact Fin.ext (by omega)

open scoped Classical in
/-- Let `N = π π̄`, with `π` a uniformiser at the places of `P` and a unit elsewhere, and no place
of `P` conjugate to a place of `P`. Then `N` is a uniformiser at the places of `P` and their
conjugates, and a unit elsewhere. -/
lemma Seesaw.IsSplitSquarefree.v_algebraMap (hπ : IsSplitSquarefree P N π) (w : FinPlace E) :
    v (algebraMap E (𝔸f E) N w) = if w ∈ P ∨ star w ∈ P then WithZero.exp (-1) else 1 := by
  rw [hπ.algebraMap_eq_mul_star, finAdele_mul_apply, map_mul, v_star_apply, hπ.v_apply,
    hπ.v_apply]
  by_cases hw : w ∈ P <;> simp +contextual [hw, hπ.star_notMem w]

/-- Under `IsSplitSquarefree P N π` the element `N = π π̄` is integral, being a uniformiser or a
unit at every place. -/
lemma Seesaw.IsSplitSquarefree.algebraMap_mem_Ô (hπ : IsSplitSquarefree P N π) :
    algebraMap E (𝔸f E) N ∈ Ô E := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [hπ.v_algebraMap]
  split_ifs <;> simp [← WithZero.exp_zero]

omit [Fintype X] in
/-- The grading `Y` indexes a basis of a hermitian space through `Y.indexEquiv`, with a string of
`s` vectors `b : Fin s` of grade `s - 1 - 2 b`; `N` is the element of `E` in its Gram matrix, and
its constant `c = Y.genericConst` is assumed to have the valuation `v` of `a ā` at every finite
place `w` of `E`. The vector `𝔢 ^ i` is a multiple of the string vector `i` by an element of `E`,
and `Y.stringSum t = ∑ t i • 𝔢 ^ i`. The claim: a coordinate of this vector at the string vector
`b` lies in the fractional ideal of `lineIdele a u b`, where `u = (a / ā) ^ ⌊(s + 2) / 2⌋` and
`divStar a = a / ā`, if and only if `t b` lies in that of `powerIdele a s b`, times `N⁻¹` in
negative grade (`s ≤ 2 b`). The same holds with both sides multiplied by any adele `r`. -/
lemma Grading.lineIdele_inv_mul_stringSum_mem_iff
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (r : 𝔸f E) (t : ℕ → 𝔸f E) (b : Fin s) :
    r * ((lineIdele a (divStar a ^ ((s + 2) / 2)) b)⁻¹.val *
        Y.stringSum t (Y.indexEquiv (.inr b))) ∈ Ô E ↔
      r * (if 2 * b.val < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s b)⁻¹.val * t b) ∈ Ô E := by
  rw [stringSum_apply_inr, lineIdele_divStar_pow]
  set n : ℤ := b - (if 2 * b.val < s then s else s - 1 : ℤ) / 2 with hn
  have h_val (w : FinPlace E) : v (algebraMap E (𝔸f E) (Y.powerCoeff b) w) =
      v (((if 2 * b.val < s then 1 else algebraMap E (𝔸f E) N) * ((a * star a) ^ n).val) w) := by
    have h_unit : ((a * star a) ^ n).val w = (a.val * star a.val) w ^ n :=
      map_zpow ((evalAt w).toMonoidHom.comp (Units.coeHom (𝔸f E))) (a * star a) n
    rw [finAdele_mul_apply, h_unit, map_mul, map_zpow₀, ← hc]
    split_ifs with hb <;> simp [powerCoeff, hn, hb]
  -- At each place the valuation of `(a ā) ^ n` cancels.
  have h_cancel (w : FinPlace E) :
      v ((r * ((powerIdele a s b * (a * star a) ^ n)⁻¹.val *
          (algebraMap E (𝔸f E) (Y.powerCoeff b) * t b))) w) =
        v ((r * (if 2 * b.val < s then 1 else algebraMap E (𝔸f E) N) *
          ((powerIdele a s b)⁻¹.val * t b)) w) := by
    simp only [finAdele_mul_apply, map_mul, h_val, idele_inv_apply_and_ne_zero, Units.val_mul,
      map_inv₀]
    have h_ne : v (((a * star a) ^ n).val w) ≠ 0 := by simp [idele_inv_apply_and_ne_zero]
    field_simp
  simp only [mem_Ô, h_cancel]

omit [DecidableEq ι] in
/-- The coordinates with index in `X ⊕ Unit` of a combination of the vectors of
`New.gradedLatticeBasis`: only the last one is rescaled, by `π̄⁻¹`, and only for odd `s`. -/
lemma gradedLatticeBasis_mulVec_apply_inl (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (c : ι → 𝔸f E)
    (i : X ⊕ Unit) :
    (gradedLatticeBasis e a π u *ᵥ c) (e (.inl i)) =
      (if Odd s ∧ i = .inr () then (star π)⁻¹.val else 1) * c (e (.inl i)) := by
  rw [gradedLatticeBasis]
  by_cases hs : Odd s <;> cases i <;>
    simp [hs, submatrix_mulVec_equiv, fromBlocks_mulVec, mulVec_diagonal]

omit [DecidableEq ι] in
/-- The string coordinates of a combination of the vectors of `New.gradedLatticeBasis`: the
coordinate of `gradedLatticeBasis e a π u *ᵥ c` at the string vector `b` is `lineIdele a u b` times
the coefficient `c` at `b`. For the middle vector, with `b = b.rev`, there is an added term:
`u (π̄ π)⁻¹` times the coefficient `c` at the last index `.inr ()` of `X ⊕ Unit`. -/
lemma gradedLatticeBasis_mulVec_apply_inr (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (c : ι → 𝔸f E) (b : Fin s) :
    (gradedLatticeBasis e a π u *ᵥ c) (e (.inr b)) =
      (if b = b.rev then u.val * (star π * π)⁻¹.val else 0) * c (e (.inl (.inr ()))) +
        (lineIdele a u b).val * c (e (.inr b)) := by
  simp [gradedLatticeBasis, lineIdele, mulVec, dotProduct, ← e.sum_comp, diagonal_apply,
    apply_ite Units.val]

namespace Grading.SpansLattice

omit [Fintype X] in
/-- Suppose `hL : Y.SpansLattice a π u`, that is, the lattice `V.lattice 1` is spanned over `Ô E` by
the columns of `gradedLatticeBasis Y.indexEquiv a π u`. Then every vector `y : ι → 𝔸f E` has
coordinates `c` in this basis. Moreover, `y` lies in `V.lattice 1` if and only if every `c i` lies
in `Ô E`. -/
lemma exists_gradedLatticeBasis_mulVec_eq (hL : Y.SpansLattice a π u) (y : ι → 𝔸f E) :
    ∃ c : ι → 𝔸f E, gradedLatticeBasis Y.indexEquiv a π u *ᵥ c = y ∧
      (y ∈ V.lattice 1 ↔ ∀ i : ι, c i ∈ Ô E) := by
  obtain ⟨k, hk, h_frame⟩ : ∃ k ∈ intGL ι (Ô E),
      V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val := hL
  obtain ⟨hk_int, hk_inv⟩ : IsIntMatrix (Ô E) k.val ∧ IsIntMatrix (Ô E) k⁻¹.val := mem_intGL.1 hk
  refine ⟨k.val *ᵥ V.xFin⁻¹.val *ᵥ y, ?_, ?_⟩
  · rw [mulVec_mulVec, ← h_frame, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [Space.mem_lattice, OneMemClass.coe_one, mul_one]
    refine ⟨hk_int.mulVec, fun hc i ↦ ?_⟩
    simpa only [mulVec_mulVec, Units.inv_mul_cancel_left] using hk_inv.mulVec hc i

/-- The hypothesis `hL` says that `Λ` has, over the integral finite adeles `Ô E`, the standard basis
attached to the ideles `a`, `π` and the unitary scale `u`: the vectors of `X`, the string vectors
`b` times `lineIdele a u b`, and the last vector `e₀` of `X ⊕ Unit`, replaced for odd `s` by
`e₀ / π̄ + u z / (π π̄)`, with `z` the middle vector of the string. So `y` lies in `Λ` if and only
if three conditions hold, on its coordinates at `X`, at the last index, and on the string. The only
condition that links two coordinates glues the last index to the middle, the `b` with
`b = b.rev`. -/
lemma mem_lattice_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u) :
    y ∈ V.lattice 1 ↔
      (∀ i : X, y (Y.indexEquiv (.inl (.inl i))) ∈ Ô E) ∧
      (if Odd s then star π.val else 1) * y (Y.indexEquiv (.inl (.inr ()))) ∈ Ô E ∧
      ∀ b : Fin s, (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) -
        (if b = b.rev then π⁻¹.val * y (Y.indexEquiv (.inl (.inr ()))) else 0) ∈ Ô E := by
  -- The three expressions are the coordinates `c` of `y` in the basis.
  obtain ⟨c, hc, h_mem⟩ : ∃ c : ι → 𝔸f E, gradedLatticeBasis Y.indexEquiv a π u *ᵥ c = y ∧
      (y ∈ V.lattice 1 ↔ ∀ i : ι, c i ∈ Ô E) := hL.exists_gradedLatticeBasis_mulVec_eq y
  set y₀ : 𝔸f E := y (Y.indexEquiv (.inl (.inr ()))) with hy₀
  set c₀ : 𝔸f E := c (Y.indexEquiv (.inl (.inr ())))
  have h_first (i : X) : y (Y.indexEquiv (.inl (.inl i))) = c (Y.indexEquiv (.inl (.inl i))) := by
    simp [← hc, gradedLatticeBasis_mulVec_apply_inl]
  have h_last : (if Odd s then star π.val else 1) * y₀ = c₀ := by
    rw [hy₀, ← hc, gradedLatticeBasis_mulVec_apply_inl]
    by_cases hs : Odd s <;> simp [c₀, hs, ← mul_assoc, ← star_mul]
  have h_line (b : Fin s) : (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) -
      (if b = b.rev then π⁻¹.val * y₀ else 0) = c (Y.indexEquiv (.inr b)) := by
    have hy_inr : y (Y.indexEquiv (.inr b)) = (if b = b.rev then u.val * (star π * π)⁻¹.val
        else 0) * c₀ + (lineIdele a u b).val * c (Y.indexEquiv (.inr b)) := by
      rw [← hc, gradedLatticeBasis_mulVec_apply_inr]
    rw [hy_inr, mul_add, Units.inv_mul_cancel_left]
    by_cases hb : b = b.rev
    · have hu : (lineIdele a u b).val = u.val := by simp [lineIdele, odd_of_eq_rev hb]
      have h_inv : (star π * π)⁻¹.val * star π.val = π⁻¹.val := by simp [mul_assoc, ← star_mul]
      have h_glue : (lineIdele a u b)⁻¹.val * (u.val * (star π * π)⁻¹.val * c₀) = π⁻¹.val * y₀ :=
        calc _ = (star π * π)⁻¹.val * c₀ := by rw [← hu, mul_assoc, Units.inv_mul_cancel_left]
          _ = (star π * π)⁻¹.val * (star π.val * y₀) := by
              rw [← h_last, ite_eq_left (odd_of_eq_rev hb)]
          _ = π⁻¹.val * y₀ := by rw [← mul_assoc, h_inv]
      rw [ite_eq_left hb, ite_eq_left hb, h_glue, add_sub_cancel_left]
    · simp [hb]
  simp only [h_mem, h_first, h_last, h_line, Y.indexEquiv.surjective.forall, Sum.forall,
    Unique.forall_iff, and_assoc, c₀]

/-- The grading `Y` of the hermitian space `V` gives each basis vector an integer grade: `0` on
`X ⊕ Unit` and `s - 1 - 2 b` at the vector `b` of the string of length `s`. If the lattice
`V.lattice 1` has the standard basis for `a`, `π`, `u` (the basis vectors rescaled, except that for
odd `s` the last vector of `X ⊕ Unit` is combined with the middle string vector), then it contains
the part in each grade of each of its vectors, since both combined vectors have grade `0`. -/
lemma isGraded (hL : Y.SpansLattice a π u) : Y.IsGraded (V.lattice 1) := by
  intro d y hy
  have h_proj (i : ι) : Y.gradeProj d y i = if Y.gradeOf i = d then y i else 0 := by
    simp [gradeProj, mulVec_diagonal]
  rw [hL.mem_lattice_iff] at hy ⊢
  obtain ⟨h_first, h_last, h_line⟩ := hy
  simp only [h_proj, gradeOf_inl, gradeOf_inr]
  refine ⟨fun i ↦ ?_, ?_, fun b ↦ ?_⟩
  · simp [ite_mem, h_first i]
  · rw [mul_ite, mul_zero]
    exact ite_mem.2 ⟨fun _ ↦ h_last, fun _ ↦ zero_mem _⟩
  · specialize h_line b
    by_cases hb : b = b.rev
    · have hb_val : 2 * b.val + 1 = s := (eq_rev_iff b).1 hb
      have h_grade : (s - 1 - 2 * b.val : ℤ) = 0 := by omega
      rw [ite_eq_left hb] at h_line ⊢
      by_cases hd : 0 = d <;> simp [h_grade, hd, h_line]
    · rw [ite_eq_right hb, sub_zero] at h_line ⊢
      simp [mul_ite, ite_mem, h_line]

/-- Let the lattice be spanned by `New.gradedLatticeBasis`. Its intersection
`Λ⁻ = Y.latticeMinus 1` with the span of the string, onto which `Y.stringProj` projects, is the sum
of its lines: the multiples of the string vector `b` by the fractional ideal of
`lineIdele a u b`. -/
lemma mem_latticeMinus_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u) :
    y ∈ Y.latticeMinus 1 ↔ Y.stringProj y = y ∧
      ∀ b : Fin s, (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) ∈ Ô E := by
  rw [mem_latticeMinus, and_comm, hL.mem_lattice_iff]
  refine and_congr_right fun hy ↦ ?_
  simp [stringProj_eq_self_iff.1 hy]

/-- Let `Λ = V.lattice 1` have the standard basis for the ideles `a`, `π` and the unitary scale `u`,
in which the string vector `b` is multiplied by `lineIdele a u b` and, for odd `s`, the last vector
of `X ⊕ Unit` is combined with the middle one. Let `N = π π̄` be split and squarefree, `P` being the
places of `π`. Then the projection `Λ⁺ = Y.latticePlus 1` of `Λ` by `Y.stringProj` to the span of
the string is the sum of its lines: the multiples of the string vector `b` by the fractional ideal
of `lineIdele a u b`, times `N⁻¹` at the middle vector, the `b` with `b = b.rev`. -/
lemma mem_latticePlus_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) :
    y ∈ Y.latticePlus 1 ↔ Y.stringProj y = y ∧ ∀ b : Fin s,
      (if b = b.rev then algebraMap E (𝔸f E) N else 1) *
        ((lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b))) ∈ Ô E := by
  constructor
  · intro hy
    refine ⟨stringProj_eq_of_mem_latticePlus hy, fun b ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ V.lattice 1, Y.stringProj z = y := mem_latticePlus.1 hy
    obtain ⟨-, h_last, h_line⟩ := hL.mem_lattice_iff.1 hz
    specialize h_line b
    rw [stringProj_apply_inr]
    by_cases hb : b = b.rev
    · rw [ite_eq_left hb] at h_line ⊢
      rw [ite_eq_left (odd_of_eq_rev hb)] at h_last
      have h_star_eq : star π.val = algebraMap E (𝔸f E) N * π⁻¹.val := by
        rw [hπ.algebraMap_eq_mul_star, mul_comm, Units.inv_mul_cancel_left]
      rw [h_star_eq, mul_assoc] at h_last
      simpa only [mul_sub, sub_add_cancel] using
        add_mem (mul_mem hπ.algebraMap_mem_Ô h_line) h_last
    · simpa [hb] using h_line
  · rintro ⟨hy, h_line⟩
    have hy_zero := stringProj_eq_self_iff.1 hy
    -- Let `η` be the middle coordinate divided by its generator, or `0` for even `s`. The
    -- coordinate `π η` at the last index of `X ⊕ Unit` glues `y` to a vector `z` of the lattice.
    let η : 𝔸f E := ∑ b : Fin s with b = b.rev,
      (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b))
    have hη (b : Fin s) (hb : b = b.rev) :
        η = (lineIdele a u b)⁻¹.val * y (Y.indexEquiv (.inr b)) :=
      Finset.sum_eq_single_of_mem b (by simpa using hb) fun b' hb' h_ne ↦
        (h_ne (eq_of_eq_rev (by simpa using hb') hb)).elim
    have hη_mem : (if Odd s then star π.val else 1) * (π.val * η) ∈ Ô E := by
      rw [← mul_assoc, Finset.mul_sum]
      refine sum_mem fun b hb_mem ↦ ?_
      have hb : b = b.rev := by simpa using hb_mem
      rw [ite_eq_left (odd_of_eq_rev hb), mul_comm (star π.val), ← hπ.algebraMap_eq_mul_star]
      simpa only [ite_eq_left hb] using h_line b
    let z : ι → 𝔸f E := Function.update y (Y.indexEquiv (.inl (.inr ()))) (π.val * η)
    have hz : z ∈ V.lattice 1 := by
      refine hL.mem_lattice_iff.2 ⟨fun i ↦ by simp [z, hy_zero],
        by simpa only [z, Function.update_self] using hη_mem, fun b ↦ ?_⟩
      by_cases hb : b = b.rev
      · simp [z, ite_eq_left hb, hη b hb]
      · simpa [z, hb] using h_line b
    refine mem_latticePlus.2 ⟨z, hz, funext fun i ↦ ?_⟩
    obtain ⟨i | b, rfl⟩ := Y.indexEquiv.surjective i <;>
      simp [z, stringProj_apply_inl, stringProj_apply_inr, hy_zero]

/-- The grading `Y` indexes the basis of the hermitian space `V`, through `Y.indexEquiv`, by
`X ⊕ Unit` and a string of `s` vectors, here with `s` odd. Let `Λ = V.lattice 1` have the standard
basis for the ideles `a`, `π` and any unitary scale `u`, in which the last vector `e₀` of
`X ⊕ Unit` is replaced by `e₀ / π̄ + u z / (π π̄)`, with `z` the middle vector of the string, and
let `N = π π̄` be split and squarefree. The intersection of `Λ` with the span of `X ⊕ Unit`, the
kernel of the projection `Y.stringProj` to the span of the string, consists of the vectors whose
coordinates on `X` are integral and whose last coordinate lies in `π Ô E`. -/
lemma mem_lattice_and_stringProj_eq_zero_iff {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hs : Odd s) :
    y ∈ V.lattice 1 ∧ Y.stringProj y = 0 ↔ Y.stringProj y = 0 ∧
      (∀ i : X, y (Y.indexEquiv (.inl (.inl i))) ∈ Ô E) ∧
      π⁻¹.val * y (Y.indexEquiv (.inl (.inr ()))) ∈ Ô E := by
  rw [and_comm, hL.mem_lattice_iff, ite_eq_left hs]
  refine and_congr_right fun hy ↦ and_congr_right fun _ ↦ ?_
  have hy_string (b : Fin s) : y (Y.indexEquiv (.inr b)) = 0 := by
    simp [← stringProj_apply_inr y b, hy]
  simp only [hy_string, mul_zero, zero_sub, neg_mem_iff]
  set y₀ : 𝔸f E := y (Y.indexEquiv (.inl (.inr ())))
  refine ⟨?_, fun h_glue ↦ ⟨?_, fun b ↦ ite_mem.2 ⟨fun _ ↦ h_glue, fun _ ↦ zero_mem _⟩⟩⟩
  · -- The glue condition at the middle vector of the string says that `π⁻¹ y₀` is integral.
    rintro ⟨-, h_line⟩
    obtain ⟨k, hk⟩ := hs
    let m : Fin s := ⟨k, by omega⟩
    have hm : m = m.rev := (eq_rev_iff m).2 hk.symm
    simpa only [ite_eq_left hm] using h_line m
  · -- The last condition is `N` times the glue condition, as `N = π π̄`.
    simpa [hπ.algebraMap_eq_mul_star, mul_assoc, mul_left_comm π.val] using
      mul_mem hπ.algebraMap_mem_Ô h_glue

/-- The grading `Y` of the hermitian space `V` has a string of `s` basis vectors; `𝔢 ^ i` is a
multiple of the string vector `i` by an element of `E` and has grade `s - 1 - 2 i`, and `N` is the
element of `E` in the Gram matrix. Let the lattice `Λ = V.lattice 1` have the standard basis of
`gradedLatticeBasis` for the ideles `a`, `π` and the scale `(a / ā) ^ ⌊(s + 2) / 2⌋`, and let the
constant `c` of `Y` have the valuations of `a ā`. Then `Y.stringSum t = ∑ t i • 𝔢 ^ i` lies in
`Λ⁻ = Y.latticeMinus 1`, the intersection of `Λ` with the span of the string, if and only if each
`t i` lies in the fractional ideal `𝔩_i` of `powerIdele a s i` in grade at least `0`, and in
`N⁻¹ 𝔩_i` in negative grade. -/
lemma stringSum_mem_latticeMinus_iff (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (t : ℕ → 𝔸f E) :
    Y.stringSum t ∈ Y.latticeMinus 1 ↔ ∀ i : ℕ, i < s →
      (if 2 * i < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s i)⁻¹.val * t i) ∈ Ô E := by
  rw [hL.mem_latticeMinus_iff, and_iff_right (stringProj_stringSum t), Nat.forall_lt_iff_fin]
  refine forall_congr' fun b ↦ ?_
  simpa only [one_mul] using lineIdele_inv_mul_stringSum_mem_iff hc 1 t b

/-- The grading `Y` of the hermitian space `V` has a string of `s` basis vectors; `𝔢 ^ i` is a
multiple of the string vector `i` by an element of `E` and has grade `s - 1 - 2 i`. Let the lattice
`Λ = V.lattice 1` have the standard basis of `gradedLatticeBasis` for the ideles `a`, `π` and the
scale `(a / ā) ^ ⌊(s + 2) / 2⌋`, let the constant `c` of `Y` have the valuations of `a ā`, and let
`N = π π̄`, with `π` a uniformiser at the places of `P`, a unit elsewhere, and no place of `P`
conjugate to another or to itself. Then `Y.stringSum t = ∑ t i • 𝔢 ^ i` lies in
`Λ⁺ = Y.latticePlus 1`, the projection of `Λ` to the span of the string, if and only if each `t i`
lies in the fractional ideal `𝔩_i` of `powerIdele a s i` in positive grade, and in `N⁻¹ 𝔩_i` in
grade at most `0`. -/
lemma stringSum_mem_latticePlus_iff (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hπ : IsSplitSquarefree P N π)
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w))
    (t : ℕ → 𝔸f E) :
    Y.stringSum t ∈ Y.latticePlus 1 ↔ ∀ i : ℕ, i < s →
      (if 2 * i + 1 < s then 1 else algebraMap E (𝔸f E) N) *
        ((powerIdele a s i)⁻¹.val * t i) ∈ Ô E := by
  rw [hL.mem_latticePlus_iff hπ, and_iff_right (stringProj_stringSum t), Nat.forall_lt_iff_fin]
  refine forall_congr' fun b ↦ ?_
  have h_factor : ((if b = b.rev then algebraMap E (𝔸f E) N else 1) *
      if 2 * b.val < s then 1 else algebraMap E (𝔸f E) N) =
        if 2 * b.val + 1 < s then 1 else algebraMap E (𝔸f E) N := by
    grind [eq_rev_iff]
  rw [lineIdele_inv_mul_stringSum_mem_iff hc, h_factor]

/-- `sh Λ⁺ = a Λ'⁻`: let `Y`, `Y'` be gradings of the hermitian spaces `V`, `V'` with strings of
`s`, `s - 1` basis vectors and the same constant `genericConst`, which has the valuations of `a ā`.
Let `N = π π̄` be split and squarefree, with `P` the places where `π` is a uniformiser. Suppose
`Y.SpansLattice` and `Y'.SpansLattice` hold: the lattices `Λ`, `Λ'` of `1` have, up to `GL(Ô)`, the
bases `gradedLatticeBasis` at the scales `(a / ā) ^ ⌊(s + 2) / 2⌋` and
`(a / ā) ^ ⌊(s - 1 + 2) / 2⌋`. The shift `sh = Y.stringMapFin Y'` kills `X ⊕ Unit` and sends each
string vector of `V` to a multiple of the string vector of `V'` with the same number, if there is
one. It takes the projection `Λ⁺` of `Λ` to the span of the string onto `a` times the intersection
`Λ'⁻` of `Λ'` with the span of the string. -/
lemma map_stringMapFin_latticePlus (hL : Y.SpansLattice a π (divStar a ^ ((s + 2) / 2)))
    (hL' : Y'.SpansLattice a π (divStar a ^ ((s - 1 + 2) / 2))) (hπ : IsSplitSquarefree P N π)
    (hconst_eq : Y'.genericConst = Y.genericConst)
    (hc : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y.genericConst.val w) = v
      ((a.val * star a.val) w)) :
    (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      a.val • Y'.latticeMinus 1 := by
  -- On the line of `𝔢 ^ i` with `i < s - 1` the conditions for `Λ⁺` and for `a Λ'⁻` are the same.
  have h_line (i : ℕ) (hi : i < s - 1) (x : 𝔸f E) :
      (if 2 * i + 1 < s then 1 else algebraMap E (𝔸f E) N) *
          ((powerIdele a s i)⁻¹.val * (a.val * x)) =
        (if 2 * i < s - 1 then 1 else algebraMap E (𝔸f E) N) *
          ((powerIdele a (s - 1) i)⁻¹.val * x) := by
    simp [powerIdele_eq_mul (show 0 < s by omega), Nat.lt_sub_iff_add_lt, mul_assoc]
  have hc' : ∀ w : FinPlace E, v (algebraMap E (𝔸f E) Y'.genericConst.val w) = v
    ((a.val * star a.val) w) := by
    rwa [hconst_eq]
  have h_smul (t : ℕ → 𝔸f E) : a.val • Y'.stringSum t = Y'.stringSum fun i ↦ a.val * t i := by
    simp only [stringSum, Finset.smul_sum, smul_smul]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := exists_stringSum_eq (stringProj_eq_of_mem_latticePlus hy)
    refine ⟨Y'.stringSum fun i ↦ a⁻¹.val * t i, ?_,
      by simp [h_smul, stringMapFin_stringSum hconst_eq]⟩
    refine (hL'.stringSum_mem_latticeMinus_iff hc' _).2 fun i hi ↦ ?_
    rw [← h_line i hi, Units.mul_inv_cancel_left]
    exact (hL.stringSum_mem_latticePlus_iff hπ hc t).1 hy i (by omega)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := exists_stringSum_eq (mem_latticeMinus.1 hz).right
    let t' (i : ℕ) : 𝔸f E := if i < s - 1 then a.val * t i else 0
    have h_mem : Y.stringSum t' ∈ Y.latticePlus 1 := by
      refine (hL.stringSum_mem_latticePlus_iff hπ hc t').2 fun i _ ↦ ?_
      by_cases hi : i < s - 1
      · simpa [t', hi, h_line i hi] using (hL'.stringSum_mem_latticeMinus_iff hc' t).1 hz i hi
      · simp [t', hi]
    have h_shift : Y.stringMapFin Y' (Y.stringSum t') = a.val • Y'.stringSum t := by
      rw [stringMapFin_stringSum hconst_eq, h_smul, stringSum, stringSum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [t', ite_eq_left (Finset.mem_range.1 hi)]
    exact ⟨Y.stringSum t', h_mem, h_shift⟩

/-- Let `Λ⁻ = Y.latticeMinus 1` and `Λ⁺ = Y.latticePlus 1` be the intersection with and the
projection to the span of the string of the lattice with standard basis `gradedLatticeBasis` for
`a`, `π` and any unitary scale `u`, in which the string vector `b` is multiplied by
`lineIdele a u b`. Let `N = π π̄` be split and squarefree. For `y` in `Λ⁺` outside `Λ⁻`, the string
has a middle index `m = m.rev`, and the coordinate of `y` there, divided by `lineIdele a u m`, which
generates `Λ⁻` on this line, has a pole at a place `w` above `N`: a place of `P` or a conjugate of
one. -/
lemma exists_pole_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    ∃ (m : Fin s) (w : FinPlace E), m = m.rev ∧ (w ∈ P ∨ star w ∈ P) ∧
      1 < v (((lineIdele a u m)⁻¹.val * y (Y.indexEquiv (.inr m))) w) := by
  obtain ⟨hy_string, hy_line⟩ := (hL.mem_latticePlus_iff hπ).1 hy
  obtain ⟨m, w, h_pole⟩ : ∃ (m : Fin s) (w : FinPlace E),
      1 < v (((lineIdele a u m)⁻¹.val * y (Y.indexEquiv (.inr m))) w) := by
    simpa only [hL.mem_latticeMinus_iff, hy_string, true_and, mem_Ô, not_forall, not_le]
      using hy_notMem
  -- The factor that clears this pole is not a unit at `w`.
  have hm : m = m.rev := by
    by_contra hm
    exact h_pole.not_ge (by simpa [hm] using mem_Ô.1 (hy_line m) w)
  have hw : w ∈ P ∨ star w ∈ P := by
    by_contra hw
    exact h_pole.not_ge
      (by simpa only [ite_eq_left hm, finAdele_mul_apply (algebraMap E (𝔸f E) N), map_mul,
        hπ.v_algebraMap, ite_eq_right hw, one_mul] using mem_Ô.1 (hy_line m) w)
  exact ⟨m, w, hm, hw, h_pole⟩

/-- Let `Λ⁻ = Y.latticeMinus 1` and `Λ⁺ = Y.latticePlus 1` be the intersection with and the
projection to the span of the string of the lattice with basis `New.gradedLatticeBasis`, and let
`N = π π̄` be split and squarefree. If some vector of `Λ⁺` lies outside `Λ⁻`, then the length `s`
of the string is odd. -/
lemma odd_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    Odd s := by
  obtain ⟨m, -, hm, -⟩ := hL.exists_pole_of_notMem_latticeMinus hπ hy hy_notMem
  exact odd_of_eq_rev hm

/-- Suppose `Y.SpansLattice a π u`: the lattice of `1` has, up to `GL(Ô)`, the basis
`gradedLatticeBasis` built from `a`, `π` and the unitary scale `u`. Let `Λ⁻ = Y.latticeMinus 1` and
`Λ⁺ = Y.latticePlus 1` be its intersection with and its projection to the span of the string. Let
`N = π π̄` be split and squarefree. A vector `y` of `Λ⁺` outside `Λ⁻` generates `Λ⁺` over `Λ⁻` at
some place `w` above `N`: every `z` in `Λ⁺` differs from a multiple `c • y` with `c ∈ Ô E` by a
vector whose component at `w` lies in `Λ⁻`. -/
lemma exists_place_generates_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    ∃ w : FinPlace E, (w ∈ P ∨ star w ∈ P) ∧ ∀ z ∈ Y.latticePlus 1,
      ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • y) ∈ Y.latticeMinus 1 := by
  -- At a place `w` where the middle coordinate of `y` has a pole, it divides that of `z`.
  let coord (x : ι → 𝔸f E) (b : Fin s) : 𝔸f E :=
    (lineIdele a u b)⁻¹.val * x (Y.indexEquiv (.inr b))
  have h_plus (x : ι → 𝔸f E) : x ∈ Y.latticePlus 1 ↔ Y.stringProj x = x ∧
      ∀ b : Fin s, (if b = b.rev then algebraMap E (𝔸f E) N else 1) * coord x b ∈ Ô E :=
    hL.mem_latticePlus_iff hπ
  obtain ⟨hy_string, hy_line⟩ := (h_plus y).1 hy
  obtain ⟨m, w, hm, hw, (h_pole : 1 < v (coord y m w))⟩ :=
    hL.exists_pole_of_notMem_latticeMinus hπ hy hy_notMem
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  obtain ⟨hz_string, hz_line⟩ := (h_plus z).1 hz
  -- The pole of the middle coordinate of `z` at `w` is at most simple.
  have hz_bound : WithZero.exp (-1) * v (coord z m w) ≤ 1 := by
    simpa only [ite_eq_left hm, finAdele_mul_apply (algebraMap E (𝔸f E) N), map_mul,
      hπ.v_algebraMap, ite_eq_left hw] using mem_Ô.1 (hz_line m) w
  have h_le_pole : v (coord z m w) ≤ v (coord y m w) :=
    calc v (coord z m w)
      _ ≤ WithZero.exp 1 := by rwa [WithZero.exp_neg, inv_mul_le_one₀ WithZero.exp_pos] at hz_bound
      _ ≤ v (coord y m w) := by
        simpa [← WithZero.lt_mul_exp_iff_le (zero_lt_one.trans h_pole).ne'] using h_pole
  obtain ⟨c, hc, h_quot⟩ : ∃ c ∈ Ô E, idem {w} * coord z m = coord y m * c := by
    refine exists_eq_mul_iff_v_le.2 fun w' ↦ ?_
    obtain rfl | hw' := eq_or_ne w' w
    · simpa [finAdele_mul_apply] using h_le_pole
    · simp [finAdele_mul_apply, hw']
  refine ⟨c, hc, hL.mem_latticeMinus_iff.2 ⟨by simp [hy_string, hz_string], fun b ↦ ?_⟩⟩
  suffices idem {w} * (coord z b - c * coord y b) ∈ Ô E by
    simpa [coord, mul_sub, mul_left_comm] using this
  by_cases hb : b = b.rev
  · -- The middle index is unique.
    obtain rfl : b = m := eq_of_eq_rev hb hm
    simp [mul_comm c, ← h_quot, mul_sub, ← mul_assoc, idem_mul_self]
  · exact mul_mem (idem_mem_Ô _) (sub_mem (by simpa [hb] using hz_line b)
      (mul_mem hc (by simpa [hb] using hy_line b)))

/-- Let `Λ⁻ = Y.latticeMinus 1` and `Λ⁺ = Y.latticePlus 1` be the intersection with and the
projection to the span of the string of the lattice with basis `New.gradedLatticeBasis`. If `y` is
a vector of `Λ⁺` outside `Λ⁻`, then `s` is odd and `y` generates `Λ⁺` over `Λ⁻` at some place `w`
above `N = π π̄`, that is, a place of `P` or a conjugate of one. -/
lemma odd_and_exists_place_of_notMem_latticeMinus {y : ι → 𝔸f E} (hL : Y.SpansLattice a π u)
    (hπ : IsSplitSquarefree P N π) (hy : y ∈ Y.latticePlus 1) (hy_notMem : y ∉ Y.latticeMinus 1) :
    Odd s ∧
      ∃ w : FinPlace E, (w ∈ P ∨ star w ∈ P) ∧ ∀ z ∈ Y.latticePlus 1,
        ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • y) ∈ Y.latticeMinus 1 :=
  ⟨hL.odd_of_notMem_latticeMinus hπ hy hy_notMem,
    hL.exists_place_generates_of_notMem_latticeMinus hπ hy hy_notMem⟩

end Grading.SpansLattice

end New

end

end GrhPort0

-- New.UpperBound.Seesaw.Sandwich
section GrhPort1

/-!
# Bounds for the lattices of points on graded spaces

Let `Λ'` be the lattice `V.lattice x` of a finite point `x` of a graded space and `Λ` the lattice
of the point `1`. The file proves lattice steps of the induction for the bounds
`Q̄ ^ k Λ⁻ ⊆ Λ'⁻ ⊆ Q ^ (-k) Λ⁻`, where `q` generates `Q`.

* `New.Grading.smul_latticeMinus_le_of_map_latticePlus`: if `sh Λ⁺` is `a` times the `Λ⁻` of the
  next space, then the upper bound on one space and an inclusion `(q̄ / a) sh Λ'⁺ ⊆ Λ''⁻`, with
  `Λ''` the lattice of a point on the next space, give the lower bound on the next space.
* `New.Grading.SpansLattice.hasLatticeBounds_or_latticeSplitsAt`: for a grading over `X ⊕ Unit`,
  duality turns the lower bound into both bounds, unless `s` is odd and `Λ'` splits along `X ⊕ Unit`
  at a place above `N`.
* `New.Grading.LatticeSplitsAt.conj_scalarFin_mem`: if `Λ'` splits along `X` at a place `w ≠ w̄`,
  then the integral scalings of `X` supported at `w` and `w̄` preserve `Λ'`.

Notions from other files:

* `Gf E ι`: the finite adelic unitary group in the variables `ι`, whose elements are the finite
  points. The lattice `V.lattice x` is spanned over `Ô E` by the columns of `V.xFin * x`, where
  `V.xFin` is the finite frame of the hermitian space `V`.
* `New.Grading V N X s`: a splitting of the basis `ι` of `V` into an orthonormal part `X` of grade
  `0` and a string of `s` vectors, where vector `i` pairs only with vector `s - 1 - i`, to `1`,
  except that the middle vector (for odd `s`) pairs with itself to `-N`.
* `Y.latticePlus x`, `Y.latticeMinus x`: the projection `Λ'⁺` of the lattice of `x` to `X^⊥` and
  its intersection `Λ'⁻` with `X^⊥`, the span of the string.
* `Y.stringMapFin Y'`: the shift `sh` from the vectors of one graded space to those of the next.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open Matrix Pointwise Valued

noncomputable section

namespace New

open Seesaw Gf Space

variable {E X X' ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [DecidableEq X']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {s : ℕ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}

namespace Grading

section Splitting

/-- Let `Y` split the basis of `V` into `X` and a string spanning `X^⊥`, and let `Λ' = V.lattice x`
be the lattice of the point `x` of the finite adelic unitary group. Then `Λ'` splits along `X` at
the place `w` if there the projection `Λ'⁺` of `Λ'` to `X^⊥` lies in the intersection `Λ'⁻` of `Λ'`
with `X^⊥`, so the two are equal. The idempotent `idem {w}` cuts out the component at `w`. -/
def LatticeSplitsAt (Y : Grading V N X s) (w : FinPlace E) (x : Gf E ι) : Prop :=
  (idem {w} : 𝔸f E) • Y.latticePlus x ≤ Y.latticeMinus x

/-- If the lattice of `x` splits along `X` at the place `w`, then it splits at the complex conjugate
place `star w` too. -/
lemma LatticeSplitsAt.conj {Y : Grading V N X s} {w : FinPlace E} {x : Gf E ι}
    (h_split : Y.LatticeSplitsAt w x) : Y.LatticeSplitsAt (star w) x := by
  have h_idem : (idem {star w} : 𝔸f E) = star (idem {w}) := by
    rw [star_idem]
    congr with u
    exact eq_star_iff_eq_star.trans eq_comm
  simpa only [LatticeSplitsAt, h_idem] using star_smul_latticePlus_le_latticeMinus h_split

/-- In rational coordinates, the finite point `Y.inclXFin (scalarFin X z)` of `U(V)`, which scales
`X` by `z`, sends a vector `y` to `y + (z - 1) (y - p y)`, where `p = Y.stringProj` is the
projection to `X^⊥`. -/
lemma inclXFin_scalarFin_mulVec {Y : Grading V N X s} (z : unitary (𝔸f E)) (y : ι → 𝔸f E) :
    V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z)) *ᵥ y =
      y + (z.val - 1) • (y - Y.stringProj y) := by
  ext1 i
  obtain ⟨a | b, rfl⟩ := Y.indexEquiv.surjective i <;>
    simp [ratCoordMatrixFin_inclXFin, submatrix_mulVec_equiv, fromBlocks_mulVec,
      stringProj_apply_inl, stringProj_apply_inr, sub_mul, scalarFin]

omit [Fintype X] in
/-- Let the lattice of `x` split along `X` at the place `w`: there its projection to `X^⊥` lies in
the lattice. For every vector `y` of the lattice, the component at `w` (cut out by `idem {w}`) of
the part `y - Y.stringProj y` of `y` in `X` lies in the lattice. -/
lemma LatticeSplitsAt.idem_smul_sub_stringProj_mem {Y : Grading V N X s} {w : FinPlace E}
    {x : Gf E ι} (h_split : Y.LatticeSplitsAt w x) {y : ι → 𝔸f E} (hy : y ∈ V.lattice x) :
    (idem {w} : 𝔸f E) • (y - Y.stringProj y) ∈ V.lattice x := by
  have h_minus : (idem {w} : 𝔸f E) • Y.stringProj y ∈ Y.latticeMinus x :=
    smul_le_iff_forall.1 h_split _ (Submodule.mem_map_of_mem hy)
  rw [smul_sub]
  exact sub_mem ((V.lattice x).smul_mem ⟨_, idem_mem_Ô _⟩ hy) (mem_latticeMinus.1 h_minus).1

/-- At a place `u` where the unitary adele `z` is `1`, the finite point that scales `X` by `z`,
conjugated by the finite frame `V.xFin` into rational coordinates, has the identity matrix. -/
lemma inclXFin_scalarFin_map_evalAt {Y : Grading V N X s} {z : unitary (𝔸f E)} {u : FinPlace E}
    (hz : z.val u = 1) :
    (V.xFin * Y.inclXFin (scalarFin X z) * V.xFin⁻¹).map (evalAt u) = 1 := by
  refine Units.ext ?_
  change (V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z))).map (evalAt u) = 1
  rw [ratCoordMatrixFin_inclXFin]
  ext i l
  obtain ⟨i | i, rfl⟩ := Y.indexEquiv.surjective i <;>
    obtain ⟨l | l, rfl⟩ := Y.indexEquiv.surjective l <;>
    simp [scalarFin, Matrix.one_apply, diagonal_apply, apply_ite, hz]

/-- Let `x` be a point of the finite adelic unitary group `Gf E ι` whose lattice, spanned by the
columns of `V.xFin * x`, splits along `X` at a place `w ≠ w̄`: there its projection to `X^⊥` lies in
the lattice. Let `z` be an integral unitary adele that is `1` off `w` and `w̄`. Then the conjugate
by `x` of the scaling `Y.inclXFin (scalarFin X z)` of `X` by `z` lies in `maxCompactAt ι w`: it is
integral and trivial off `w` and `w̄`. -/
lemma LatticeSplitsAt.conj_scalarFin_mem {Y : Grading V N X s} {w : FinPlace E} {x : Gf E ι}
    (h_split : Y.LatticeSplitsAt w x) (hw : star w ≠ w)
    {z : unitary (𝔸f E)} (hz_int : z.val ∈ Ô E)
    (hz_off : ∀ u : FinPlace E, u ≠ w → star u ≠ w → z.val u = 1) :
    x⁻¹ * (Y.inclXFin (scalarFin X z) * x) ∈ maxCompactAt ι w := by
  refine ⟨V.conj_mem_stdLevel_iff.2 fun y hy ↦ ?_, mem_supportedOn.2 fun u hu hu' ↦ ?_⟩
  · -- The conjugate is integral, as the scaling by `z` maps the lattice of `x` into itself.
    show V.ratCoordMatrixFin (Y.inclXFin (scalarFin X z)) *ᵥ y ∈ V.lattice x
    have h_supp : z.val - 1 = (z.val - 1) * (idem {w} + idem {star w}) := by
      ext u
      by_cases hu : u = w
      · simp [hu, hw.symm]
      by_cases hu' : u = star w
      · simp [hu', hw]
      -- At a place other than `w` and `w̄` both sides are `0`.
      have h_off : z.val u = 1 := hz_off u hu fun h_eq ↦ hu' (eq_star_of_eq_star h_eq.symm)
      simp [h_off]
    rw [inclXFin_scalarFin_mulVec, h_supp, mul_smul, add_smul]
    -- The two components of the part of `y` in `X`, at `w` and at `w̄`, lie in the lattice.
    exact add_mem hy ((V.lattice x).smul_mem ⟨_, sub_mem hz_int (one_mem _)⟩ (add_mem
      (h_split.idem_smul_sub_stringProj_mem hy) (h_split.conj.idem_smul_sub_stringProj_mem hy)))
  · -- The conjugate is trivial at a place other than `w` and `w̄`, where `z` is `1`.
    have h_scaling : atPlace u (Y.inclXFin (scalarFin X z)) = 1 := by
      simpa [atPlace, mul_eq_one_iff_eq_inv] using inclXFin_scalarFin_map_evalAt (hz_off u hu hu')
    simp [h_scaling]

end Splitting

/-- Write `Λ⁺` and `Λ'⁺` for the projections to `X^⊥` of the lattices of `1` and `x`, `Λ⁻` and `Λ'⁻`
for their intersections with `X^⊥`, and `M⁻` and `M'⁻` for the intersections with `X'^⊥` of the
lattices of `1` and `x'` in `V'`. Let `sh Λ⁺ = a M⁻` and `(q̄ / a) sh Λ'⁺ ⊆ M'⁻` for finite ideles
`a`, `q`. Then the upper bound `q ^ k Λ'⁻ ⊆ Λ⁻` on `V` gives `q̄ ^ (k + 1) M⁻ ⊆ M'⁻` on `V'`. -/
lemma smul_latticeMinus_le_of_map_latticePlus {Y : Grading V N X s} {Y' : Grading V' N X' (s - 1)}
    {a q : (𝔸f E)ˣ} {k : ℕ} {x : Gf E ι} {x' : Gf E ι'}
    (h_shift_one_eq : (Y.latticePlus 1).map ((Y.stringMapFin Y').restrictScalars (Ô E)) =
      a.val • Y'.latticeMinus 1)
    (h_upper : q.val ^ k • Y.latticeMinus x ≤ Y.latticeMinus 1)
    (h_shift_le : (star q / a).val •
      (Y.latticePlus x).map ((Y.stringMapFin Y').restrictScalars (Ô E)) ≤ Y'.latticeMinus x') :
    star q.val ^ (k + 1) • Y'.latticeMinus 1 ≤ Y'.latticeMinus x' := by
  refine smul_le_iff_forall.2 fun y hy ↦ ?_
  obtain ⟨z, hz, hzy⟩ : ∃ z ∈ Y.latticePlus 1, Y.stringMapFin Y' z = a.val • y :=
    h_shift_one_eq.ge (Submodule.smul_mem_pointwise_smul y a.val _ hy)
  -- The dual `q̄ ^ k Λ⁺ ⊆ Λ'⁺` of the upper bound puts `q̄ ^ k z` into `Λ'⁺`.
  have h_mem : star (q.val ^ k) • z ∈ Y.latticePlus x :=
    smul_le_iff_forall.1 (star_smul_latticePlus_le h_upper) z hz
  have h_eq : star q.val ^ (k + 1) • y =
      (star q / a).val • Y.stringMapFin Y' (star (q.val ^ k) • z) := by
    rw [map_smul, hzy, smul_smul, smul_smul, mul_right_comm, ← Units.val_mul, div_mul_cancel,
      Units.coe_star, star_pow, pow_succ']
  rw [h_eq]
  exact smul_le_iff_forall.1 h_shift_le _ (Submodule.mem_map_of_mem h_mem)

omit [Fintype X] in
/-- Write `Λ±` and `Λ'±` for the projection to `X^⊥` (`+`) and the intersection with it (`-`) of the
lattices of `1` and `x`, and `v` for the valuation at a place. Let `q` and `q̄` be units at `w`, let
`q̄ ^ k Λ⁻ ⊆ Λ'⁻` and `q ^ k Λ'⁺ ⊆ Λ⁺`, and let `y ∈ Λ'⁻` be such that `q ^ k y` generates `Λ⁺` over
`Λ⁻` at `w`. Then the lattice of `x` splits at `w`: there `Λ'⁺ ⊆ Λ⁺ = Λ⁻ + Ô y ⊆ Λ'⁻`. -/
lemma latticeSplitsAt_of_generates {Y : Grading V N X s} {q : (𝔸f E)ˣ} {k : ℕ} {x : Gf E ι}
    {w : FinPlace E} {y : ι → 𝔸f E}
    (h_lower : star q.val ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x)
    (h_dual : q.val ^ k • Y.latticePlus x ≤ Y.latticePlus 1)
    (hy : y ∈ Y.latticeMinus x) (hq : v (q.val w) = 1) (hq_star : v (q.val (star w)) = 1)
    (h_gen : ∀ z ∈ Y.latticePlus 1,
      ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • q.val ^ k • y) ∈ Y.latticeMinus 1) :
    Y.LatticeSplitsAt w x := by
  refine smul_le_iff_forall.2 fun z hz ↦ ?_
  obtain ⟨c, hc, h_sub⟩ : ∃ c ∈ Ô E,
      (idem {w} : 𝔸f E) • (q.val ^ k • z - c • q.val ^ k • y) ∈ Y.latticeMinus 1 :=
    h_gen (q.val ^ k • z) (smul_le_iff_forall.1 h_dual z hz)
  -- The norm `n = (q̄ q) ^ k` is a unit at `w`, so its inverse is integral there.
  let n : (𝔸f E)ˣ := (star q * q) ^ k
  have hn : idem {w} * n⁻¹.val ∈ Ô E := by
    simp [idem_mul_mem_Ô, n, ← inv_pow, idele_inv_apply_and_ne_zero, hq, hq_star]
  have h_inv : n⁻¹.val * (star q.val ^ k * q.val ^ k) = 1 := by
    rw [← mul_pow]
    exact n.inv_mul
  -- Split the component of `z` at `w` into its parts from `Λ⁻` and from `y`.
  have h_eq : (idem {w} : 𝔸f E) • z = (idem {w} * n⁻¹.val) • star q.val ^ k •
      (idem {w} : 𝔸f E) • (q.val ^ k • z - c • q.val ^ k • y) + (idem {w} * c) • y := by
    linear_combination (norm := module)
      (-(idem {w} * idem {w}) * h_inv - idem_mul_self (E := E) {w}) • (z - c • y)
  have h_sub_mem : star q.val ^ k • (idem {w} : 𝔸f E) • (q.val ^ k • z - c • q.val ^ k • y) ∈
      Y.latticeMinus x :=
    smul_le_iff_forall.1 h_lower _ h_sub
  rw [h_eq]
  exact add_mem ((Y.latticeMinus x).smul_mem ⟨_, hn⟩ h_sub_mem)
    ((Y.latticeMinus x).smul_mem ⟨_, mul_mem (idem_mem_Ô _) hc⟩ hy)

/-- Let the lattice of `1` have the basis `gradedLatticeBasis` built from the ideles `a`, `π` and
the unitary adele `u`. Let `N = π π̄` with `π` a uniformiser at the places of `P`, none of which has
its conjugate in `P`, and a unit elsewhere, and let `q` be a unit at the places of `P` and their
conjugates. Write `Λ⁻` and `Λ'⁻` for the intersections of the lattices of `1` and `x` with
`(X ⊕ Unit)^⊥`, and assume the lower bound `q̄ ^ k Λ⁻ ⊆ Λ'⁻`. Then the upper bound `q ^ k Λ'⁻ ⊆ Λ⁻`
holds too, or `s` is odd and the lattice of `x` splits at some `w ∈ P`: there its projection to
`(X ⊕ Unit)^⊥` lies in `Λ'⁻`. -/
lemma SpansLattice.hasLatticeBounds_or_latticeSplitsAt {Y : Grading V N (X ⊕ Unit) s}
    {a π q : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {P : Finset (FinPlace E)} {k : ℕ} {x : Gf E ι}
    (hL : Y.SpansLattice a π u) (hπ : IsSplitSquarefree P N π)
    (hq : ∀ w : FinPlace E, w ∈ P ∨ star w ∈ P → v (q.val w) = 1)
    (h_lower : star q.val ^ k • Y.latticeMinus 1 ≤ Y.latticeMinus x) :
    Y.HasLatticeBounds q.val k x ∨ Odd s ∧ ∃ w ∈ P, Y.LatticeSplitsAt w x := by
  have h_dual : q.val ^ k • Y.latticePlus x ≤ Y.latticePlus 1 := by
    simpa only [star_pow, star_star] using star_smul_latticePlus_le h_lower
  refine or_iff_not_imp_left.2 fun h_fail ↦ ?_
  obtain ⟨y, hy, hy_notMem⟩ : ∃ y ∈ Y.latticeMinus x, q.val ^ k • y ∉ Y.latticeMinus 1 := by
    by_contra! h_upper
    exact h_fail ⟨h_lower, smul_le_iff_forall.2 h_upper⟩
  -- The vector `q ^ k y` of `Λ⁺` is not in `Λ⁻`, so it generates `Λ⁺` over `Λ⁻` at some `w ∣ N`.
  have h_plus : q.val ^ k • y ∈ Y.latticePlus 1 :=
    smul_le_iff_forall.1 h_dual y (latticeMinus_le_latticePlus hy)
  obtain ⟨hs, w, hw, h_gen⟩ : Odd s ∧ ∃ w : FinPlace E, (w ∈ P ∨ star w ∈ P) ∧
      ∀ z ∈ Y.latticePlus 1,
        ∃ c ∈ Ô E, (idem {w} : 𝔸f E) • (z - c • q.val ^ k • y) ∈ Y.latticeMinus 1 :=
    hL.odd_and_exists_place_of_notMem_latticeMinus hπ h_plus hy_notMem
  have hw_star : star w ∈ P ∨ star (star w) ∈ P := by simpa [or_comm] using hw
  have h_split : Y.LatticeSplitsAt w x :=
    latticeSplitsAt_of_generates h_lower h_dual hy (hq w hw) (hq (star w) hw_star) h_gen
  rcases hw with hw | hw
  · exact ⟨hs, w, hw, h_split⟩
  · exact ⟨hs, star w, hw, h_split.conj⟩

/-- Suppose that each translate `r x` by the finite Bessel subgroup `Y.besselFin` whose lattice is
graded (closed under the projections to the grades) has the bounds `Y.HasLatticeBounds q k`. Then
the orbit of `x` is bounded: some translate has both properties, as every orbit has a graded
lattice. The field `E` is assumed to contain a primitive root of unity of order `5040`. -/
lemma HasBoundedOrbit.of_forall [HasPrimitiveRoot5040 E] {Y : Grading V N X s} {q : 𝔸f E} {k : ℕ}
    {x : Gf E ι} (h_bounds : ∀ r ∈ Y.besselFin,
      Y.IsGraded (V.lattice (r * x)) → Y.HasLatticeBounds q k (r * x)) :
    Y.HasBoundedOrbit q k x := by
  obtain ⟨u, hu, h_graded⟩ :
      ∃ u : Gf E ι, ((1, u) : G E ε) ∈ Y.unipotent ∧ Y.IsGraded (V.lattice (u * x)) :=
    Y.exists_isGraded x
  have hu_bessel : u ∈ Y.besselFin := Y.unipotent_le_besselGroup hu
  exact ⟨u, hu_bessel, h_graded, h_bounds u hu_bessel h_graded⟩

/-- Let the lattice of `1`, spanned by the finite frame `V.xFin`, have the basis
`gradedLatticeBasis` with parameters `a`, `π`, `u`. If the orbit of the finite point `x` under the
finite Bessel subgroup `Y.besselFin` has an integral point `r x ∈ stdLevel E ι`, then some point of
the orbit has a graded lattice with the bounds for `k = 0`: the lattice of `r x` is the one of
`1`. -/
lemma SpansLattice.hasBoundedOrbit_zero {Y : Grading V N (X ⊕ Unit) s} {a π : (𝔸f E)ˣ}
    {u : unitary (𝔸f E)} (hL : Y.SpansLattice a π u) (q : 𝔸f E) {r x : Gf E ι}
    (hr : r ∈ Y.besselFin) (hx : r * x ∈ stdLevel E ι) : Y.HasBoundedOrbit q 0 x := by
  have h_lattice : V.lattice (r * x) = V.lattice 1 := (lattice_eq_iff.2 (by simpa using hx)).symm
  have h_minus : Y.latticeMinus (r * x) = Y.latticeMinus 1 := by simp [latticeMinus, h_lattice]
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · simpa [h_lattice] using hL.isGraded
  · simp [h_minus]
  · simp [h_minus]

end Grading

end New

end

end GrhPort1

-- New.UpperBound.Seesaw.UnfoldingStages
section GrhPort2

/-!
# Unfolding the chain of lifts: double lifts and the functions of the unfolding

A double theta integral over two definite unitary groups is a coefficient of the composite of two
lifts. Two unfolding steps give the double lift of the finite evaluation. Starting from `𝒲_φ`, each
unfolding step then gives an equivariant function on the next group `R_j`. Their supports are
bounded when the source form is ramified.

## Main definitions and results

* `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq`: take the product of two
  constant terms. Integrate it over the Bessel subgroup `New.Grading.besselGroup` of `Y'`, and over
  that of `Y` against an equivariant function `W`. The result is an integral over the unitary group
  of `X`. Its integrand is `W` times a constant times a theta integral over the unitary group of
  `X'`. The theta integral is of the datum translated by `New.Seesaw.stackedStringMap` and cut down
  along `New.Seesaw.DoubleLiftData.splitting`.
* `New.Data.unfoldStage`: the function `𝒲_{k+1}` that the first `k + 1` unfolding steps leave;
  `New.Data.exists_unfoldStage_eq_algFormCoeff` evaluates it after each double lift.
* `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero`: the support lemma, in terms of graded
  lattices.

Notions from other files:
* `New.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors; `Y.inclX` embeds the unitary group of `X`.
* `New.Seesaw.DoubleLiftData`: For gradings `Y, Y', Y''` of `V, V', V''`, it identifies the
  grade-zero part of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus hyperbolic planes.
* `New.Space.Splitting.zeroTerm`: For a splitting with frames `i`, `k`, the map that sends a datum f
  to y ↦ the mean of f(i y + k b) over adelic vectors b modulo rational ones.
* `New.Seesaw.flipSum`: For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its
  form negated and V''.
* `New.Seesaw.stackedStringMap`: The adelic map (T*, T') from V' to V⁻ ⊕ V'', where
  `T = Y.stringMap Y'` and `T' = Y'.stringMap Y''`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

/-!
## Two unfolding steps and the double lift of the finite evaluation

Notation as in `New.UpperBound.Seesaw.EdgePairEvaluation`. `D : New.Seesaw.DoubleLiftData X'' q Y Y'
Y''` describes three graded spaces `V, V', V''` with definite parts. `New.Seesaw.arrowProduct` joins
data on `Hom (V, V')` and `Hom (V', V'')`, and `New.Seesaw.tripleWeil` is the joint Weil action.
`New.stdSpace E X` is the standard definite space on `X`, and `(stdSpace E X).quotMeasure`
integrates over its unitary group modulo rational points. `New.Grading.constTermAtStringMap` is the
constant term at the map `Y.stringMap Y'` along maps of positive degree. `New.algFormCoeff 1 t φ` is
the coefficient of an algebraic form `φ` at a linear form `t`.
-/

namespace New.Seesaw

open Matrix MeasureTheory Space Subtype Fintype Exchange Splitting Grading LinearMap MvPolynomial
  Subgroup Fock CoordChange Finset

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {N : E}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
  {Y : Grading V N X s} {Y' : Grading V' N X' s'} {Y'' : Grading V'' N X₀ s''}

/-- A coefficient of an algebraic form times the theta function of a triple Weil translate is
integrable over the compact quotients of the two definite unitary groups. -/
lemma integrable_algFormCoeff_mul_theta_tripleWeil {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e : NumberField.InfinitePlace E → ℤ} (a b : AutChar E)
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : ↥(AlgForm X κ e)) (g : G E (1 : X'' → ℤˣ))
    (f : 𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))) :
    Integrable (fun x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ) ↦ algFormCoeff 1 t φ x.1 *
        θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
          (tripleWeil a b (x.1, x.2, g) f))
      ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) := by
  obtain ⟨h_cont, h_rat, -⟩ := (stdSpace E X).isAutomorphic_algFormCoeff (L := t) φ
  refine integrable_of_isCocompact (isCocompact_prod (stdSpace E X).isCocompact_Gamma
    (stdSpace E X').isCocompact_Gamma) ?_ ?_
  · -- the coefficient is continuous and the Weil action is continuous in the group points
    simp [tripleWeil, pairChar, mul_assoc, -circleChar_inv_apply]
    fun_prop
  · -- both factors are invariant under rational points
    rintro ⟨γ, δ⟩ ⟨hγ, hδ⟩ ⟨x, r⟩
    simp only [Prod.mk_mul_mk, h_rat γ hγ x, theta_tripleWeil_rat_mul a b f γ hγ δ hδ x r g]

/-- Write `P ⊗ Φ` for `integrated` applied to the Fock vector `polyVector P` and the finite datum
`Φ`. Combining with `arrowProduct` the data `P ⊗ Φ` on `Hom(X, X')` and `Q ⊗ Φ'` on `Hom(X', X'')`,
for polynomials `P` and `Q`, gives the datum `P Q ⊗ arrowTensor (Φ ⊗ Φ')` on `Hom(X', X⁻ ⊕ X'')`.
The variables of `P` are transposed into the block of `X`, and those of `Q` go into the block of
`X''`. -/
lemma arrowProduct_integrated_polyVector (P : MvPolynomial (NumberField.InfinitePlace E × X' × X) ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × X'' × X') ℂ)
    (Φ : ((stdSpace E X).hom (stdSpace E X')).finitePart)
    (Φ' : ((stdSpace E X').hom (stdSpace E X'')).finitePart) :
    arrowProduct
        (integrated ((stdSpace E X).hom (stdSpace E X'))
          (polyVector (realSigns E (homSigns (1 : X → ℤˣ) (1 : X' → ℤˣ))) P) Φ)
        (integrated ((stdSpace E X').hom (stdSpace E X''))
          (polyVector (realSigns E (homSigns (1 : X' → ℤˣ) (1 : X'' → ℤˣ))) Q) Φ') =
      integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
        (polyVector (realSigns E (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ))))
          (rename (fun (v, j, i) ↦ (v, Sum.inl i, j)) P *
            rename (fun (v, i, j) ↦ (v, Sum.inr i, j)) Q))
        (arrowTensor (Φ ⊗ₜ Φ')) := by
  simp [arrowProduct, flipPoly, pairSign, rename_eq_aeval, bind₁_bind₁, map_integrated,
    realMap_flipCoords_polyVector, boxProd_integrated, realBoxProd_polyVector]
  -- the two descriptions of the renamed variables of `P` and `Q` agree by definition
  rfl

/-- Write U(X) for the adelic unitary group of the standard definite space `stdSpace E X`, and
`flipSum` for the sum X⁻ ⊕ X'' of X with its form negated and X''. Let the families `k`, `k'`
compute the theta lifts of algebraic forms from `X` to `X'` and from `X'` to `X''` (`IsThetaLift`)
for the characters `rankTwist (a o)` and `rankTwist (b o)`, the twists of the automorphic characters
`a o`, `b o` of U(1) by a power of a fixed character that depends on the rank. Let `L o` be the
composite lift, which sends `Φ ⊗ Φ'` to `k' o Φ' ∘ k o Φ`. For every vector `u` of the Fock space of
`Hom(X', X⁻ ⊕ X'')` and every linear form `t` there is a linear form `t''` with the following
property for all `o`, finite data `y`, forms `φ` and points `g` of U(X''). Carry `y` to
`Hom(X', X⁻ ⊕ X'')` by `arrowTensor`, tensor it with `u` (`integrated`), and move it by `(x, r, g)`
under the Weil action `tripleWeil (a o) (b o)` of U(X) × U(X') × U(X''). Integrate its theta value
over `r`, and then over `x` against the coefficient of `φ` at `t`, both modulo rational points. The
result is the coefficient of `L o y φ` at `t''`, taken at `g`. -/
lemma integral_theta_tripleWeil_eq_lift_comp {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e e' e'' : NumberField.InfinitePlace E → ℤ} {O : Type*}
    {k : O → ↥((stdSpace E X).hom (stdSpace E X')).finitePart →ₗ[ℂ]
      ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X' κ e')}
    {k' : O → ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
      ↥(AlgForm X' κ e') →ₗ[ℂ] ↥(AlgForm X'' κ e'')}
    {a b : O → AutChar E} (hk : IsThetaLift κ e e' (fun o : O ↦ rankTwist (a o)) k)
    (hk' : IsThetaLift κ e' e'' (fun o : O ↦ rankTwist (b o)) k')
    (u : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
      (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ))))))
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) :
    -- the composite lift: `L o (Φ ⊗ₜ Φ')` is `k' o Φ'` after `k o Φ`
    let L (o : O) : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart →ₗ[ℂ]
          ↥(AlgForm X κ e) →ₗ[ℂ] ↥(AlgForm X'' κ e'') :=
      TensorProduct.lift (LinearMap.flip
        (compl₁₂ (llcomp ℂ (AlgForm X κ e) (AlgForm X' κ e') (AlgForm X'' κ e'')) (k' o) (k o)))
    ∃ t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ, ∀ (o : O)
      (y : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart)
      (φ : ↥(AlgForm X κ e)) (g : G E (1 : X'' → ℤˣ)),
      ∫ x : G E (1 : X → ℤˣ), algFormCoeff 1 t φ x *
          ∫ r : G E (1 : X' → ℤˣ),
            θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
              (tripleWeil (V'' := stdSpace E X'') (a o) (b o) (x, r, g)
                (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u
                  (arrowTensor y))) ∂(stdSpace E X').quotMeasure
        ∂(stdSpace E X).quotMeasure =
      algFormCoeff 1 t'' (L o y φ) g := by
  -- The families given by a linear form `t''` make up a finite-dimensional, hence closed, space,
  -- and the family of integrals `J u` is continuous in `u`. So it suffices to take for `u` a Fock
  -- polynomial, a sum of products `P Q`, and then the double integral is an iterated theta lift.
  intro L
  obtain ⟨z, -, hz⟩ := theta_arrowProduct (stdSpace E X) (stdSpace E X') (stdSpace E X'')
  let F (o : O) (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ))
      (x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ)) :
      𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) →L[ℂ] ℂ :=
    algFormCoeff 1 t φ x.1 •
      θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) ∘L
        tripleWeil (V'' := stdSpace E X'') (a o) (b o) (x.1, x.2, g)
  have hF {o : O} {φ : AlgForm X κ e} {g : G E (1 : X'' → ℤˣ)}
      (f : 𝒮 ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))) :
      Integrable (F o φ g · f) ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) := by
    simpa [F] using integrable_algFormCoeff_mul_theta_tripleWeil (a o) (b o) t φ g f
  let J (u : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E
        (homSigns (1 : X' → ℤˣ) (-(1 : X → ℤˣ) ⊕ᵥ (1 : X'' → ℤˣ)))))) (o : O)
      (y : TensorProduct ℂ ↥((stdSpace E X).hom (stdSpace E X')).finitePart
        ↥((stdSpace E X').hom (stdSpace E X'')).finitePart)
      (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ)) : ℂ :=
    strongIntegral ((stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure) (F o φ g)
      (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u (arrowTensor y))
  have hJ (u) (o : O) (y) (φ : AlgForm X κ e) (g : G E (1 : X'' → ℤˣ)) : J u o y φ g =
      ∫ x : G E (1 : X → ℤˣ) × G E (1 : X' → ℤˣ), F o φ g x
        (integrated ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) u
          (arrowTensor y)) ∂(stdSpace E X).quotMeasure.prod (stdSpace E X').quotMeasure := by
    simp [J, strongIntegral_apply, hF]
  -- `Λ t''` is the family on the right side of the claim, a linear function of `t''`.
  let Λ := IsLinearMap.mk' (R := ℂ)
    (fun (t'' : (WeylIndex X'' κ → ℂ) →ₗ[ℂ] ℂ) (o : O) y (φ : AlgForm X κ e) ↦
      algFormCoeff 1 t'' (L o y φ))
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  suffices h_mem : ∀ u, J u ∈ Λ.range by
    obtain ⟨t'', ht''⟩ := h_mem u
    refine ⟨t'', fun o y φ g ↦ ?_⟩
    have h_eq : J u o y φ g = algFormCoeff 1 t'' (L o y φ) g := by
      rw [← ht'']
      rfl
    rw [← h_eq, hJ, integral_prod _ (hF _)]
    simp [F, integral_const_mul]
  refine isClosed_property denseRange_polyVector
    (Λ.range.closed_of_finiteDimensional.preimage_of_continuous (f := J)) fun R ↦ ?_
  -- `R` is a sum of products of a polynomial on `Hom(X, X')` and one on `Hom(X', X'')`.
  let inl : NumberField.InfinitePlace E × X' × X → NumberField.InfinitePlace E × (X ⊕ X'') × X' :=
    fun (v, j, i) ↦ (v, Sum.inl i, j)
  let inr : NumberField.InfinitePlace E × X'' × X' → NumberField.InfinitePlace E × (X ⊕ X'') × X' :=
    fun (v, i, j) ↦ (v, Sum.inr i, j)
  have hR : R ∈ (rename inl).range.toSubmodule * (rename (R := ℂ) inr).range.toSubmodule :=
    mem_rename_range_mul inl inr (by simp [inl, inr]) R
  -- the polynomials that satisfy the claim are closed under addition, so products suffice
  have h_add (u₁ u₂) : J (u₁ + u₂) = J u₁ + J u₂ := by
    ext
    simp [J]
  refine Submodule.mul_induction_on hR ?_ fun P₁ P₂ h₁ h₂ ↦ by
    simpa only [Set.mem_preimage, SetLike.mem_coe, map_add, h_add] using add_mem h₁ h₂
  rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
  obtain ⟨t', ht'⟩ := hk P t
  obtain ⟨t'', ht''⟩ := hk' (z • Q) t'
  use t''
  ext o y φ g
  change algFormCoeff 1 t'' (L o y φ) g = _
  induction y with
  | tmul Φ Φ' =>
    -- Unfold the left side by `ht''` and `ht'`: both sides are iterated integrals, and by `hz`
    -- the kernel of `P Q` is `z` times the product of the two theta kernels.
    have h_lift : L o (Φ ⊗ₜ Φ') φ = k' o Φ' (k o Φ φ) := by simp [L]
    rw [h_lift, ← ht'', hJ, integral_prod_symm _ (hF _)]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    simp only [← ht', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [F, map_smul, smul_eq_mul, mul_assoc, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
    have h_reorder (θQ θP c : ℂ) : z * (θQ * (θP * c)) = c * (z * (θP * θQ)) := by ring
    rw [h_reorder, ← hz, arrowProduct_twistedPairWeil, arrowProduct_integrated_polyVector]
    rfl
  | add y y' ih ih' =>
    rw [map_add, LinearMap.add_apply, map_add, Pi.add_apply, ih, ih']
    simp [J]

/-- Let `Y, Y', Y''` be gradings of the hermitian spaces `V, V', V''`, and let `D` be data for two
consecutive lifts. The constant term `Y.constTerm Y'.gradeOf f w` is the mean of the theta function
of `f`, Heisenberg translated by `w` (`homHeisenbergOp w`), over the maps `V → V'` that raise
grades. The datum `arrowProduct f f'` on `Hom(V', V⁻ ⊕ V'')` joins `f` and `f'`, where `V⁻` is `V`
with its form negated; by `hθ` its theta value is `z ≠ 0` times the product of those of `f` and
`f'`. The splitting `D.homZeroPart.splitting` cuts `Hom(V', V⁻ ⊕ V'')` down to its part of degree
zero, and its zero term is the mean over the maps of positive degree. Then the product of the
constant terms of `f` at `w` and of `f'` at `w'` is `z⁻¹` times the value at 0 of the zero term of
the join of the two translates. -/
lemma DoubleLiftData.constTerm_mul_constTerm_eq_inv_mul_zeroTerm (D : DoubleLiftData X'' q Y Y' Y'')
    {z : ℂ} (hz : z ≠ 0)
    (hθ : ∀ (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')),
      θ (V'.hom (flipSum V V'')) (arrowProduct f f') = z * ((V.hom V').θ f * (V'.hom V'').θ f'))
    (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')) (w : Matrix ι' ι (𝔸 E)) (w' : Matrix ι'' ι' (𝔸 E)) :
    Y.constTerm Y'.gradeOf f w * Y'.constTerm Y''.gradeOf f' w' = z⁻¹ *
      D.homZeroPart.splitting.zeroTerm
        (arrowProduct (homHeisenbergOp w f) (homHeisenbergOp w' f')) 0 := by
  -- The right side is a mean over the maps V' → V⁻ ⊕ V'' of positive degree. Such a map is a pair
  -- (a*, a') with a : V → V' and a' : V' → V'', so the mean is an iterated mean over a and a',
  -- and `hθ` factors the integrand.
  -- `φ (a, a')` is the map (a*, a'), cut down to its entries of positive degree
  let φ : (ι' × ι → 𝔸 E) × (ι'' × ι' → 𝔸 E) →+
      ({r : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2} → 𝔸 E) :=
    .mk' (fun a ↦ matrixToVec ((V.formAdjoint V' (vecToMatrix a.1)).fromRows (vecToMatrix a.2)) ∘
      val)
      (by simp [funext_iff, Y.formAdjoint_apply Y', mul_add, add_mul, vecToMatrix, matrixToVec])
  have h_cont : Continuous φ := by
    simp [continuous_pi_iff, φ, Y.formAdjoint_apply Y', -continuous_prodMk, vecToMatrix,
      matrixToVec, mul_assoc]
    exact ⟨by fun_prop, by fun_prop⟩
  have h_rat : ∀ᵉ (a ∈ ratVectors E (ι' × ι)) (a' ∈ ratVectors E (ι'' × ι')),
      φ (a, a') ∈ ratVectors E _ := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    simp [mem_ratVectors, φ, Y.formAdjoint_apply Y', ← map_mul, ratAdeles, vecToMatrix, matrixToVec]
  have h_onto : Function.Surjective φ := by
    intro b₀
    obtain ⟨b, rfl⟩ := val_injective.surjective_comp_right b₀
    -- every entry comes from the pair (rows₁ b)*, rows₂ b
    use (matrixToVec (V'.formAdjoint V (vecToMatrix b).toRows₁),
      matrixToVec (vecToMatrix b).toRows₂)
    change matrixToVec (fromRows _ _) ∘ val = _
    simp [formAdjoint_formAdjoint]
  rw [eq_inv_mul_iff_mul_eq₀ hz, Splitting.zeroTerm_apply,
    ← quotMean_quotMean (ratVectors E (ι' × ι)) (isContPeriodic_along_k ..)
      (ratVectors E (ι'' × ι')) φ h_cont h_rat h_onto]
  -- both sides become double integrals of `θ` of one translate of `arrowProduct f f'`
  simp_rw [constTerm, quotMean, ← integral_mul_const, ← integral_const_mul, ← theta_rho, ← hθ,
    ← homHeisenbergOp_arrowProduct, homHeisenbergOp, ← x_inv_mulVec_matrixToVec, mulVec_zero,
    zero_add]
  congr! with a a'
  -- the translation vectors agree: (a*, a') has positive degree when a and a' have
  rw [← kAdelic_mulVec D.homZeroPart.splitting rfl]
  · congr 1
    simp +contextual [_root_.funext_iff, φ, Y.formAdjoint_apply Y', matrixToVec, vecToMatrix]
  · simp +contextual [Y.formAdjoint_apply Y', matrixToVec, vecToMatrix, LE.le.not_gt]

/-- The adjoint of a map (A, B) into V⁻ ⊕ V'' is (−A*, B*). -/
lemma formAdjoint_fromRows (A : Matrix ι ι' (𝔸 E)) (B : Matrix ι'' ι' (𝔸 E)) :
    V'.formAdjoint (flipSum V V'') (A.fromRows B) =
      (-V'.formAdjoint V A).fromCols (V'.formAdjoint V'' B) := by
  simp [formAdjoint, flipSpace, ← Matrix.ext_iff, Matrix.mul_apply]

/-- Let `D` be data for the two consecutive lifts `Y → Y' → Y''`, and let `n` be a unipotent element
of U(V'), with matrix `V'.ratCoordMatrix n` in rational coordinates. Let
`S = stackedStringMap Y Y' Y''` be the map (T*, T') from V' to V⁻ ⊕ V'' made of the maps `T`, `T'`
between consecutive strings. As a vector of `Hom(V', V⁻ ⊕ V'')` in adelic coordinates
(`homAtPoint`), the map `S (n - 1)` is a sum of two parts. The first is a map of positive degree,
with entries `y`. The second is a map of degree zero that sends `X'` into an isotropic half of the
hyperbolic planes indexed by `q`. Its matrix is `Y'.genericConst`, the constant of the grading,
times the block of `n - 1` whose rows are the basis vectors `D.gradeOne` of grade one and whose
columns are `X'`. -/
lemma DoubleLiftData.exists_add_eq_homAtPoint_stackedStringMap (D : DoubleLiftData X'' q Y Y' Y'')
    {n : G E ε'} (hn : n ∈ Y'.unipotent) :
    ∃ y : { i : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i.1 - Y'.gradeOf i.2 } → 𝔸 E,
      D.homZeroPart.splitting.kAdelic *ᵥ y +
          D.homZeroPart.splitting.iAdelic *ᵥ ((removePlanes q (flipSum (stdSpace E X)
            (stdSpace E X''))).homTarget (stdSpace E X')).kAdelic *ᵥ (fun p : q × X' ↦
            ↑Y'.genericConst * (V'.ratCoordMatrix n - 1) (D.gradeOne p.1)
              (Y'.indexEquiv (Sum.inl p.2))) =
        V'.homAtPoint (flipSum V V'') (stackedStringMap Y Y' Y'' * (V'.ratCoordMatrix n - 1)) := by
  obtain rfl : s' = s - 1 := D.length_middle
  obtain rfl : s'' = s - 1 - 1 := D.length_last
  -- in rational coordinates, the difference u of the two vectors lives in positive degree
  let σ := D.homZeroPart.splitting
  let planes := (removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))).homTarget (stdSpace E X')
  let u : (ι ⊕ ι'') × ι' → 𝔸 E :=
    matrixToVec (stackedStringMap Y Y' Y'' * (V'.ratCoordMatrix n - 1)) -
      (σ.i.map toAdele *
        ((stdSpace E X').hom (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X'')))).x.val) *ᵥ
        planes.kAdelic *ᵥ fun p : q × X' ↦
          ↑Y'.genericConst * (V'.ratCoordMatrix n - 1) (D.gradeOne p.1) (Y'.indexEquiv (.inl p.2))
  have hu (p) (hp : ¬0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) p.1 - Y'.gradeOf p.2) : u p = 0 := by
    obtain h_ne | ⟨⟨i, l⟩, rfl⟩ := not_or_of_imp (D.homZeroPart.mem_range_index p).mpr
    · -- negative degree: `stackedStringMap` has degree ≥ -1 and n - 1 has degree ≥ 1, so the first
      -- term vanishes; the second term lives in degree zero
      have h_deg : HasDegreeGe (Y.gradeOf ⊕ᵥ Y''.gradeOf) Y'.gradeOf (-1)
          (stackedStringMap Y Y' Y'') := by
        rintro (i | i)
        · simp +contextual [stackedStringMap, Y.formAdjoint_apply Y',
            Y.hasDegreeGe_neg_one_stringMap _, add_comm]
        · exact Y'.hasDegreeGe_neg_one_stringMap i
      simp [u, σ, D.homZeroPart.incl_eq_zero, h_ne,
        ↓h_deg.mul (Y'.mem_unipotent.mp hn) le_rfl p.1 p.2 (by omega), GradeZeroPart.splitting,
        matrixToVec, Matrix.mul_apply, mulVec, dotProduct]
    · -- degree zero: p is a basis vector of the weight-zero part; compute the entry by
      -- `D.stackedStringMap_apply`
      simp [u, σ, planes, homZeroPart, GradeZeroPart.hom, D.stackedStringMap_apply, homTarget,
        removePlanes, inclMatrix, sum_prod_type, apply_ite toAdele, sum_mul, sum_comm, kAdelic,
        Matrix.mul_assoc, GradeZeroPart.splitting, Matrix.one_apply, matrixToVec, Matrix.mul_apply,
        mulVec, dotProduct, mul_assoc]
  -- the frame `k` returns `u`, and the frame `i` adds back what was subtracted
  use u ∘ val
  rw [show σ.kAdelic *ᵥ u ∘ val = (↑(V'.hom (flipSum V V'')).x⁻¹ : Matrix _ _ _) *ᵥ u from
    kAdelic_mulVec σ rfl hu, iAdelic, Space.ratMap, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_add,
    sub_add_cancel, x_inv_mulVec_matrixToVec]

/-- The stacked map `stackedStringMap Y Y' Y''` = (T*, T'), with `T = Y.stringMap Y'` and
`T' = Y'.stringMap Y''`, is isotropic. Its `formAdjoint` for `flipSum V V''` times it is -T T* + T'*
T' = 0: given the double-lift data `D`, both products depend only on `Y'` and the common constant
`genericConst`. -/
lemma formAdjoint_stackedStringMap_mul_stackedStringMap (D : DoubleLiftData X'' q Y Y' Y'') :
    V'.formAdjoint (flipSum V V'') (stackedStringMap Y Y' Y'') * stackedStringMap Y Y' Y'' = 0 := by
  obtain rfl : s' = s - 1 := D.length_middle
  obtain rfl : s'' = s - 1 - 1 := D.length_last
  rw [stackedStringMap, formAdjoint_fromRows]
  simp [formAdjoint_stringMap_mul_stringMap, D.c_eq, formAdjoint_formAdjoint, fromCols_mul_fromRows]

/-- In the second argument `h` of `constTermAtStringMap`, a unipotent `n` in `Y'.unipotent` moves
into the map at which `constTerm` is taken: `Y.stringMap Y'` is multiplied on the left by the matrix
of `n⁻¹` in rational coordinates. -/
lemma constTermAtStringMap_unipotent_mul_right {Y' : Grading V' N X' (s - 1)}
    (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V')) {n : G E ε'}
    (hn : n ∈ Y'.unipotent) (g : G E ε) (h : G E ε') :
    Y.constTermAtStringMap Y' α f g (n * h) = Y.constTerm Y'.gradeOf
      (twistedPairWeil α (g, h) f) (V'.ratCoordMatrix n⁻¹ * Y.stringMap Y') := by
  simpa using Y.constTerm_mul (Y' := Y') Y'.gradeOf_stringReversal
    (.inr ⟨one_mem _, Y'.mem_unipotent.1 hn⟩) g h _

/-- For `n` in `Y.unipotent`, `Y.constTermAtStringMap Y' α f (n * g) h` is `Y.constTerm` for the
weights `Y'.gradeOf` of `twistedPairWeil α (g, h) f` at `Y.stringMap Y' * V.ratCoordMatrix n`: the
factor `n` moves into the point of the constant term, on the right. -/
lemma constTermAtStringMap_unipotent_mul_left {Y' : Grading V' N X' (s - 1)}
    (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V')) {n : G E ε}
    (hn : n ∈ Y.unipotent) (g : G E ε) (h : G E ε') :
    Y.constTermAtStringMap Y' α f (n * g) h = Y.constTerm Y'.gradeOf
      (twistedPairWeil α (g, h) f) (Y.stringMap Y' * V.ratCoordMatrix n) := by
  simpa using Y.constTerm_mul (Y' := Y') Y'.gradeOf_stringReversal
    (.inr ⟨hn, Y'.mem_unipotent.1 (one_mem _)⟩) g h _

/-- For odd `s` and `W` equivariant for `Y` (left translation by unipotents acts by a character),
the product of `W` and the constant term at `Y.stringMap Y'`, with the characters `rankTwist a`, is
invariant under the unipotent group of `Y`: the two characters cancel. -/
lemma mul_constTermAtStringMap_unipotent_mul {Y' : Grading V' N X' (s - 1)} (h_odd : Odd s)
    (a : AutChar E) (f : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W) {n : G E ε}
    (hn : n ∈ Y.unipotent) (g : Y.besselGroup) (r : G E ε') :
    W (⟨n, Y.unipotent_le_besselGroup hn⟩ * g) *
        Y.constTermAtStringMap Y' (rankTwist a) f (n * g.1) r =
      W g * Y.constTermAtStringMap Y' (rankTwist a) f g.1 r := by
  have h_deg : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix n - 1) :=
    Y.hasDegreeGe_two_of_odd h_odd hn
  simp [constTermAtStringMap, homBicharacter_eq, hW.unipotent_mul_constTerm
    Y'.gradeOf_stringReversal (u := ⟨n, Y.unipotent_le_besselGroup hn⟩) h_deg
    (Y.hasDegreeGe_neg_one_stringMap.mul h_deg (by omega))]

/-- Let `D` be data for the two consecutive lifts `Y → Y' → Y''`. Let `n` be a unipotent element of
U(V'), with matrix `V'.ratCoordMatrix n` in rational coordinates, and put `T = Y.stringMap Y'`,
`T' = Y'.stringMap Y''`. Join `f` and `f'` to the datum `arrowProduct f f'` on `Hom(V', V⁻ ⊕ V'')`;
by `hθ`, its theta value is `z ≠ 0` times the product of those of `f` and `f'`. Translate this datum
by the map `stackedStringMap Y Y' Y''` = (T*, T'). Then take the zero term along
`D.homZeroPart.splitting`, which is the mean over the maps of positive degree. Evaluate the result
at the map from `X'` to an isotropic half of the hyperbolic planes indexed by `q`. Its matrix is
`Y'.genericConst` times the block of `n - 1` whose rows are the basis vectors `D.gradeOne` of grade
one and whose columns are `X'`. Then `z⁻¹` times this value is the product of the constant terms of
`f` at `n⁻¹ T` and of `f'` at `T' n`. -/
lemma DoubleLiftData.zeroTerm_stackedStringMap_planes (D : DoubleLiftData X'' q Y Y' Y'') {z : ℂ}
    (hz : z ≠ 0)
    (hθ : ∀ (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')),
      θ (V'.hom (flipSum V V'')) (arrowProduct f f') = z * ((V.hom V').θ f * (V'.hom V'').θ f'))
    (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V'')) {n : G E ε'} (hn : n ∈ Y'.unipotent) :
    let planes : Splitting
        ((stdSpace E X').hom (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))))
        ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X''))) (q × X') :=
      (removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))).homTarget (stdSpace E X')
    z⁻¹ * D.homZeroPart.splitting.zeroTerm
        (homHeisenbergOp (stackedStringMap Y Y' Y'') (arrowProduct f f'))
        (planes.kAdelic *ᵥ fun p : q × X' ↦
          ↑Y'.genericConst * (V'.ratCoordMatrix n - 1) (D.gradeOne p.1)
            (Y'.indexEquiv (Sum.inl p.2))) =
      Y.constTerm Y'.gradeOf f (V'.ratCoordMatrix n⁻¹ * Y.stringMap Y') *
        Y'.constTerm Y''.gradeOf f' (Y'.stringMap Y'' * V'.ratCoordMatrix n) := by
  intro planes
  -- The zero term ignores translations along `kAdelic`; add the one that completes the
  -- translation vector to `stackedStringMap * (n - 1)`. The two translations compose without a
  -- phase.
  obtain ⟨y, hy⟩ := D.exists_add_eq_homAtPoint_stackedStringMap hn
  have h_beta (v : ((q ⊕ q) ⊕ X ⊕ X'') × X' → 𝔸 E) :
      (adelicHeisenberg E (homSigns ε' (-ε ⊕ᵥ ε''))).β
      (D.homZeroPart.splitting.kAdelic *ᵥ y) (D.homZeroPart.splitting.iAdelic *ᵥ v) = 1 := by
    simp [D.homZeroPart.splitting.beta_eq_coords]
  rw [← theta_rho, ← zeroTerm_rho_iAdelic, ← zeroTerm_rho_kAdelic y, (heisenbergRep _).mul, h_beta,
    one_smul, hy]
  -- Compose with the translation by `stackedStringMap`, which gives `stackedStringMap * n`. The
  -- phase is 1, because (T*, T')* (T*, T') = -T T* + T'* T' = 0.
  rw [(heisenbergRep _).mul, ← homBicharacter, homBicharacter_eq, ← Matrix.mul_assoc,
    formAdjoint_stackedStringMap_mul_stackedStringMap D]
  simp [D.constTerm_mul_constTerm_eq_inv_mul_zeroTerm hz hθ, stackedStringMap, Matrix.mul_sub,
    ← homHeisenbergOp_arrowProduct, formAdjoint_ratCoordMatrix_mul, GradeZeroPart.splitting]

/-- Let `Y, Y', Y''` be gradings of the hermitian spaces `V, V', V''` over `E` with definite parts
`X, X', X₀`, and let `D` be data for two consecutive lifts. There is a constant `z` with the
following property. Let `a`, `b` be automorphic characters of U(1), which normalise the two Weil
actions; let `f`, `f'` be data on `Hom(V, V')` and `Hom(V', V'')`, and `k` a point of U(X₀). Let `W`
be a continuous function on the Bessel (Fourier–Jacobi) subgroup of `Y`, invariant under rational
points and equivariant for the unipotent character (`Y.IsEquivariant W`). Let `F g r` be `W g` times
the constant terms of the Weil translates of `f` by `(g, r)` and of `f'` by `(r, Y''.inclX k)`. The
integral of `F` over the Bessel subgroups of `Y` and `Y'` is the integral over `g` in U(X) of
`W (Y.inclX g)` times `z` times a theta integral over `r` in U(X'), all modulo rational points. Its
datum is made from the join `arrowProduct f f'` on `Hom(V', V⁻ ⊕ V'')`: translate by
`stackedStringMap Y Y' Y''`, the map V' → V⁻ ⊕ V'' along the strings; cut down to
`Hom(X', X⁻ ⊕ X'')` by the mean over the isotropic part of `D.splitting` (`zeroTerm`); and act by
`(g, r, D.embX k)` under the joint Weil action `tripleWeil a b`. -/
lemma DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq
    (D : DoubleLiftData X'' q Y Y' Y'') :
    ∃ z : ℂ, ∀ (a b : AutChar E) (f : 𝒮 (V.hom V')) (f' : 𝒮 (V'.hom V''))
      (k : G E (1 : X₀ → ℤˣ)) (W : Y.besselGroup → ℂ), Y.IsEquivariant W →
      let F (g : Y.besselGroup) (r : Y'.besselGroup) :=
        W g * Y.constTermAtStringMap Y' (rankTwist a) f g r *
          Y'.constTermAtStringMap Y'' (rankTwist b) f' r (Y''.inclX k)
      ∫ r : Y'.besselGroup, ∫ g : Y.besselGroup, F g r ∂Y.besselMeasure ∂Y'.besselMeasure =
        ∫ g : G E (1 : X → ℤˣ), W ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩ *
          (z * ∫ r : G E (1 : X' → ℤˣ),
            θ ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
            (tripleWeil a b (g, r, D.embX k)
              (D.splitting.zeroTerm (homHeisenbergOp (stackedStringMap Y Y' Y'')
                (arrowProduct f f'))))
            ∂(stdSpace E X').quotMeasure) ∂(stdSpace E X).quotMeasure := by
  -- Apply `integral_besselMeasure_eq_of_mean` twice. Over the unipotent group of `Y` the character
  -- of the kernel cancels that of `W`. Over that of `Y'` the mean turns the zero term along
  -- `D.homZeroPart.splitting` into the zero term along `D.splitting`.
  obtain ⟨z, hz_ne, hθ⟩ := theta_arrowProduct V V' V''
  have h_odd : Odd s := D.odd_length
  obtain rfl : s' = s - 1 := D.length_middle
  obtain rfl : s'' = s - 1 - 1 := D.length_last
  -- `hκ`, `hκ'`: if `φ (n * x) = f x (row n)` for unipotent n and x in U(X) or U(X'), where the
  -- row is a block of `n - 1`, and `f x` has mean `M x`, then `∫ φ = κ * ∫ M` (under continuity and
  -- invariance hypotheses)
  obtain ⟨κ, hκ⟩ := Y.integral_besselMeasure_eq_of_mean (.refl _)
  obtain ⟨κ', hκ'⟩ := Y'.integral_besselMeasure_eq_of_mean D.gradeOne
  refine ⟨κ * κ' * z⁻¹, fun a b f f' k W hW ↦ ?_⟩
  intro F
  have h_cont : Continuous ↿F := by
    have := hW.continuous
    simp only [F, mul_assoc, D.constTerm_mul_constTerm_eq_inv_mul_zeroTerm hz_ne hθ]
    fun_prop
  have h_fix_left (r : Y'.besselGroup) :
      (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft (fun g ↦ F g r) := fun γ hγ g ↦ by
    simp [F, hW.rat_mul γ hγ.1, ← constTermAtStringMap_rat_mul ⟨γ.1, hγ⟩ 1 g.1]
  have h_fix_right (g : Y.besselGroup) :
      (Y'.ratBessel.subgroupOf Y'.besselGroup).FixesLeft (F g) := fun δ hδ r ↦ by
    simp [F, ← constTermAtStringMap_rat_mul 1 ⟨δ.1, hδ⟩ g.1 r.1,
      ← constTermAtStringMap_rat_mul ⟨δ.1, hδ⟩ 1 r.1]
  let ι₀ := Y.inclX.codRestrict Y.besselGroup Y.inclX_mem_besselGroup
  have ι₀_cont : Continuous ι₀ := Y.continuous_inclX.subtype_mk _
  have h_fix_levi (r : Y'.besselGroup) :
      (stdSpace E X).Γ.FixesLeft fun x ↦ F (ι₀ x) r := fun γ hγ x ↦ by
    simpa only [map_mul] using h_fix_left r (ι₀ γ) (Y.inclX_mem_ratBessel hγ) (ι₀ x)
  -- for odd `s` the characters of `W` and of the kernel cancel on unipotent elements
  have h_unip (r : Y'.besselGroup) (n : G E ε) (hn : n ∈ Y.unipotent) (x : G E 1) :
      F (⟨n, Y.unipotent_le_besselGroup hn⟩ * ι₀ x) r = F (ι₀ x) r := by
    simp [F, mul_constTermAtStringMap_unipotent_mul h_odd a f hW hn (ι₀ x) r.1]
  have h_inner (r : Y'.besselGroup) :
      ∫ g, F g r ∂Y.besselMeasure = κ * ∫ x, F (ι₀ x) r ∂(stdSpace E X).quotMeasure :=
    hκ (f := fun x _ ↦ F (ι₀ x) r) (h_fix_left r) h_cont.along_fst (h_unip r)
      (by simp [IsContPeriodic, continuous_const]) (by fun_prop) (h_fix_levi r)
  have h_int : Integrable (Function.uncurry fun r x ↦ F (ι₀ x) r)
      (Y'.besselMeasure.prod (stdSpace E X).quotMeasure) :=
    integrable_of_isCocompact
      (isCocompact_prod Y'.isCocompact_ratBessel (stdSpace E X).isCocompact_Gamma)
      (by fun_prop) (by simp +contextual [h_fix_levi, h_fix_right, -map_mul, mem_prod])
  rw [funext h_inner, integral_const_mul, integral_integral_swap h_int]
  -- pull the constants `κ`, `κ'` and `z⁻¹` to where they arise
  simp_rw [mul_assoc, ← integral_const_mul z⁻¹, mul_left_comm (W _), ← integral_const_mul (W _),
    integral_const_mul κ]
  congr with x
  -- `hκ'` applies to the integral over the Bessel group of `Y'`
  -- `Φ g`: the zero term along `D.homZeroPart.splitting` of the joined datum, moved by (x, g, k)
  -- through `ω g` and `ω' g`, scaled and translated by `stackedStringMap`
  let ω g := twistedPairWeil (rankTwist a) (Y.inclX x, Y'.inclX g) (V := V) (V' := V')
  let ω' g := twistedPairWeil (rankTwist b) (Y'.inclX g, Y''.inclX k) (V := V') (V' := V'')
  let Φ g := D.homZeroPart.splitting.zeroTerm <| homHeisenbergOp (stackedStringMap Y Y' Y'') <|
    arrowProduct (ω g f) (ω' g (W (ι₀ x) • z⁻¹ • f'))
  let planes := (removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))).homTarget (stdSpace E X')
  refine hκ' (f := fun g y ↦ Φ g (planes.iAdelic *ᵥ 0 + planes.kAdelic *ᵥ y))
    (φ_inv := h_fix_right _) (φ_cont := h_cont.along_snd) (φ_eq := fun n hn g ↦ ?_)
    (f_mean := fun g ↦ ⟨isContPeriodic_along_k .., ?_⟩) (M_cont := ?_) (M_inv := fun γ hγ g ↦ ?_)
  · -- `F (ι₀ x) (n * Y'.inclX g)` is a value of `Φ g`. Both constant terms absorb n into their
    -- frequency.
    simpa [F, ι₀, Φ, planes, ω, ω', constTermAtStringMap_unipotent_mul_right (hn := hn),
      constTermAtStringMap_unipotent_mul_left (hn := hn), mul_assoc] using congrArg (W (ι₀ x) * ·)
        (D.zeroTerm_stackedStringMap_planes hz_ne hθ (ω g f) (ω' g f') hn).symm
  · -- the mean over the planes is the zero term along `D.splitting`, which intertwines the actions
    rw [← Splitting.zeroTerm_apply, ← D.zeroTerm_splitting_tripleWeil]
    -- split the triple action into the two pair actions, which commute with `stackedStringMap`
    simp_rw [stackedStringMap, homHeisenbergOp_arrowProduct, ← arrowProduct_twistedPairWeil,
      pairWeil_homHeisenbergOp, inclX_mul_stringMap_mul_inclX_inv, ← homHeisenbergOp_arrowProduct,
      ← smul_eq_mul, ← map_smul, splitting, zeroTerm_comp]
    rfl
  · -- the mean is continuous in the point of U(X')
    simp [tripleWeil, -circleChar_inv_apply, pairChar, mul_assoc]
    fun_prop
  · -- and invariant under its rational points
    congr 2
    simpa only [one_mul] using theta_tripleWeil_rat_mul a b _ 1 (one_mem _) γ hγ x g _

end New.Seesaw

/-! ## The functions produced by the unfolding -/

namespace New.Data

open scoped Pointwise

open MeasureTheory Function UniqueFactorizationMonoid Multiset IsDedekindDomain.HeightOneSpectrum
  Seesaw Space Grading stdLattice Rows Prod Modulus ProbabilityTheory TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

/-- The embedding `inclXFin` of the finite points of `U(X_k)` in those of `U(Y_k)` maps the level
`D.levelX k` into the level `D.chosenLevel`. -/
lemma inclXFin_mem_chosenLevel {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} {a : Gf D.E (D.X k)}
    (ha : a ∈ D.levelX k) : (D.gradingY k hk).inclXFin a ∈ D.chosenLevel := by
  -- The chosen places and their conjugates do not lie above `N`.
  have not_chosen {w : FinPlace D.E} (hw : w ∈ D.piNPlaces) :
      ¬D.IsChosen w ∧ ¬D.IsChosen (star w) :=
    D.not_isChosen_of_N_mem (D.isSplitLevel_piNPlaces.natCast_level_mem w hw)
  have is_chosen (i : Σ i : Fin 2, D.ChosenPlace i) : D.IsChosen (D.chosenPlace i) := by
    obtain ⟨-, -, h_chosen, -⟩ := i
    exact h_chosen
  exact inclXFin_mem_levelOf _ (D.spansLattice_gradingY k hk) D.isSplitSquarefree_piNIdele ha.2
    (fun i hi ↦ (not_chosen hi).1 (is_chosen i))
    (fun i hi ↦ (not_chosen hi).2 (by simpa using is_chosen i)) ha.1

/-- The datum of lift `k + 1` (`New.Data.datumY`) moved by the outer variable `g_k = (ξ k, y k)`,
which acts on `Y_k`. -/
noncomputable def movedDatum (k : ℕ) : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1))) :=
  twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1))) ((ξ k, y k), 1) (datumY ϑ k)

/-- The action of `(g, h)` on the moved datum of lift `k + 1` is that of `(g * g_k, h)` on the
original datum, where `g_k = (ξ k, y k)`. -/
lemma twistedPairWeil_movedDatum (k : ℕ) (g : New.G D.E (D.signsY k))
    (h : New.G D.E (D.signsY (k + 1))) :
    twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1))) (g, h) (movedDatum ϑ ξ y k) =
      twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1))) (g * (ξ k, y k), h) (datumY ϑ k) := by
  rw [movedDatum, rep_apply_apply, mk_mul_mk, mul_one]

/-- In the constant term `constTermAtStringMap` of the moved datum at `(g, g' * a)`, the point `a`
may be moved into the datum: it is the constant term at `(g, g')` of `datumY` acted on by
`(g_k, a)`, where `g_k = (ξ k, y k)`. -/
lemma constTermAtStringMap_movedDatum {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} {X : Type} {s : ℕ} [Fintype X]
    [DecidableEq X] (Y' : Grading (D.spaceY (k + 1)) D.N X s) (g : New.G D.E (D.signsY k))
    (g' a : New.G D.E (D.signsY (k + 1))) :
    (D.gradingY k hk).constTermAtStringMap Y' (rankTwist (D.chainChar ϑ (k + 1)))
        (movedDatum ϑ ξ y k) g (g' * a) =
      (D.gradingY k hk).constTermAtStringMap Y' (rankTwist (D.chainChar ϑ (k + 1)))
        (twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1))) ((ξ k, y k), a) (datumY ϑ k))
        g g' := by
  simp only [constTermAtStringMap, twistedPairWeil_movedDatum, rep_apply_apply, mk_mul_mk]

/-- The function on `R_k` that enters step `k + 1` of the unfolding: `𝒲_φ` for `k = 0`, and
`γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. -/
noncomputable def unfoldStageOn :
    ∀ (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1), (D.gradingY k hk).besselGroup → ℂ
  | 0, _ => (D.gradingY 0).sourceFn t φ.1
  | k + 1, hk => fun γ ↦
    (D.gradingY k).unfoldStep (D.gradingY (k + 1) hk) (rankTwist (D.chainChar ϑ (k + 1)))
      (movedDatum ϑ ξ y k) (unfoldStageOn k (by omega)) (γ.1 * (ξ (k + 1), y (k + 1)))

/-- The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. -/
noncomputable def unfoldStage (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} {s : ℕ} [Fintype X]
    [DecidableEq X] (Y' : Grading (D.spaceY (k + 1)) D.N X s) : New.G D.E (D.signsY (k + 1)) → ℂ :=
  (D.gradingY k hk).unfoldStep Y' (rankTwist (D.chainChar ϑ (k + 1))) (movedDatum ϑ ξ y k)
    (unfoldStageOn ϑ t φ ξ y k hk)

lemma unfoldStageOn_zero (hk : 0 ≤ 2 * D.ϱ + 1) :
    unfoldStageOn ϑ t φ ξ y 0 hk = (D.gradingY 0).sourceFn t φ.1 := rfl

/-- On `R_{k+1}`, the Bessel group of `D.gradingY (k + 1) hk`, the function `unfoldStageOn` of the
unfolding is `γ ↦ 𝒲_{k+1} (γ g_{k+1})`, where `𝒲_{k+1}` is `unfoldStage` at `k` and
`g_{k+1} = (ξ (k + 1), y (k + 1))`. -/
lemma unfoldStageOn_succ (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    (γ : (D.gradingY (k + 1) hk).besselGroup) :
    unfoldStageOn ϑ t φ ξ y (k + 1) hk γ =
      unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) hk) (γ.1 * (ξ (k + 1), y (k + 1))) :=
  rfl

/-- For `k < l`, the function `unfoldStageOn` on `R_k` does not change when the points `ξ l` and
`y l` of stage `l` are replaced by any `a` and `b`. -/
lemma unfoldStageOn_update {l : ℕ} (a : GInf D.E (D.signsY l)) (b : Gf D.E (D.Y l)) (k : ℕ)
    (hk : k ≤ 2 * D.ϱ + 1) (hkl : k < l) :
    unfoldStageOn ϑ t φ (update ξ l a) (update y l b) k hk = unfoldStageOn ϑ t φ ξ y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unfoldStageOn, movedDatum, ih _ (by omega), update_of_ne hkl.ne,
      update_of_ne (by omega : k ≠ l)]

/-- The function `𝒲_{k+1}` (`unfoldStage`) depends only on the outer variables `g_j = (ξ j, y j)`
for `j ≤ k`: changing `ξ` and `y` at an index `l > k` does not change it. -/
lemma unfoldStage_update {l : ℕ} (a : GInf D.E (D.signsY l)) (b : Gf D.E (D.Y l)) (k : ℕ)
    (hk : k ≤ 2 * D.ϱ + 1) (hkl : k < l) {X : Type} {s : ℕ} [Fintype X] [DecidableEq X]
    (Y' : Grading (D.spaceY (k + 1)) D.N X s) :
    unfoldStage ϑ t φ (update ξ l a) (update y l b) k hk Y' = unfoldStage ϑ t φ ξ y k hk Y' := by
  simp only [unfoldStage, movedDatum, unfoldStageOn_update ϑ t φ ξ y a b k hk hkl,
    update_of_ne hkl.ne]

/-- The function `unfoldStageOn` on the Bessel group `R_k` of `D.gradingY k hk` is equivariant under
the unipotent character and invariant under the rational points (`New.Grading.IsEquivariant`). -/
lemma isEquivariant_unfoldStageOn (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    (D.gradingY k hk).IsEquivariant (unfoldStageOn ϑ t φ ξ y k hk) := by
  induction k with
  | zero => exact (D.gradingY 0).isEquivariant_sourceFn (by simp) t φ.1
  | succ k ih => exact isEquivariant_unfoldStep (ih (by omega)) rfl (ξ (k + 1), y (k + 1))

section

variable (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X] [DecidableEq X]
  (Y' : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1)))

lemma continuous_unfoldStage : Continuous (unfoldStage ϑ t φ ξ y k hk Y') :=
  continuous_unfoldStep (isEquivariant_unfoldStageOn ϑ t φ ξ y k hk)

/-- The function `𝒲_{k+1}` is invariant on the left under the rational points of `R_{k+1}`, the
Bessel group of `Y'`. -/
lemma fixesLeft_ratBessel_unfoldStage : Y'.ratBessel.FixesLeft (unfoldStage ϑ t φ ξ y k hk Y') :=
  unfoldStep_rat_mul

end

/-- Fix a tame character `ϑ`, a source form `φ` on U(X_0) with a linear form `t` on its values, and
adelic points `g_k = (ξ k, y k)` of the unitary groups U(Y_k). Let `Y'` be a grading of `Y_{k+1}`
with a string of length `2 ϱ + 1 - (k + 1)`, and let `𝒲_{k+1}` be the function `unfoldStage` on
U(Y_{k+1}) that `k + 1` unfolding steps leave, the last one with `Y'`. Let `z` be automorphic and
rapidly decreasing on U(Y_{k+1}). Take the theta lift of `z` to U(Y_k) with the datum `datumY ϑ k`
on `Hom(Y_k, Y_{k+1})` and the Weil action `twistedPairWeil` normalised by the character
`D.chainChar ϑ (k + 1)`, and translate the lift on the right by `g_k`. Its integral against the
function `unfoldStageOn` of the previous stage, over the Bessel group `R_k` of `D.gradingY k` modulo
rational points, is the integral of `𝒲_{k+1} z` over U(Y_{k+1}) modulo the rational points
`Y'.ratBessel` of the Bessel group of `Y'`. The latter integral converges absolutely. -/
lemma integral_unfoldStageOn (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X] [DecidableEq X]
    (Y' : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1)))
    {z : New.G D.E (D.signsY (k + 1)) → ℂ}
    (hz_aut : (D.spaceY (k + 1)).IsAutomorphic z) (hz_rapid : (D.spaceY (k + 1)).IsRapid z) :
    Integrable (unfoldStage ϑ t φ ξ y k hk Y' * z) Y'.ratBessel.quotMeasure ∧
      ∫ r : (D.gradingY k hk).besselGroup, unfoldStageOn ϑ t φ ξ y k hk r *
        ∫ h : New.G D.E (D.signsY (k + 1)), θ ((D.spaceY k).hom (D.spaceY (k + 1)))
          (twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1))) (r.1 * (ξ k, y k), h) (datumY ϑ k)) *
            z h ∂(D.spaceY (k + 1)).quotMeasure ∂(D.gradingY k hk).besselMeasure =
      Y'.ratBessel.quotMeasure[unfoldStage ϑ t φ ξ y k hk Y' * z] := by
  simpa only [unfoldStage, twistedPairWeil_movedDatum, Pi.mul_def]
    using integral_besselGroup_unfold Y' (rankTwist (D.chainChar ϑ (k + 1))) (movedDatum ϑ ξ y k)
      (isEquivariant_unfoldStageOn ϑ t φ ξ y k hk) hz_aut hz_rapid

set_option synthInstance.maxSize 512 in
/-- Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with the
grading `Y`. Suppose that the linear map `D.doubleLiftEvalY i` on finite data is `R.finEval`, the
finite analogue of the translation and zero term below. Fix archimedean points `ξ k` of U(Y_k) and
`x` of U(Y_{2i+2}). Move the data `datumY` of lifts `2 i + 1` and `2 i + 2` under the Weil action by
`(ξ k, y k)` for `k = 2 i, 2 i + 1` and by `(x, y (2 i + 2))`. Join them (`arrowProduct`), translate
by the map `stackedStringMap` along the strings, and cut down to
`Hom(X_{2i+1}, X_{2i}⁻ ⊕ X_{2i+2})` by the mean over the isotropic part of `R.splitting`
(`zeroTerm`). The result is a pure tensor (`integrated`) of a vector `v` of the Fock space,
independent of the tame character `ϑ` and the finite points `y`, and of `evaluatedDatum ϑ y i`, the
value of `D.doubleLiftEvalY i` on the finite factors, carried to this space by `arrowTensor`. -/
lemma exists_zeroTerm_eq_integrated (ξ : ∀ k : ℕ, GInf D.E (D.signsY k))
    (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1) {X q : Type} {s : ℕ}
    [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (hR : D.doubleLiftEvalY i = R.finEval) (x : GInf D.E (D.signsY (2 * i + 2))) :
    ∃ v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns D.E
      (homSigns (1 : D.X (2 * i + 1) → ℤˣ)
        (Sum.elim (-(1 : D.X (2 * i) → ℤˣ)) (1 : D.X (2 * i + 2) → ℤˣ))))),
      ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      R.splitting.zeroTerm (homHeisenbergOp
        (stackedStringMap (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi) Y)
        (arrowProduct
          (twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1)))
            ((ξ (2 * i), y (2 * i)), ξ (2 * i + 1), y (2 * i + 1)) (datumY ϑ (2 * i)))
          (twistedPairWeil (rankTwist (D.chainChar ϑ (2 * i + 1 + 1)))
            ((ξ (2 * i + 1), y (2 * i + 1)), x, y (2 * i + 2)) (datumY ϑ (2 * i + 1))))) =
        integrated ((stdSpace D.E (D.X (2 * i + 1))).hom
            (flipSum (stdSpace D.E (D.X (2 * i))) (stdSpace D.E (D.X (2 * i + 2))))) v
          (arrowTensor (evaluatedDatum ϑ y i)) := by
  -- Each operation acts separately on the real and on the finite factor. On the real factor the
  -- characters act through their weights, which do not depend on `ϑ`.
  -- The zero term of a translated pure tensor has real factor `u w v`.
  choose u ev_eq using exists_zeroTerm_rho_integrated_eq R.splitting
  simp only [evaluatedDatum, hR, R.arrowTensor_finEval]
  simp +instances only [pairWeil_integrated_all, arrowProduct, ContinuousLinearMap.comp_apply,
    CoordChange.map_integrated, boxProd_integrated, ev_eq]
  -- Both sides are now pure tensors with one finite factor; `v` is the real factor on the left.
  exact ⟨_, fun _ _ ↦ rfl⟩

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
seal Finset.univ in
/-- A double unfolding step. Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the
last space with a grading `Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear
map that turns finite data for the spaces `Y_k` into finite data for their definite parts `X_k`, is
the map `R.finEval` of `R`. Fix archimedean points `ξ k` of U(Y_k) and `x` of U(Y_{2i+2}), and a
linear form `l` on the values of algebraic forms on U(X_{2i}). There is a linear form `l''`,
independent of `ϑ`, `t`, `φ`, `y` and `ψ`, with the following property. Suppose the function
`unfoldStageOn` on the Bessel group of the grading of `Y_{2i}` is `sourceFn l ψ`. This is the
function that is equivariant for the unipotent character and equals the coefficient
`algFormCoeff 1 l ψ` of the form `ψ` on U(X_{2i}). Then for `g` in U(X), the value of `𝒲_{2i+2}` at
`Y.inclX g * (x, y (2 i + 2))` is the coefficient at `l''` of `Θ ψ`, taken at the image `R.embX g`
of `g` in U(X_{2i+2}). Here `Θ` is the composite (`liftInPairs`) of the theta lifts
`X_{2i} → X_{2i+1} → X_{2i+2}`, with kernels `D.liftKernel ϑ` and datum `evaluatedDatum ϑ y i`. -/
lemma exists_unfoldStage_eq_algFormCoeff_of_sourceFn (ξ : ∀ k : ℕ, GInf D.E (D.signsY k))
    (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1)
    {X q : Type} {s : ℕ} [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (hR : D.doubleLiftEvalY i = R.finEval) (x : GInf D.E (D.signsY (2 * i + 2)))
    (l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ l'' : (WeylIndex (D.X (2 * i + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
        (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (ψ : AlgForm (E := D.E) (D.X (2 * i)) D.columnCount (D.lastEntry (2 * i))),
      unfoldStageOn ϑ t φ ξ y (2 * i) hi.le = (D.gradingY (2 * i) hi.le).sourceFn l ψ →
      ∀ g : New.G D.E (1 : X → ℤˣ),
        unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l'' (liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
          (evaluatedDatum ϑ y i) ψ) (R.embX g) := by
  -- The integrals over the two unipotent groups leave `z` times a double theta integral over
  -- U(X_{2i}) × U(X_{2i+1}) (`h_mean`). Its datum is a real vector `v` times the evaluated finite
  -- datum (`hv`), and such an integral against the coefficient `l` is a coefficient `l''` of the
  -- double lift (`hl''`).
  choose z h_mean using R.exists_integral_constTermAtStringMap_mul_eq
  choose v hv using exists_zeroTerm_eq_integrated ξ i hi R hR x
  have lift (j : ℕ) : IsThetaLift D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (fun ϑ : D.TameChar ↦ rankTwist (D.chainChar ϑ (j + 1)))
      fun ϑ : D.TameChar ↦ (D.liftKernel ϑ j).lift :=
    isThetaLift_thetaKernel (by simp)
  choose l'' hl'' using
    integral_theta_tripleWeil_eq_lift_comp (lift (2 * i)) (lift (2 * i + 1)) (z • v) l
  refine ⟨l'', fun ϑ t φ y ψ hψ g ↦ ?_⟩
  refine .trans ?_ (hl'' ϑ (evaluatedDatum ϑ y i) ψ (R.embX g))
  -- Write the two steps as an iterated integral of a product of two constant terms and apply
  -- `h_mean`.
  simp only [unfoldStage, unfoldStageOn_succ, unfoldStep, constTermAtStringMap_movedDatum,
    ← integral_mul_const]
  refine (h_mean _ _ _ _ _ _ (isEquivariant_unfoldStageOn ϑ t φ ξ y (2 * i) hi.le)).trans ?_
  simp [hψ, hv, sourceFn_inclX, integral_const_mul]

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
seal Finset.univ in
/-- At an even stage `2 i` there is a linear form `l`, independent of the tame character `ϑ`, the
source form `φ` and the finite points `y`, such that the function `unfoldStageOn` that `2 i`
unfolding steps leave on the Bessel group `R_{2i}` is `sourceFn l (Θ φ)`: it is equivariant for the
unipotent character and equals the coefficient of `Θ φ` at `l` on U(X_{2i}). Here `Θ` is the
composite `doubleLiftChain` of the first `i` pairs of theta lifts between the definite spaces `X_k`,
with kernels `D.liftKernel ϑ` and finite data `evaluatedDatum ϑ y`. -/
lemma exists_unfoldStageOn_even_eq_sourceFn (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i ≤ 2 * D.ϱ + 1) :
    ∃ l : (WeylIndex (D.X (2 * i)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
        unfoldStageOn ϑ t φ ξ y (2 * i) hi =
          (D.gradingY (2 * i) hi).sourceFn l
            (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) i φ) := by
  induction i with
  | zero => exact ⟨t, fun _ _ _ ↦ rfl⟩
  | succ i ih =>
    choose l hl using ih (by omega)
    choose l'' hl'' using exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ i
      (show 2 * i < 2 * D.ϱ + 1 by omega) _ (dite_eq_left (by omega)) (ξ (2 * i + 2)) l
    -- The function is equivariant for the unipotent character (`IsEquivariant`), so it is
    -- determined by its values on the image of U(X_{2i+2}) under `inclX`.
    exact ⟨l'', fun ϑ φ y ↦ (isEquivariant_unfoldStageOn ϑ t φ ξ y _ hi).eq_sourceFn
      ⟨D.ϱ - (i + 1), by omega⟩ (hl'' ϑ t φ y _ (hl ϑ φ y))⟩

-- Without this, comparing the index types of neighbouring stages unfolds `Finset.univ`.
seal Finset.univ in
set_option synthInstance.maxSize 512 in
/-- Let `R` be data for the two lifts `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, the last space with a grading
`Y` of definite part `X`. Suppose that `D.doubleLiftEvalY i`, the linear map that turns finite data
for the spaces `Y_k` into finite data for their definite parts `X_k`, is the map `R.finEval` of `R`.
Fix a linear form `t` on the values of source forms and archimedean points `ξ k` of U(Y_k) and `x`
of U(Y_{2i+2}). There is a linear form `l`, independent of `ϑ`, `φ` and `y`, such that for `g` in
U(X) the value of `𝒲_{2i+2}` (`unfoldStage`) at `Y.inclX g * (x, y (2 i + 2))` is the coefficient
`algFormCoeff 1 l (Θ φ)` of `Θ φ` at `l`, taken at `R.embX g`. Here `Y.inclX` and `R.embX` map U(X)
to U(Y_{2i+2}) and to U(X_{2i+2}), and `Θ` is the composite `doubleLiftChain` of the first `i + 1`
pairs of theta lifts between the spaces `X_k`, with kernels `D.liftKernel ϑ` and finite data
`evaluatedDatum ϑ y`. -/
lemma exists_unfoldStage_eq_algFormCoeff (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (i : ℕ) (hi : 2 * i < 2 * D.ϱ + 1) {X q : Type} {s : ℕ}
    [Fintype X] [DecidableEq X] [Fintype q] [DecidableEq q]
    {Y : Grading (D.spaceY (2 * i + 2)) D.N X s}
    (R : DoubleLiftData (D.X (2 * i + 2)) q (D.gradingY (2 * i) hi.le) (D.gradingY (2 * i + 1) hi)
      Y)
    (hR : D.doubleLiftEvalY i = R.finEval) (x : GInf D.E (D.signsY (2 * i + 2))) :
    ∃ l : (WeylIndex (D.X (2 * i + 2)) D.columnCount → ℂ) →ₗ[ℂ] ℂ,
      ∀ (ϑ : D.TameChar) (φ : D.SourceForm) (y : ∀ k : ℕ, Gf D.E (D.Y k))
        (g : New.G D.E (1 : X → ℤˣ)),
      unfoldStage ϑ t φ ξ y (2 * i + 1) hi Y (Y.inclX g * (x, y (2 * i + 2))) =
        algFormCoeff 1 l (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y) (i + 1) φ)
          (R.embX g) := by
  choose l hl using exists_unfoldStageOn_even_eq_sourceFn t ξ i hi.le
  choose l'' hl'' using exists_unfoldStage_eq_algFormCoeff_of_sourceFn ξ i hi R hR x l
  exact ⟨l'', fun ϑ φ y ↦ hl'' ϑ t φ y _ (hl ϑ φ y)⟩

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelY ϑ k) (hu' : u' ∈ levelY ϑ (k + 1)) :
    liftWeilFin (D.chainChar ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  -- `u` and `u'` reduce to 1 at every place of the level, so the factor in the action is 1.
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  ext1
  simpa using! thetaKernelY_omega_pointDatumY_eq_smul ϑ k hu_red hu'_red fun _ ↦
    (Matrix.mul_one _).symm

/-- The map `D.doubleLiftEvalY i` sends the join `arrowProduct Φ Φ'` of finite data `Φ`, `Φ'` on
`Hom(Y_{2i}, Y_{2i+1})` and `Hom(Y_{2i+1}, Y_{2i+2})` to a tensor of finite data on
`Hom(X_{2i}, X_{2i+1})` and `Hom(X_{2i+1}, X_{2i+2})`. If `2 i + 2 ≤ 2 ϱ + 1`, so that `Y_{2i+2}` is
graded by `D.gradingY`, it is equivariant for the finite points `u` of U(X_{2i+2}): acting on `Φ'`
by the image of `u` in U(Y_{2i+2}) before the map is acting by `u` on the second factor after it. -/
lemma doubleLiftEvalY_inclXFin (i : ℕ) (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) (b : AutChar D.E)
    (u : Gf D.E (D.X (2 * i + 1 + 1)))
    (Φ : ((D.spaceY (2 * i)).hom (D.spaceY (2 * i + 1))).finitePart)
    (Φ' : ((D.spaceY (2 * i + 1)).hom (D.spaceY (2 * i + 1 + 1))).finitePart) :
    D.doubleLiftEvalY i
        (arrowProduct Φ.1 (liftWeilFin b (1, (D.gradingY (2 * i + 1 + 1) hi).inclXFin u) Φ').1) =
      TensorProduct.map .id (liftWeilFin b (1, u))
        (D.doubleLiftEvalY i (arrowProduct Φ.1 Φ'.1)) := by
  -- Before the last pair, `doubleLiftEvalY i` is by definition the evaluation of a double lift
  -- datum `R`.
  obtain ⟨q, _, _, R, hR, h_emb⟩ : ∃ (q : Type) (_ : Fintype q) (_ : DecidableEq q)
      (R : DoubleLiftData (D.X (2 * i + 1 + 1)) q
        (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY _ hi)),
      D.doubleLiftEvalY i = R.finEval ∧ R.embX (1, u) = (1, u) :=
    ⟨_, _, _, _, dite_eq_left (by omega), rfl⟩
  -- `using!`: the two index types `2 * i + 1 + 1` and `2 * i + 2` agree only after unfolding.
  simpa only [hR, MonoidHom.map_one, Prod.mk_one_one, Module.End.one_apply] using!
    R.finEval_arrowProduct_equivariant 1 b (g := 1) (g' := 1) h_emb Φ Φ'

/-- If `z`, conjugated by `y (j + 1)`, lies in the level `levelY ϑ (j + 1)`, then `(1, z)` fixes the
translated datum `translatedPointDatumY ϑ y j` of lift `j + 1` under the finite Weil representation
`liftWeilFin` with the character `D.chainChar ϑ (j + 1)`. -/
lemma liftWeilFin_translatedPointDatumY (j : ℕ) {z : Gf D.E (D.Y (j + 1))}
    (hz : (y (j + 1))⁻¹ * (z * y (j + 1)) ∈ levelY ϑ (j + 1)) :
    liftWeilFin (D.chainChar ϑ (j + 1)) (1, z) (translatedPointDatumY ϑ y j) =
      translatedPointDatumY ϑ y j := by
  have h_conj : (1, z) * (y j, y (j + 1)) =
      (y j, y (j + 1)) * (1, (y (j + 1))⁻¹ * (z * y (j + 1))) := by simp
  rw [translatedPointDatumY, ← Module.End.mul_apply, ← map_mul, h_conj, map_mul,
    Module.End.mul_apply,
    liftWeilFin_pointDatumY ϑ _ (one_mem _) hz]

/-- Let `ϑ` be a tame character and `y k` finite points of U(Y_k). The tensor
`evaluatedDatum ϑ y i` is the finite datum of the two theta lifts `X_{2i} → X_{2i+1} → X_{2i+2}`.
Let `u` be a finite point of U(X_{2i+2}) whose image in U(Y_{2i+2}), conjugated by `y (2 * i + 2)`,
lies in `levelY ϑ`: it is integral and reduces to `1` at the chosen places and at those of `ϑ.Q`.
Then `(1, u)`, acting on the second tensor factor through the Weil action `ω` of the theta kernel
`D.liftKernel ϑ (2 * i + 1)`, fixes `evaluatedDatum ϑ y i`. -/
lemma map_evaluatedDatum_of_conj_mem (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)) (i : ℕ)
    (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) {u : Gf D.E (D.X (2 * i + 1 + 1))}
    (hu : (y (2 * i + 1 + 1))⁻¹ * ((D.gradingY (2 * i + 1 + 1) hi).inclXFin u * y (2 * i + 1 + 1)) ∈
      levelY ϑ (2 * i + 1 + 1)) :
    TensorProduct.map .id ((D.liftKernel ϑ (2 * i + 1)).ω (1, u)) (evaluatedDatum ϑ y i) =
      evaluatedDatum ϑ y i := by
  -- The evaluation carries `ω(1, z)` on the data for the `Y_k` to `ω(1, u)`, where `z` is the image
  -- of `u`; the former fixes the translated datum, as the level fixes `pointDatumY`.
  let Φ (j : ℕ) : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart := translatedPointDatumY ϑ y j
  let z : Gf D.E (D.Y (2 * i + 1 + 1)) := (D.gradingY _ hi).inclXFin u
  have fix_lower :
      liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1)) = Φ (2 * i + 1) :=
    liftWeilFin_translatedPointDatumY ϑ y (2 * i + 1) hu
  have equivariant :
      D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1
          (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1))).1) =
        TensorProduct.map .id (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, u))
          (D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1 (Φ (2 * i + 1)).1)) :=
    doubleLiftEvalY_inclXFin i hi (D.chainChar ϑ (2 * i + 1 + 1)) u (Φ (2 * i)) (Φ (2 * i + 1))
  rw [fix_lower] at equivariant
  exact equivariant.symm

/-- The evaluated data do not change if each `y k` is replaced by the chosen representative of its
class modulo the level `levelY ϑ k`. -/
lemma evaluatedDatum_out :
    evaluatedDatum ϑ (fun k : ℕ ↦ (y k : Gf D.E (D.Y k) ⧸ levelY ϑ k).out) =
      evaluatedDatum ϑ y := by
  -- Each representative is `y k * u k` with `u k ∈ levelY ϑ k`, and such elements fix the data.
  choose u out_eq using fun k : ℕ ↦ QuotientGroup.mk_out_eq_mul (levelY ϑ k) (y k)
  simp [funext_iff, evaluatedDatum, translatedPointDatumY, out_eq, ← mk_mul_mk,
    liftWeilFin_pointDatumY ϑ _ (u _).2 (u _).2]

/-- An idele that generates the ideal `Q`: the generator of `π_M Q` divided by that of `π_M`. -/
noncomputable def twistIdele : (𝔸f D.E)ˣ := (D.twistModulus ϑ 1).generator / D.chosenIdele

open scoped Classical in
/-- At the places of `ϑ.Q` the idele `twistIdele ϑ` has the valuation of a uniformiser, and at all
other places it is a unit. -/
lemma valued_twistIdele (w : FinPlace D.E) :
    Valued.v ((twistIdele ϑ).val w) = if w ∈ ϑ.Q then WithZero.exp (-1) else 1 := by
  -- The modulus is `D.piM` times the product of the distinct primes of `ϑ.Q`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  have h_mult : multiplicity w.asIdeal 𝔪.ideal =
      multiplicity w.asIdeal (Ideal.span {D.piM}) + if w ∈ ϑ.Q then 1 else 0 := by
    have h_Q : multiplicity w.asIdeal (∏ v ∈ ϑ.Q, v.asIdeal) = if w ∈ ϑ.Q then 1 else 0 := by
      rw [← count_normalizedFactors_eq_multiplicity
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ v.prime.ne_zero), Finset.prod,
        normalizedFactors_prod_of_prime (by simp [prime])]
      -- the places of `ϑ.Q` are distinct, so `w` occurs in their product at most once
      simp [count_map_eq_count', asIdeal_injective, count_eq_of_nodup ϑ.Q.nodup]
    erw [multiplicity_mul w.prime (.of_prime_left w.prime 𝔪.ne_bot), ← span_piM,
      ϑ.Q.prod_coe_sort]
    simp [h_Q]
  have h_mul : (twistIdele ϑ).val * D.chosenIdele.val = 𝔪.generator.val := by
    rw [← Units.val_mul, twistIdele, div_mul_cancel]
  have h_val : Valued.v ((twistIdele ϑ).val w) * Valued.v (D.chosenIdele.val w) =
      Valued.v (𝔪.generator.val w) := by
    rw [← h_mul, ← map_mul]
    rfl
  rw [valued_chosenIdele, valued_generator, h_mult, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_comm, mul_right_inj' WithZero.exp_ne_zero] at h_val
  split_ifs at h_val ⊢ with hw <;> simp [h_val]

/-- The modulus `D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) ((D.twistModulus ϑ 1).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  set 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- The datum is a combination of translates `finHeisenbergOp t vacElem` of the vacuum, with
  -- `star 𝔪.generator • t` integral.
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) t
          ((D.spaceY k).hom (D.spaceY (k + 1))).vacElem)
      (translations (D.Y (k + 1) × D.Y k) 1 (star 𝔪.generator.val)) 1 _ _ 0 (pointDatumY ϑ k).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [𝔪, reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice D.E (D.Y (k + 1) × D.Y k) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  -- So the translation by `𝔪.generator • x` commutes with the one by `t`, and it fixes the vacuum.
  have h_comm : stdLattice.selfDualAddChar D.E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

end Stages

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from a ramified source form
`φ`, the linear form `t` and the points `(ξ k, y k)` of U(Y_k). Let `w` be a place dividing
`π_N = D.piN`. View the chosen scaling `z_w = D.scalingGenerator w`, a finite adele of norm one, as
the point `inclXFin (scalarFin z_w)` of `U(Y_{2j+2})` that is the scalar `z_w` on the definite part
`X_{2j+2}` and the identity on the string. Suppose `x⁻¹ z_w x` lies in `levelY`: it is integral and
reduces to `1` at the chosen places and at those of `ϑ.Q`. Then `𝒲_{2j+2}` vanishes at `γ (a, x)`
for every `γ` in the Bessel group `R_{2j+2}` and every archimedean point `a`. -/
lemma unfoldStage_eq_zero_of_scalingGenerator (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : x⁻¹ * ((D.gradingY (2 * j + 1 + 1) hj).inclXFin
      (scalarFin (D.X (2 * j + 1 + 1)) (D.scalingGenerator w)) * x) ∈ levelY ϑ (2 * j + 1 + 1)) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  -- Take `(a, x)` as the outer variable: the function is a coefficient of a chain of lifts of `φ`.
  let y' : ∀ k : ℕ, Gf D.E (D.Y k) := update y (2 * j + 1 + 1) x
  let ξ' : ∀ k : ℕ, GInf D.E (D.signsY k) := update ξ (2 * j + 1 + 1) a
  choose l hl using exists_unfoldStageOn_even_eq_sourceFn t ξ' (j + 1) hj
  have h_succ : unfoldStageOn ϑ t φ ξ' y' (2 * j + 1 + 1) hj γ =
      unfoldStage ϑ t φ ξ' y' (2 * j + 1) (by omega) (D.gradingY _ hj) (γ.1 * (a, x)) := by
    simp only [unfoldStageOn_succ, ξ', y', update_self]
  have value : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY _ hj) (γ.1 * (a, x)) =
      (D.gradingY _ hj).sourceFn l
        (doubleLiftChain (D.liftKernel ϑ) (evaluatedDatum ϑ y') (j + 1) φ.1) γ := by
    rw [← unfoldStage_update ϑ t φ ξ y a x _ _ (Nat.lt_add_one _), ← h_succ]
    exact congrFun (hl ϑ φ y') γ
  -- `ω(1, z_w)`, acting on the last lift alone, fixes the data, so the chain annihilates `φ`.
  have h_fix := map_evaluatedDatum_of_conj_mem ϑ y' j hj (by simpa only [y', update_self] using hx)
  rw [value, D.doubleLiftChain_eq_zero_of_ramified ϑ w j.lt_succ_self h_fix hφ]
  simp [sourceFn, algFormCoeff_apply]

/-- For consecutive gradings `D.gradingY k` and `D.gradingY (k + 1)`, the finite string map
`stringMapFin` between them sends `latticePlus 1` of `Y_k` (the projection `Λ_k⁺` of the standard
lattice to the span of the string) onto `D.ideleA • latticeMinus 1` of `Y_{k+1}`, that is onto
`𝔞 Λ_{k+1}⁻`, where the idele `D.ideleA` generates `𝔞`. -/
lemma map_stringMapFin_latticePlus_gradingY (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1) :
    ((D.gradingY k).latticePlus 1).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) =
      D.ideleA.val • (D.gradingY (k + 1) hk).latticeMinus 1 := by
  have h_spans (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) : (D.gradingY j hj).SpansLattice D.ideleA D.piNIdele
      (divStar D.ideleA ^ ((2 * D.ϱ + 1 - j + 2) / 2)) := by
    rw [show 2 * D.ϱ + 1 - j + 2 = D.m - j + 1 by have := D.m_eq_two_mul_varrho_add_two; omega]
    exact D.spansLattice_gradingY j hj
  exact (h_spans k _).map_stringMapFin_latticePlus (h_spans (k + 1) hk)
    D.isSplitSquarefree_piNIdele rfl D.v_gradingY_genericConst_eq_ideleA_mul_star

/-- A place `w` with `w` or its conjugate `star w` in `D.piNPlaces` (the places dividing `D.piN`) is
not among the places `ϑ.Q` of the tame character `ϑ`. -/
lemma notMem_Q_of_mem_piNPlaces (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) : w ∉ ϑ.Q := by
  intro hQ
  obtain ⟨-, -, hN⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hQ)
  exact hN ((D.isSplitLevel_piNPlaces.natCast_mem_iff w).2 hw)

/-- Let `𝒲_{2j+2}` be the function `unfoldStage` on `U(Y_{2j+2})` built from the character `ϑ`, a
ramified source form `φ`, the linear form `t` and the archimedean and finite points `(ξ k, y k)` of
U(Y_k). Let `w` be a place dividing `π_N = D.piN`, and let `x` be a finite point whose lattice `Λ'`
splits along `X_{2j+2}` at `w`: there the projection of `Λ'` to the span of the string lies in `Λ'`.
Then `𝒲_{2j+2}` vanishes at `γ (a, x)` for every `γ` in the Bessel group `R_{2j+2}` and every
archimedean point `a`. -/
lemma unfoldStage_eq_zero_of_latticeSplitsAt (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms) (j : ℕ)
    (hj : 2 * j + 1 + 1 ≤ 2 * D.ϱ + 1) (w : D.piNPlaces)
    (γ : (D.gradingY (2 * j + 1 + 1) hj).besselGroup)
    (a : GInf D.E (D.signsY (2 * j + 1 + 1))) {x : Gf D.E (D.Y (2 * j + 1 + 1))}
    (hx : (D.gradingY (2 * j + 1 + 1) hj).LatticeSplitsAt w x) :
    unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hj) (γ.val * (a, x)) =
      0 := by
  obtain ⟨hz_int, hz_off⟩ := D.isScalingAt_scalingGenerator w
  have hw_ne : star w.1 ≠ w.1 := fun h ↦
    D.isSplitSquarefree_piNIdele.star_notMem w w.2 (by simp [h])
  -- The level is maximal above `w`.
  have w_notMem : w.1 ∉ (Set.range (D.levelPlaces ϑ).placeAt).conjClosure := by
    suffices (¬D.IsChosen w.1 ∧ w.1 ∉ ϑ.Q) ∧ ¬D.IsChosen (star w.1) ∧ star w.1 ∉ ϑ.Q by
      simpa [levelPlaces, range_chosenPlace]
    obtain ⟨h_chosen, h_chosen_star⟩ :=
      D.not_isChosen_of_N_mem (D.isSplitLevel_piNPlaces.natCast_level_mem w.1 w.2)
    exact ⟨⟨h_chosen, notMem_Q_of_mem_piNPlaces ϑ (.inl w.2)⟩, h_chosen_star,
      notMem_Q_of_mem_piNPlaces ϑ (.inr (by simp))⟩
  exact unfoldStage_eq_zero_of_scalingGenerator ϑ t φ ξ y hφ j hj w γ a
    (maxCompactAt_le_levelOf w_notMem (hx.conj_scalarFin_mem hw_ne hz_int hz_off))

/-- **Support**. Let `j = k + 1 ≤ 2 ϱ + 1`, so that `D.gradingY j` presents the hermitian space
`Y_j` as a definite part `X_j` of grade zero plus a string of `2 ϱ + 1 - j` graded basis vectors.
Let `𝒲_j` be the function `unfoldStage` on U(Y_j) that `j` unfolding steps leave. It is built from a
tame character `ϑ` of modulus `ϑ.Q`, a source form `φ` on U(X_0) with a linear form `t` on its
values, and adelic points `(ξ i, y i)` of U(Y_i). Assume that `φ` is ramified and that `y 0` is
integral and reduces to `1` at the chosen places (`D.chosenLevel`). Suppose `𝒲_j (a, x) ≠ 0` for an
archimedean point `a` and a finite point `x`, and let `r'` be a finite point of the Bessel subgroup
of the grading such that the lattice `Λ'` of `r' x` is graded: it contains the part in each grade of
each of its vectors. Then `q̄ ^ j Λ⁻ ⊆ Λ'⁻` and `q ^ j Λ'⁻ ⊆ Λ⁻`. Here the idele `q = twistIdele ϑ`
generates the product of the places of `ϑ.Q`, `q̄` is its complex conjugate, `Λ` is the lattice of
`1` in `Y_j`, and `Λ⁻`, `Λ'⁻` (`latticeMinus`) are the intersections with the span of the string. -/
lemma hasLatticeBounds_of_unfoldStage_ne_zero (ϑ : D.TameChar)
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))
    (hφ : φ ∈ D.ramifiedSourceForms)
    (hy₀ : y 0 ∈ D.chosenLevel) (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1)
    (a : GInf D.E (D.signsY (k + 1))) (x : Gf D.E (D.Y (k + 1)))
    (h_ne : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) hk) (a, x) ≠ 0)
    {r' : Gf D.E (D.Y (k + 1))} (hr' : r' ∈ (D.gradingY (k + 1) hk).besselFin)
    (h_graded' : (D.gradingY (k + 1) hk).IsGraded ((D.spaceY (k + 1)).lattice (r' * x))) :
    (D.gradingY (k + 1) hk).HasLatticeBounds (twistIdele ϑ).val (k + 1) (r' * x) := by
  induction k using Nat.strongRec with | ind k ih =>
  -- At some point `γ g_k` the function of the previous stage and the partial theta sum are both
  -- non-zero. The orbit of this point has a graded lattice with the bounds for `k`.
  obtain ⟨γ, hγ⟩ : ∃ γ : (D.gradingY k).besselGroup,
      unfoldStageOn ϑ t φ ξ y k (by omega) γ *
        (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
          (rankTwist (D.chainChar ϑ (k + 1))) (movedDatum ϑ ξ y k) γ.1 (a, x) ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero h_ne
  obtain ⟨r, hr, h_graded, h_bounds⟩ :
      (D.gradingY k).HasBoundedOrbit (twistIdele ϑ).val k (γ.1 * (ξ k, y k)).2 := by
    cases k with
    | zero =>
      exact (D.spansLattice_gradingY 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2)
        (by simpa using levelOf_le_stdLevel hy₀)
    | succ k =>
      -- `unfoldStageOn` at stage `k + 1` is a value of `𝒲_{k+1}`, so the induction hypothesis
      -- applies to every graded lattice in the orbit.
      let g : New.G D.E (D.signsY (k + 1)) := γ.1 * (ξ (k + 1), y (k + 1))
      have h_prev : unfoldStage ϑ t φ ξ y k (by omega) (D.gradingY (k + 1) (by omega)) g ≠ 0 :=
        left_ne_zero_of_mul hγ
      exact .of_forall fun r ↦ ih k .refl _ g.1 g.2 h_prev
  have term_ne : (D.gradingY k).constTermAtStringMap (D.gradingY (k + 1) hk)
      (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k) (γ.1 * (ξ k, y k)) (a, x) ≠ 0 := by
    simpa only [constTermAtStringMap, twistedPairWeil_movedDatum] using right_ne_zero_of_mul hγ
  -- Frequency: a non-zero term forces the shifted projection `Λ⁺`, scaled by
  -- `star (twistIdele ϑ) / D.ideleA`, of the lattice at stage `k` into `latticeMinus` at stage
  -- `k + 1`.
  have h_freq : (star (twistIdele ϑ) / D.ideleA).val •
      ((D.gradingY k).latticePlus (r * (γ.1 * (ξ k, y k)).2)).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) ≤
      (D.gradingY (k + 1) hk).latticeMinus (r' * x) := by
    rw [ideleA, twistIdele, star_div, div_div_div_cancel_right]
    exact smul_map_stringMapFin_latticePlus_le term_ne (D.twistModulus ϑ 1).generator
      (fun _ ↦ finHeisenbergOp_generator_smul_pointDatumY ϑ k) hr h_graded hr' h_graded'
  -- Sandwich: with the upper bound at stage `k` this gives the lower bound at stage `k + 1`.
  have h_lower : star (twistIdele ϑ).val ^ (k + 1) • (D.gradingY (k + 1) hk).latticeMinus 1 ≤
      (D.gradingY (k + 1) hk).latticeMinus (r' * x) :=
    smul_latticeMinus_le_of_map_latticePlus (map_stringMapFin_latticePlus_gradingY k hk)
      h_bounds.upper
      h_freq
  have hq_unit (w : FinPlace D.E) (hw : w ∈ D.piNPlaces ∨ star w ∈ D.piNPlaces) :
      Valued.v ((twistIdele ϑ).val w) = 1 := by
    rw [valued_twistIdele, ite_eq_right (notMem_Q_of_mem_piNPlaces ϑ hw)]
  obtain h_bounds' | ⟨h_odd, w, hw, h_split⟩ :=
    (D.spansLattice_gradingY (k + 1) hk).hasLatticeBounds_or_latticeSplitsAt
      D.isSplitSquarefree_piNIdele
      hq_unit h_lower
  · exact h_bounds'
  -- Otherwise the lattice splits at a place above `π_N`, where ramification makes `𝒲_j` vanish.
  obtain ⟨j, rfl⟩ : Odd k := ⟨k / 2, h_odd.elim (by omega)⟩
  let r₀ : (D.gradingY (2 * j + 1 + 1) hk).besselGroup := ⟨(1, r'), hr'⟩
  have h_zero : unfoldStage ϑ t φ ξ y (2 * j + 1) (by omega) (D.gradingY (2 * j + 1 + 1) hk)
      (a, x) = 0 := by
    simpa [r₀] using unfoldStage_eq_zero_of_latticeSplitsAt ϑ t φ ξ y hφ j hk ⟨w, hw⟩ r₀⁻¹ a h_split
  exact absurd h_zero h_ne

end New.Data

end GrhPort2

-- New.UpperBound.Seesaw.Cut
section GrhPort3

/-!
# The outer variables: finitely many classes, with weights

Let `G_j = Gf D.E (D.Y j)` be the finite adelic unitary group of the hermitian space `Y_j` over the
CM field `D.E`. For each `j ≤ 2ϱ + 1` and each tame character `ϑ` we choose a finite set `Ω_j` of
classes of `G_j` modulo the level `levelY ϑ j`, with multiplicities that divide a power of
`q = ϑ.normQ`. The file defines the weighted sum of a function over `Ω_0 × ⋯ × Ω_{k-1}` and proves
that it is invariant under the levels `D.levelX j` and has coefficients integral away from `q`.

Notions from other files:
* A tame character `ϑ` is an automorphic character of `U(1)` of weight `0` with a finite set `ϑ.Q`
  of places as modulus, and `ϑ.normQ` is the product of the norms of these places.
* The chosen places are the prime divisors of `D.piM`; they lie above the primes `p₀` and `p₁` of
  the data `D`.
* `stdLevel D.E (D.Y j)` is the stabiliser in `G_j` of the standard lattice, and `levelY ϑ j` its
  subgroup of elements that reduce to `1` at the chosen places and at the places of `ϑ.Q`.
* `localLevel n S` is the group of points that are integral at every place in `S`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open Function Finset MulAction
noncomputable section
namespace New.Data
open Gf Seesaw IsTopologicalGroup
variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- Since the number `D.m` of lifts equals `2 ϱ + 2`, an index `j ≤ 2 ϱ + 1` satisfies `j < D.m`. -/
lemma lt_m_of_le {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) : j < D.m := by
  grind [D.m_eq_two_mul_varrho_add_two]

/-! ### The cuts -/

/-- Let `x` be a finite adelic point of the unitary group of the space `Y_j` whose component
`x.atPlace w` is in `localIntGL = GL(O_w)` at every place `w` outside `ϑ.Q` and its conjugate. Then
there is an `n` such that, for all `u` in `levelY ϑ j`, the `q ^ n`-th power of `x u x⁻¹` lies in
the stabiliser `stdLevel` of the standard lattice. -/
lemma exists_conj_pow_mem_stdLevel {j : ℕ} {x : Gf D.E (D.Y j)}
    (hx : ∀ w : FinPlace D.E, ¬(w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → x.atPlace w ∈ localIntGL (D.Y j) w) :
    ∃ n : ℕ, ∀ u ∈ levelY ϑ j, (x * u * x⁻¹) ^ ϑ.normQ ^ n ∈ stdLevel D.E (D.Y j) := by
  -- At `w ∈ ϑ.Q`, conjugation by `x` keeps elements close to `1` integral, and high powers of
  -- `u ≡ 1` are close to `1` by lifting the exponent.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ w ∈ ϑ.Q, ∀ g ∈ localCongruence (D.Y j) w n,
      x.atPlace w * g * (x.atPlace w)⁻¹ ∈ localIntGL (D.Y j) w :=
    (ϑ.Q.eventually_all.2 fun w _ ↦ eventually_localCongruence_subset
      (((isOpen_localIntGL w).preimage (continuous_conj (x.atPlace w))).mem_nhds (by simp))).exists
  refine ⟨n, fun u hu ↦ mem_stdLevel_iff.2 fun w ↦ ?_⟩
  have hu_int := mem_stdLevel_iff.1 (levelOf_le_stdLevel hu)
  have h_onQ (w : FinPlace D.E) (hw : w ∈ ϑ.Q) :
      ((x * u * x⁻¹) ^ ϑ.normQ ^ n).atPlace w ∈ localIntGL (D.Y j) w := by
    -- `u` reduces to `1` at every place of `D.levelPlaces ϑ`, and `w` is the place `.inr ⟨w, hw⟩`.
    have hu_near : u.atPlace w ∈ localCongruence (D.Y j) w 0 :=
      mem_localCongruence_zero.2 ⟨hu_int w, congrFun (mem_levelOf.1 hu).2 (.inr ⟨w, hw⟩)⟩
    have hu_pow : u.atPlace w ^ ϑ.normQ ^ n ∈ localCongruence (D.Y j) w n := by
      simpa using pow_pow_mem_localCongruence
        (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hw)).1 hu_near n
    simpa using hn w hw _ hu_pow
  by_cases hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q
  · exact hw.elim (h_onQ w) fun hw ↦ atPlace_star_mem_iff.1 (h_onQ (star w) hw)
  · simp [hx w hw, mul_mem, pow_mem (hu_int w)]

/-- A cut for the `j`-th outer variable: a finite set `T` of classes of `G_j = Gf D.E (D.Y j)`
modulo the level `levelY ϑ j`, used to write integrals over `R_j \ G_j` as finite sums. Here `R_j`
is the finite Bessel subgroup `(D.gradingY j hj).besselFin`. The multiplicity of a class is the
number of translates of `T` under `R_j / (R_j ∩ stdLevel)` that contain it, `stdLevel` the lattice
stabiliser. -/
structure IsStageCut (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) (T : Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j)) :
    Prop where
  /-- The group `R_j ∩ stdLevel` permutes `T`. -/
  mem_iff_smul_mem : ∀ p : (D.gradingY j hj).besselFin,
    ↑p ∈ stdLevel D.E (D.Y j) → ∀ c : Gf D.E (D.Y j) ⧸ levelY ϑ j, c ∈ T ↔ p • c ∈ T
  /-- The points over `T` are integral at the places that do not divide `ϑ.normQ`. -/
  integral : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}
  /-- On `T` the multiplicity divides a power of `ϑ.normQ`. -/
  multiplicity_dvd_pow : ∀ x : Gf D.E (D.Y j), ↑x ∈ T →
    ∃ n : ℕ,
      coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ∣ ϑ.normQ ^ n
  /-- The multiplicity is nonzero at the points whose `R_j`-orbit meets the lattice bounds. -/
  ne_zero_of_hasBoundedOrbit : ∀ x : Gf D.E (D.Y j),
    (D.gradingY j hj).HasBoundedOrbit (twistIdele ϑ).val j x →
    coverMultiplicity (D.gradingY j hj).besselFin (stdLevel D.E (D.Y j)) T x ≠ 0

open scoped Pointwise in
/-- For every `j ≤ 2 D.ϱ + 1` there is a finite set `T` of classes of `Gf D.E (D.Y j)` modulo
`levelY ϑ j` with `IsStageCut ϑ j hj T`. Let `R_j` be the finite Bessel subgroup
`(D.gradingY j hj).besselFin`, and let `stdLevel` be the lattice stabiliser. The multiplicity of a
class is the number of translates of `T` under `R_j / (R_j ∩ stdLevel)` that contain it. Being a cut
means four things. First, `T` is stable under `R_j ∩ stdLevel`. Second, its points are integral at
the places prime to `q = ϑ.normQ`. Third, on `T` the multiplicity divides a power of `q`. Fourth,
the multiplicity is nonzero at each `x` such that some point of the orbit `R_j x` has a graded
lattice satisfying `HasLatticeBounds` for `twistIdele ϑ`, a generator of the ideal `ϑ.Q`
(`HasBoundedOrbit`). -/
lemma exists_isStageCut (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) :
    ∃ T : Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j), IsStageCut ϑ j hj T := by
  -- Finitely many cosets `c stdLevel`, with `c` supported on `Q ∪ Q̄`, meet all orbits with the
  -- bounds.
  obtain ⟨C, hC_finite, hC_supp, hC_meets⟩ :=
    (D.gradingY j hj).exists_finite_representatives (Q := (ϑ.Q : Set (FinPlace D.E)))
      (twistIdele ϑ) j fun w hw ↦ (valued_twistIdele ϑ w).trans (ite_eq_right hw)
  have h_off : ∀ x ∈ C * (stdLevel D.E (D.Y j) : Set (Gf D.E (D.Y j))), ∀ w : FinPlace D.E,
      ¬(w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → x.atPlace w ∈ localIntGL (D.Y j) w := by
    rintro _ ⟨c, hc, z, hz, rfl⟩ w hw
    obtain ⟨hw, hw_star⟩ := not_or.1 hw
    simp [mem_supportedOn.1 (hC_supp hc) w hw hw_star, mem_stdLevel_iff.1 hz]
  have h_int : ∀ x ∈ C * (stdLevel D.E (D.Y j) : Set (Gf D.E (D.Y j))),
      x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} := fun x hx w hw ↦
    h_off x hx w fun hwQ ↦ hw (D.normQ_mem_and_notMem_of_mem_Q ϑ hwQ).1
  -- A cut on these points: its multiplicity divides a power of `q` also where the bounds are met.
  obtain ⟨T, h_stable, h_integral, h_dvd⟩ :=
    exists_finset_coverMultiplicity_dvd_pow (J := levelY ϑ j) levelOf_le_stdLevel
      (hC_finite.isCompact.mul isCompact_stdLevel) stdLevel_le_localLevel
      (fun x hx ↦ ⟨h_int x hx, exists_conj_pow_mem_stdLevel ϑ (h_off x hx)⟩) hC_meets
  refine ⟨T, h_stable, h_integral, fun x hx ↦ h_dvd x (.inl hx), fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := h_dvd x (.inr hx)
  exact ne_zero_of_dvd_ne_zero
    (pow_ne_zero n (by simp [prod_eq_zero_iff]; exact fun x _ ↦ x.ne_bot)) hn

/-- The classes `Ω_j` modulo `levelY ϑ j` over which the `j`-th outer variable is summed: the
classes of the elements of `D.chosenLevel` (integral points that reduce to `1` at the chosen places)
for `j = 0`, and a chosen cut (`IsStageCut`) for `j > 0`. -/
def cutPoints : ∀ j : ℕ, j ≤ 2 * D.ϱ + 1 → Finset (Gf D.E (D.Y j) ⧸ levelY ϑ j)
  | 0, _ => (finite_quotient_image_of_isCompact (IsLevel.isOpen (K := levelY ϑ 0))
      (IsLevel.isCompact (K := D.chosenLevel))).toFinset
  | k + 1, hk => (exists_isStageCut ϑ (k + 1) hk).choose

/-- For `k + 1 ≤ 2 ϱ + 1` the set `cutPoints ϑ (k + 1)` is a cut (`IsStageCut`). -/
lemma isStageCut_cutPoints (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1) :
    IsStageCut ϑ (k + 1) hk (cutPoints ϑ (k + 1) hk) :=
  (exists_isStageCut ϑ (k + 1) hk).choose_spec

/-- The multiplicity of a class modulo `levelY ϑ j`: it is `1` for `j = 0`, and for `j > 0` the
number of translates of `cutPoints ϑ j` under `R_j / (R_j ∩ stdLevel)` that contain the class, with
`R_j` the finite Bessel subgroup and `stdLevel` the lattice stabiliser. -/
def cutMultiplicity : ∀ j : ℕ, j ≤ 2 * D.ϱ + 1 → Gf D.E (D.Y j) ⧸ levelY ϑ j → ℕ
  | 0, _ => fun _ ↦ 1
  | k + 1, hk => coverMultiplicity (D.gradingY (k + 1) hk).besselFin (stdLevel D.E (D.Y (k + 1)))
      (cutPoints ϑ (k + 1) hk)

/-- The set `cutPoints ϑ 0` consists of the classes modulo `levelY ϑ 0` of the elements of
`D.chosenLevel`, the integral points that reduce to `1` at every prime divisor of `D.piM`: the class
of a finite adelic point `x` of the unitary group of `Y_0` lies in it if and only if
`x ∈ D.chosenLevel`. -/
lemma mk_mem_cutPoints_zero {hj : 0 ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y 0)} :
    ↑x ∈ cutPoints ϑ 0 hj ↔ x ∈ D.chosenLevel := by
  rw [cutPoints, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨x', hx', h_eq⟩ ↦ (mul_mem_cancel_left (inv_mem hx')).1
    (levelY_le_chosenLevel ϑ 0 (QuotientGroup.eq.1 h_eq)), fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- A point whose class lies in `cutPoints ϑ j` is integral at every place that does not divide
`ϑ.normQ`. -/
lemma mem_localLevel_of_mem_cutPoints {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y j)}
    (hx : ↑x ∈ cutPoints ϑ j hj) :
    x ∈ localLevel (D.Y j) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} := by
  cases j with
  | zero => exact stdLevel_le_localLevel (levelOf_le_stdLevel ((mk_mem_cutPoints_zero ϑ).1 hx))
  | succ k => exact (isStageCut_cutPoints ϑ k hj).integral x hx

/-- If the class of a point `x` lies in `cutPoints ϑ j`, then its multiplicity
`cutMultiplicity ϑ j hj x` divides some power `ϑ.normQ ^ n` of `ϑ.normQ`. -/
lemma exists_cutMultiplicity_dvd {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {x : Gf D.E (D.Y j)}
    (hx : ↑x ∈ cutPoints ϑ j hj) : ∃ n : ℕ, cutMultiplicity ϑ j hj x ∣ ϑ.normQ ^ n := by
  cases j with
  | zero => exact ⟨0, one_dvd _⟩
  | succ k => exact (isStageCut_cutPoints ϑ k hj).multiplicity_dvd_pow x hx

/-- The image in `U(Y_j)` of a finite point of `U(X_j)` lies in the finite Bessel subgroup. -/
lemma inclXFin_gradingY_mem_besselFin {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) (b : Gf D.E (D.X j)) :
    (D.gradingY j hj).inclXFin b ∈ (D.gradingY j hj).besselFin :=
  (D.gradingY j hj).snd_mem_besselFin ((D.gradingY j hj).inclX_mem_besselGroup (1, b))

/-- Let `X_j` be the space that `D.gradingY j` embeds in the hermitian space `Y_j`, and let
`cutPoints ϑ j` be the finite set of classes of the finite adelic unitary group of `Y_j` modulo
`levelY ϑ j` over which the `j`-th variable is summed. If `b` lies in the level `D.levelX j` of
`U(X_j)`, then a class `c` lies in `cutPoints ϑ j` if and only if its translate by the image of `b`
in `U(Y_j)` does. -/
lemma smul_mem_cutPoints_iff {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {b : Gf D.E (D.X j)}
    (hb : b ∈ D.levelX j) (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    c ∈ cutPoints ϑ j hj ↔ (D.gradingY j hj).inclXFin b • c ∈ cutPoints ϑ j hj := by
  cases j with
  | zero =>
    induction c using QuotientGroup.induction_on with | H x =>
    rw [Quotient.smul_mk, mk_mem_cutPoints_zero, mk_mem_cutPoints_zero]
    exact (mul_mem_cancel_left (inclXFin_mem_chosenLevel hb)).symm
  | succ k =>
    have hb_stdLevel : (D.gradingY (k + 1) hj).inclXFin b ∈ stdLevel D.E (D.Y (k + 1)) :=
      (D.gradingY (k + 1) hj).inclXFin_mem_stdLevel (D.spansLattice_gradingY (k + 1) hj)
        D.isSplitSquarefree_piNIdele (Subgroup.mem_inf.1 hb).2
    exact (isStageCut_cutPoints ϑ k hj).mem_iff_smul_mem ⟨_, inclXFin_gradingY_mem_besselFin hj b⟩
      hb_stdLevel c

/-- For a finite point `b` of `U(X_j)` and a class `c` modulo `levelY ϑ j`, moving `c` by the image
`(D.gradingY j hj).inclXFin b` of `b` in `U(Y_j)` does not change `cutMultiplicity ϑ j hj c`. -/
lemma cutMultiplicity_smul {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} (b : Gf D.E (D.X j))
    (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    cutMultiplicity ϑ j hj ((D.gradingY j hj).inclXFin b • c) = cutMultiplicity ϑ j hj c := by
  cases j with
  | zero => rfl
  | succ k => exact coverMultiplicity_smul _ ⟨_, inclXFin_gradingY_mem_besselFin hj b⟩ c

variable {ϑ} in
/-- Suppose that the modulus `ϑ.Q` of `ϑ` is empty (`hQ`) and that `k < D.m`. Let `T` be a finite
set of classes of `Gf D.E (D.Y k)` modulo `levelY ϑ k`, and suppose (`hT`) that every point over `T`
lies in `localLevel` at the places not dividing `ϑ.normQ = 1`. Then `T` has at most
`D.residueMatrixCount = M ^ (f n²)` elements, where `M = D.M = p₀ p₁` (the primes of `D`), `f = D.f`
is the number of infinite places of `E`, and `n = D.n D.m`. -/
lemma card_le_residueMatrixCount (hQ : ϑ.Q = ∅) {k : ℕ} (hk : k < D.m)
    {T : Finset (Gf D.E (D.Y k) ⧸ levelY ϑ k)}
    (hT : ∀ x : Gf D.E (D.Y k),
      ↑x ∈ T → x ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
    T.card ≤ D.residueMatrixCount := by
  -- As `Q = ∅`, the points over `T` lie in `stdLevel` and the principal level of `D.piM` lies in
  -- `levelY ϑ k`. So `T` injects into `stdLevel` modulo that principal level.
  have h_out (t : T) : t.val.out ∈ stdLevel D.E (D.Y k) := by
    simpa [hQ, mem_stdLevel_iff, localLevel, Ideal.one_notMem] using hT t.val.out (by simp)
  have h_level : principalLevel (D.Y k) D.piM ≤ levelY ϑ k := fun g hg ↦
    D.chosenLevel_inf_trivialOn_le ϑ ⟨D.principalLevel_le_chosenLevel dvd_rfl hg, by simp [hQ]⟩
  have h_inj (t t' : T) (h_quot : t.val.out⁻¹ * t'.val.out ∈ principalLevel (D.Y k) D.piM) :
      t = t' := by
    simpa using QuotientGroup.eq.2 (h_level h_quot)
  have : Fact (D.piM ≠ 0) := ⟨D.piM_ne_zero⟩
  calc T.card = Nat.card T := by simp
    _ ≤ (principalLevel (D.Y k) D.piM).relIndex (stdLevel D.E (D.Y k)) :=
      Finite.card_le_of_injective' (f := fun t : T ↦ QuotientGroup.mk ⟨t.val.out, h_out t⟩)
        (fun t t' h_eq ↦ h_inj t t' (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h_eq)))
        fun h_zero ↦ absurd h_zero (relIndex_ne_zero_of_isLevel _)
    _ ≤ Ideal.absNorm (Ideal.span {D.piM}) ^ Fintype.card (D.Y k) ^ 2 :=
      relIndex_principalLevel_le D.piM_ne_zero
    _ = D.M ^ (D.f * Fintype.card (D.Y k) ^ 2) := by rw [absNorm_piM, ← pow_mul]
    _ ≤ D.M ^ (D.f * D.n D.m ^ 2) :=
      Nat.pow_le_pow_right NeZero.one_le (by grw [D.card_Y_le hk.le])
    _ = D.residueMatrixCount := rfl

/-! ### Sums over the cuts -/

section CutSum
variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- The sum of `S` over the tuples obtained from `c` by letting the `j`-th coordinate run over
`cutPoints ϑ j`, each term divided by the multiplicity of that coordinate. -/
def cutSumAt (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M)
    (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) : M :=
  ∑ x ∈ cutPoints ϑ j hj, (cutMultiplicity ϑ j hj x : ℂ)⁻¹ • S (update c j x)

/-- The sum of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_j = cutPoints ϑ j`, each term divided by the
multiplicities of its coordinates; the coordinates from `k` on are the class of `1`. -/
def cutSum : ∀ k : ℕ, k ≤ 2 * D.ϱ + 2 → ((∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) → M
  | 0, _, S => S fun i ↦ (1 : Gf D.E (D.Y i))
  | k + 1, hk, S => cutSum k (by omega) (cutSumAt ϑ k (by omega) S)

/-- A ℂ-linear map `L : M → M'` commutes with `cutSum ϑ k`: the sum of `S` over `Ω_0 × ⋯ × Ω_{k-1}`,
`Ω_i = cutPoints ϑ i`, with each term divided by the multiplicities of its coordinates. -/
lemma map_cutSum (L : M →ₗ[ℂ] M') (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) :
    L (cutSum ϑ k hk S) =
      cutSum ϑ k hk fun c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ L (S c) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [cutSum, ih, cutSumAt, map_sum, _root_.map_smul]
    rfl

/-- Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a
complex vector space `M`, and `h` a tuple of group elements whose `k`-th entry is the image of an
element `b` of the level `D.levelX k` of `U(X_k)`. Then `h k` drops out of `cutSumAt ϑ k`, the sum
over the `k`-th coordinate in `cutPoints ϑ k` weighted by the inverses of the multiplicities: this
sum of `S` translated by `h` at `c` is the same sum of `S` at the translate of `c` by `h` with
`k`-th entry replaced by `1`. -/
lemma cutSumAt_smul {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    {b : Gf D.E (D.X k)} (hb : b ∈ D.levelX k) (h_eq : h k = (D.gradingY k hk).inclXFin b)
    (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    cutSumAt ϑ k hk (fun c' : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c' i) c =
      cutSumAt ϑ k hk S fun i : ℕ ↦ update h k 1 i • c i := by
  -- `h k` permutes `cutPoints ϑ k` and keeps the multiplicities.
  refine sum_equiv (toPerm (h k)) (fun x ↦ ?_) fun x _ ↦ ?_
  · simpa [h_eq] using smul_mem_cutPoints_iff ϑ hb x
  · have h_update : (fun i : ℕ ↦ h i • update c k x i) =
        update (fun i : ℕ ↦ update h k 1 i • c i) k (h k • x) := by
      ext i
      obtain rfl | hi := eq_or_ne i k <;> simp [*]
    simp only [toPerm_apply, h_update, h_eq, cutMultiplicity_smul]

/-- Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a
complex vector space `M`. The sum `cutSum` of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_i = cutPoints ϑ i`,
weighted by the inverses of the multiplicities of the coordinates, is invariant under translation
of `S` by a tuple `h` of group elements such that `h i` is the image of an element of the level
`D.levelX i` of `U(X_i)` for `i < k` and `h i = 1` for `i ≥ k`. -/
lemma cutSum_comp_smul (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    (h_low : ∀ (i : ℕ) (hi : i < k),
      ∃ b ∈ D.levelX i, h i = (D.gradingY i (by omega)).inclXFin b)
    (h_high : ∀ i : ℕ, k ≤ i → h i = 1) :
    (cutSum ϑ k hk fun c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c i) =
      cutSum ϑ k hk S := by
  induction k generalizing S h with
  | zero => simp [h_high]
  | succ k ih =>
    obtain ⟨b, hb, h_eq⟩ := h_low k k.lt_succ_self
    -- `h k` drops out of the last sum; the induction hypothesis applies to `update h k 1`.
    rw [cutSum, cutSum, funext (cutSumAt_smul ϑ (by omega) S hb h_eq)]
    have h_high' (i : ℕ) (hi : k ≤ i) : update h k 1 i = 1 := by
      obtain rfl | hi' := hi.eq_or_lt
      · simp
      · simpa [hi'.ne'] using h_high i hi'
    exact ih _ _ (fun i hi ↦ by simpa [hi.ne] using h_low i (by omega)) h_high'

/-- Let `k ≤ 2 ϱ + 1`, let `S` be a function from tuples of classes modulo the levels `levelY ϑ i`
to a complex vector space `M`, and let `y` be a tuple of points integral at the places that do not
divide `q = ϑ.normQ`. Let `cutSumAt` be the sum of `S` over the tuples got from `y` by letting the
`k`-th coordinate run over the finite set `cutPoints ϑ k`, each term divided by the multiplicity of
that coordinate. It is an admissible combination of the values of `S` at all such tuples `y'`: a
finite linear combination with coefficients integral away from `q` (denominator `1`) that, if the
modulus `ϑ.Q` is empty, have absolute sum at most `D.residueMatrixCount` under every automorphism of
`ℂ`. -/
lemma isAdmissibleCombination_cutSumAt {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M)
    (y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
    IsAdmissibleCombination
      (fun y' : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} ↦
        S fun i : ℕ ↦ ⟦(y' i).val⟧)
      Set.univ ϑ.normQ 1 (ϑ.Q = ∅) D.residueMatrixCount
      (cutSumAt ϑ k hk S fun i : ℕ ↦ ⟦(y i).val⟧) := by
  have h_integral : ∀ c ∈ cutPoints ϑ k hk,
      ((1 : ℕ) : ℂ) * (cutMultiplicity ϑ k hk c : ℂ)⁻¹ ∈ integralAway ϑ.normQ := by
    intro c hc
    induction c using QuotientGroup.induction_on with | H x =>
    obtain ⟨n, hn⟩ : ∃ n : ℕ, cutMultiplicity ϑ k hk x ∣ ϑ.normQ ^ n :=
      exists_cutMultiplicity_dvd ϑ hc
    simpa [div_eq_mul_inv] using div_mem_integralAway (hn.mul_left 1)
  have h_size (hQ : ϑ.Q = ∅) (σ : ℂ ≃+* ℂ) :
      ∑ c ∈ cutPoints ϑ k hk, ‖σ (cutMultiplicity ϑ k hk c : ℂ)⁻¹‖ ≤ D.residueMatrixCount := by
    have h_card : (cutPoints ϑ k hk).card ≤ D.residueMatrixCount :=
      card_le_residueMatrixCount hQ (lt_m_of_le hk) fun x ↦ mem_localLevel_of_mem_cutPoints ϑ
    grw [sum_le_card_nsmul _ _ (1 : ℝ) (by simp [Nat.cast_inv_le_one]), nsmul_one, h_card]
  refine .of_eq_isOfFinOrder_smul (.of_sum h_integral h_size) fun c hc ↦ ?_
  -- Each term is `1` times the value of `S` at `y` updated by a point `x` integral away from `q`.
  induction c using QuotientGroup.induction_on with | H x =>
  refine ⟨1, .one, update y k ⟨x, mem_localLevel_of_mem_cutPoints ϑ hc⟩, Set.mem_univ _, ?_⟩
  rw [one_smul]
  congr! with i
  obtain rfl | hi := eq_or_ne i k <;> simp [*, QuotientGroup.mk]

/-- Let `k ≤ 2 ϱ + 2` and let `S` be a function from tuples of classes modulo the levels
`levelY ϑ i` to a complex vector space `M`. Let `cutSum` be the sum of `S` over `Ω_0 × ⋯ × Ω_{k-1}`,
`Ω_i = cutPoints ϑ i`, each term divided by the multiplicities of its coordinates, the other
coordinates being the class of `1`. It is an admissible combination of the values of `S` at all
tuples of points integral at the places that do not divide `q = ϑ.normQ`: a finite linear
combination with coefficients integral away from `q` (denominator `1`) that, if the modulus `ϑ.Q` is
empty, have absolute sum at most `D.residueMatrixCount ^ k` under every automorphism of `ℂ`. -/
lemma isAdmissibleCombination_cutSum (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) :
    IsAdmissibleCombination
      (fun y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} ↦
        S fun i : ℕ ↦ ⟦(y i).val⟧)
      Set.univ ϑ.normQ 1 (ϑ.Q = ∅) (D.residueMatrixCount ^ k) (cutSum ϑ k hk S) := by
  induction k generalizing S with
  | zero => simpa only [pow_zero, cutSum] using .single 1 (Set.mem_univ 1)
  | succ k ih =>
    exact (ih (by omega) (cutSumAt ϑ k (by omega) S)).bind 1 D.residueMatrixCount
      (fun y _ ↦ isAdmissibleCombination_cutSumAt ϑ (by omega) S y) (one_mul 1).dvd
      fun _ ↦ by rw [Nat.abs_cast, pow_succ]

end CutSum

end New.Data

end

end GrhPort3

-- New.UpperBound.Seesaw.NeighbourLattice
section GrhPort4

/-!
# The neighbour lattice of a pair of edges

Take definite spaces with bases indexed by `X ⊕ Unit`, `X'` and `X'' ⊕ Unit`, written `X`, `X'`,
`X''` for short, and let `e` and `e''` be the last basis vectors of the first and of the third. An
explicit unitary carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to `neighbourLattice`. Away
from `N` this lattice is the standard one with scaled rows. Above `N` it is a neighbour of the
standard lattice, and the translations `neighbourTranslation` represent it modulo its integral
points. The sums `neighbourCosetRep` of these and of scaled rows away from `N` represent the whole
lattice modulo its integral points.

Notions from other files:
* `𝔸f E` is the ring of finite adeles of the CM field `E` and `Ô E` its subring of integral adeles;
  `star` is complex conjugation and `idem S` is the adele that is `1` on `S` and `0` off it.
* `IsSplitLevel P N`: the places above the prime `N` are those in `P` and their conjugates, all
  split of degree one and unramified.
* `IsSplitSquarefree P N π`: the idele `π` is a uniformiser on `P` and a unit elsewhere,
  `N = π π̄`, and `P` does not meet its conjugate.
* `stdLattice E ι` consists of the vectors with integral entries, `integralBox ι S` of those whose
  entries are integral at the places of `S`; `S.conjClosure` is `S` with its conjugate places.
* `residueOverN y` is the adele `y / N` at `P`, for residues `y` modulo `N` at the places of `P`.
* `Gf E ι` is the group of unitary matrices over `𝔸f E` with rows and columns indexed by `ι`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open Matrix Space WeilData Kronecker Exchange Finset Weil Valued stdLattice

section Denominators

open NumberField

variable {E n n₀ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] {q : ℕ}

/-- The denominators allowed on `X⁻ ⊕ X''`: the integral adele `β` on the first block of indices
and its conjugate on the second. -/
def selfOrConj {ι κ : Type*} (β : Ô E) (j : ι ⊕ κ) : 𝔸f E :=
  if j.isLeft then (β : 𝔸f E) else star (β : 𝔸f E)

omit [IsCMField E] in
/-- A vector `x` lies in `weightedTranslations q d` if and only if, for each index `i` and each
finite place `w` not dividing `q`, the absolute values `v` at `w` of `d i` and `x i` have product at
most one. -/
lemma mem_weightedTranslations {ι : Type*} {d x : ι → 𝔸f E} :
    x ∈ weightedTranslations q d ↔
      ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v (d i w) * v (x i w) ≤ 1 := by
  simp [weightedTranslations]

/-- The group `weightedTranslations q d` consists of the vectors `y` with denominators `d` away from
`q`: for every index `i` and every place `w` not dividing `q` one has `v (d i w) * v (y i w) ≤ 1`.
The adjoint of an integral matrix `M` maps this group to the one for `d'`, provided that `M i j`
vanishes at the conjugate place `star w` whenever `d i` and `d' j` have different valuations at
`w`. -/
lemma conjTranspose_mulVec_mem_weightedTranslations {M : Matrix n n₀ (𝔸f E)}
    (hM_int : IsIntMatrix (Ô E) M) {d y : n → 𝔸f E} {d' : n₀ → 𝔸f E}
    (hy : y ∈ weightedTranslations q d) (hM_zero : ∀ (i : n) (j : n₀) (w : FinPlace E),
      v (d i w) ≠ v (d' j w) → M i j (star w) = 0) :
    Mᴴ *ᵥ y ∈ weightedTranslations q d' := by
  -- `Mᴴ y` is the sum over the rows `i` of the conjugate of row `i` times `y i`.
  have h_rows : Mᴴ *ᵥ y = ∑ i, fun j ↦ star (M i j) * y i :=
    funext fun j ↦ by simp [mulVec, dotProduct]
  rw [h_rows]
  refine sum_mem fun i _ ↦ mem_weightedTranslations.2 fun j w hw ↦ ?_
  by_cases h_val : v (d i w) = v (d' j w)
  · calc v (d' j w) * v ((star (M i j) * y i) w)
        = v (M i j (star w)) * (v (d i w) * v (y i w)) := by simp [h_val, mul_left_comm]
      _ ≤ 1 :=
        mul_le_one' (mem_Ô.1 (hM_int i j) (star w)) (mem_weightedTranslations.1 hy i w hw)
  · simp [hM_zero i j w h_val]

/-- If `x` lies in `weightedTranslations q d`, then `i ↦ c * star (x (f i))` lies in
`weightedTranslations q` for `i ↦ star (d (f i))`. Here `c` is integral (`hc`) and `f` is any change
of indices. -/
lemma star_mem_weightedTranslations {ι X : Type*} {c : 𝔸f E} (hc : c ∈ Ô E) {d x : ι → 𝔸f E}
    (hx : x ∈ weightedTranslations q d) (f : X → ι) :
    (fun i : X ↦ c * star (x (f i))) ∈ weightedTranslations q fun i : X ↦ star (d (f i)) := by
  refine mem_weightedTranslations.2 fun i w hw ↦ ?_
  calc v (star (d (f i)) w) * v ((c * star (x (f i))) w)
      = v (c w) * v ((d (f i) * x (f i)) (star w)) := by simp [mul_left_comm]
    _ ≤ 1 := mul_le_one' (mem_Ô.1 hc w) (hx (f i) (star w) (by simpa using hw))

end Denominators

/-- The basis indices of the sum `X⁻ ⊕ X''` of two definite spaces: those of the first space are
`X ⊕ Unit` and those of the second `X'' ⊕ Unit`, `Unit` indexing a last basis vector. -/
abbrev PairIndex (X X'' : Type) : Type := (X ⊕ Unit) ⊕ X'' ⊕ Unit

/-- The index of the last basis vector `e` of the first space. -/
abbrev PairIndex.lastSource {X X'' : Type} : PairIndex X X'' := Sum.inl (Sum.inr ())

/-- The index of the last basis vector `e''` of the second space. -/
abbrev PairIndex.lastTarget {X X'' : Type} : PairIndex X X'' := Sum.inr (Sum.inr ())

open PairIndex

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

/-- The gluing conditions on a vector `x` of `X⁻ ⊕ X''` and an adele `c`, which in the application
is the coefficient of an isotropic vector: `x` is integral except at `e` and `e''`, where it has
denominator at most `π̄`, and its entries there, divided by `π`, are congruent to `c` and `η̄ c`. -/
structure IsNeighbourVector (π : (𝔸f E)ˣ) (δ c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : Prop where
  /-- The coefficient `c` is unchanged by `δ`. -/
  mul_coeff : δ * c = c
  /-- The entries other than those at `e` and `e''` are integral. -/
  mem_of_ne (i : PairIndex X X'') (h_source : i ≠ lastSource) (h_target : i ≠ lastTarget) :
    x i ∈ Ô E
  /-- All entries have denominator at most `π̄`. -/
  star_mul_mem (i : PairIndex X X'') : star (π : 𝔸f E) * x i ∈ Ô E
  /-- The entry at `e`, divided by `π`, differs from `c` by an integral adele. -/
  sub_source_mem : c - ↑π⁻¹ * x lastSource ∈ Ô E
  /-- The entry at `e''`, divided by `π`, differs from `η̄ c` by an integral adele, where `η` is the
  unit `normNegOne` of norm `-1`. -/
  sub_target_mem : star (normNegOne (E := E) : 𝔸f E) * c - ↑π⁻¹ * x lastTarget ∈ Ô E

/-- The factors `κ` by which the rows of the standard lattice are scaled at the places dividing
`β` and `β̄`: each is `1` or a fixed adele `δ` of norm one, and nothing happens above `N`. In the
application `β β̄` is the auxiliary level `M` and `δ` generates the ideal `(β / β̄)`. -/
structure IsScalingAtM (N : ℕ) (β : Ô E) (δ : 𝔸f E) (κ : PairIndex X X'' → 𝔸f E) : Prop where
  /-- `δ` has norm one. -/
  mul_star_self_eq_one : δ * star δ = 1
  /-- `δ` is `1` above `N`. -/
  apply_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : δ w = 1
  /-- `β` is a unit above `N`. -/
  v_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : v ((β : 𝔸f E) w) = 1
  /-- Each factor is `1` or `δ`. -/
  eq_one_or_eq (b : PairIndex X X'') : κ b = 1 ∨ κ b = δ
  /-- Each factor has denominator at most `β̄`. -/
  star_mul_mem (b : PairIndex X X'') : star (β : 𝔸f E) * κ b ∈ Ô E
  /-- The factors on `X⁻` have denominator at most `β`, those on `X''` at most `β̄`. -/
  selfOrConj_mul_mem (b : PairIndex X X'') : selfOrConj β b * κ b ∈ Ô E

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

/-- The vector `ρ = e + η̄ j̄ e''`, where `j` is the idempotent of `P` and `η` the unit of norm
`-1`. It is `e` except at the places conjugate to `P`, where it is `e + η̄ e''`. It has norm one
when `P` is disjoint from its conjugate. -/
def neighbourAxis : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ 1) ⊕ᵥ (0 ⊕ᵥ fun _ ↦ star ((normNegOne (E := E) : 𝔸f E) * idem P))

/-- The adele `A` such that, when `P` is disjoint from its conjugate, `1 + A` is `π` at `P`, `π̄⁻¹`
at the conjugate places and `1` elsewhere. -/
def neighbourScale : 𝔸f E :=
  idem P * ((π : 𝔸f E) - 1) + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)

/-- The matrix `γ = 1 + A ρ ρ*`. When `P` is disjoint from its conjugate, so that `ρ` has norm one,
it scales `ρ` by `1 + A` and fixes its orthogonal complement; its columns then span a neighbour at
`N` of the standard lattice. -/
def neighbourMatrix : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
  1 + neighbourScale P π • vecMulVec (neighbourAxis X X'' P) (star (neighbourAxis X X'' P))

/-- The coefficient of the isotropic vector that goes with each column of `neighbourMatrix`; it is
zero except for the columns of `e` and `e''`. -/
def neighbourCoeff : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * star (idem P)) ⊕ᵥ
    (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * ((normNegOne (E := E) : 𝔸f E) * idem P))

/-- The translation `n y` attached to residues `y` at `P`: the matrix with row `η ȳ / N` at `e`,
row `-ȳ / N` at `e''` and zero elsewhere. It is supported at the places conjugate to `P`. -/
def neighbourTranslation {P : Finset (FinPlace E)} {N : ℕ} (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') : 𝔸f E :=
  Sum.elim (0 ⊕ᵥ fun _ ↦ (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2)))
    (0 ⊕ᵥ fun _ ↦ -star (residueOverN (y i.2))) i.1

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

section Relations

omit [WeilData E] [Fintype X] [Fintype X'] [Fintype X'']

/-- The matrix that scales a unit vector `ρ` by a factor `1 + A` of norm one and fixes its
orthogonal complement is unitary. -/
lemma conjTranspose_mul_one_add_smul_vecMulVec {R n : Type*} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {ρ : n → R} {A : R} (hρ : star ρ ⬝ᵥ ρ = 1) (hA : star (1 + A) * (1 + A) = 1) :
    (1 + A • vecMulVec ρ (star ρ))ᴴ * (1 + A • vecMulVec ρ (star ρ)) = 1 := by
  -- The projection `Q = ρ ρ*` is hermitian and idempotent.
  set Q : Matrix n n R := vecMulVec ρ (star ρ) with hQ
  have h_adj : Qᴴ = Q := by rw [hQ, conjTranspose_vecMulVec, star_star]
  have h_sq : Q * Q = Q := by rw [hQ, vecMulVec_mul_vecMulVec, hρ, one_smul]
  have h_sum : star A + A + star A * A = 0 := by grind [star_one]
  calc (1 + A • Q)ᴴ * (1 + A • Q)
    _ = 1 + (star A + A + star A * A) • Q := by
      simp [h_adj, add_mul, mul_add, smul_smul, h_sq, add_smul, add_assoc, mul_comm]
    _ = 1 := by simp [h_sum]

lemma IsSplitSquarefree.isConjDisjoint (hπ : IsSplitSquarefree P (N : E) π) :
    Set.IsConjDisjoint (P : Set (FinPlace E)) :=
  Set.disjoint_left.2 hπ.star_notMem

lemma IsSplitSquarefree.natCast_eq_mul_star (hπ : IsSplitSquarefree P (N : E) π) :
    (N : 𝔸f E) = π * star (π : 𝔸f E) := by
  simpa using hπ.algebraMap_eq_mul_star

lemma IsSplitSquarefree.mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    (π : 𝔸f E) ∈ Ô E := by
  refine mem_Ô.2 fun w ↦ ?_
  rw [hπ.v_apply]
  split_ifs
  exacts [(WithZero.exp_le_exp.2 (by simp)).trans_eq WithZero.exp_zero, le_rfl]

lemma IsSplitSquarefree.star_mem_integralAdeles (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) ∈ Ô E :=
  star_mem_Ô hπ.mem_integralAdeles

/-- If `π` is a uniformiser on `P` and a unit elsewhere, then `π⁻¹` is integral off `P`. -/
lemma IsSplitSquarefree.one_sub_idem_mul_inv_mem (hπ : IsSplitSquarefree P (N : E) π) :
    (1 - idem P) * (↑π⁻¹ : 𝔸f E) ∈ Ô E := by
  rw [← idem_compl, idem_mul_mem_Ô]
  intro w (hw : w ∉ P)
  simp [idele_inv_apply_and_ne_zero, hπ.v_apply, hw]

lemma star_idem_mul_self (S : Set (FinPlace E)) :
    star (idem S) * star (idem S) = (star (idem S) : 𝔸f E) := by
  rw [← star_mul', idem_mul_self]

lemma star_mul_star_inv (π : (𝔸f E)ˣ) : star (π : 𝔸f E) * star (↑π⁻¹ : 𝔸f E) = 1 := by
  rw [← star_mul', π.mul_inv, star_one]

/-- Every scaling factor has norm one. -/
lemma IsScalingAtM.apply_mul_star_eq_one (hκ : IsScalingAtM N β δ κ) (i : PairIndex X X'') :
    κ i * star (κ i) = 1 := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.mul_star_self_eq_one]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at `P`. -/
lemma IsScalingAtM.idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : idem P * δ = idem P := by
  ext w
  by_cases hw : w ∈ P <;> simp [hw, hκ.apply_eq_one, hP.natCast_mem_iff]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at the places conjugate to `P`. -/
lemma IsScalingAtM.star_idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : star (idem P) * δ = star (idem P) := by
  rw [star_idem]
  ext w
  by_cases hw : star w ∈ P
  · simp [hκ.apply_eq_one w ((hP.natCast_mem_iff w).2 (Or.inr hw))]
  · simp [hw]

/-- Let `N = π π̄` with `π` a uniformiser on `P` and a unit elsewhere, and let `P` be disjoint from
its conjugate (`IsSplitSquarefree`). The adele `A = neighbourScale P π`, which is `π - 1` at `P`,
`π̄⁻¹ - 1` at the conjugate places and `0` elsewhere, has denominator at most `π̄`: the product
`π̄ A` is integral. -/
lemma star_mul_neighbourScale_mem (hπ : IsSplitSquarefree P (N : E) π) :
    star (π : 𝔸f E) * neighbourScale P π ∈ Ô E := by
  have h_eq : star (π : 𝔸f E) * neighbourScale P π =
      star (π : 𝔸f E) * (idem P * (π : 𝔸f E) - idem P - star (idem P)) + star (idem P) := by
    rw [neighbourScale]
    linear_combination star (idem P) * star_mul_star_inv π
  have hj : idem P ∈ Ô E := idem_mem_Ô _
  rw [h_eq]
  exact add_mem (mul_mem hπ.star_mem_integralAdeles
    (sub_mem (sub_mem (mul_mem hj hπ.mem_integralAdeles) hj) (star_mem_Ô hj))) (star_mem_Ô hj)

/-- The adele `neighbourScale P π` vanishes at each place outside `P` and its conjugate. -/
lemma neighbourScale_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) :
    evalAt w (neighbourScale P π) = 0 := by
  simp [neighbourScale, star_idem, hw, hw_star]

end Relations

section Entries

omit [Fintype X] [Fintype X'] [Fintype X'']

omit [WeilData E] in
/-- Let `π` be split squarefree for `N` at the finite set of places `P` (`IsSplitSquarefree`):
`N = π π̄`, the idele `π` is a uniformiser at each place of `P` and a unit at all others, and no
place of `P` has its conjugate in `P`. For `A = neighbourScale P π` the adele `1 + A`, which is `π`
at `P`, `π̄⁻¹` at the conjugate places and `1` elsewhere, has norm one: its product with its own
conjugate is `1`. -/
lemma star_one_add_neighbourScale_mul (hπ : IsSplitSquarefree P (N : E) π) :
    star (1 + neighbourScale P π) * (1 + neighbourScale P π) = 1 := by
  -- For an idempotent `e`, the map `u ↦ 1 + e (u - 1)` takes inverses to inverses.
  have h_inv {e u u' : 𝔸f E} (he : e * e = e) (hu : u * u' = 1) :
      (1 + e * (u - 1)) * (1 + e * (u' - 1)) = 1 := by
    linear_combination (u - 1) * (u' - 1) * he + e * hu
  have h_factor : 1 + neighbourScale P π =
      (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)) := by
    rw [neighbourScale]
    linear_combination
      -((π : 𝔸f E) - 1) * (star (↑π⁻¹ : 𝔸f E) - 1) * idem_mul_star hπ.isConjDisjoint
  calc star (1 + neighbourScale P π) * (1 + neighbourScale P π)
    _ = (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + idem P * ((↑π⁻¹ : 𝔸f E) - 1)) *
        ((1 + star (idem P) * (star (π : 𝔸f E) - 1)) *
          (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1))) := by
      simp only [h_factor, star_add, star_sub, star_mul', star_one, star_star]
      ring
    _ = 1 := by simp [h_inv, idem_mul_self, star_idem_mul_self, π.mul_inv, star_mul_star_inv π]

lemma normNegOne_mem : (normNegOne (E := E) : 𝔸f E) ∈ Ô E :=
  SetLike.coe_mem _

lemma neighbourAxis_mem (i : PairIndex X X'') : neighbourAxis X X'' P i ∈ Ô E := by
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourAxis, zero_mem, one_mem, star_mem_Ô, mul_mem, idem_mem_Ô]

/-- The entries of `γ = 1 + A ρ ρ*`, where `A = neighbourScale P π` and
`ρ = neighbourAxis X X'' P`. -/
lemma neighbourMatrix_apply [DecidableEq X] [DecidableEq X''] (i m : PairIndex X X'') :
    neighbourMatrix X X'' P π i m = (if i = m then 1 else 0) +
      neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) := by
  simp [neighbourMatrix, vecMulVec_apply, Matrix.one_apply]

/-- Off `P` and its conjugate, `γ = neighbourMatrix X X'' P π` is the identity. -/
lemma neighbourMatrix_apply_of_notMem [DecidableEq X] [DecidableEq X'']
    {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) (i m : PairIndex X X'') :
    evalAt w (neighbourMatrix X X'' P π i m) = if i = m then 1 else 0 := by
  rw [neighbourMatrix_apply, map_add, map_mul, neighbourScale_apply_of_notMem hw hw_star]
  split_ifs <;> simp

/-- The coefficient `neighbourCoeff X X'' P π m` attached to each column `m` of `neighbourMatrix`
has component `0` at every place `w` outside `P` and its conjugate. -/
lemma neighbourCoeff_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P)
    (m : PairIndex X X'') : evalAt w (neighbourCoeff X X'' P π m) = 0 := by
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, map_mul,
      neighbourScale_apply_of_notMem hw hw_star, zero_mul]

/-- Let `P` and its conjugates be the places above the prime `N` (`IsSplitLevel`). Let `δ` be the
scaling adele of `IsScalingAtM`, which is `1` above `N`. Then multiplying by `δ` does not change the
coefficient `neighbourCoeff X X'' P π m` of the isotropic vector that goes with column `m` of
`neighbourMatrix`. -/
lemma mul_neighbourCoeff [Fact N.Prime] (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (m : PairIndex X X'') :
    δ * neighbourCoeff X X'' P π m = neighbourCoeff X X'' P π m := by
  have h_scale : δ * neighbourScale P π = neighbourScale P π := by
    rw [neighbourScale]
    linear_combination ((π : 𝔸f E) - 1) * hκ.idem_mul hP +
      (star (↑π⁻¹ : 𝔸f E) - 1) * hκ.star_idem_mul hP
  rcases m with (m | m) | (m | m) <;> simp [neighbourCoeff, ← mul_assoc, h_scale]

/-- Let `π` be split squarefree for `N` at `P`: `N = π π̄`, `π` is a uniformiser on `P` and a unit
elsewhere, and `P` does not meet its conjugate. The matrix `γ = neighbourMatrix X X'' P π` is
`1 + A ρ ρ*`, with rows and columns indexed by the bases of two spaces with last vectors `e`
(index `lastSource`) and `e''` (index `lastTarget`); here `A = neighbourScale P π`,
`j = idem P` is `1` at `P` and `0` elsewhere, `η = normNegOne` has norm `-1`, and
`ρ = e + η̄ j̄ e''`. The adele `neighbourCoeff X X'' P π m` is `A π⁻¹ j̄` for the column of `e`,
`A π⁻¹ η j` for that of `e''` and `0` for the others. This lemma computes it minus `π⁻¹` times
the entry `γ lastSource m`: it is `-ϖ` if `m` is the index of `e` and `0` otherwise, where
`ϖ = j + (1 - j) π⁻¹` is `1` at `P` and `π⁻¹` elsewhere. -/
lemma neighbourCoeff_sub_lastSource [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    neighbourCoeff X X'' P π m - (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastSource m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastSource = m then 1 else 0 := by
  let π' : 𝔸f E := ↑π⁻¹
  have h_corner : neighbourScale P π * π' * star (idem P) - π' * (1 + neighbourScale P π) =
      -(idem P + (1 - idem P) * π') := by
    -- Off the places conjugate to `P`, the adele `A` is `π - 1` at `P` and `0` elsewhere.
    have hA_off : neighbourScale P π * (1 - star (idem P)) = idem P * ((π : 𝔸f E) - 1) := by
      rw [neighbourScale]
      linear_combination (1 - (π : 𝔸f E)) * idem_mul_star hπ.isConjDisjoint +
        (1 - star π') * star_idem_mul_self (P : Set (FinPlace E))
    linear_combination -π' * hA_off - idem P * π.mul_inv
  rw [neighbourMatrix_apply]
  rcases m with (m | m) | (m | m)
  case inl.inr => simpa [neighbourCoeff, neighbourAxis] using h_corner
  all_goals simp [neighbourCoeff, neighbourAxis, mul_assoc, mul_left_comm]

/-- Let `π` be split squarefree for `N` at `P`: `N = π π̄`, `π` is a uniformiser on `P` and a unit
elsewhere, and `P` does not meet its conjugate. The matrix `γ = neighbourMatrix X X'' P π` is
`1 + A ρ ρ*`, with rows and columns indexed by the bases of two spaces with last vectors `e`
(index `lastSource`) and `e''` (index `lastTarget`); here `A = neighbourScale P π`,
`j = idem P` is `1` at `P` and `0` elsewhere, `η = normNegOne` has norm `-1`, and
`ρ = e + η̄ j̄ e''`. The adele `neighbourCoeff X X'' P π m` is `A π⁻¹ j̄` for the column of `e`,
`A π⁻¹ η j` for that of `e''` and `0` for the others. This lemma computes `η̄` times it minus
`π⁻¹` times the entry `γ lastTarget m`: it is `-ϖ` if `m` is the index of `e''` and `0`
otherwise, where `ϖ = j + (1 - j) π⁻¹` is `1` at `P` and `π⁻¹` elsewhere. -/
lemma star_normNegOne_mul_neighbourCoeff_sub_lastTarget [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (m : PairIndex X X'') :
    star (normNegOne (E := E) : 𝔸f E) * neighbourCoeff X X'' P π m -
        (↑π⁻¹ : 𝔸f E) * neighbourMatrix X X'' P π lastTarget m =
      -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) * if lastTarget = m then 1 else 0 := by
  let η : 𝔸f E := normNegOne (E := E)
  let π' : 𝔸f E := ↑π⁻¹
  have h_corner : star η * (neighbourScale P π * π' * (η * idem P)) -
      π' * (1 + neighbourScale P π * (star η * star (idem P) * (η * idem P))) =
      -(idem P + (1 - idem P) * π') := by
    -- At `P` the adele `neighbourScale P π` is `π - 1`.
    have hA_on : neighbourScale P π * idem P = idem P * ((π : 𝔸f E) - 1) := by
      rw [neighbourScale]
      linear_combination ((π : 𝔸f E) - 1) * idem_mul_self (P : Set (FinPlace E)) +
        (star π' - 1) * idem_mul_star hπ.isConjDisjoint
    linear_combination
      neighbourScale P π * π' * idem P * star_normNegOne_mul_self (E := E) -
        π' * neighbourScale P π * (star η * η) * idem_mul_star hπ.isConjDisjoint -
        π' * hA_on - idem P * π.mul_inv
  rw [neighbourMatrix_apply]
  rcases m with (m | m) | (m | m)
  case inr.inr => simpa [neighbourCoeff, neighbourAxis] using h_corner
  all_goals simp [neighbourCoeff, neighbourAxis, mul_assoc, mul_left_comm]

/-- The coefficients of the isotropic vector are supported above `N`. -/
lemma idem_conjClosure_mul_neighbourCoeff (hπ : IsSplitSquarefree P (N : E) π)
    (m : PairIndex X X'') :
    idem (P : Set (FinPlace E)).conjClosure * neighbourCoeff X X'' P π m =
      neighbourCoeff X X'' P π m := by
  rw [idem_conjClosure_eq_add_star hπ.isConjDisjoint]
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;>
    grind [idem_mul_self (P : Set (FinPlace E)), star_idem_mul_self (P : Set (FinPlace E)),
      idem_mul_star hπ.isConjDisjoint]

/-- Suppose that the places above the prime `N` are `P` and its conjugate, that `N = π π̄` with `π`
a uniformiser on `P` and a unit elsewhere, and that `κ` are factors `1` or `δ` for an adele `δ` of
norm one that is `1` above `N`, with the denominators bounded by `β` and `β̄` (`IsScalingAtM`). Let
`x` be column `m` of `γ = neighbourMatrix X X'' P π = 1 + A ρ ρ*` and `c` its coefficient
`neighbourCoeff`. Then `δ c = c`; `x` is integral except at `e` and `e''`; all of `π̄ x` is
integral; and `c - π⁻¹ x_e` and `η̄ c - π⁻¹ x_e''` are integral, with `η = normNegOne` of norm `-1`.
These are the conditions `IsNeighbourVector`. -/
lemma isNeighbourVector_col_neighbourMatrix [DecidableEq X] [DecidableEq X'']
    [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (m : PairIndex X X'') :
    IsNeighbourVector π δ (neighbourCoeff X X'' P π m) ((neighbourMatrix X X'' P π).col m) := by
  have h_one (i : PairIndex X X'') : (if i = m then 1 else 0) ∈ Ô E := by
    split_ifs <;> simp [one_mem, zero_mem]
  have hϖ_mem : -(idem P + (1 - idem P) * (↑π⁻¹ : 𝔸f E)) ∈ Ô E :=
    neg_mem (add_mem (idem_mem_Ô _) hπ.one_sub_idem_mul_inv_mem)
  have h_entry (i : PairIndex X X'') : (neighbourMatrix X X'' P π).col m i =
      (if i = m then 1 else 0) +
        neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) :=
    neighbourMatrix_apply i m
  refine
    { mul_coeff := mul_neighbourCoeff hP hκ m
      mem_of_ne := fun i hi_source hi_target ↦ ?_
      star_mul_mem := fun i ↦ ?_
      sub_source_mem := ?_
      sub_target_mem := ?_ }
  · have h_axis : neighbourAxis X X'' P i = 0 := by
      rcases i with (i | i) | (i | i) <;> simp_all [neighbourAxis]
    simpa [neighbourMatrix_apply, h_axis] using h_one i
  · rw [h_entry, mul_add, ← mul_assoc]
    exact add_mem (mul_mem hπ.star_mem_integralAdeles (h_one i))
      (mul_mem (star_mul_neighbourScale_mem hπ)
      (mul_mem (neighbourAxis_mem i) (star_mem_Ô (neighbourAxis_mem m))))
  · rw [Matrix.col_apply, neighbourCoeff_sub_lastSource hπ]
    exact mul_mem hϖ_mem (h_one _)
  · rw [Matrix.col_apply, star_normNegOne_mul_neighbourCoeff_sub_lastTarget hπ]
    exact mul_mem hϖ_mem (h_one _)

end Entries

/-- The inner product of `ρ = e + η̄ j̄ e''` with a vector `x` is the sum of the entry at `e` and
`η j` times the entry at `e''`, where `j` is the idempotent of `P` and `η` the unit of norm `-1`. -/
lemma star_neighbourAxis_dotProduct (x : PairIndex X X'' → 𝔸f E) :
    star (neighbourAxis X X'' P) ⬝ᵥ x =
      x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget := by
  simp [neighbourAxis, dotProduct, Fintype.sum_sum_type]

/-- The vector `ρ = neighbourAxis X X'' P` satisfies `star ρ ⬝ᵥ ρ = 1` when `π` is a split
squarefree idele for `N` at `P` (`hπ`), so that `P` is disjoint from its conjugate. -/
lemma star_neighbourAxis_dotProduct_self (hπ : IsSplitSquarefree P (N : E) π) :
    star (neighbourAxis X X'' P) ⬝ᵥ neighbourAxis X X'' P = 1 := by
  rw [star_neighbourAxis_dotProduct]
  simp only [neighbourAxis, Sum.elim_inl, Sum.elim_inr, star_mul']
  -- The product at `e''` has the factor `j j̄ = 0`.
  grind [idem_mul_star hπ.isConjDisjoint]

/-- Multiplication by `γ = neighbourMatrix X X'' P π` adds to a vector `x` the multiple `A ⟨ρ, x⟩ ρ`
of `ρ`. Here `A` is `neighbourScale P π`, `ρ` is `neighbourAxis X X'' P`, and `⟨ρ, x⟩ = x
lastSource + normNegOne * idem P * x lastTarget`. -/
lemma neighbourMatrix_mulVec [DecidableEq X] [DecidableEq X'']
    (x : PairIndex X X'' → 𝔸f E) (i : PairIndex X X'') :
    (neighbourMatrix X X'' P π *ᵥ x) i = x i + neighbourScale P π *
      (x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget) *
        neighbourAxis X X'' P i := by
  simp [neighbourMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, star_neighbourAxis_dotProduct,
    mul_comm, mul_left_comm]

variable (X X'') in
/-- The matrix `γ` (`neighbourMatrix`) as a finite point of the unitary group, for a split
squarefree idele `π` for `N` at `P`. -/
def neighbourUnitary [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (neighbourMatrix X X'' P π) <| by
    rw [mul_one]
    exact conjTranspose_mul_one_add_smul_vecMulVec (star_neighbourAxis_dotProduct_self hπ)
      (star_one_add_neighbourScale_mul hπ)

/-- The matrix of `neighbourUnitary` is `γ`. -/
lemma coe_neighbourUnitary [DecidableEq X] [DecidableEq X''] (hπ : IsSplitSquarefree P (N : E) π) :
    (neighbourUnitary X X'' hπ : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E)) =
      neighbourMatrix X X'' P π :=
  rfl

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places of `P`:
`idem P * κ i = idem P`. -/
lemma IsScalingAtM.idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : idem P * κ i = idem P := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.idem_mul hP]

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places conjugate to `P`:
`star (idem P) * κ i = star (idem P)`. -/
lemma IsScalingAtM.star_idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : star (idem P) * κ i = star (idem P) := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.star_idem_mul hP]

variable [DecidableEq X] [DecidableEq X'']

/-- At a level prime `N` split as `P` and its conjugate, the matrix `γ` commutes with the diagonal
matrix of the scaling factors `κ`: it differs from `1` only above `N`, where all of these factors
are `1`. -/
lemma commute_neighbourMatrix_diagonal [Fact N.Prime] (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ) : Commute (neighbourMatrix X X'' P π) (diagonal κ) := by
  have h_scale (i : PairIndex X X'') : neighbourScale P π * κ i = neighbourScale P π := by
    grind [neighbourScale, hκ.idem_mul_apply hP i, hκ.star_idem_mul_apply hP i]
  ext i m : 1
  rw [mul_diagonal, diagonal_mul]
  simp only [neighbourMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  grind [h_scale i, h_scale m]

/-- The diagonal matrix of the factors `κ`, each of which has norm one, as a finite point of the
unitary group. -/
def scalingUnitary (hκ : IsScalingAtM N β δ κ) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (diagonal κ) <| by simp [mul_comm (star _), hκ.apply_mul_star_eq_one]

section Vanishing

omit [WeilData E]

/-- The vectors that vanish at the places of `P` and at their conjugates. For a split level `N`
these are the places above `N`. -/
def vanishingAbove (ι : Type) (P : Finset (FinPlace E)) : AddSubgroup (ι → 𝔸f E) :=
  ((idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • AddMonoidHom.id (ι → 𝔸f E)).ker

lemma mem_vanishingAbove {ι : Type} {x : ι → 𝔸f E} :
    x ∈ vanishingAbove ι P ↔ (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x = 0 :=
  .rfl

lemma mulVec_mem_vanishingAbove {ι ι' : Type} {x : ι → 𝔸f E} [Fintype ι] (M : Matrix ι' ι (𝔸f E))
    (hx : x ∈ vanishingAbove ι P) : M *ᵥ x ∈ vanishingAbove ι' P := by
  rw [mem_vanishingAbove, ← mulVec_smul, mem_vanishingAbove.1 hx, mulVec_zero]

/-- The part of a vector off `P` and its conjugate vanishes at these places. -/
lemma sub_idem_smul_mem_vanishingAbove {ι : Type} (x : ι → 𝔸f E) :
    x - (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • x ∈ vanishingAbove ι P := by
  rw [mem_vanishingAbove, smul_sub, smul_smul, idem_mul_self, sub_self]

end Vanishing

section Lattices

variable (X')
/-- The homomorphism `g ↦ g ⊗ 1`. Its values act on matrices with columns indexed by `X'` by left
multiplication with `g`. -/
def kroneckerOne (ι : Type) [Fintype ι] [DecidableEq ι] : Gf E ι →* Gf E (ι × X') :=
  (U.kroneckerHom (S := (1 : Matrix X' X' (𝔸f E))) (one_mul 1) (by simp)).comp
    (MonoidHom.inr (U (1 : Matrix X' X' (𝔸f E))) (Gf E ι))

/-- The unitary `(γ κ) ⊗ 1`. It carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to the lattice
that is the neighbour above `N` and has its rows scaled by `κ` elsewhere. -/
def latticeUnitary (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Gf E (PairIndex X X'' × X') :=
  kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ * scalingUnitary hκ)

/-- The image of the standard lattice under `latticeUnitary`. For a pair of edges it is the lattice
`zeroTermLattice` of their splitting, by `DoubleLiftData.zeroTermLattice_splitting_eq`. -/
def neighbourLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  (stdLattice E (PairIndex X X'' × X')).map
    (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸f E) (latticeUnitary X' hπ hκ))

/-- The elements of the lattice that vanish above `N`. -/
def awayLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  neighbourLattice X' hπ hκ ⊓ vanishingAbove (PairIndex X X'' × X') P

/-- The classes of `awayLattice` modulo its integral points. Only the rows scaled by `δ` can fail
to be integral. -/
abbrev AwayLatticeQuotient (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Type :=
  awayLattice X' hπ hκ ⧸ (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ)

end Lattices

omit [WeilData E] in
/-- The matrix of `g ⊗ 1` is the Kronecker product of that of `g` with the identity. -/
lemma coe_kroneckerOne {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) :
    (kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) =
      (g : Matrix ι ι (𝔸f E)) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  simp [kroneckerOne]

omit [WeilData E] in
/-- The action of `g ⊗ 1` on a matrix `x` multiplies each column of `x` by `g`. -/
lemma kroneckerOne_smul {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gf E ι) (x : ι × X' → 𝔸f E)
    (i : ι × X') :
    (kroneckerOne X' ι g • x) i = ((g : Matrix ι ι (𝔸f E)) *ᵥ fun l : ι ↦ x (l, i.2)) i.1 := by
  change ((kroneckerOne X' ι g : Matrix (ι × X') (ι × X') (𝔸f E)) *ᵥ x) i = _
  simp [coe_kroneckerOne, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

omit [WeilData E] in
/-- The conjugate of `residueOverN y` (the adele `y w / N` at `w ∈ P`, `0` elsewhere) is unchanged
by multiplication with the conjugate of `idem P`, so it is supported at the places conjugate to
`P`. -/
lemma star_idem_mul_star_residueOverN [Fact N.Prime] (y : P → ZMod N) :
    star (idem P) * star (residueOverN y) = star (residueOverN y) := by
  rw [← star_mul', idem_mul_residueOverN]

omit [Fintype X'] [DecidableEq X'] in
/-- Let `π` be split squarefree for `N` at `P`, `j = idem P` the adele `1` at `P` and `0` elsewhere
and `η = normNegOne` of norm `-1`. The matrix `x` has rows indexed by `PairIndex X X''`, with last
indices `e = lastSource` and `e'' = lastTarget`, and columns by `X'`. Let
`γ = neighbourMatrix X X'' P π`, let `ρ = neighbourAxis X X'' P = e + η̄ j̄ e''` and, for residues
`y` modulo `N` at the places of `P`, let `n y = neighbourTranslation X X'' y` be the matrix with row
`η ȳ / N` at `e`, row `-ȳ / N` at `e''` and zero elsewhere. After multiplication by `j̄`, each
column of `γ x + n y` is that of `x` plus `ρ` times `j̄ (π̄⁻¹ x_e + η ȳ / N) - j̄ x_e`. -/
lemma star_idem_mul_neighbour_add_translation (hπ : IsSplitSquarefree P (N : E) π)
    (x : PairIndex X X'' × X' → 𝔸f E) (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    star (idem P) * ((neighbourMatrix X X'' P π *ᵥ fun l : PairIndex X X'' ↦ x (l, i.2)) i.1 +
        neighbourTranslation X X'' y i) =
      star (idem P) * x i + neighbourAxis X X'' P i.1 *
        (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * x (lastSource, i.2) +
          (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2))) -
            star (idem P) * x (lastSource, i.2)) := by
  obtain ⟨b, a⟩ := i
  simp only [neighbourMatrix_mulVec, neighbourTranslation, neighbourScale]
  have h_star_sq : star (idem P) * star (idem P) = (star (idem P) : 𝔸f E) :=
    star_idem_mul_self _
  have h_disjoint : idem P * star (idem P) = (0 : 𝔸f E) := idem_mul_star hπ.isConjDisjoint
  have h_norm : star (normNegOne (E := E) : 𝔸f E) * (normNegOne (E := E) : 𝔸f E) = -1 :=
    star_normNegOne_mul_self
  rcases b with (b | b) | (b | b)
  -- The four kinds of row index differ only in the entries of `ρ` and of `n y`.
  all_goals
    simp only [neighbourAxis, star_mul', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    grind

/-- Let the prime `N` be split as `P` and its conjugate, let `π` be split squarefree for `N` at `P`,
let `η = normNegOne` have norm `-1` and, for residues `y` modulo `N` at the places of `P`, let
`residueOverN y` be the adele `y / N` at `P` and `0` elsewhere. Multiplication by the conjugate of
`idem P` keeps only the places conjugate to `P`. If `t` is integral there, then `π̄⁻¹ t + η ȳ / N`
is integral there for exactly one family of residues `y`, and otherwise for none. -/
lemma exists_class_star_idem_mul_mem_iff [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (t : 𝔸f E) :
    ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN y)) ∈ Ô E ↔
      star (idem P) * t ∈ Ô E ∧ y₀ = y := by
  set η : 𝔸f E := ↑(normNegOne (E := E))
  have hη_norm : star η * η = -1 := star_normNegOne_mul_self
  have hη_mem : η ∈ Ô E := normNegOne_mem
  -- The map `w ↦ η w̄` preserves integrality in both directions.
  have h_twist (w : 𝔸f E) : η * star w ∈ Ô E ↔ w ∈ Ô E := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem hη_mem (star_mem_Ô h)⟩
    have h_inv : η * star (η * star w) = -w := by grind [star_mul', star_star]
    simpa only [h_inv, neg_mem_iff] using mul_mem hη_mem (star_mem_Ô h)
  -- It turns the left side into `z - y / N` at `P`.
  set z : 𝔸f E := η * ↑π⁻¹ * star t with hz
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      idem P * (z - residueOverN y) ∈ Ô E ↔ idem P * ((N : 𝔸f E) * z) ∈ Ô E ∧ y₀ = y :=
    hP.exists_sub_residueOverN_mem_iff z
  refine ⟨y₀, fun y ↦ ?_⟩
  have h_sub : η * star (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t + η * star (residueOverN y))) =
      idem P * (z - residueOverN y) := by
    simp only [hz, star_mul', star_add, star_star]
    grind
  -- `N z = η π̄ t̄`, and `π̄` is a unit at `P`.
  have h_mul : idem P * ((N : 𝔸f E) * z) = star (π : 𝔸f E) * (η * star (star (idem P) * t)) := by
    simp only [hz, hπ.natCast_eq_mul_star, star_mul', star_star]
    grind [π.mul_inv]
  have h_div : η * star (star (idem P) * t) =
      star ((1 - idem P) * (↑π⁻¹ : 𝔸f E)) * (idem P * ((N : 𝔸f E) * z)) := by
    simp only [h_mul, star_sub, star_one, star_mul', star_star]
    grind [idem_mul_star hπ.isConjDisjoint, star_mul_star_inv π]
  rw [← h_twist, h_sub, hy₀, ← h_twist (star (idem (P : Set (FinPlace E))) * t)]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_div]
    exact mul_mem (star_mem_Ô hπ.one_sub_idem_mul_inv_mem) h
  · rw [h_mul]
    exact mul_mem hπ.star_mem_integralAdeles h

/-- Let the prime `N` be split as `P` and its conjugate and `π` split squarefree for `N` at `P`.
`kroneckerOne` lets the unitary `γ` act on each column. Let `η = normNegOne` have norm `-1`. For
residues `y` modulo `N` at `P`, `n y = neighbourTranslation X X'' y` has row `η ȳ / N` at `e`, row
`-ȳ / N` at `e''` and zero elsewhere. At the places conjugate to `P`, `γ x + n y` is integral for
exactly one `y` if `x` is integral there, and for none otherwise. -/
lemma exists_add_neighbourTranslation_mem_iff [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (x : PairIndex X X'' × X' → 𝔸f E) :
    ∃ y₀ : X' → P → ZMod N, ∀ y : X' → P → ZMod N,
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • x +
          neighbourTranslation X X'' y ∈ integralBox (PairIndex X X'' × X')
          (star ⁻¹' (P : Set (FinPlace E))) ↔
        x ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) ∧ y₀ = y := by
  -- In column `a`, take the residues attached to the entry of `x` at `lastSource`.
  choose y₀ hy₀ using fun a : X' ↦ exists_class_star_idem_mul_mem_iff hP hπ (x (lastSource, a))
  refine ⟨y₀, fun y ↦ ?_⟩
  simp only [mem_integralBox, ← star_idem, Pi.add_apply, kroneckerOne_smul,
    coe_neighbourUnitary, star_idem_mul_neighbour_add_translation hπ]
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ i ↦ ?_⟩
  · -- The row at `lastSource` decides the residues; then, times `j̄`, all entries differ from those
    -- of `x` by integral adeles.
    have h_row (a : X') : star (idem P) * (star (↑π⁻¹ : 𝔸f E) * x (lastSource, a) +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y a))) ∈ Ô E := by
      simpa [neighbourAxis] using h (lastSource, a)
    have h_residues (a : X') : star (idem P) * x (lastSource, a) ∈ Ô E ∧ y₀ a = y a :=
      (hy₀ a (y a)).1 (h_row a)
    refine ⟨fun i ↦ ?_, funext fun a ↦ (h_residues a).2⟩
    exact (add_mem_cancel_right
      (mul_mem (neighbourAxis_mem i.1) (sub_mem (h_row i.2) (h_residues i.2).1))).1 (h i)
  · exact add_mem (hx i) (mul_mem (neighbourAxis_mem i.1)
      (sub_mem ((hy₀ i.2 (y i.2)).2 ⟨hx (lastSource, i.2), congrFun hy i.2⟩)
        (hx (lastSource, i.2))))

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- The translation `n y = neighbourTranslation X X'' y` is supported at the places conjugate to
`P`: multiplication by `star (idem P)`, the idempotent `j̄` of these places, fixes it. -/
lemma star_idem_smul_neighbourTranslation [Fact N.Prime] (y : X' → P → ZMod N) :
    star (idem P : 𝔸f E) • neighbourTranslation X X'' y = neighbourTranslation X X'' y := by
  ext1 ⟨i, a⟩
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourTranslation, mul_left_comm _ (normNegOne (E := E) : 𝔸f E),
      star_idem_mul_star_residueOverN (y a)]

omit [WeilData E] in
/-- The element `scalingUnitary hκ ⊗ 1`, where `scalingUnitary hκ` is the diagonal matrix of the
factors `κ`, multiplies row `i.1` of a matrix `x` by `κ i.1`. -/
lemma kroneckerOne_scalingUnitary_smul (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) (i : PairIndex X X'' × X') :
    (kroneckerOne X' (PairIndex X X'') (scalingUnitary hκ) • x) i = κ i.1 * x i := by
  rw [kroneckerOne_smul]
  exact mulVec_diagonal κ _ i.1

/-- At a level prime `N` split as `P` and its conjugate, the matrix of `latticeUnitary` is
`(diagonal κ * γ) ⊗ 1`, where `γ = neighbourMatrix X X'' P π`. -/
lemma coe_latticeUnitary [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    (latticeUnitary X' hπ hκ : Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') (𝔸f E)) =
      (diagonal κ * neighbourMatrix X X'' P π) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  rw [latticeUnitary, coe_kroneckerOne, ← (commute_neighbourMatrix_diagonal hP hκ).eq]
  rfl

/-- Acting by `latticeUnitary` means scaling the rows by `κ`, then acting by `γ ⊗ 1`. -/
lemma latticeUnitary_smul (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) :
    latticeUnitary X' hπ hκ • x =
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) •
        fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  rw [latticeUnitary, map_mul, mul_smul, funext (kroneckerOne_scalingUnitary_smul hκ x)]

instance (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype (AwayLatticeQuotient X' hπ hκ) := by
  -- The integral points have finite index in the whole lattice.
  refine AddSubgroup.fintypeOfIndexNeZero fun h_zero ↦ ?_
  exact relIndex_map_stdLattice_ne_zero (latticeUnitary X' hπ hκ)
    (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left h_zero)

end Unitary

section AwayFromN

/-- Let `π` be split squarefree for `N` at `P`, and let `κ` be row factors that are `1` or a fixed
adele `δ` of norm one (`IsScalingAtM`). The unitary `latticeUnitary` is `(γ κ) ⊗ 1` for
`γ = neighbourMatrix X X'' P π`. On a matrix `x` that vanishes at `P` and its conjugate, where `γ`
acts trivially, it multiplies row `b` by `κ b`. -/
lemma latticeUnitary_smul_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    latticeUnitary X' hπ hκ • x = fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  have h_zero (i : PairIndex X X'' × X') : (idem P + star (idem P)) * x i = 0 := by
    simpa [← idem_conjClosure_eq_add_star hπ.isConjDisjoint] using
      congrFun (mem_vanishingAbove.1 hx) i
  have h_scale (i : PairIndex X X'' × X') : neighbourScale P π * x i = 0 := by
    grind [neighbourScale, h_zero i, idem_mul_self (P : Set (FinPlace E)),
      star_idem_mul_self (P : Set (FinPlace E)), idem_mul_star hπ.isConjDisjoint]
  ext1 i
  simp only [latticeUnitary_smul, kroneckerOne_smul, coe_neighbourUnitary, neighbourMatrix_mulVec]
  grind [h_scale (lastSource, i.2), h_scale (lastTarget, i.2)]

/-- Let `π` be split squarefree for `N` at `P`. Let `κ` be row factors that are `1` or a fixed adele
`δ` of norm one, with denominators bounded by `β` and `β̄` (`IsScalingAtM`). Off `P` and its
conjugate, `neighbourLattice` is the standard lattice with its rows scaled by `κ`: a matrix `x` that
vanishes at `P` and its conjugate lies in it if and only if `κ⁻¹ x = κ̄ x` has integral entries. -/
lemma mem_neighbourLattice_iff_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    x ∈ neighbourLattice X' hπ hκ ↔ ∀ i : PairIndex X X'' × X', star (κ i.1) * x i ∈ Ô E := by
  -- The matrix `x` is the image of `κ̄ x`.
  have h_vanish : (fun i ↦ star (κ i.1) * x i) ∈ vanishingAbove (PairIndex X X'' × X') P :=
    funext fun i ↦ (mul_left_comm _ _ _).trans (mul_eq_zero_of_right _ (congrFun hx i))
  have h_image : latticeUnitary X' hπ hκ • (fun i ↦ star (κ i.1) * x i) = x := by
    simp only [latticeUnitary_smul_of_mem_vanishingAbove hπ hκ h_vanish, ← mul_assoc,
      hκ.apply_mul_star_eq_one, one_mul]
  refine ⟨fun ⟨x₀, hx₀, h_eq⟩ i ↦ ?_, fun h ↦ ⟨_, h, h_image⟩⟩
  obtain rfl : x₀ = fun i ↦ star (κ i.1) * x i :=
    MulAction.injective (latticeUnitary X' hπ hκ) (h_eq.trans h_image.symm)
  exact hx₀ i

/-- Let `π` be split squarefree for `N` at `P`, and let `κ` be row factors of norm one with
denominator at most `β` in the first block and `β̄` in the second (`IsScalingAtM`). An element of
`awayLattice`, the part of `neighbourLattice` that vanishes at `P` and its conjugate, is `κ` times
an integral matrix. So its rows, times `β` in the first block and `β̄` in the second, are integral
at every place, in particular at those not dividing `n`, as `weightedTranslations n` asks. -/
lemma awayLattice_le_weightedTranslations {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) (n : ℕ) :
    awayLattice X' hπ hκ ≤
      weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1 := by
  rintro x ⟨hx, hx_zero⟩ i w -
  have h_eq : selfOrConj β i.1 * x i = selfOrConj β i.1 * κ i.1 * (star (κ i.1) * x i) := by
    linear_combination -(selfOrConj β i.1 * x i) * hκ.apply_mul_star_eq_one i.1
  rw [h_eq]
  exact mem_Ô.1 (mul_mem (hκ.selfOrConj_mul_mem i.1)
    ((mem_neighbourLattice_iff_of_mem_vanishingAbove hπ hκ hx_zero).1 hx i)) w

/-- Let `π` be split squarefree for `N` at `P` (`IsSplitSquarefree`): `N = π π̄`, `π` is a
uniformiser on `P` and a unit elsewhere, and `P` does not meet its conjugate. Let `κ` be row factors
that are `1` or a fixed adele `δ`, with denominator at most `β̄` (`IsScalingAtM`). The matrices have
rows indexed by `PairIndex X X''`, the basis indices of a sum of two definite spaces, and columns
indexed by `X'`. The group `awayLattice` consists of the matrices in `neighbourLattice` that vanish
at `P` and its conjugate. `AwayLatticeQuotient` is its quotient by the matrices all of whose entries
lie in the integral adeles `Ô E`. The order of this quotient divides the number of such matrices
with entries in `Ô E ⧸ (β)`. -/
lemma card_awayLatticeQuotient_dvd {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Fintype.card (AwayLatticeQuotient X' hπ hκ) ∣
      Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β}) := by
  -- Reduce the conjugate of `κ̄ x` modulo `β`. If it is `0`, then `x` is `β̄ κ` times an integral
  -- matrix, hence integral.
  have h_int (x : awayLattice X' hπ hκ) (i : PairIndex X X'' × X') :
      star (κ i.1) * x.val i ∈ Ô E :=
    (mem_neighbourLattice_iff_of_mem_vanishingAbove hπ hκ x.property.2).1 x.property.1 i
  let reduction : awayLattice X' hπ hκ →+ PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β} :=
    AddMonoidHom.mk' (fun x i ↦ Ideal.Quotient.mk _ (star ⟨_, h_int x i⟩)) fun x y ↦ by
      ext i
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (by simp [mul_add]))
  have h_ker : reduction.ker ≤
      (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ) := by
    intro x hx i
    obtain ⟨z, hz⟩ : ∃ z : Ô E, star ⟨_, h_int x i⟩ = β * z :=
      (Ideal.Quotient.eq_zero_iff_dvd β _).1 (congrFun hx i)
    have hz_coe : star (star (κ i.1) * x.val i) = (β : 𝔸f E) * z := congrArg Subtype.val hz
    have hx_eq : x.val i = star (β : 𝔸f E) * κ i.1 * star (z : 𝔸f E) := by
      rw [mul_comm _ (κ i.1), mul_assoc, ← star_mul', ← hz_coe, star_star, ← mul_assoc,
        hκ.apply_mul_star_eq_one, one_mul]
    change x.val i ∈ Ô E
    rw [hx_eq]
    exact mul_mem (hκ.star_mul_mem i.1) (star_mem_Ô z.property)
  rw [← Nat.card_eq_fintype_card]
  exact (AddSubgroup.dvd_index_map _ h_ker).trans (AddSubgroup.index_dvd_card _)

end AwayFromN

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` or `δ`, where `δ` is `1` above `N`
(`IsScalingAtM`). Then every translation `n y` attached to residues `y` modulo `N` at `P` lies in
`neighbourLattice`, the image of the standard lattice under `(γ κ) ⊗ 1` for
`γ = neighbourMatrix X X'' P π`. -/
lemma neighbourTranslation_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (y : X' → P → ZMod N) : neighbourTranslation X X'' y ∈ neighbourLattice X' hπ hκ := by
  -- Write `-n y = γ x`. Then `γ x + n y = 0` is integral, so `x` is integral at the places
  -- conjugate to `P`, and `n y` is the image of the part of `-x` at these places.
  set γ : Gf E (PairIndex X X'' × X') :=
    kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ)
  obtain ⟨x, hx⟩ : ∃ x : PairIndex X X'' × X' → 𝔸f E, γ • x = -neighbourTranslation X X'' y :=
    MulAction.surjective γ (-neighbourTranslation X X'' y)
  obtain ⟨y₀, hy₀⟩ := exists_add_neighbourTranslation_mem_iff hP hπ x
  have hx_box : x ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) :=
    ((hy₀ y).1 (by simp [γ, hx])).1
  have h_scaled : (fun i ↦ κ i.1 * (-(star (idem P) * x i))) = -(star (idem P : 𝔸f E) • x) :=
    funext fun i ↦ by simp [mul_left_comm (κ i.1), ← mul_assoc, hκ.star_idem_mul_apply hP i.1]
  refine ⟨fun i ↦ -(star (idem P) * x i), fun i ↦ neg_mem ?_, ?_⟩
  · rw [star_idem]
    exact mem_integralBox.1 hx_box i
  · -- `γ` is linear, so it commutes with multiplication by the idempotent.
    have h_comm : γ • star (idem P : 𝔸f E) • x = star (idem P : 𝔸f E) • γ • x :=
      mulVec_smul ..
    rw [DistribSMul.toAddMonoidHom_apply, latticeUnitary_smul, h_scaled, smul_neg, h_comm, hx,
      smul_neg, neg_neg, star_idem_smul_neighbourTranslation]

/-- Let `N = π π̄` with `π` a uniformiser on `P` and a unit elsewhere, and let `P` be disjoint from
its conjugate (`IsSplitSquarefree`). An adele is integral at `P` if its product with `idem P`,
which is `1` at `P` and `0` elsewhere, is integral. The matrices have rows indexed by
`PairIndex X X''`, with last indices `e` and `e''`, and columns by `X'`; `kroneckerOne` lets the
unitary `γ` (`neighbourUnitary`, with matrix `neighbourMatrix X X'' P π`) act on each column, and
`n y = neighbourTranslation X X'' y` has row `η ȳ / N` at `e` and `-ȳ / N` at `e''`, both
supported at the places conjugate to `P`. If `z` is integral at `P`, then so is `γ z + n y`: at
`P`, `γ` is integral and `n y` is `0`. -/
lemma idem_mul_neighbour_add_translation_mem {π : (𝔸f E)ˣ} [DecidableEq X] [DecidableEq X'']
    [Fact N.Prime] (hπ : IsSplitSquarefree P (N : E) π)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : ∀ i : PairIndex X X'' × X', idem P * z i ∈ Ô E)
    (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    idem P * (kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • z +
      neighbourTranslation X X'' y) i ∈ Ô E := by
  have h_translation : idem P * neighbourTranslation X X'' y i = 0 := by
    simpa [← mul_assoc, idem_mul_star hπ.isConjDisjoint] using
      congrArg (idem P * ·) (congrFun (star_idem_smul_neighbourTranslation y) i).symm
  set c : 𝔸f E := idem P * z (lastSource, i.2) +
    (normNegOne (E := E) : 𝔸f E) * (idem P * z (lastTarget, i.2)) with hc
  have h_entry : idem P * (neighbourMatrix X X'' P π *ᵥ fun l ↦ z (l, i.2)) i.1 =
      idem P * z i + ((π : 𝔸f E) - 1) * c * neighbourAxis X X'' P i.1 := by
    rw [neighbourMatrix_mulVec, neighbourScale, hc]
    grind [idem_mul_self (P : Set (FinPlace E)), idem_mul_star hπ.isConjDisjoint]
  rw [Pi.add_apply, mul_add, h_translation, add_zero, kroneckerOne_smul, coe_neighbourUnitary,
    h_entry]
  exact add_mem (hz i) (mul_mem (mul_mem (sub_mem hπ.mem_integralAdeles (one_mem _))
    (add_mem (hz _) (mul_mem normNegOne_mem (hz _)))) (neighbourAxis_mem i.1))

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` above `N` (`IsScalingAtM`). Above
`N` the translations `n y` represent `neighbourLattice` modulo its integral points: for each element
`x` there is exactly one family `y` of residues modulo `N` at `P` such that `x + n y` is integral at
`P` and its conjugate, the places above `N`. -/
lemma existsUnique_add_neighbourTranslation_mem {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ neighbourLattice X' hπ hκ) :
    ∃! y : X' → P → ZMod N, x + neighbourTranslation X X'' y ∈
      integralBox (PairIndex X X'' × X') (P : Set (FinPlace E)).conjClosure := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  set z : PairIndex X X'' × X' → 𝔸f E := fun i ↦ κ i.1 * x₀ i with hz
  -- Above `N` the factors `κ` are `1`, so `z = κ x₀` is integral there.
  have hz_idem (i : PairIndex X X'' × X') : idem P * z i ∈ Ô E := by
    simpa only [hz, ← mul_assoc, hκ.idem_mul_apply hP] using mul_mem (idem_mem_Ô _) (hx₀ i)
  have hz_box : z ∈ integralBox (PairIndex X X'' × X') (star ⁻¹' (P : Set (FinPlace E))) := by
    simpa only [mem_integralBox, hz, ← star_idem, ← mul_assoc, hκ.star_idem_mul_apply hP] using
      fun i ↦ mul_mem (star_mem_Ô (idem_mem_Ô _)) (hx₀ i)
  -- At the places conjugate to `P`, the sum `γ z + n y` is integral for exactly one family `y₀`.
  obtain ⟨y₀, hy₀⟩ := exists_add_neighbourTranslation_mem_iff hP hπ z
  have h_iff (y : X' → P → ZMod N) :
      latticeUnitary X' hπ hκ • x₀ + neighbourTranslation X X'' y ∈
        integralBox (PairIndex X X'' × X') (P : Set (FinPlace E)).conjClosure ↔ y₀ = y := by
    -- At `P` the sum is integral, so only the conjugate places count.
    have h_conj : kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) • z +
        neighbourTranslation X X'' y ∈ integralBox (PairIndex X X'' × X')
          (star ⁻¹' (P : Set (FinPlace E))) ↔ y₀ = y :=
      (hy₀ y).trans (and_iff_right hz_box)
    simp only [← h_conj, latticeUnitary_smul, ← hz, mem_integralBox, add_mul, ← star_idem,
      idem_conjClosure_eq_add_star hπ.isConjDisjoint,
      add_mem_cancel_left (idem_mul_neighbour_add_translation_mem hπ hz_idem y _)]
  exact ⟨y₀, (h_iff y₀).2 rfl, fun y hy ↦ ((h_iff y).1 hy).symm⟩

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X'] in
/-- Under `hπ`, the translations `n y = neighbourTranslation X X'' y` are supported above `N`:
multiplication by the idempotent `idem` of `P` and its conjugate places fixes them. -/
lemma idem_conjClosure_smul_neighbourTranslation {π : (𝔸f E)ˣ} [Fact N.Prime]
    (hπ : IsSplitSquarefree P (N : E) π) (y : X' → P → ZMod N) :
    (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • neighbourTranslation X X'' y =
      neighbourTranslation X X'' y := by
  rw [← star_idem_smul_neighbourTranslation, smul_smul,
    idem_conjClosure_eq_add_star hπ.isConjDisjoint,
    add_mul, idem_mul_star hπ.isConjDisjoint, star_idem_mul_self, zero_add]

/-- The representative `n y + t`, where `n y = neighbourTranslation X X'' y` is attached to residues
`y` at `P` and `t` is the chosen representative of a class in `AwayLatticeQuotient`. -/
def neighbourCosetRep {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}
    [DecidableEq X] [DecidableEq X'']
    {hπ : IsSplitSquarefree P (N : E) π} {hκ : IsScalingAtM N β δ κ}
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) : PairIndex X X'' × X' → 𝔸f E :=
  neighbourTranslation X X'' a.1 + a.2.out.val

/-- Let `N` be prime, `IsSplitLevel P N`, `IsSplitSquarefree P (N : E) π` and
`IsScalingAtM N β δ κ`. Then `neighbourCosetRep a` lies in `neighbourLattice X' hπ hκ`, the image of
the standard lattice under `latticeUnitary`. -/
lemma neighbourCosetRep_mem_neighbourLattice {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ) :
      neighbourCosetRep a ∈ neighbourLattice X' hπ hκ :=
  add_mem (neighbourTranslation_mem_neighbourLattice hP hπ hκ a.1) a.2.out.property.1

/-- Let the prime `N` be split as `P` and its conjugate, let `N = π π̄` with `π` a uniformiser on
`P` and a unit elsewhere, and let `κ` be row factors that are `1` above `N` (`IsScalingAtM`). Then
each `z` in `neighbourLattice` differs by a matrix with integral entries (`stdLattice`) from
`neighbourCosetRep (y, q)` for exactly one pair `(y, q)`. Here `y` is a family of residues modulo
`N` at `P`, `q` is a class of lattice elements vanishing above `N` modulo integral ones, and
`neighbourCosetRep (y, q)` is `neighbourTranslation X X'' y` plus the chosen representative of
`q`. -/
lemma existsUnique_sub_neighbourCosetRep_mem {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X''] [Fact N.Prime]
    (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {z : PairIndex X X'' × X' → 𝔸f E} (hz : z ∈ neighbourLattice X' hπ hκ) :
    ∃! a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
      z - neighbourCosetRep a ∈ stdLattice E (PairIndex X X'' × X') := by
  -- The part of `z` above `N` decides `y`; the part `z'` away from `N` decides the class `q`.
  set e : 𝔸f E := idem (P : Set (FinPlace E)).conjClosure
  have h_above : e • z ∈ neighbourLattice X' hπ hκ := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨e • x, smul_mem_stdLattice (idem_mem_Ô _) hx, mulVec_smul ..⟩
  let z' : awayLattice X' hπ hκ :=
    ⟨z - e • z, AddSubgroup.mem_inf.2 ⟨sub_mem hz h_above, sub_idem_smul_mem_vanishingAbove z⟩⟩
  obtain ⟨y₀, hy₀, hy₀_unique⟩ :
      ∃! y : X' → P → ZMod N, e • (-z + neighbourTranslation X X'' y) ∈ stdLattice E _ :=
    existsUnique_add_neighbourTranslation_mem hP hπ hκ (neg_mem hz)
  have h_iff (y : X' → P → ZMod N) (q : AwayLatticeQuotient X' hπ hκ) :
      z - neighbourCosetRep (y, q) ∈ stdLattice E _ ↔
        e • (-z + neighbourTranslation X X'' y) ∈ stdLattice E _ ∧ q = z' := by
    have h_part : e • (z - neighbourCosetRep (y, q)) =
      -(e • (-z + neighbourTranslation X X'' y)) := by
      rw [neighbourCosetRep, smul_sub, smul_add, mem_vanishingAbove.1 q.out.property.2, smul_add,
        smul_neg]
      abel
    have h_split : z - neighbourCosetRep (y, q) =
        -(e • (-z + neighbourTranslation X X'' y)) + (-q.out.val + (z - e • z)) := by
      rw [neighbourCosetRep, smul_add, smul_neg, idem_conjClosure_smul_neighbourTranslation hπ]
      abel
    have h_class : q = z' ↔ -q.out.val + (z - e • z) ∈ stdLattice E _ := by
      conv_lhs => rw [← q.out_eq', QuotientAddGroup.eq]
      rfl
    rw [h_class]
    refine ⟨fun h ↦ ?_, fun ⟨h_int, h_away⟩ ↦ ?_⟩
    · have h_neg : -(e • (-z + neighbourTranslation X X'' y)) ∈ stdLattice E _ :=
        by simpa only [← h_part] using smul_mem_stdLattice (idem_mem_Ô _) h
      rw [h_split, add_mem_cancel_left h_neg] at h
      exact ⟨neg_mem_iff.1 h_neg, h⟩
    · rw [h_split]
      exact add_mem (neg_mem h_int) h_away
  refine ⟨(y₀, z'), (h_iff _ _).2 ⟨hy₀, rfl⟩, fun ⟨y, q⟩ h ↦ ?_⟩
  obtain ⟨hy, hq⟩ := (h_iff y q).1 h
  exact Prod.ext (hy₀_unique y hy) hq

end

end New.Seesaw

end GrhPort4

-- New.UpperBound.Seesaw.NeighbourVacuum
section GrhPort5

/-!
# The vacuum of the neighbour lattice

The sum of the translates of the vacuum by the representatives of the neighbour lattice is computed
on the two edges of the pair. A representative is `neighbourTranslation X X'' y + t`, for residues
`y` and a vector `t` that vanishes above `N`. The translations by the `neighbourTranslation X X'' y`
add up to `doubleLiftGluing`, and they commute with the translations that vanish above `N`. So a
translate of the sum by such a vector is a sum of roots of unity times vectors `gluedTranslate`,
one for each class of the `t`. The result is
`isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep`.

Notions from other files:
* `PairIndex X X''`: the indices of a basis of `X⁻ ⊕ X''`, where each of the two definite spaces
  has a last basis vector.
* `neighbourTranslation X X'' y`: the matrix attached to residues `y` modulo `N` at the places of
  `P`, with `η ȳ / N` (`η` the unit of norm `-1`) in the row of the last basis vector of `X`,
  `-ȳ / N` in that of `X''`, and zero elsewhere. It is supported at the places conjugate to `P`.
* `vanishingAbove ι P`: the vectors that vanish at the places of `P` and their conjugates (for
  split `N`, the places above `N`).
* `AwayLatticeQuotient`, `neighbourCosetRep`: the classes, modulo the integral ones, of the
  elements of the neighbour lattice that vanish above `N`, and the sum
  `neighbourTranslation X X'' y + t` for a chosen representative `t` of such a class.
* `Z.finHeisenbergOp x`, `Z.vacElem`: the translation by a finite adelic vector `x` and the vacuum
  in the space `𝒮 Z`.
* `IsAdmissibleCombination v A n d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `n` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `arrowTensor`: the map that joins data on `Hom(V, V')` and `Hom(V', V'')` to one datum on
  `Hom(V', V⁻ ⊕ V'')`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open Matrix Space WeilData Exchange Finset Weil Valued Splitting stdLattice DoubleLiftData
  TensorProduct
  PairIndex

section Translations

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} {P : Finset (FinPlace E)}
  {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

variable (E X X' X'') in
/-- The space `Hom (X', (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` of the standard spaces, the target of
`arrowTensor` for a pair of standard edges. -/
abbrev stdPairSpace : Space E (PairIndex X X'' × X') (homSigns 1 (-1 ⊕ᵥ 1)) :=
  (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))

/-- The glued translate attached to a pair of finite adelic matrices `t = (t₁, t₂)`: translate the
vacuum of the edge `Hom(X ⊕ Unit, X')` by `t₁` and that of `Hom(X', X'' ⊕ Unit)` by `t₂`, and apply
`doubleLiftGluing` (the sum over residues modulo `N` at `P`) to the tensor of the two. -/
def gluedTranslate (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E)) :
    ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart :=
  doubleLiftGluing X X' P N X''
    (((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).heisenbergFinPart t.1
        ⟨((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).vacElem, vacElem_mem_finitePart⟩ ⊗ₜ
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).heisenbergFinPart t.2
        ⟨((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).vacElem, vacElem_mem_finitePart⟩)

/-- There is a constant `C` such that, for every `n` prime to `N` and every proposition `p`, the map
`L` sends each translate of the vacuum of `Hom(V', V⁻ ⊕ V'')` by a matrix `y`, whose row `i` times
`d i` is integral away from `n`, to an admissible combination of the vectors
`C • gluedTranslate N P (t₁, t₂)`, where `β̄ t₁`, `β̄ t₂` are integral away from `n`. The
coefficients are integral away from `n` after multiplication by the number of classes of integral
matrices modulo `β`, and if `p` holds their absolute sum is at most `1` under every automorphism
of `ℂ`. -/
def IsAdmissibleEval {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (β : Ô E) (L : 𝒮 (V'.hom (flipSum V V'')) →
      ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
        ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart)
    (d : ι ⊕ ι'' → 𝔸f E) : Prop :=
  ∃ C : ℂ, ∀ (n : ℕ) (p : Prop), N.Coprime n →
    ∀ y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ d i.1,
      IsAdmissibleCombination
        (fun t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E) ↦
          C • gluedTranslate N P t)
        (translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) ×ˢ
          translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E))) n
        (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β})) p 1
        (L ((V'.hom (flipSum V V'')).finHeisenbergOp y (V'.hom (flipSum V V'')).vacElem))

/-! ### Translations above `N` and away from `N` -/

/-- Let `N = π π̄` with no place of `P` conjugate to one in `P` (`hπ`). A vector `x` fixed by
multiplication by the conjugate of `idem P` (the adele with component `1` on `P` and `0` elsewhere)
is supported at the places conjugate to `P`, so `x* x = 0`. Hence `semichar x`, an additive
character of a multiple of `x* x`, is `1`. -/
lemma semichar_eq_one_of_smul_eq (hπ : IsSplitSquarefree P (N : E) π) {ι : Type} [Fintype ι]
    {x : ι → 𝔸f E} (hx : star (idem P : 𝔸f E) • x = x) : semichar x = 1 := by
  apply semichar_eq_one_of_dotProduct_self_eq_zero
  rw [← hx, star_smul, star_star, smul_dotProduct, dotProduct_smul, smul_smul,
    idem_mul_star hπ.isConjDisjoint, zero_smul]

section Commute

variable [Fact N.Prime] {s : PairIndex X X'' × X' → ℤˣ} (Z : Space E (PairIndex X X'' × X') s)
  {x : PairIndex X X'' × X' → 𝔸f E}

omit [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, whose only nonzero rows are
multiples of `ȳ / N` at the two last basis vectors and which is supported at the places conjugate
to `P`, is orthogonal to every matrix `x` that vanishes at the places of `P` and their
conjugates. -/
lemma star_neighbourTranslation_dotProduct_eq_zero (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    star (neighbourTranslation X X'' y) ⬝ᵥ x = 0 := by
  rw [← idem_conjClosure_smul_neighbourTranslation hπ, star_smul, star_idem_conjClosure,
    smul_dotProduct,
    ← dotProduct_smul, mem_vanishingAbove.1 hx, dotProduct_zero]

/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, made from residues `y` modulo
`N`, is supported at the conjugates of these places. So if `x` vanishes at the places of `P` and
their conjugates, the translation of `f ∈ 𝒮 Z` by `neighbourTranslation X X'' y + x` is the
product of the translations by the two summands. -/
lemma finHeisenbergOp_neighbourTranslation_add (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp (neighbourTranslation X X'' y + x) f =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by
  rw [finHeisenbergOp_finHeisenbergOp, star_dotProduct,
    star_neighbourTranslation_dotProduct_eq_zero hπ y hx, star_zero, mul_zero,
    AddChar.map_zero_eq_one, one_smul]

/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, made from residues `y` modulo
`N`, is supported at the conjugates of these places. So the translation of `𝒮 Z` by it commutes
with the translation by any `x` that vanishes at the places of `P` and their conjugates. -/
lemma finHeisenbergOp_comm_neighbourTranslation (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp x (Z.finHeisenbergOp (neighbourTranslation X X'' y) f) =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by
  rw [finHeisenbergOp_comm, star_neighbourTranslation_dotProduct_eq_zero hπ y hx,
    AddChar.map_zero_eq_one, one_smul]

end Commute

omit [WeilData E] [Fintype X] [DecidableEq X] [Fintype X''] [DecidableEq X''] in
/-- If the scaling data `β`, `δ`, `κ` are away from `N` (`hκ`), then `β` is a unit above `N`, hence
so are `β̄` and every denominator `selfOrConj β b` (`β` on the first block, `β̄` on the second). -/
lemma v_selfOrConj_eq_one (hκ : IsScalingAtM N β δ κ) {ι ι' : Type} (b : ι ⊕ ι') {w : FinPlace E}
    (hw : ↑N ∈ w.asIdeal) : v (selfOrConj β b w) = 1 := by
  rw [selfOrConj]
  split_ifs
  exacts [hκ.v_eq_one w hw, (v_star_apply ..).trans (hκ.v_eq_one (star w) (by simpa using hw))]

omit [Fintype X] [DecidableEq X] [Fintype X''] [DecidableEq X''] in
/-- Let `P` contain one place of each conjugate pair above the prime `N`, let `β` be a unit above
`N` and `n` prime to `N`. Let `W` be a hermitian space on the entries of a matrix with two blocks of
rows. If the rows of `y` have denominator at most `β` in the first block and `β̄` in the second
(`selfOrConj β`) away from `n`, the translate of the vacuum of `W` by `y` is a root of unity times
the translate by a matrix `y'` that has the same denominators and vanishes above `N`. -/
lemma exists_finHeisenbergOp_vacElem_eq_of_coprime (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ)
    {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
    [DecidableEq ι''] {s : (ι ⊕ ι'') × ι' → ℤˣ} (W : Space E ((ι ⊕ ι'') × ι') s) {n : ℕ}
    (hn : N.Coprime n) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ y' ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        y' ∈ vanishingAbove ((ι ⊕ ι'') × ι') P ∧
          W.finHeisenbergOp y W.vacElem = ζ • W.finHeisenbergOp y' W.vacElem := by
  -- The part `l` of `y` above `N` is integral; take `y' = y - l`.
  let l : (ι ⊕ ι'') × ι' → 𝔸f E := (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • y
  have hl : l ∈ stdLattice E ((ι ⊕ ι'') × ι') := by
    refine fun i ↦ idem_mul_mem_Ô.2 fun w hw ↦ ?_
    have hN : ↑N ∈ w.asIdeal := by simpa [hP.natCast_mem_iff] using hw
    have h_le : v ((selfOrConj β i.1 * y i) w) ≤ 1 :=
      hy i w (w.isPrime.notMem_of_isCoprime_of_mem hn.cast hN)
    simpa [v_selfOrConj_eq_one hκ i.1 hN] using h_le
  have hl_den : l ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1 := by
    intro i w _
    have h_den : selfOrConj β i.1 ∈ Ô E := ite_mem.2 ⟨fun _ ↦ β.2, fun _ ↦ star_mem_Ô β.2⟩
    exact mem_Ô.1 (mul_mem h_den (hl i)) w
  obtain ⟨ζ, hζ, h_shift⟩ := exists_finHeisenbergOp_add_vacElem W y (neg_mem hl)
  rw [← sub_eq_add_neg] at h_shift
  exact ⟨ζ, hζ, y - l, sub_mem hy hl_den, sub_idem_smul_mem_vanishingAbove y, h_shift⟩

end Translations

/-! ### The two edges of the pair -/

section Edges

variable {E : Type} [Field E] [CMType E] [WeilData E] {ι ι' ι'' : Type} [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}

/-- On a pure tensor `Φ ⊗ Ψ` of data on the two edges, `arrowTensor` is `arrowProduct Φ Ψ`. -/
lemma arrowTensor_tmul (Φ : (V.hom V').finitePart) (Ψ : (V'.hom V'').finitePart) :
    arrowTensor (Φ ⊗ₜ[ℂ] Ψ) = arrowProduct (Φ : 𝒮 (V.hom V')) (Ψ : 𝒮 (V'.hom V'')) :=
  rfl

/-- The translate by `z` of the vacuum of `Hom(V', V⁻ ⊕ V'')` is the square of `semichar` of the
first block of `z` times the image under `arrowTensor` of the tensor of two translates. These are
the vacuum of `Hom(V, V')` translated by `normNegOne` (the unit of norm `-1`) times the adjoint of
the first block of `z`, and the vacuum of `Hom(V', V'')` translated by the second block of `z`. -/
lemma finHeisenbergOp_vacElem_eq_smul_arrowTensor (z : (ι ⊕ ι'') × ι' → 𝔸f E) :
    (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      semichar (fun i : ι' × ι ↦ z (Sum.inl i.2, i.1)) ^ 2 • arrowTensor
        ((V.hom V').heisenbergFinPart
            (fun i : ι' × ι ↦ (normNegOne (E := E) : 𝔸f E) * star (z (Sum.inl i.2, i.1)))
            ⟨(V.hom V').vacElem, vacElem_mem_finitePart⟩ ⊗ₜ[ℂ]
          (V'.hom V'').heisenbergFinPart (fun i : ι'' × ι' ↦ z (Sum.inr i.1, i.2))
            ⟨(V'.hom V'').vacElem, vacElem_mem_finitePart⟩) := by
  rw [arrowTensor_tmul, heisenbergFinPart_apply_coe, heisenbergFinPart_apply_coe,
    ← arrowProduct_vacElem, finHeisenbergOp_arrowProduct]

end Edges

/-! ### The sum over the neighbour lattice -/

section Sum

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} [Fact N.Prime]
  {P : Finset (FinPlace E)} {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

open scoped Classical in
/-- Let `N` be a prime that splits as `N = π π̄`. Let `t` be a tensor of finite data (`finitePart`)
on the two edges `Hom(X ⊕ Unit, X')` and `Hom(X', X'' ⊕ Unit)` of standard spaces. The map
`arrowTensor` joins it to one datum on `stdPairSpace`, the space
`Hom(X', (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))`. There the operator `doubleLiftGluing` (the sum over residues
`y` of the translation of the first datum by the last column `-y / N` and of the second by the last
row `-ȳ / N`) becomes the sum of the translations by `neighbourTranslation X X'' y`, the matrices
whose only nonzero rows are `η ȳ / N` and `-ȳ / N` at the two last basis vectors. -/
lemma arrowTensor_doubleLiftGluing (hπ : IsSplitSquarefree P (N : E) π)
    (t : ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart) :
    arrowTensor (doubleLiftGluing X X' P N X'' t) =
      ∑ y : X' → P → ZMod N,
        (stdPairSpace E X X' X'').finHeisenbergOp (neighbourTranslation X X'' y)
          (arrowTensor t) := by
  induction t with
  | add t t' ht ht' => simp [ht, ht', Finset.sum_add_distrib]
  | tmul Φ Ψ =>
    -- The adjoint, times the unit of norm `-1`, turns the first nonzero row of
    -- `neighbourTranslation y` into the last column `-y / N`; the second nonzero row is the last
    -- row `-ȳ / N`.
    have h_column (y : X' → P → ZMod N) :
        (fun q : X' × (X ⊕ Unit) ↦ (normNegOne (E := E) : 𝔸f E) *
          star (neighbourTranslation X X'' y (Sum.inl q.2, q.1))) = poleColumn X y := by
      ext ⟨a, i | i⟩ : 1 <;> simp [neighbourTranslation, ← mul_assoc, mul_comm _ (star _)]
    have h_row (y : X' → P → ZMod N) :
        (fun q : (X'' ⊕ Unit) × X' ↦ neighbourTranslation X X'' y (Sum.inr q.1, q.2)) =
          poleRow X'' y := by
      ext ⟨i | i, a⟩ : 1 <;> simp [neighbourTranslation]
    have h_phase (y : X' → P → ZMod N) :
        semichar (fun q : X' × (X ⊕ Unit) ↦ neighbourTranslation X X'' y (Sum.inl q.2, q.1)) = 1 :=
      semichar_eq_one_of_smul_eq hπ <|
        funext fun q ↦ congrFun (star_idem_smul_neighbourTranslation y) (Sum.inl q.2, q.1)
    simp only [doubleLiftGluing, LinearMap.sum_apply, map_sum, map_tmul, arrowTensor_tmul,
      finHeisenbergOp_arrowProduct, h_column, h_row, h_phase, one_pow, one_smul,
      heisenbergFinPart_apply_coe]

open scoped Classical in
/-- Let `N` be a prime that splits as `N = π π̄`, where `π` is a uniformiser at the places of `P`
and a unit elsewhere. Let `z` be a matrix on `PairIndex X X''` times `X'` whose rows have
denominator at most `β` in the first block and `β̄` in the second (`selfOrConj β`), away from `n`.
In `stdPairSpace`, the space `Hom(X', (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))`, add up over residues `y` modulo
`N` at `P` the translates, by `neighbourTranslation X X'' y`, of the translate of the vacuum by `z`.
The sum is a root of unity times the image under `arrowTensor` of `gluedTranslate N P (t₁, t₂)`, the
glued tensor of the translates by `t₁`, `t₂` of the vacua of the two edges, for some `t₁`, `t₂` with
`β̄ t₁`, `β̄ t₂` integral away from `n`. -/
lemma exists_sum_finHeisenbergOp_neighbourTranslation_eq (hπ : IsSplitSquarefree P (N : E) π)
    {n : ℕ} {z : PairIndex X X'' × X' → 𝔸f E}
    (hz : z ∈ weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ t₁ ∈ translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)),
        ∃ t₂ ∈ translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E)),
          ∑ y : X' → P → ZMod N, (stdPairSpace E X X' X'').finHeisenbergOp
            (neighbourTranslation X X'' y)
              ((stdPairSpace E X X' X'').finHeisenbergOp z (stdPairSpace E X X' X'').vacElem) =
            ζ • arrowTensor (gluedTranslate N P (t₁, t₂)) := by
  -- `z` splits into `t₁` on the first edge, through the adjoint, and `t₂` on the second.
  let t₁ : X' × (X ⊕ Unit) → 𝔸f E := fun i ↦
    (normNegOne (E := E) : 𝔸f E) * star (z (Sum.inl i.2, i.1))
  have ht₁ : t₁ ∈ translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) :=
    star_mem_weightedTranslations normNegOne_mem hz fun i : X' × (X ⊕ Unit) ↦ (Sum.inl i.2, i.1)
  let t₂ : (X'' ⊕ Unit) × X' → 𝔸f E := fun i ↦ z (Sum.inr i.1, i.2)
  have ht₂ : t₂ ∈ translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E)) := fun i ↦
    hz (Sum.inr i.1, i.2)
  refine ⟨semichar (fun i : X' × (X ⊕ Unit) ↦ z (Sum.inl i.2, i.1)) ^ 2, (isOfFinOrder_ψf _).pow,
    t₁, ht₁, t₂, ht₂, ?_⟩
  simp only [t₁, t₂, finHeisenbergOp_vacElem_eq_smul_arrowTensor, gluedTranslate,
    arrowTensor_doubleLiftGluing hπ, map_smul, smul_sum]

open scoped Classical in
/-- Let `N = π π̄` be a split prime with places `P`. By `hκ`, `β` is a unit above `N` and each row
factor `κ` is `1` or `δ`, with denominator at most `β̄`. The classes
`q : AwayLatticeQuotient X' hπ hκ` are those, modulo integral matrices, of the elements of the
neighbour lattice that vanish above `N`; for residues `y` modulo `N` at `P`,
`neighbourCosetRep (y, q)` is `neighbourTranslation X X'' y` plus a chosen representative of `q`.

Let `x` vanish above `N` and have rows of denominator at most `β` in the first block and `β̄` in the
second, away from `n`. Translate by `x` the sum over `(y, q)` of the translates of the vacuum by
these representatives, and read the result on the two edges `Hom(X ⊕ Unit, X')`,
`Hom(X', X'' ⊕ Unit)`. With `K` the number of classes `q`, it is a finite combination of
`K • gluedTranslate N P (t₁, t₂)`, where `gluedTranslate` glues the translates by `t₁`, `t₂` of the
vacua of the edges and `β̄ t₁`, `β̄ t₂` are integral away from `n`. Its coefficients, times the
number of integral matrices modulo `β`, are integral away from `n`. The proposition `boundHyp` is
arbitrary; if it holds, the absolute sum of the coefficients is at most `1` under every automorphism
of `ℂ`. -/
theorem isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {n : ℕ} (boundHyp : Prop)
    {x : PairIndex X X'' × X' → 𝔸f E}
    (hx : x ∈ weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1)
    (hx_zero : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    IsAdmissibleCombination
      (fun t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E) ↦
        (Fintype.card (AwayLatticeQuotient X' hπ hκ) : ℂ) • gluedTranslate N P t)
      (translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) ×ˢ
        translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E))) n
      (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β})) boundHyp 1
      (arrowTensor.leftInverse ((stdPairSpace E X X' X'').finHeisenbergOp x
        (∑ a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
          (stdPairSpace E X X' X'').finHeisenbergOp (neighbourCosetRep a)
            (stdPairSpace E X X' X'').vacElem))) := by
  let Z := stdPairSpace E X X' X''
  let K : ℕ := Fintype.card (AwayLatticeQuotient X' hπ hκ)
  -- The term of a class `q`: its representative splits off, and `x` passes the shifts.
  let classTerm (q : AwayLatticeQuotient X' hπ hκ) : 𝒮 Z := ∑ y : X' → P → ZMod N,
    Z.finHeisenbergOp (neighbourTranslation X X'' y)
      (Z.finHeisenbergOp x (Z.finHeisenbergOp q.out.val Z.vacElem))
  have h_terms : Z.finHeisenbergOp x (∑ a : (X' → P → ZMod N) × AwayLatticeQuotient X' hπ hκ,
      Z.finHeisenbergOp (neighbourCosetRep a) Z.vacElem) = ∑ q : AwayLatticeQuotient X' hπ hκ,
        classTerm q := by
    rw [map_sum, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun q _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hq_zero : q.out.val ∈ vanishingAbove (PairIndex X X'' × X') P :=
      (AddSubgroup.mem_inf.1 q.out.property).2
    rw [neighbourCosetRep, finHeisenbergOp_neighbourTranslation_add Z hπ y hq_zero,
      finHeisenbergOp_comm_neighbourTranslation Z hπ y hx_zero]
  have h_mean : arrowTensor.leftInverse (∑ q : AwayLatticeQuotient X' hπ hκ, classTerm q) =
      ∑ q : AwayLatticeQuotient X' hπ hκ,
        (1 / K : ℂ) • (K : ℂ) • arrowTensor.leftInverse (classTerm q) := by
    simp [K, smul_smul]
  have h_int : (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β}) : ℂ) * (1 / K) ∈
      integralAway n := by
    simpa [K, div_eq_mul_inv] using
      div_mem_integralAway ((card_awayLatticeQuotient_dvd (X' := X') hπ hκ).mul_right (n ^ 0))
  have h_size (σ : ℂ ≃+* ℂ) : ∑ _q : AwayLatticeQuotient X' hπ hκ, ‖σ (1 / K)‖ ≤ 1 := by
    simp [K]
  rw [h_terms, h_mean]
  refine (IsAdmissibleCombination.of_sum (fun _ _ ↦ h_int)
    fun _ ↦ h_size).of_eq_isOfFinOrder_smul fun q _ ↦ ?_
  -- Translations by `x` and by the representative of `q` compose to the translation by their sum
  -- up to the value `ξ` of the standard additive character `selfDualAddChar`, a root of unity.
  let ξ : ℂ := selfDualAddChar E (star traceOneAdele * star q.out.val ⬝ᵥ x)
  have h_sum_mem : x + q.out.val ∈
      weightedTranslations n fun i : PairIndex X X'' × X' ↦ selfOrConj β i.1 :=
    add_mem hx (awayLattice_le_weightedTranslations hπ hκ n q.out.property)
  obtain ⟨ζ, hζ, t₁, ht₁, t₂, ht₂, h_glue⟩ :=
    exists_sum_finHeisenbergOp_neighbourTranslation_eq hπ h_sum_mem
  have h_term : classTerm q = ξ • ζ • arrowTensor (gluedTranslate N P (t₁, t₂)) := by
    simp only [classTerm, Z, ξ, ← h_glue, smul_sum, Z.finHeisenbergOp_finHeisenbergOp (x := x),
      map_smul]
  refine ⟨ξ * ζ, (isOfFinOrder_ψf _).mul hζ, (t₁, t₂), ⟨ht₁, ht₂⟩, ?_⟩
  rw [h_term, map_smul, map_smul, leftInverse_arrowTensor, ← mul_smul ξ, smul_comm]

end Sum

end

end New.Seesaw

end GrhPort5

-- New.UpperBound.Seesaw.AdmissibleEvaluation
section GrhPort6

/-!
# Finite evaluation of edge pairs takes translates of the vacuum to admissible combinations

This file proves that the finite evaluation of a pair of edges takes translates of the vacuum to
admissible combinations. It first gives a test for membership in the lattice of a graded space whose
string has odd length. For a pair of edges it then builds an integral matrix `latticeLift`, whose
adjoint kills the shift and keeps denominators, and uses it to identify the image `L'` of `L ∩ I^⊥`
in `I^⊥ / I` with the neighbour lattice. Here `L` is the lattice of the vacuum and `I` is the
isotropic subspace of the splitting. It follows that the evaluation of a translate of the vacuum is
`0` or a root of unity times a translate of the zero term of the vacuum, and that this zero term is
a nonzero multiple of the sum of the translates of the vacuum by representatives of `L'`. The two
conditions `LiftsNeighbours` and `MatchesDenominators` are checked for the middle double lift and
for the last double lift.

Notions from other files:
* A `Space` is a hermitian space over `E` with a point, an adelic basis that is orthonormal at the
  finite places; the columns of its finite part `V.xFin` span the lattice of `V`. The space `V⁻` is
  `V` with the form negated, and `flipSum V V''` is `V⁻ ⊕ V''`.
* `Grading V N (X ⊕ Unit) m` presents `V` as the orthonormal vectors `X ⊕ Unit` plus a string of `m`
  basis vectors, in which vector `i` pairs only with vector `m - 1 - i`, to `1`, or to `-N` if it is
  the middle vector; `Grading.SpansLattice` says that the point of `V` spans the lattice of the
  basis `gradedLatticeBasis`, in which, for odd `m`, the last vector of `X ⊕ Unit` is glued to the
  middle vector of the string.
* `DoubleLiftData`, called a pair of edges `Y → Y' → Y''`, is the data of two consecutive lifts
  between graded spaces `V`, `V'`, `V''`. It identifies the part of grade zero of `V⁻ ⊕ V''` with
  `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` plus hyperbolic planes.
* `IsNeighbourVector π δ c x` lists the congruences that glue the last entries of a vector `x`
  indexed by `PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)` to the coefficient `c`.
* `selfOrConj β` is the allowed denominator: `β` on the first block of indices, `β̄` on the second.
* `IsScalingAtM N β δ κ` says that each factor of `κ` is `1` or `δ`, that `δ` has norm one and is
  `1` above `N`, that `β` is a unit above `N`, and that the denominators of `κ` are bounded by `β`
  and `β̄`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

noncomputable section

namespace New.Seesaw

/-! ## Membership in a glued lattice -/

section GluedLattice

open NumberField Matrix Valued

variable {n n₀ : Type} [Fintype n]

/-- Let the grading `Y` present the space `V` as `n₀ ⊕ Unit` plus a string of `m` vectors, and
suppose that the columns of `V.xFin`, the finite point of `V`, span the lattice of
`gradedLatticeBasis` for `a`, `π` and `u`, in which the last vector of `n₀ ⊕ Unit` is glued to the
middle of the string. Let `vec` have the component `x` in `n₀ ⊕ Unit`, the coordinate
`u * (π⁻¹ * x e + c)` at the middle vector of the string, where `e = Sum.inr ()` is the last index,
and `0` at the other vectors of the string. If `c`, `π̄ * x e` and the other entries of `x` are
integral, then `vec` lies in that lattice. -/
lemma inv_xFin_mulVec_mem_of_spansLattice {E : Type} [Field E] [CMType E]
    [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
    {s : n → ℤˣ} {N : E} {m : ℕ} {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {V : Space E n s}
    {Y : Grading V N (n₀ ⊕ Unit) m} (hL : Y.SpansLattice a π u) (hm : Odd m) {x : n₀ ⊕ Unit → 𝔸f E}
    {c : 𝔸f E} (hx_int : ∀ i : n₀, x (Sum.inl i) ∈ Ô E)
    (hx_last : star (π : 𝔸f E) * x (Sum.inr ()) ∈ Ô E)
    (hc : c ∈ Ô E) {vec : n → 𝔸f E}
    (h_gradeZero : ∀ i : n₀ ⊕ Unit, vec (Y.indexEquiv (Sum.inl i)) = x i)
    (h_string : ∀ b : Fin m, vec (Y.indexEquiv (Sum.inr b)) =
      if 2 * b.val + 1 = m then u * (↑π⁻¹ * x (Sum.inr ()) + c) else 0) :
    V.xFin⁻¹.val *ᵥ vec ∈ stdLattice E n := by
  obtain ⟨k, hk, h_point⟩ : ∃ k ∈ intGL n (Ô E),
      V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val := hL
  -- The coordinates of `vec` in `gradedLatticeBasis`: `x` on `n₀`, `π̄ * x e` at the glue vector,
  -- `c` at the middle vector of the string, and `0` elsewhere.
  let y : (n₀ ⊕ Unit) ⊕ Fin m → 𝔸f E :=
    (x ∘ Sum.inl ⊕ᵥ fun _ ↦ star (π : 𝔸f E) * x (Sum.inr ())) ⊕ᵥ
      fun b ↦ if 2 * b.val + 1 = m then c else 0
  have hy_int : y ∘ Y.indexEquiv.symm ∈ stdLattice E n := fun j ↦ by
    obtain ⟨(i | i) | b, rfl⟩ := Y.indexEquiv.surjective j <;>
      simp [y, hx_int, hx_last, hc, ite_mem]
  have h_cancel : star (↑π⁻¹ : 𝔸f E) * star (π : 𝔸f E) = 1 := by simp [← star_mul]
  have h_basis : vec = gradedLatticeBasis Y.indexEquiv a π u *ᵥ (y ∘ Y.indexEquiv.symm) := by
    funext j
    obtain ⟨i, rfl⟩ := Y.indexEquiv.surjective j
    simp only [gradedLatticeBasis, ite_eq_left hm, reindex_apply, submatrix_mulVec_equiv]
    rcases i with (i | i) | b
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal]
    · simp [y, h_gradeZero, fromBlocks_mulVec, mulVec_diagonal, ← mul_assoc, h_cancel]
    · -- Only the middle vector of the string is fixed by the reversal, and there the glue vector
      -- contributes `u (π̄ π)⁻¹ π̄ x e = u π⁻¹ x e`.
      have h_middle : b = b.rev ↔ 2 * b.val + 1 = m := by grind
      have h_glue : (u : 𝔸f E) * (↑π⁻¹ * star (↑π⁻¹ : 𝔸f E)) * (star (π : 𝔸f E) * x (Sum.inr ())) =
          u * (↑π⁻¹ * x (Sum.inr ())) := by
        linear_combination u * ↑π⁻¹ * x (Sum.inr ()) * h_cancel
      by_cases hb : 2 * b.val + 1 = m <;>
        simp [y, h_string, fromBlocks_mulVec, mulVec, dotProduct, h_middle,
          hb, mul_add, h_glue]
  -- The point of `V` is `gradedLatticeBasis * k` with `k` integral and integrally invertible.
  have h_inv : V.xFin⁻¹.val * gradedLatticeBasis Y.indexEquiv a π u = k⁻¹.val := by
    rw [Units.inv_mul_eq_iff_eq_mul, Units.eq_mul_inv_iff_mul_eq, h_point]
  rw [h_basis, mulVec_mulVec, h_inv]
  exact IsIntMatrix.mulVec (mem_intGL.1 hk).2 hy_int

end GluedLattice

section AdmissibleEvaluation

open Matrix Space WeilData Kronecker Exchange Finset Weil Valued Prod Grading Splitting stdLattice
  DoubleLiftData TensorProduct PairIndex

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

section Lift

variable {ι ι' ι'' μ q : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype μ] [DecidableEq μ] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ Unit) m'}

variable (E) in
/-- The finite idele by which negating the form of a space scales its point: the finite part of
the conjugate of `flipIdele` for `η = normNegOne`, a unit of `Ô E` with `η̄ η = -1`. -/
def flipScale : (𝔸f E)ˣ :=
  Units.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).toMonoidHom
    (star (flipIdele normNegOne 1))

/-- The idele `flipScale E` is the conjugate of `η = normNegOne` times `ᾱ α⁻¹`, where `α` is the
finite idele of the Weil data. -/
lemma coe_flipScale :
    (flipScale E : 𝔸f E) = star (normNegOne (E := E) : 𝔸f E) * ↑(star α * α⁻¹ : (𝔸f E)ˣ) := by
  simp [flipScale, val_flipIdele, mul_assoc]

variable (V V'') in
/-- The inverse of the finite point of `V⁻ ⊕ V''` is block diagonal, with blocks the inverse point
of `V` divided by `flipScale E` and the inverse point of `V''`. -/
lemma inv_xFin_flipSum :
    (flipSum V V'').xFin⁻¹.val =
      fromBlocks ((flipScale E)⁻¹.val • V.xFin⁻¹.val) 0 0 V''.xFin⁻¹.val := by
  simp [flipScale, xFin, Space.sum, flipSpace, ← map_inv, ← smul_eq_mul_diagonal,
    ← Matrix.ext_iff]

variable (V V'') in
/-- A vector `y` of finite adeles indexed by `ι ⊕ ι''` lies in the lattice of `V⁻ ⊕ V''`, that is
`(flipSum V V'').xFin⁻¹ *ᵥ y ∈ stdLattice`, exactly if its first block, divided by `flipScale E`,
lies in the lattice of `V` and its second block lies in the lattice of `V''`. -/
lemma inv_xFin_flipSum_mulVec_mem_iff (y : ι ⊕ ι'' → 𝔸f E) :
    (flipSum V V'').xFin⁻¹.val *ᵥ y ∈ stdLattice E (ι ⊕ ι'') ↔
      V.xFin⁻¹.val *ᵥ ((flipScale E)⁻¹.val • y ∘ Sum.inl) ∈ stdLattice E ι ∧
        V''.xFin⁻¹.val *ᵥ (y ∘ Sum.inr) ∈ stdLattice E ι'' := by
  simp only [inv_xFin_flipSum, fromBlocks_mulVec, mem_stdLattice, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, zero_mulVec, add_zero, zero_add, smul_mulVec, mulVec_smul]

/-- The rows of the finite part of the point of `V'` at the basis vectors of `X' ⊕ Unit`. -/
def _root_.New.Grading.gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Matrix (X' ⊕ Unit) ι' (𝔸f E) :=
  (inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl))ᵀ * V'.xFin.val

omit [WeilData E] in
/-- Let `Y'` present `V'` as `X' ⊕ Unit` plus a string of even length `m'`, and suppose that the
finite point of `V'` spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u`. For even length
this basis is the identity on `X' ⊕ Unit` and scales the string vectors by `u a⁻¹` or `u ā`. Then
the rows of the point at `X' ⊕ Unit` are integral. -/
lemma _root_.New.Grading.isIntMatrix_gradeZeroRows {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u) (h_even : ¬Odd m') : IsIntMatrix (Ô E) Y'.gradeZeroRows := by
  obtain ⟨k, hk, h_point⟩ : ∃ k ∈ intGL ι' (Ô E),
      V'.xFin.val = gradedLatticeBasis Y'.indexEquiv a π u * k.val := hL
  intro l j
  have h_row : Y'.gradeZeroRows l j = k.val (Y'.indexEquiv (Sum.inl l)) j := by
    -- The row of the graded basis at an index of `X' ⊕ Unit` is that of the identity matrix.
    cases l <;>
      simp [gradeZeroRows, h_point, gradedLatticeBasis, Matrix.mul_apply, inclMatrix, Matrix.one_apply,
        reindex_equiv Y'.indexEquiv, h_even]
  rw [h_row]
  exact (mem_intGL.1 hk).1 _ j

omit [WeilData E] in
/-- The adjoint of the rows of the point of `V'` at `X' ⊕ Unit` consists of the columns of the
inverse point at these basis vectors, since the form of `V'` is `1` on them. -/
lemma _root_.New.Grading.conjTranspose_gradeZeroRows (Y' : Grading V' N (X' ⊕ Unit) m') :
    Y'.gradeZeroRowsᴴ = V'.xFin⁻¹.val * inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl) := by
  -- The inverse of the point is its adjoint times the Gram matrix, which is `1` on `X' ⊕ Unit`.
  simp [gradeZeroRows, inv_eq_left_inv V'.gram_xFin, ← Matrix.ext_iff, Matrix.mul_apply, Y'.gram_eq,
    gradedGram, inclMatrix, Matrix.one_apply, reindex_equiv Y'.indexEquiv]

namespace DoubleLiftData

-- `D` is a pair of edges `Y → Y' → Y''` between the graded spaces `V`, `V'`, `V''`, where `q`
-- indexes the hyperbolic planes in grade zero.
variable {Y'' : Grading V'' N μ m''} (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'')
  (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (κ : PairIndex X X'' → 𝔸f E)

/-- The vector of grade zero in `V⁻ ⊕ V''`, in rational coordinates, with the component `κ x` in
`X⁻ ⊕ X''` and the coefficient `u c` at the second basis vector of each plane; this coefficient
and the component in `X⁻` are multiplied by `flipScale E`. -/
def liftVector (c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : ι ⊕ ι'' → 𝔸f E :=
  D.zeroPart.incl.map (algebraMap E (𝔸f E)) *ᵥ
    ((0 ⊕ᵥ fun _ ↦ flipScale E * u * c) ⊕ᵥ
      ((fun _ : X ⊕ Unit ↦ (flipScale E : 𝔸f E)) ⊕ᵥ (1 : X'' ⊕ Unit → 𝔸f E)) * κ * x)

/-- Every neighbour vector `(c, x)`, that is, every solution of the gluing congruences
`IsNeighbourVector π δ c x`, has its lift `liftVector` in the lattice of `V⁻ ⊕ V''`. -/
def LiftsNeighbours (δ : 𝔸f E) : Prop :=
  ∀ (c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E), IsNeighbourVector π δ c x →
    (flipSum V V'').xFin⁻¹.val *ᵥ D.liftVector u κ c x ∈ stdLattice E (ι ⊕ ι'')

/-- Where the inclusion of `X⁻ ⊕ X''` joins an index `b` to an index `i` of `V⁻ ⊕ V''`, the
denominator allowed at `i` has the valuations of the denominator allowed at `b` times `κ b`. -/
def MatchesDenominators (β : Ô E) : Prop :=
  ∀ (i : ι ⊕ ι'') (b : PairIndex X X''), D.zeroPart.incl i (Sum.inr b) ≠ 0 →
    ∀ w : FinPlace E, v (selfOrConj β i w) = v ((selfOrConj β b * κ b) w)

/-- The matrix whose columns are the lifts of the columns of `neighbourMatrix`, in the coordinates
of the lattice of `V⁻ ⊕ V''`. -/
def neighbourLift : Matrix (ι ⊕ ι'') (PairIndex X X'') (𝔸f E) :=
  (of fun j ↦ (flipSum V V'').xFin⁻¹.val *ᵥ
    D.liftVector u κ (neighbourCoeff X X'' P π j) ((neighbourMatrix X X'' P π).col j))ᵀ

variable (q) in
/-- The coefficients of the lifted columns at the second basis vectors of the planes. -/
def planeCoeff : Matrix q (PairIndex X X'') (𝔸f E) :=
  of fun _ j ↦ flipScale E * u * neighbourCoeff X X'' P π j

variable (q Y Y' Y'') in
/-- The coordinates, in the isotropic frame of the splitting of `Hom (V', V⁻ ⊕ V'')`, of the
isotropic part of the columns of `latticeLift` (see `latticeLift_eq_latticeUnitary_add_isotropic`):
zero at the indices of positive grade and `planeCoeff ⊗ 1` at the planes. -/
def isotropicCoeff :
    Matrix ({r : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2} ⊕
      q × (X' ⊕ Unit)) (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
  fromRows 0 (planeCoeff q P π u ⊗ₖ 1)

/-- The matrix `B` of the map `x ↦ A x R` from `Hom (X' ⊕ Unit, X⁻ ⊕ X'')` to
`Hom (V', V⁻ ⊕ V'')`, in the coordinates of the lattices, with `A = neighbourLift` and
`R = gradeZeroRows`. -/
def latticeLift : Matrix ((ι ⊕ ι'') × ι') (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
  D.neighbourLift P π u κ ⊗ₖ Y'.gradeZeroRowsᵀ

variable {P π u κ} {a : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}

/-- For a finite set of places `P`, an idele `π`, a unitary adele `u` and scaling factors `κ`, let
`B = latticeLift` be the matrix of `x ↦ A x R`. Here the columns of `A` are the lifts to `V⁻ ⊕ V''`
of the columns of `neighbourMatrix`, and `R` consists of the rows of the point of `V'` at
`X' ⊕ Unit`. Then `Bᴴ` kills `stackedStringMapFin`, the finite coordinates of the map
`V' → V⁻ ⊕ V''` made of the adjoint of `stringMap` for `V → V'` and of `stringMap` for `V' → V''`;
these maps only move vectors of the strings. -/
lemma conjTranspose_latticeLift_mulVec_stackedStringMapFin :
    (D.latticeLift P π u κ)ᴴ *ᵥ stackedStringMapFin Y Y' Y'' = 0 := by
  -- `Bᴴ` first restricts a map to `X' ⊕ Unit`. There the shift vanishes, as the two string maps
  -- only move vectors of the strings.
  have h_vanish : (stackedStringMap Y Y' Y'').map Prod.snd *
      inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl) = 0 := by
    simp [mul_inclMatrix, ← Matrix.ext_iff, stackedStringMap, Y.formAdjoint_apply Y', stringMap,
      stringReversal, reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]
  have h_adjoint : (D.latticeLift P π u κ)ᴴ =
      (D.neighbourLift P π u κ)ᴴ ⊗ₖ (Y'.gradeZeroRowsᴴ)ᵀ := conjTranspose_kronecker _ _
  rw [h_adjoint, stackedStringMapFin, finCoord_homAtPoint, kronecker_mulVec_eq_matrixToVec,
    vecToMatrix_matrixToVec]
  simp [Matrix.mul_assoc, conjTranspose_gradeZeroRows, h_vanish]

variable [Fact N.Prime]

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated.
For a unitary adele `u`, let `B = latticeLift` be the matrix of `x ↦ A x R`, where the columns
of `A` are the lifts to `V⁻ ⊕ V''` (`liftVector` for `u` and `κ`) of the columns of
`neighbourMatrix` and `R` consists of the rows of the point of `V'` at `X' ⊕ Unit`.
Let `g = latticeUnitary` be the unitary `(κ γ) ⊗ 1`, with `γ = neighbourMatrix` and `κ` read as a
diagonal matrix. Then `B x` is the image of `g x` in `Hom (V', V⁻ ⊕ V'')` (by `iFin`) plus a vector
of the isotropic subspace `I` of the splitting of `D`. Its coordinates in the basis
`isotropicBasisFin` of `I` are `isotropicCoeff` applied to `x`: zero in positive grade and
`planeCoeff ⊗ 1` at the hyperbolic planes, which `q` indexes. So `B x` lies in `I^⊥` and has the
class `g x` in `I^⊥ / I`. -/
lemma latticeLift_eq_latticeUnitary_add_isotropic (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    D.latticeLift P π u κ =
      D.splitting.iFin * (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val +
        D.splitting.isotropicBasisFin * isotropicCoeff q Y Y' Y'' P π u := by
  let f : E →+* 𝔸f E := algebraMap E (𝔸f E)
  let Z : Space E (PairIndex X X'') (-1 ⊕ᵥ 1) :=
    flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit))
  let S : (hyperbolicSum q Z).Splitting Z q := removePlanes q Z
  -- In the part of grade zero, a lifted column is the column of `κ γ` in
  -- `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)`, with `γ = neighbourMatrix`, plus an isotropic vector of the
  -- planes.
  let M : Matrix ((q ⊕ q) ⊕ PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
    S.i.map f * (Z.xFin.val * (diagonal κ * neighbourMatrix X X'' P π)) +
      S.k.map f * planeCoeff q P π u
  let A : Matrix (ι ⊕ ι'') ((q ⊕ q) ⊕ PairIndex X X'') (𝔸f E) :=
    (flipSum V V'').xFin⁻¹.val * D.zeroPart.incl.map f
  have h_neighbourLift_eq : D.neighbourLift P π u κ = A * M := by
    ext1 i j
    have h_column : M.col j =
        ((0 : q → 𝔸f E) ⊕ᵥ fun _ : q ↦ (flipScale E : 𝔸f E) * u * neighbourCoeff X X'' P π j) ⊕ᵥ
          ((fun _ : X ⊕ Unit ↦ (flipScale E : 𝔸f E)) ⊕ᵥ (1 : X'' ⊕ Unit → 𝔸f E)) * κ *
            (neighbourMatrix X X'' P π).col j := by
      simp [funext_iff, Matrix.mul_apply, planeCoeff, M, S, Z, removePlanes, flipScale, xFin, Space.sum,
        flipSpace, ← mul_assoc, diagonal_apply, Matrix.one_apply, fromRows_map, fromBlocks_map]
    rw [neighbourLift, Matrix.transpose_apply, Matrix.of_apply, liftVector, ← h_column, mulVec_mulVec]
    rfl
  -- The image of `κ γ ⊗ 1` and that of `planeCoeff ⊗ 1` are Kronecker products with the same
  -- second factor, and their first factors add up to that of `latticeLift`.
  let R : Matrix ι' (X' ⊕ Unit) (𝔸f E) :=
    V'.xFin.valᵀ * inclMatrix (𝔸f E) (Y'.indexEquiv ∘ Sum.inl)
  obtain ⟨h_iFin, h_isotropic⟩ : D.splitting.iFin = (A * (S.i.map f * Z.xFin.val)) ⊗ₖ R ∧
      D.splitting.isotropicBasisFin * isotropicCoeff (X'' := X'') q Y Y' Y'' P π u =
        (A * (S.k.map f * planeCoeff q P π u)) ⊗ₖ R := by
    constructor <;>
      simp [A, R, S, Z, f, iFin, iAdelic, isotropicBasisFin, kAdelic, isotropicCoeff, Space.ratMap,
        splitting,
        Splitting.comp, homTarget, Space.hom, GradeZeroPart.splitting, homZeroPart,
        GradeZeroPart.hom, ← RingHom.coe_snd, ← RingHom.coe_comp, inclMatrix, xFin, toAdele,
        ← map_inv, ← submatrix_map, Matrix.mul_assoc, map_kronecker, fromCols_map,
        fromCols_mul_fromRows, ← mul_kronecker_mul, transpose_map]
  rw [coe_latticeUnitary hP, latticeLift, h_neighbourLift_eq, h_iFin, h_isotropic, gradeZeroRows,
    transpose_mul, transpose_transpose]
  simp [M, R, Matrix.mul_add, Matrix.mul_assoc, add_kronecker, ← mul_kronecker_mul]

/-- Let `P` contain one place of each conjugate pair above `N`, let `π` be the matching idele and
`κ` scaling factors with values `1` or `δ`. Suppose that the point of `V'` spans the lattice of
its grading `Y'` and that all neighbour vectors lift to the lattice of `V⁻ ⊕ V''`. Then the matrix
`B = latticeLift` of the pair of edges `D : Y → Y' → Y''` is integral:
its columns lie in the lattice `L` of the vacuum of `Hom (V', V⁻ ⊕ V'')`. -/
lemma isIntMatrix_latticeLift (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)} (hL : Y'.SpansLattice a π u')
    (h_lift : D.LiftsNeighbours π u κ δ) : IsIntMatrix (Ô E) (D.latticeLift P π u κ) := by
  intro i j
  have h_entry : D.neighbourLift P π u κ i.1 j.1 ∈ Ô E :=
    h_lift _ _ (isNeighbourVector_col_neighbourMatrix hP hπ hκ j.1) i.1
  rw [latticeLift, kroneckerMap_apply, Matrix.transpose_apply]
  exact mul_mem h_entry
    (Y'.isIntMatrix_gradeZeroRows hL (Nat.not_odd_iff_even.2 D.even_length_middle) j.2 i.2)

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated. Suppose that the point of `V'` spans the
lattice of `gradedLatticeBasis` for `a`, `π`, `u'` (`hL`) and that every solution of the
congruences `IsNeighbourVector` lifts to the lattice of `V⁻ ⊕ V''` (`h_lift`). Let `L` be the
standard integral lattice of `Hom (V', V⁻ ⊕ V'')` and `I` the isotropic subspace of the splitting
of `D`. Then the image of `L ∩ I^⊥` in `I^⊥ / I` is `neighbourLattice`, the image of the standard
lattice under `latticeUnitary`. -/
lemma zeroTermLattice_splitting_eq (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    zeroTermLattice D.splitting = neighbourLattice (X' ⊕ Unit) hπ hκ := by
  -- The neighbour lattice lies in the image of `L ∩ I^⊥`, and both lattices are their own duals.
  have h_le : neighbourLattice (X' ⊕ Unit) hπ hκ ≤ zeroTermLattice D.splitting :=
    map_stdLattice_le_zeroTermLattice (D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ)
      (D.isIntMatrix_latticeLift hP hπ hκ hL h_lift)
  exact zeroTermLattice_eq_map_of_le D.splitting h_le

section

omit [Fintype X']

omit [Fact N.Prime] in
/-- Let `D` be the data of two consecutive lifts between `V`, `V'`, `V''`, let the place `w` and its
conjugate `star w` lie outside `P`, and let `j` be an index of
`PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)`. Suppose that the entry `(l, j)` of the inclusion of
`(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` in `V⁻ ⊕ V''` is zero. Then, for all `u` and `κ`, the lift of the
column `j` of `neighbourMatrix`, with its coefficient `neighbourCoeff` at the isotropic vectors, has
entry `l` vanishing at `star w`. -/
lemma evalAt_liftVector_eq_zero {j : PairIndex X X''} {w : FinPlace E} (hw_star : star w ∉ P)
    (hw_star_star : star (star w) ∉ P) {l : ι ⊕ ι''}
    (hl : D.zeroPart.incl l (Sum.inr j) = 0) :
    evalAt (star w) (D.liftVector u κ (neighbourCoeff X X'' P π j)
      ((neighbourMatrix X X'' P π).col j) l) = 0 := by
  -- At `star w` the column `j` of `neighbourMatrix` is the basis vector `j` and its coefficient
  -- is `0`, so only the column `j` of the inclusion counts.
  rw [liftVector, mulVec, dotProduct, map_sum]
  refine sum_eq_zero fun b _ ↦ ?_
  rw [map_mul]
  rcases b with (b | b) | b
  · simp
  · simp only [Sum.elim_inl, Sum.elim_inr, map_mul,
      neighbourCoeff_apply_of_notMem hw_star hw_star_star, mul_zero]
  · obtain rfl | hb := eq_or_ne b j
    · simp [hl]
    · simp only [Sum.elim_inr, Pi.mul_apply, map_mul, col_apply, ite_eq_right hb, mul_zero,
        neighbourMatrix_apply_of_notMem hw_star hw_star_star]

omit [Fact N.Prime] in
/-- Let `P` contain one place of each conjugate pair above `N` (`hP`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`). Write `d = selfOrConj β`, which is `β` on the first block of indices
and `β̄` on the second. Suppose that `d l` and `d b * κ b` have the same valuation `v` at every
finite place whenever the entry `(l, b)` of the inclusion of `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` in
`V⁻ ⊕ V''` is nonzero (`h_match`). If `d i` and `d j * κ j` have different valuations at `w`, then,
for every idele `π` and unitary adele `u`, the entry `(i, j)` of `neighbourLift`, the matrix of the
lifted columns of `neighbourMatrix`, vanishes at the conjugate place `star w`. -/
lemma evalAt_neighbourLift_eq_zero (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) {i : ι ⊕ ι''} {j : PairIndex X X''} {w : FinPlace E}
    (h_ne : v (selfOrConj β i w) ≠ v ((selfOrConj β j * κ j) w)) :
    evalAt (star w) (D.neighbourLift P π u κ i j) = 0 := by
  -- Above `N` all denominators are units, so `w` is not above `N`.
  have hw : ¬(w ∈ P ∨ star w ∈ P) := by
    rw [← hP.natCast_mem_iff]
    intro hN
    have h_κ : κ j w = 1 := by
      rcases hκ.eq_one_or_eq j with h_val | h_val <;> simp [h_val, hκ.apply_eq_one w hN]
    exact h_ne (by simp [v_selfOrConj_eq_one hκ _ hN, h_κ])
  obtain ⟨hw_P, hw_star⟩ := not_or.1 hw
  rw [neighbourLift, Matrix.transpose_apply, Matrix.of_apply, mulVec, dotProduct, map_sum]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : D.zeroPart.incl l (Sum.inr j) = 0
  · rw [map_mul, D.evalAt_liftVector_eq_zero hw_star (by rwa [star_star]) hl, mul_zero]
  · -- Here `i` and `l` lie in different blocks, and the point of `V⁻ ⊕ V''` is block diagonal.
    have h_val : v (selfOrConj β l w) = v ((selfOrConj β j * κ j) w) := h_match l j hl w
    rw [inv_xFin_flipSum]
    rcases i with i | i <;> rcases l with l | l
    · exact absurd h_val h_ne
    · simp
    · simp
    · exact absurd h_val h_ne

omit [Fact N.Prime] in
/-- Let `P` contain one place of each conjugate pair above `N` (`hP`) and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N` (`hκ`). Let `D` be double-lift data for `Y`, `Y'`, `Y''`
whose matrix `B = D.latticeLift P π u κ` is integral (`h_int`) and whose denominators match through
`κ` (`h_match`). Then `Bᴴ` keeps the allowed denominators up to `κ`: if each entry of `y` in a row
`(i, i')`, times `selfOrConj β i`, is integral at the places not dividing `n`, then so is each entry
of `Bᴴ y` in a row `(j, j')`, times `selfOrConj β j * κ j`. -/
lemma conjTranspose_latticeLift_mulVec_mem (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (h_match : D.MatchesDenominators κ β) (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ))
    {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) :
    (D.latticeLift P π u κ)ᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 * κ j.1 := by
  exact conjTranspose_mulVec_mem_weightedTranslations h_int hy fun i j w h_ne ↦
    mul_eq_zero_of_left (D.evalAt_neighbourLift_eq_zero hP hκ h_match h_ne) _

end

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Let `D` be the data of two consecutive lifts between the graded hermitian
spaces `V`, `V'`, `V''`, and let `V⁻` be `V` with the form negated. For a unitary adele `u`, let
`B = latticeLift` be the matrix of `x ↦ A x R`, where the columns of `A` are the lifts to `V⁻ ⊕ V''`
(`liftVector` for `u` and `κ`) of the columns of `neighbourMatrix` and `R` consists of the rows of
the point of `V'` at `X' ⊕ Unit`. Let `g = latticeUnitary` be the unitary `(κ γ) ⊗ 1` with
`γ = neighbourMatrix`, and let `iFin` be the inclusion of
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` in `Hom (V', V⁻ ⊕ V'')` given by the splitting of `D`.
If `y` vanishes above `N`, then `g Bᴴ y` is the orthogonal projection `iFinᴴ y` of `y`. -/
lemma latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val *ᵥ (D.latticeLift P π u κ)ᴴ *ᵥ y =
      D.splitting.iFinᴴ *ᵥ y := by
  -- The isotropic part `c` of the lift is supported above `N`, where `y` vanishes.
  set e : 𝔸f E := idem (P : Set (FinPlace E)).conjClosure with he
  set c : Matrix _ (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
    isotropicCoeff q Y Y' Y'' P π u with hc
  have h_support : e • c = c := by
    ext1 (r | r) j
    · exact mul_zero e
    · -- The entry at a plane is that of `planeCoeff ⊗ 1`.
      let r₁ : 𝔸f E := (1 : Matrix (X' ⊕ Unit) (X' ⊕ Unit) (𝔸f E)) r.2 j.2
      change e * (flipScale E * u * neighbourCoeff X X'' P π j.1 * r₁) =
        flipScale E * u * neighbourCoeff X X'' P π j.1 * r₁
      linear_combination (flipScale E : 𝔸f E) * u * r₁ *
        idem_conjClosure_mul_neighbourCoeff hπ j.1
  have h_isotropic : cᴴ *ᵥ D.splitting.isotropicBasisFinᴴ *ᵥ y = 0 := by
    rw [← h_support, conjTranspose_smul, he, star_idem_conjClosure, smul_mulVec, ← mulVec_smul,
      mem_vanishingAbove.1 (mulVec_mem_vanishingAbove _ hy), mulVec_zero]
  rw [D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul,
    add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_isotropic, add_zero,
    ← U.inv_val_eq_conjTranspose]
  exact smul_inv_smul (latticeUnitary (X' ⊕ Unit) hπ hκ) _

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Suppose that, for a unitary adele `u`, the matrix `latticeLift` built from the
lifted columns of `neighbourMatrix` is integral, that the denominators match through `κ`, and that
`y` vanishes above `N`. If each entry of `y` in a row `i`, times `selfOrConj β i`, is integral at
all places not dividing `n`, then the orthogonal projection `iFinᴴ y` of `y` to
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` has the same property. -/
lemma conjTranspose_iFin_mulVec_mem (hP : IsSplitLevel P N) (hπ : IsSplitSquarefree P (N : E) π)
    (hκ : IsScalingAtM N β δ κ) (h_match : D.MatchesDenominators κ β)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {n : ℕ} {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1)
    (hy_vanish : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    D.splitting.iFinᴴ *ᵥ y ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 := by
  -- The projection is `g Bᴴ y = κ Bᴴ y`.
  have h_scaled : D.splitting.iFinᴴ *ᵥ y = fun j ↦ κ j.1 * ((D.latticeLift P π u κ)ᴴ *ᵥ y) j := by
    rw [← D.latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec hP hπ hκ hy_vanish (u := u)]
    exact latticeUnitary_smul_of_mem_vanishingAbove hπ hκ (mulVec_mem_vanishingAbove _ hy_vanish)
  intro j w hw
  rw [h_scaled, ← mul_assoc]
  exact D.conjTranspose_latticeLift_mulVec_mem hP hκ h_match h_int hy j w hw

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`,
`V''`, and let `V⁻` be `V` with the form negated.
Suppose that, for a unitary adele `u`, the matrix `latticeLift` built from the lifted columns of
`neighbourMatrix` is integral, and that `y` vanishes above `N`. Let `φ = vacElem` be the vacuum
(Gaussian times twisted lattice indicator) of `V'.hom (flipSum V V'') = Hom (V', V⁻ ⊕ V'')`. The
map `D.finEval` translates by `stackedStringMapFin`, takes the finite constant term `zeroTermFin`
along the splitting of `D`, and applies a left inverse of `arrowTensor`, the map that joins data on
`Hom (X ⊕ Unit, X' ⊕ Unit)` and on `Hom (X' ⊕ Unit, X'' ⊕ Unit)`. Its value on the Heisenberg
translate of `φ` by `y` is `0` or a root of unity times that left inverse applied to the constant
term of `φ` translated by the orthogonal projection `iFinᴴ y`. -/
lemma exists_finEval_finHeisenbergOp_vacElem (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ)) {y : (ι ⊕ ι'') × ι' → 𝔸f E}
    (hy : y ∈ vanishingAbove ((ι ⊕ ι'') × ι') P) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      D.finEval (finHeisenbergOp (V'.hom (flipSum V V'')) y (vacElem (V'.hom (flipSum V V'')))) =
        ζ • arrowTensor.leftInverse
          ((stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y)
            (zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))))) := by
  -- The evaluation first translates by the shift `τ`, which `Bᴴ` kills. The two translations
  -- compose to the translation by `τ + y` up to the root of unity `ξ`.
  let W := V'.hom (flipSum V V'')
  let τ : (ι ⊕ ι'') × ι' → 𝔸f E := stackedStringMapFin Y Y' Y''
  let ξ : ℂ := selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ τ)
  have h_shift :
      (latticeUnitary (X' ⊕ Unit) hπ hκ).val.val *ᵥ (D.latticeLift P π u κ)ᴴ *ᵥ (τ + y) =
        D.splitting.iFinᴴ *ᵥ y := by
    simp [τ, mulVec_add, conjTranspose_latticeLift_mulVec_stackedStringMapFin,
      D.latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec hP hπ hκ hy]
  obtain ⟨ζ, hζ, h_zeroTerm⟩ : ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      zeroTermFin D.splitting (W.finHeisenbergOp (τ + y) W.vacElem) =
        ζ • (stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y)
          (zeroTermFin D.splitting W.vacElem) := by
    rw [← h_shift]
    exact exists_zeroTermFin_finHeisenbergOp_eq_smul
      (D.latticeLift_eq_latticeUnitary_add_isotropic hP hπ hκ) h_int (τ + y)
  refine ⟨ξ * ζ, hζ.imp (fun h ↦ by simp [h]) (isOfFinOrder_ψf _).mul, ?_⟩
  -- By definition `finEval` translates by `τ` and then reads the zero term on the two edges.
  change arrowTensor.leftInverse
    (zeroTermFin D.splitting (W.finHeisenbergOp τ (W.finHeisenbergOp y W.vacElem))) = _
  rw [finHeisenbergOp_finHeisenbergOp, map_smul, h_zeroTerm, map_smul, map_smul, mul_smul]

open scoped Classical in
/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄` with
`π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling factors
with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele `β` and
its conjugate (`hκ`). Let `D` be the data of two consecutive lifts between the graded hermitian
spaces `V`, `V'`, `V''`, and let `V⁻` be `V` with the form negated. Suppose that the point of `V'`
spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u'` (`hL`) and that every solution of the
congruences `IsNeighbourVector` lifts, with `u` and `κ`, to the lattice of `V⁻ ⊕ V''` (`h_lift`).
Then the finite constant term `zeroTermFin`, along the splitting of `D`, of the vacuum of
`Hom (V', V⁻ ⊕ V'')` is a nonzero multiple of the sum of the translates of the vacuum of
`Hom (X' ⊕ Unit, (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` by the vectors `neighbourCosetRep r`. These represent
`neighbourLattice`, the image of the standard lattice under `latticeUnitary`, modulo its integral
points. Here `r` consists of residues at `P`, which give the vector `neighbourTranslation` (rows
`η ȳ / N` and `-ȳ / N` at the two last indices for residues `y`, `η = normNegOne`), and a class
modulo integral points of vectors of `neighbourLattice` that vanish above `N`
(`AwayLatticeQuotient`); the representative is the sum of that vector and a member of the class. -/
lemma exists_zeroTermFin_splitting_vacElem_eq_sum (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) {u' : unitary (𝔸f E)}
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ) :
    ∃ c ≠ (0 : ℂ), zeroTermFin D.splitting (vacElem (V'.hom (flipSum V V''))) =
      c • ∑ r : (X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ,
        (stdPairSpace E X (X' ⊕ Unit) X'').finHeisenbergOp (neighbourCosetRep r)
          (stdPairSpace E X (X' ⊕ Unit) X'').vacElem := by
  have h_lattice : zeroTermLattice D.splitting = neighbourLattice (X' ⊕ Unit) hπ hκ :=
    D.zeroTermLattice_splitting_eq hP hπ hκ hL h_lift
  exact exists_zeroTermFin_vacElem_eq_sum D.splitting
    (fun r ↦ h_lattice.ge (neighbourCosetRep_mem_neighbourLattice hP hπ hκ r))
    fun z hz ↦ existsUnique_sub_neighbourCosetRep_mem hP hπ hκ (h_lattice.le hz)

end DoubleLiftData

/-- Let `P` contain one place of each conjugate pair above the prime `N` (`hP`), let `N = π π̄`
with `π` a uniformiser at the places of `P` and a unit elsewhere (`hπ`), and let `κ` be scaling
factors with values `1` or `δ`, trivial above `N`, with denominators bounded by the integral adele
`β` and its conjugate (`hκ`).
Let `D` be the data of two consecutive lifts between the graded hermitian spaces `V`, `V'`, `V''`,
with hyperbolic planes indexed by `q`, and let `V⁻` be `V` with the form negated. Suppose that the
point of `V'` spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u'`, that the solutions of
the congruences `IsNeighbourVector` lift to the lattice of `V⁻ ⊕ V''`, and that the denominators
match through `κ`. The map `D.finEval` translates by `stackedStringMapFin`, takes the finite
constant term along the splitting of `D` and splits the result into a tensor. There is then a
constant `C` such that, for `n` prime to `N` and `y` with denominators `β` on `V⁻` and `β̄` on
`V''` away from `n`, it sends the vacuum translated by `y` to a finite combination of vectors
`C • gluedTranslate N P (t₁, t₂)` (the gluing of the tensor of the vacua translated by `t₁`, `t₂`)
with `β̄ t₁`, `β̄ t₂` integral away from `n`. The coefficients have a denominator away from `n`
that depends only on `β` and the index types, and absolute sum at most `1` under every automorphism
of `ℂ` (`IsAdmissibleEval`). -/
theorem isAdmissibleEval_finEval {Y'' : Grading V'' N μ m''} [Fact N.Prime]
    {P : Finset (FinPlace E)} {a π : (𝔸f E)ˣ} {u u' : unitary (𝔸f E)} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E}
    (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'') (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (hL : Y'.SpansLattice a π u') (h_lift : D.LiftsNeighbours π u κ δ)
    (h_match : D.MatchesDenominators κ β) :
    IsAdmissibleEval N P β D.finEval (selfOrConj β) := by
  -- Replace `y` by its part `y'` away from `N`. The evaluation is `0` or a root of unity times the
  -- translate by the projection of `y'` of the zero term of the vacuum, which is `c` times the sum
  -- over the representatives `neighbourCosetRep r` of `neighbourLattice` modulo integral points.
  have h_int : IsIntMatrix (Ô E) (D.latticeLift P π u κ) :=
    D.isIntMatrix_latticeLift hP hπ hκ hL h_lift
  classical
  let W := V'.hom (flipSum V V'')
  let Z := stdPairSpace E X (X' ⊕ Unit) X''
  obtain ⟨c, -, hc⟩ : ∃ c ≠ (0 : ℂ), zeroTermFin D.splitting W.vacElem =
      c • ∑ r : (X' ⊕ Unit → P → ZMod N) × AwayLatticeQuotient (X' ⊕ Unit) hπ hκ,
        Z.finHeisenbergOp (neighbourCosetRep r) Z.vacElem :=
    D.exists_zeroTermFin_splitting_vacElem_eq_sum hP hπ hκ hL h_lift
  refine ⟨c * Fintype.card (AwayLatticeQuotient (X' ⊕ Unit) hπ hκ), fun n p hn y hy ↦ ?_⟩
  obtain ⟨ξ, hξ, y', hy', hy'_vanish, h_away⟩ : ∃ ξ : ℂ, IsOfFinOrder ξ ∧
      ∃ y' ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        y' ∈ vanishingAbove ((ι ⊕ ι'') × ι') P ∧
          W.finHeisenbergOp y W.vacElem = ξ • W.finHeisenbergOp y' W.vacElem :=
    exists_finHeisenbergOp_vacElem_eq_of_coprime hP hκ W hn hy
  obtain ⟨ζ, hζ, h_value⟩ : ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      D.finEval (W.finHeisenbergOp y' W.vacElem) = ζ • arrowTensor.leftInverse
        (Z.finHeisenbergOp (D.splitting.iFinᴴ *ᵥ y') (zeroTermFin D.splitting W.vacElem)) :=
    D.exists_finEval_finHeisenbergOp_vacElem hP hπ hκ h_int hy'_vanish
  -- The projection of `y'` has the same denominators as `y'`.
  have h_den : D.splitting.iFinᴴ *ᵥ y' ∈ weightedTranslations n
      fun j : PairIndex X X'' × (X' ⊕ Unit) ↦ selfOrConj β j.1 :=
    D.conjTranspose_iFin_mulVec_mem hP hπ hκ h_match h_int hy' hy'_vanish
  rw [h_away, map_smul, h_value, hc, map_smul, map_smul]
  simp only [mul_smul]
  -- Roots of unity and zero keep a combination admissible, and the constant is pulled out.
  refine IsAdmissibleCombination.smul_of_eq_zero_or_isOfFinOrder
    (IsAdmissibleCombination.smul_of_eq_zero_or_isOfFinOrder ?_ hζ) (Or.inr hξ)
  exact (isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep hπ hκ p h_den
    (mulVec_mem_vanishingAbove _ hy'_vanish)).map (c • LinearMap.id)

end Lift

section Pairs

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}

/-- Let `Y`, `Y'`, `Y''` present the hermitian spaces `V`, `V'`, `V''` as orthonormal vectors
`X ⊕ Unit`, `X' ⊕ Unit`, `X'' ⊕ Unit` plus strings of `m`, `m - 1`, `m - 2` further basis vectors,
paired in reverse order, with `m` odd and `Y.genericConst = Y'.genericConst` (`h_string`). Let
`m ≠ 1` and let `dim V + dim V''` be even. The middle vectors `z`, `z''` of the strings of `V`,
`V''` have norm `-N`, so `z + z''` is isotropic in `V⁻ ⊕ V''`. Suppose that the points (adelic bases
`xFin`) of `V` and `V''` span the lattices of `gradedLatticeBasis` for `a`, `π` and `u`, `u''`, and
that `s u = η̄ δ u''`, where `η = normNegOne` has `η̄ η = -1` and `s = flipScale E` scales the point
of `V⁻`. Let `e`, `e''` be the last indices of `X ⊕ Unit`, `X'' ⊕ Unit`, and let `(c, x)` satisfy
`IsNeighbourVector π δ c x`: `δ c = c`, the entries of `x` are integral except that `x e`, `x e''`
have denominator at most `π̄`, and `x e / π ≡ c`, `x e'' / π ≡ η̄ c` modulo integral adeles. Then
the lift of `(c, x)`, with component `s x` in `X ⊕ Unit`, `x` in `X'' ⊕ Unit` and coefficient
`s u c` at `z + z''`, lies in the lattice of `V⁻ ⊕ V''`. -/
lemma liftsNeighbours_middleDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N (X'' ⊕ Unit) m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) (hm : m ≠ 1)
    {a π : (𝔸f E)ˣ} {u u'' : unitary (𝔸f E)} {δ : 𝔸f E}
    (hL : Y.SpansLattice a π u) (hL'' : Y''.SpansLattice a π u'')
    (h_scale : (flipScale E : 𝔸f E) * u = star (normNegOne (E := E) : 𝔸f E) * δ * u'') :
    (middleDoubleLift Y Y' Y'' h_string h_card hm).LiftsNeighbours π u 1 δ := by
  intro c x hx
  have h_odd : Odd m := h_string.odd_length
  have h_odd'' : Odd m'' := by grind [h_string.length_last, h_string.length_middle]
  -- The entries of the lift `y`: those of `x`, scaled by `s = flipScale E` in `X ⊕ Unit`, and
  -- `s u c` at the middle vectors `z` and `z''`.
  set y : ι ⊕ ι'' → 𝔸f E := (middleDoubleLift Y Y' Y'' h_string h_card hm).liftVector u 1 c x with
    hy
  have h_middle {k : ℕ} (hk : Odd k) (b : Fin k) : b.val = k / 2 ↔ 2 * b.val + 1 = k := by grind
  obtain ⟨hy_source, hy_string, hy_target, hy_string''⟩ :
      (∀ i : X ⊕ Unit, y (Sum.inl (Y.indexEquiv (Sum.inl i))) = flipScale E * x (Sum.inl i)) ∧
      (∀ b : Fin m, y (Sum.inl (Y.indexEquiv (Sum.inr b))) =
        if 2 * b.val + 1 = m then (flipScale E : 𝔸f E) * u * c else 0) ∧
      (∀ i : X'' ⊕ Unit, y (Sum.inr (Y''.indexEquiv (Sum.inl i))) = x (Sum.inr i)) ∧
      ∀ b : Fin m'', y (Sum.inr (Y''.indexEquiv (Sum.inr b))) =
        if 2 * b.val + 1 = m'' then (flipScale E : 𝔸f E) * u * c else 0 := by
    simp [hy, liftVector, middleDoubleLift, inclMatrix, Matrix.one_apply, mulVec, dotProduct,
      Fin.ext_iff, h_middle h_odd, h_middle h_odd'']
  refine (inv_xFin_flipSum_mulVec_mem_iff V V'' y).2 ⟨?_, ?_⟩
  · -- In `V`, after division by `s`, the entries are those of `x`, and `u c` at `z`.
    refine inv_xFin_mulVec_mem_of_spansLattice hL h_odd (x := x ∘ Sum.inl)
      (fun i : X ↦ hx.mem_of_ne _ (by simp) (by simp))
      (hx.star_mul_mem lastSource) hx.sub_source_mem (fun i ↦ ?_) fun b ↦ ?_
    · simp [hy_source]
    · simp [hy_string, mul_assoc]
  · -- In `V''` the coefficient at `z''` is `u'' η̄ δ c = u'' η̄ c`, with `η = normNegOne`.
    have h_coeff : (flipScale E : 𝔸f E) * u * c =
        u'' * (star (normNegOne (E := E) : 𝔸f E) * c) := by
      linear_combination c * h_scale + star (normNegOne (E := E) : 𝔸f E) * u'' * hx.mul_coeff
    refine inv_xFin_mulVec_mem_of_spansLattice hL'' h_odd'' (x := x ∘ Sum.inr)
      (fun i : X'' ↦ hx.mem_of_ne _ (by simp) (by simp))
      (hx.star_mul_mem lastTarget) hx.sub_target_mem hy_target fun b ↦ ?_
    simp [hy_string'', h_coeff]

/-- In a middle pair (strings of lengths `m`, `m - 1`, `m - 2` with `m` odd and not `1`) the
inclusion of `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` in `V⁻ ⊕ V''` keeps each index in its block, so the
denominators `β` on the first block and `β̄` on the second match without any scaling. -/
lemma matchesDenominators_middleDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N (X'' ⊕ Unit) m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) (hm : m ≠ 1) {β : Ô E} :
    (middleDoubleLift Y Y' Y'' h_string h_card hm).MatchesDenominators 1 β := by
  rintro (i | i) (b | b) h_ne w <;>
    simp_all [middleDoubleLift, selfOrConj, inclMatrix, Matrix.one_apply]

variable (X X'') in
/-- The scaling of the last pair: `δ` at the last basis vector of `X'' ⊕ Unit` and `1`
elsewhere. -/
def lastScaling (δ : 𝔸f E) : PairIndex X X'' → 𝔸f E := 1 ⊕ᵥ (1 ⊕ᵥ fun _ ↦ δ)

/-- Let `Y`, `Y'`, `Y''` present the hermitian spaces `V`, `V'`, `V''` as orthonormal vectors
`X ⊕ Unit`, `X' ⊕ Unit`, `X''` plus strings of `1`, `0`, `0` further basis vectors, with
`Y.genericConst = Y'.genericConst` (`h_string`, `hm`). Let `V''` be standard, `dim V + dim V''` even
and `N = p p̄`. The string vector `z` of `V` has norm `-N`, so `z / p` has norm one in `V⁻`, which
is `V` with the form negated; `lastDoubleLift` identifies `V⁻ ⊕ V''` with
`(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)`. Suppose that `π` is the principal idele of `p`, that the point (adelic
basis `xFin`) of `V` spans the lattice of `gradedLatticeBasis` for `a`, `π`, `u`, and that
`s u = η̄ δ`, where `η = normNegOne` has `η̄ η = -1` and `s = flipScale E` scales the point of `V⁻`.
Let `e`, `e''` be the last indices of `X ⊕ Unit`, `X'' ⊕ Unit`, and let `(c, x)` satisfy
`IsNeighbourVector π δ c x`: `δ c = c`, the entries of `x` are integral except that `x e`, `x e''`
have denominator at most `π̄`, and `x e / π ≡ c`, `x e'' / π ≡ η̄ c` modulo integral adeles. Then
the lift of `(c, x)`, with component `s x` in `X ⊕ Unit`, `x` in `X''` and coefficient `δ x e'' / p`
at `z`, lies in the lattice of `V⁻ ⊕ V''`; there is no hyperbolic plane, so `u c` does not enter the
lift. -/
lemma liftsNeighbours_lastDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} [V''.IsStd] {Y'' : Grading V'' N X'' m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N) (hm : m = 1)
    {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {δ : 𝔸f E}
    (hπ : (↑π⁻¹ : 𝔸f E) = algebraMap E (𝔸f E) p⁻¹) (hL : Y.SpansLattice a π u)
    (h_scale : (flipScale E : 𝔸f E) * u = star (normNegOne (E := E) : 𝔸f E) * δ) :
    (lastDoubleLift Y Y' Y'' h_string h_card hp hm).LiftsNeighbours π u (lastScaling X X'' δ)
      δ := by
  intro c x hx
  -- The entries of the lift `y`: those of `x`, scaled by `s = flipScale E` in `X ⊕ Unit`, and
  -- `p⁻¹ δ x e''` at the string vector `z`.
  set y : ι ⊕ ι'' → 𝔸f E :=
    (lastDoubleLift Y Y' Y'' h_string h_card hp hm).liftVector u (lastScaling X X'' δ) c x with hy
  obtain ⟨hy_source, hy_string, hy_target⟩ :
      (∀ i : X ⊕ Unit, y (Sum.inl (Y.indexEquiv (Sum.inl i))) = flipScale E * x (Sum.inl i)) ∧
      (∀ b : Fin m, y (Sum.inl (Y.indexEquiv (Sum.inr b))) = ↑π⁻¹ * (δ * x lastTarget)) ∧
      ∀ i : X'', y (Sum.inr (Y''.indexEquiv (Sum.inl i))) = x (Sum.inr (Sum.inl i)) := by
    subst hm
    simp [hy, liftVector, lastDoubleLift, lastScaling, mulVec, dotProduct, univ_eq_empty, ← hπ,
      Fin.forall_fin_one]
  refine (inv_xFin_flipSum_mulVec_mem_iff V V'' y).2 ⟨?_, ?_⟩
  · -- Add `η = normNegOne` times the congruence at `e''` to the congruence at the last basis vector
    -- `e` of `X ⊕ Unit`. As `η̄ η = -1`, the terms in `c` cancel.
    let η : 𝔸f E := normNegOne (E := E)
    have h_congr : -(↑π⁻¹ * x lastSource) - η * (↑π⁻¹ * x lastTarget) ∈ Ô E := by
      rw [show -(↑π⁻¹ * x lastSource) - η * (↑π⁻¹ * x lastTarget) =
          (c - ↑π⁻¹ * x lastSource) + η * (star η * c - ↑π⁻¹ * x lastTarget) by
        linear_combination -c * star_normNegOne_mul_self (E := E)]
      exact add_mem hx.sub_source_mem (mul_mem normNegOne_mem hx.sub_target_mem)
    refine inv_xFin_mulVec_mem_of_spansLattice hL h_string.odd_length (x := x ∘ Sum.inl)
      (fun i : X ↦ hx.mem_of_ne _ (by simp) (by simp))
      (hx.star_mul_mem lastSource) h_congr (fun i ↦ ?_) fun b ↦ ?_
    · simp [hy_source]
    · -- The coordinate at `z` is `s⁻¹ p⁻¹ δ x e''`, and `s⁻¹ δ = -η u`.
      have h_δ : (↑(flipScale E)⁻¹ : 𝔸f E) * δ = -(η * u) := by
        rw [Units.inv_mul_eq_iff_eq_mul]
        linear_combination η * h_scale + δ * star_normNegOne_mul_self (E := E)
      have h_coord : (↑(flipScale E)⁻¹ : 𝔸f E) * (↑π⁻¹ * (δ * x lastTarget)) =
          u * (↑π⁻¹ * x lastSource + (-(↑π⁻¹ * x lastSource) - η * (↑π⁻¹ * x lastTarget))) := by
        linear_combination ↑π⁻¹ * x lastTarget * h_δ
      simpa [hy_string, show 2 * b.val + 1 = m by lia] using h_coord
  · -- The point of `V''` is the identity and its string is empty, so the coordinates are entries
    -- of `x` other than those at `e` and `e''`.
    have h_point : V''.xFin = 1 := by simp [xFin, IsStd.point_eq_one]
    intro i
    obtain ⟨i | b, rfl⟩ := Y''.indexEquiv.surjective i
    · simpa [h_point, hy_target] using hx.mem_of_ne _ (by simp) (by simp)
    · exact (b.cast (by rw [h_string.length_last, h_string.length_middle, hm])).elim0

/-- Let `Y`, `Y'`, `Y''` present the hermitian spaces `V`, `V'`, `V''` as orthonormal vectors
`X ⊕ Unit`, `X' ⊕ Unit`, `X''` plus strings of `m = 1`, `m' = 0`, `m'' = 0` further basis vectors,
with `Y.genericConst = Y'.genericConst` (`h_string`, `hm`). Let `dim V + dim V''` be even and
`N = p p̄`. In `lastDoubleLift` the last basis vector `e''` of `X'' ⊕ Unit` is `z / p` for the
string vector `z` of `V⁻`. If, for the integral adele `β`, `β̄ δ` and `β` have the same valuation at
every finite place, then the denominators of indices joined by the inclusion of
`(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` in `V⁻ ⊕ V''` have the same valuations after the scaling `lastScaling`,
which is `δ` at `e''` and `1` elsewhere. -/
lemma matchesDenominators_lastDoubleLift {V : Space E ι ε} {V' : Space E ι' ε'}
    {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
    {Y' : Grading V' N (X' ⊕ Unit) m'} {Y'' : Grading V'' N X'' m''}
    (h_string : HasConsecutiveStrings Y Y' Y'')
    (h_card : Even (Fintype.card ι + Fintype.card ι'')) {p : E} (hp : p * star p = N) (hm : m = 1)
    {β : Ô E} {δ : 𝔸f E} (hδ : ∀ w : FinPlace E, v ((star (β : 𝔸f E) * δ) w) = v ((β : 𝔸f E) w)) :
    (lastDoubleLift Y Y' Y'' h_string h_card hp hm).MatchesDenominators (lastScaling X X'' δ)
      β := by
  -- The only index that changes its block is the last one, whose denominator `β̄` is scaled by `δ`.
  rintro (i | i) (b | b | b) h_ne w
  · simp [lastScaling, selfOrConj]
  · simp [lastDoubleLift] at h_ne
  · simpa [lastScaling, selfOrConj] using (hδ w).symm
  · simp [lastDoubleLift] at h_ne
  · simp [lastScaling, selfOrConj]
  · simp [lastDoubleLift] at h_ne

end Pairs

end AdmissibleEvaluation

end New.Seesaw

end

end GrhPort6

-- New.UpperBound.Seesaw.GoodDatum
section GrhPort7

/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`New.Data.exists_isAdmissibleCombination_gluedVacuum`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : Data P)

/-- The quotient `c / c̄` of the finite idele `c = D.chosenIdele`, which generates the ideal of
`D.piM`, by its conjugate. -/
noncomputable def chosenRatio : 𝔸f D.E := star (↑D.chosenIdele⁻¹ : 𝔸f D.E) * D.chosenIdele

/-- The adele `D.chosenRatio = c / c̄` has norm one. -/
lemma chosenRatio_mul_star : D.chosenRatio * star D.chosenRatio = 1 :=
  calc D.chosenRatio * star D.chosenRatio
    _ = D.chosenIdele * ↑D.chosenIdele⁻¹ * star (D.chosenIdele * ↑D.chosenIdele⁻¹ : 𝔸f D.E) := by
      simp only [chosenRatio, star_mul', star_star]
      ring
    _ = 1 := by rw [Units.mul_inv, star_one, mul_one]

/-- The adele `D.chosenRatio = c / c̄` has component `1` at every place above the prime `D.N`. -/
lemma chosenRatio_apply_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    D.chosenRatio w = 1 := by
  obtain ⟨h_self, h_conj⟩ : ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := D.not_isChosen_of_N_mem hw
  simp [chosenRatio, idele_inv_apply_and_ne_zero, D.chosenIdele_apply_of_not_isChosen, h_self,
    h_conj]

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a unit at the places
above the prime `D.N`. -/
lemma v_piM_eq_one_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) = 1 := by
  rw [← v_chosenIdele, D.chosenIdele_apply_of_not_isChosen (D.not_isChosen_of_N_mem hw).1, map_one]

/-- For `β = D.piM` and `δ = D.chosenRatio`, the adeles `β̄ δ` and `β` have the same valuation
at every finite place: `δ = c / c̄` for an idele `c` with the valuations of `β`. -/
lemma v_star_piM_mul_chosenRatio (w : FinPlace D.E) :
    Valued.v ((star (algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) * D.chosenRatio) w) =
      Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) := by
  let β : 𝔸f D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have hβ (u : FinPlace D.E) : Valued.v (β u) = Valued.v ((D.chosenIdele : 𝔸f D.E) u) :=
    (D.v_chosenIdele u).symm
  have h_conj : Valued.v ((star β * star (↑D.chosenIdele⁻¹ : 𝔸f D.E)) w) = 1 := by
    simp [hβ, idele_inv_apply_and_ne_zero]
  calc Valued.v ((star β * D.chosenRatio) w)
    _ = Valued.v ((star β * star (↑D.chosenIdele⁻¹ : 𝔸f D.E)) w) *
          Valued.v ((D.chosenIdele : 𝔸f D.E) w) := by
      rw [chosenRatio, ← mul_assoc, finAdele_mul_apply, map_mul]
    _ = Valued.v (β w) := by rw [h_conj, one_mul, hβ]

/-- Let `η = normNegOne` be the chosen unit of norm `-1`, `α` the idele of the Weil data and
`c = D.chosenIdele`. The idele `flipScale = η̄ ᾱ / α` times `a / ā`, for `a = D.ideleA = α / c̄`,
is `η̄` times `D.chosenRatio = c / c̄`. -/
lemma flipScale_mul_divStar_ideleA :
    (flipScale D.E : 𝔸f D.E) * divStar D.ideleA =
      star (normNegOne (E := D.E) : 𝔸f D.E) * D.chosenRatio := by
  -- The factors `α` and `ᾱ` cancel.
  have h_units : star WeilData.α * WeilData.α⁻¹ * (D.ideleA * star D.ideleA⁻¹) =
      star D.chosenIdele⁻¹ * D.chosenIdele := by
    simp [ideleA, div_eq_mul_inv, star_mul', mul_comm, mul_left_comm]
  have h_adeles : (↑(star WeilData.α * WeilData.α⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E) * divStar D.ideleA =
      D.chosenRatio := by
    rw [coe_divStar, ← Units.coe_star, ← Units.val_mul, ← Units.val_mul, h_units, Units.val_mul,
      Units.coe_star, chosenRatio]
  rw [coe_flipScale, mul_assoc, h_adeles]

variable {X X'' : Type}

/-- Let `β = D.piM` and `δ = D.chosenRatio`, and let `κ` be factors on the rows
`PairIndex X X''`, each equal to `1` or `δ` and equal to `1` on the first block. Then `κ` is a
scaling (`IsScalingAtM`): `δ` has norm one and is `1` above `D.N`, where `β` is a unit, and the
factors become integral after multiplication by `β̄`, those of the first block also by `β`. -/
lemma isScalingAtM_of_eq_one_or_eq {κ : PairIndex X X'' → 𝔸f D.E}
    (hκ : ∀ b : PairIndex X X'', κ b = 1 ∨ κ b = D.chosenRatio)
    (hκ_inl : ∀ a : X ⊕ Unit, κ (.inl a) = 1) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio κ := by
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have hβ : (β : 𝔸f D.E) ∈ Ô D.E := SetLike.coe_mem β
  have h_star (b : PairIndex X X'') : star (β : 𝔸f D.E) * κ b ∈ Ô D.E := by
    rcases hκ b with h_one | h_ratio
    · simpa only [h_one, mul_one] using star_mem_Ô hβ
    · rw [h_ratio]
      exact mem_Ô.2 fun w ↦ (D.v_star_piM_mul_chosenRatio w).trans_le (mem_Ô.1 hβ w)
  have h_selfOrConj : ∀ b : PairIndex X X'', selfOrConj β b * κ b ∈ Ô D.E := by
    rintro (a | b)
    · simp [selfOrConj, hκ_inl]
    · simpa [selfOrConj] using h_star (.inr b)
  exact
    { mul_star_self_eq_one := D.chosenRatio_mul_star
      apply_eq_one := fun _ ↦ D.chosenRatio_apply_of_N_mem
      v_eq_one := fun _ ↦ D.v_piM_eq_one_of_N_mem
      eq_one_or_eq := hκ
      star_mul_mem := h_star
      selfOrConj_mul_mem := h_selfOrConj }

/-- The scaling of a pair of edges other than the last: the factors `1` on all rows
`PairIndex X X''` form a scaling for `β = D.piM` and `δ = D.chosenRatio`
(see `isScalingAtM_of_eq_one_or_eq`). -/
lemma isScalingAtM_one :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (1 : PairIndex X X'' → 𝔸f D.E) :=
  D.isScalingAtM_of_eq_one_or_eq (fun _ ↦ Or.inl rfl) fun _ ↦ rfl

/-- The scaling of the last pair of edges: the factors `lastScaling`, equal to `δ` at the last row
and to `1` elsewhere, form a scaling for `β = D.piM` and `δ = D.chosenRatio`. -/
lemma isScalingAtM_lastScaling :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (lastScaling X X'' D.chosenRatio) := by
  refine D.isScalingAtM_of_eq_one_or_eq ?_ fun a ↦ by simp [lastScaling]
  rintro (a | b | c) <;> simp [lastScaling]

/-- The norm-one adele `D.latticeScale j = (a / ā) ^ ⌈(m - j) / 2⌉`, where `a = D.ideleA` and
`m = 2 ϱ + 2` is the length of the chain, gains one factor `a / ā` from `j = 2 i + 2` to `j = 2 i`
when `i ≤ ϱ`. -/
lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar D.ideleA * D.latticeScale (2 * i + 2) := by
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exp : (D.m - 2 * i + 1) / 2 = (D.m - (2 * i + 2) + 1) / 2 + 1 := by lia
  rw [latticeScale, latticeScale, h_exp, pow_succ']

/-- The chain of hermitian spaces `Y j = D.spaceY j` ends at `j = D.m = 2 ϱ + 2`, where `ϱ = D.ϱ`.
For `i ≤ ϱ`, `D.doubleLiftEvalY i` is the map, attached to the arrows
`Y (2 i) → Y (2 i + 1) → Y (2 i + 2)`, from data on `Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))` to
tensors of finite data on `Hom(X (2 i), X (2 i + 1))` and `Hom(X (2 i + 1), X (2 i + 2))`, for the
standard definite spaces with basis `X j = D.X j`. Let `β = D.piM`. There is a constant `C` such
that, for every `n` prime to the prime `D.N`, this map sends the translate of the vacuum by a matrix
that is integral away from `n` after multiplication by `β` on the rows of `Y (2 i)` and by `β̄` on
those of `Y (2 i + 2)` to a finite combination of the vectors
`C • gluedTranslate D.N D.piNPlaces (t₁, t₂)` with `β̄ t₁`, `β̄ t₂` integral away from `n`. The
coefficients are integral away from `n` after multiplication by the number of integral matrices
modulo `β` of shape `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)`, and the absolute sum of their images
under any automorphism of `ℂ` is at most `1`. Here `gluedTranslate` is the sum, over vectors with
simple poles at the places `D.piNPlaces` dividing `π = D.piN` (where `π π̄ = D.N`), of translates of
the tensor of the two vacua moved by `t₁` and `t₂`. -/
lemma isAdmissibleEval_doubleLiftEvalY (i : ℕ) (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piNPlaces (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (D.doubleLiftEvalY i)
      (selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) := by
  -- Apply `isAdmissibleEval_finEval` to the middle pair (`i < ϱ`) or the last pair (`i = ϱ`).
  have h_scale : (flipScale D.E : 𝔸f D.E) * D.latticeScale (2 * i) =
      star (normNegOne (E := D.E) : 𝔸f D.E) * D.chosenRatio * D.latticeScale (2 * i + 2) := by
    rw [D.latticeScale_two_mul hi, Submonoid.coe_mul, ← mul_assoc, D.flipScale_mul_divStar_ideleA]
  unfold doubleLiftEvalY
  split_ifs with h_middle h_last
  · apply isAdmissibleEval_finEval (hP := D.isSplitLevel_piNPlaces) (hκ := D.isScalingAtM_one)
      (hπ := D.isSplitSquarefree_piNIdele) (hL := D.spansLattice_gradingY (2 * i + 1) _)
    · apply liftsNeighbours_middleDoubleLift (h_scale := h_scale) <;> apply D.spansLattice_gradingY
    · apply matchesDenominators_middleDoubleLift
  · -- The last space is standard (an instance argument of `liftsNeighbours_lastDoubleLift`), and
    -- its factor `latticeScale` is `1`.
    subst h_last
    have h_std : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← D.m_eq_two_mul_varrho_add_two]
      exact D.isStd_spaceY_last
    have h_one : D.latticeScale (2 * D.ϱ + 2) = 1 := by
      simp [latticeScale, D.m_eq_two_mul_varrho_add_two]
    rw [h_one, OneMemClass.coe_one, mul_one] at h_scale
    apply isAdmissibleEval_finEval (hP := D.isSplitLevel_piNPlaces)
      (hκ := D.isScalingAtM_lastScaling) (hπ := D.isSplitSquarefree_piNIdele)
      (hL := D.spansLattice_gradingY (2 * D.ϱ + 1) _)
    · -- `D.piNIdele` is by definition the principal idele of `π`.
      apply liftsNeighbours_lastDoubleLift (hπ := rfl) (h_scale := h_scale)
      exact D.spansLattice_gradingY (2 * D.ϱ) _
    · apply matchesDenominators_lastDoubleLift (hδ := D.v_star_piM_mul_chosenRatio)
  · lia

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Seesaw

open Matrix Space Weil Valued

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

/-- An element `g` of the finite adelic unitary group that is integral away from `q` preserves the
group of vectors `x` with `d x` integral away from `q`. -/
lemma mulVec_mem_translations (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal})
    (hx : x ∈ translations n q d) : (g : Matrix n n (𝔸f E)) *ᵥ x ∈ translations n q d := by
  let M : Matrix n n (𝔸f E) := g
  have h_cols : M *ᵥ x = ∑ j : n, fun i : n ↦ M i j * x j :=
    funext fun i ↦ by rw [Finset.sum_apply, mulVec, dotProduct]
  rw [h_cols]
  refine sum_mem fun j _ i w hw ↦ ?_
  calc v ((d * (M i j * x j)) w)
    _ = v (M i j w) * v ((d * x j) w) := by rw [mul_left_comm, finAdele_mul_apply, map_mul]
    _ ≤ 1 := mul_le_one' ((hg w hw).isIntMatrix i j) (hx j w hw)

omit [Fintype n] [DecidableEq n] in
/-- If `d` is an integral adele and `x` lies in the standard lattice of integral vectors, then
`d x` is integral away from `q`. -/
lemma mem_translations_of_mem_stdLattice (hd : d ∈ Ô E) (hx : x ∈ stdLattice E n) :
    x ∈ translations n q d :=
  fun i w _ ↦ mem_Ô.1 (mul_mem hd (hx i)) w

variable [WeilData E]

/-- Let `g` in the finite adelic unitary group `Gf E n` be integral away from `q`, let `d` be an
integral adele, and let `d x` be integral away from `q`. Then `V.ω (1, g)`, with archimedean
component `1`, takes the translate of the vacuum by `x` to a finite combination of translates by
vectors `y` with `d y` integral away from `q`. The coefficients are integral away from `q`. If `p`
holds, which forces `q = 1`, the absolute sum of their images under any automorphism of `ℂ` is at
most `1`. -/
lemma isAdmissibleCombination_weil_of_mem_localLevel {s : n → ℤˣ} (V : Space E n s) {p : Prop}
    (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal}) (hd : d ∈ Ô E)
    (hx : x ∈ translations n q d) (hp : p → q = 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y V.vacElem) (translations n q d)
      q 1 p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  have h_mem (z : n → 𝔸f E) (hz : z ∈ stdLattice E n) :
      (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ translations n q d :=
    mulVec_mem_translations hg (add_mem hx (mem_translations_of_mem_stdLattice hd hz))
  -- The coefficients are roots of unity times `(finMultiplier g⁻¹)⁻¹`, a unit away from `q`.
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← Complex.mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  have h_int :
      ((1 : ℕ) : ℂ) * (finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q := by
    intro l _ hl ι
    rw [Nat.cast_one, one_mul, h_coeff, map_inv₀, norm_inv, Parameters.norm_finMultiplier_eq_one
      (localLevel_le_integralAbove_of_coprime hl (inv_mem hg)), inv_one]
  -- If `q = 1` then `g` is integral at all places, so its multiplier is `1`.
  have h_size (h_p : p) (σ : ℂ ≃+* ℂ) : ‖σ (finMultiplier g)‖ ≤ 1 := by
    have hg_int : g ∈ stdLevel E n :=
      mem_stdLevel_iff.2 fun w ↦ hg w (by simp [hp h_p, Ideal.one_notMem])
    simp [finMultiplier_eq_one_of_mem hg_int]
  simpa only [one_smul] using
    isAdmissibleCombination_weil_vacElem V (mul_one (finMultiplier g)) h_mem h_int h_size

/-- The product `arrowProduct` of the translates by `t₁` and `t₂` of the vacua of
`Hom(V, V')` and `Hom(V', V'')` is a root of unity times a translate of the vacuum of
`Hom(V', V⁻ ⊕ V'')`, where `V⁻ ⊕ V''` is `flipSum V V''`. If `star β` times each of the two
translations is integral away from `q`, then the joined translation `z` becomes integral away from
`q` after multiplication by `β` on the block of `V⁻` and by `star β` on the block of `V''`
(`selfOrConj β`). -/
lemma exists_arrowProduct_eq_smul_finHeisenbergOp {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    (V : Space E ι ε) (V' : Space E ι' ε') (V'' : Space E ι'' ε'') {β : Ô E} {t₁ : ι' × ι → 𝔸f E}
    {t₂ : ι'' × ι' → 𝔸f E} (ht₁ : t₁ ∈ translations (ι' × ι) q (star (β : 𝔸f E)))
    (ht₂ : t₂ ∈ translations (ι'' × ι') q (star (β : 𝔸f E))) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) =
          ζ • (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem := by
  -- The first block of `z` is `-c` times the adjoint of `t₁`, where `c` has norm `-1`; the second
  -- block is `t₂`.
  let c : 𝔸f E := normNegOne (E := E)
  let z : (ι ⊕ ι'') × ι' → 𝔸f E := fun
    | (.inl a, l) => -c * star (t₁ (l, a))
    | (.inr b, l) => t₂ (b, l)
  have hz_mem : z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1 := by
    rintro ⟨a | b, l⟩
    · have hc_mem : -c ∈ Ô E := neg_mem (SetLike.coe_mem (normNegOne (E := E) : Ô E))
      simpa [selfOrConj, z] using star_mem_weightedTranslations hc_mem ht₁ id (l, a)
    · simpa [selfOrConj, z] using ht₂ (b, l)
  have hz_source : (fun i : ι' × ι ↦ c * star (z (.inl i.2, i.1))) = t₁ := by
    funext i
    calc c * star (-c * star (t₁ i)) = -(star c * c) * t₁ i := by
          rw [star_mul', star_neg, star_star]
          ring
      _ = t₁ i := by rw [star_normNegOne_mul_self, neg_neg, one_mul]
  let ζ : ℂ := stdLattice.semichar (fun i : ι' × ι ↦ z (.inl i.2, i.1)) ^ 2
  have hζ : IsOfFinOrder ζ := (stdLattice.isOfFinOrder_semichar _).pow
  have h_split : (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      ζ • arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
        ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) := by
    rw [← arrowProduct_vacElem, finHeisenbergOp_arrowProduct, hz_source]
  refine ⟨ζ⁻¹, invMonoidHom.isOfFinOrder hζ, z, hz_mem, ?_⟩
  rw [h_split, inv_smul_smul₀ hζ.isUnit.ne_zero]

end New.Seesaw

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`. The modulus `D.twistModulus ϑ 1`, the product of the chosen places and of the places of
`ϑ.Q`, divides `D.piM` times the product `ϑ.normQ` of the norms of the places of `ϑ.Q`. -/
lemma piM_mul_normQ_mem_ideal (ϑ : D.TameChar) :
    D.piM * (ϑ.normQ : 𝓞 D.E) ∈ (D.twistModulus ϑ 1).ideal := by
  have h_twist : (ϑ.normQ : 𝓞 D.E) ∈ ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := by
    rw [Nat.cast_prod, prod_coe_sort ϑ.Q fun w ↦ w.asIdeal]
    exact prod_mem_prod fun w _ ↦ absNorm_mem w.asIdeal
  have h_ideal : (D.twistModulus ϑ 1).ideal =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).asIdeal) ^ 1 *
        ∏ w : ϑ.Q, (w : FinPlace D.E).asIdeal := rfl
  rw [h_ideal, pow_one, ← Rows.span_piM D]
  exact mul_mem_mul (mem_span_singleton_self _) h_twist

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let `Y k = D.spaceY k` be
the hermitian spaces of the chain, with bases `D.Y k ⊆ D.Y (k + 1)`. The datum `pointDatumY ϑ k` on
`Hom(Y k, Y (k + 1))` is the indicator of the matrix of this inclusion modulo the product of the
prime divisors of `D.piM` and the places of `ϑ.Q`, and the vacuum at the other finite places. It is
a finite combination of Heisenberg translates of the vacuum by adelic matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and the absolute sum of their images under
any automorphism of `ℂ` is at most `1`, so this bound holds whatever the proposition `p` under which
it is asked for. -/
lemma isAdmissibleCombination_pointDatumY (ϑ : D.TameChar) (k : ℕ) (p : Prop) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) p 1
      (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The datum is the Schrödinger operator of the indicator `Ψ` of the class `M` of the inclusion
  -- matrix, applied to the vacuum.
  let R : Type := (D.twistModulus ϑ 1).ResidueRing
  let M : Matrix (D.Y (k + 1)) (D.Y k) R := inclMatrix _ (D.inclY k)
  let Ψ : (D.Y (k + 1) × D.Y k → R) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : D.Y (k + 1) × D.Y k → R) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) =
      ((D.spaceY k).hom (D.spaceY (k + 1))).schrodingerOp (D.twistModulus ϑ 1).places
        ((D.twistModulus ϑ 1).liftFn Ψ)
        (vacElem _) := rfl
  rw [h_datum]
  exact isAdmissibleCombination_schrodingerOp _ _ (D.piM_mul_normQ_mem_ideal ϑ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size) (projOn_vacElem _)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every finite adelic
point `y k` of the unitary group of `Y k = D.spaceY k` be integral away from `q`. The datum
`pointDatumY ϑ k` on `Hom(Y k, Y (k + 1))`, moved by `(y k, y (k + 1))` under the Weil
representation, is a finite combination of Heisenberg translates of the vacuum by matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and if `ϑ.Q` is empty the absolute sum of
their images under any automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_translatedPointDatumY (ϑ : D.TameChar) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The pair `(y k, y (k + 1))` acts as a character value `c` times the Weil action of one element
  -- `g` of the finite unitary group of the space of maps.
  let V : Space D.E (D.Y (k + 1) × D.Y k) (homSigns (D.signsY k) (D.signsY (k + 1))) :=
    (D.spaceY k).hom (D.spaceY (k + 1))
  let pair : New.G D.E (D.signsY k) × New.G D.E (D.signsY (k + 1)) := ((1, y k), (1, y (k + 1)))
  let g : Gf D.E (D.Y (k + 1) × D.Y k) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist (D.chainChar ϑ (k + 1)) (D.Y k))
    (rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))) pair
  have h_act : (translatedPointDatumY ϑ y k : 𝒮 V) = c • V.ω (1, g) (pointDatumY ϑ k) := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hy k w hw) (hy (k + 1) w hw)
  -- The number `c` is a quotient of values, at the determinants of `y (k + 1)` and `y k`, of
  -- characters that have a weight.
  have hc_int : c ∈ integralAway ϑ.normQ := fun l _ hl ι ↦ by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl (hy _)]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  -- Expand the datum in translates of the vacuum and move each translate by `g`.
  let A : AddSubgroup (D.Y (k + 1) × D.Y k → 𝔸f D.E) :=
    translations _ ϑ.normQ (star (D.piM : 𝔸f D.E))
  have h_term (x : D.Y (k + 1) × D.Y k → 𝔸f D.E) (hx : x ∈ A) :
      IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ 1 (ϑ.Q = ∅) 1
        (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hx
      fun hQ ↦ by simp [hQ]
  have h_moved : IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (V.ω (1, g) (pointDatumY ϑ k)) :=
    ((D.isAdmissibleCombination_pointDatumY ϑ k _).map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

/-- Let `Y j = D.Y j` and `X j = D.X j` be the basis index sets of the spaces `D.spaceY j` and of
the standard definite spaces of rank `D.n j`, for `j ≤ D.m = 2 D.ϱ + 2`, and let `i ≤ D.ϱ`. The
numbers of matrices modulo `D.piM` of the three shapes `Y (2 i + 1) × Y (2 i)`,
`Y (2 i + 2) × Y (2 i + 1)` and `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)` multiply to a divisor of
`D.residueMatrixCount ^ 4`, where `D.residueMatrixCount` is the norm of `D.piM` to the power
`D.n D.m ^ 2`. -/
lemma absNorm_pow_mul_card_dvd_residueMatrixCount_pow {i : ℕ} (hi : i ≤ D.ϱ) :
    absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)) *
        Nat.card (PairIndex (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2)) × D.X (2 * i + 1) →
          Ô D.E ⧸ span {algebraMap (𝓞 D.E) (Ô D.E) D.piM}) ∣
      D.residueMatrixCount ^ 4 := by
  -- All three are powers of the norm of `D.piM`, and all ranks are at most `D.n D.m`.
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  let r : ℕ := D.n D.m
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ r := D.card_Y_le (by lia)
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ r :=
    (D.card_X _).trans_le (D.n_mono (by lia))
  have h_exp :
      Fintype.card (D.Y (2 * i + 1)) * Fintype.card (D.Y (2 * i)) +
          Fintype.card (D.Y (2 * i + 2)) * Fintype.card (D.Y (2 * i + 1)) +
          (Fintype.card (D.X (2 * i)) + Fintype.card (D.X (2 * i + 2))) *
            Fintype.card (D.X (2 * i + 1)) ≤ r ^ 2 * 4 :=
    calc
      _ ≤ r * r + r * r + (r + r) * r := by
        gcongr <;> first | exact hY _ (by lia) | exact hX _ (by lia)
      _ = r ^ 2 * 4 := by ring
  have h_bound : D.residueMatrixCount ^ 4 = absNorm (span {D.piM}) ^ (r ^ 2 * 4) := by
    rw [absNorm_piM, ← pow_mul, ← pow_mul, mul_assoc]
  rw [Nat.card_fun, card_Ô_quot_span D.piM_ne_zero, Nat.card_eq_fintype_card, ← pow_add,
    ← pow_add, h_bound]
  exact pow_dvd_pow _ <| by
    simpa only [Fintype.card_prod, Fintype.card_sum (α := D.X (2 * i))] using h_exp

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every point `y k` of
the unitary group of `Y k = D.spaceY k` be integral away from `q`. The product `arrowProduct` of the
data `translatedPointDatumY ϑ y k` on `Hom(Y k, Y (k + 1))` and `translatedPointDatumY ϑ y (k + 1)`
on `Hom(Y (k + 1), Y (k + 2))` lies on `Hom(Y (k + 1), (Y k)⁻ ⊕ Y (k + 2))`. It is a finite
combination of translates of the vacuum by matrices that become integral away from `q` after
multiplication by `D.piM` on the rows of `Y k` and by its conjugate on those of `Y (k + 2)`. The
coefficients become integral away from `q` after multiplication by the numbers of matrices modulo
`D.piM` of the two shapes, and if `ϑ.Q` is empty the absolute sum of their images under any
automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_arrowProduct_translatedPointDatumY (ϑ : D.TameChar)
    {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun z : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) → 𝔸f D.E ↦
        ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2)))).finHeisenbergOp z
          (vacElem ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2))))))
      (weightedTranslations ϑ.normQ fun r : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) ↦
        selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM) r.1)
      ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 2) × D.Y (k + 1)))
      (ϑ.Q = ∅) 1
      (arrowProduct (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1))))
        (translatedPointDatumY ϑ y (k + 1) : 𝒮 ((D.spaceY (k + 1)).hom (D.spaceY (k + 2))))) := by
  -- The product is bilinear and takes two translated vacua to a root of unity times a third.
  have h_bilinear := (D.isAdmissibleCombination_translatedPointDatumY ϑ hy k).map_bilinear
    arrowProduct.toLinearMap₁₂ (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (k + 1))
  rw [abs_one, mul_one] at h_bilinear
  exact h_bilinear.of_eq_isOfFinOrder_smul fun _ ⟨hx, hx'⟩ ↦
    exists_arrowProduct_eq_smul_finHeisenbergOp (β := algebraMap _ (Ô D.E) D.piM) _ _ _ hx hx'

/-- Let `i ≤ D.ϱ`, where the chain of spaces `Y j = D.spaceY j` ends at `j = 2 D.ϱ + 2`. There is a
constant `C` with the following property. Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part
supported on the finite set of places `ϑ.Q`, let `q = ϑ.normQ` be the product of their norms, and
let the points `y k` of the unitary groups of the `Y k` be integral away from `q`. Then
`evaluatedDatum ϑ y i`, the image under `D.doubleLiftEvalY i` of the product of the moved data on
`Hom(Y (2 i), Y (2 i + 1))` and `Hom(Y (2 i + 1), Y (2 i + 2))`, is a finite combination of the
vectors `C • gluedTranslate D.N D.piNPlaces (t₁, t₂)`. The matrices `t₁`, `t₂` are indexed by the
bases `D.X j` of the standard definite spaces and have denominator `star D.piM` away from `q`.
Here `gluedTranslate` is the sum over simple poles at the places `D.piNPlaces` above the prime `D.N`
(`doubleLiftGluing`) applied to the tensor of the two vacua translated by `t₁` and `t₂`. The
coefficients times `D.residueMatrixCount ^ 4`, a power of the norm of `D.piM`, are integral away
from `q`, and if `ϑ.Q` is empty the absolute sum of their images under any automorphism of `ℂ` is at
most `1`. -/
lemma exists_isAdmissibleCombination_evaluatedDatum {i : ℕ} (hi : i ≤ D.ϱ) :
    ∃ C : ℂ, ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            C • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ (D.residueMatrixCount ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
  -- The product of the two data is a combination of translates `V.finHeisenbergOp z V.vacElem` of
  -- the vacuum of `V = Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))`, and the evaluation takes each
  -- of these to a combination of the vectors `C • gluedTranslate …`. Substitute the latter.
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  let V := (D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))
  obtain ⟨C, h_eval⟩ : IsAdmissibleEval D.N D.piNPlaces β (D.doubleLiftEvalY i) (selfOrConj β) :=
    D.isAdmissibleEval_doubleLiftEvalY i hi
  refine ⟨C, fun ϑ y hy ↦ ?_⟩
  have h_coprime : D.N.Coprime ϑ.normQ := ϑ.coprime.coprime_mul_left
  have h_product :
      IsAdmissibleCombination (fun z ↦ D.doubleLiftEvalY i (V.finHeisenbergOp z V.vacElem))
        (weightedTranslations ϑ.normQ
          fun r : (D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1) ↦ selfOrConj β r.1) ϑ.normQ
        (absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
          absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)))
        (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) :=
    (D.isAdmissibleCombination_arrowProduct_translatedPointDatumY ϑ hy (2 * i)).map
      (D.doubleLiftEvalY i)
  exact h_product.bind _ 1 (h_eval ϑ.normQ (ϑ.Q = ∅) h_coprime)
    (D.absNorm_pow_mul_card_dvd_residueMatrixCount_pow hi)
    fun _ ↦ by simp

/-- The chain of spaces `Y j = D.spaceY j` ends at `j = D.m = 2 D.ϱ + 2`. There is a constant `C`
with the following property. Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on
the finite set of places `ϑ.Q`, let `q = ϑ.normQ` be the product of their norms, and let the points
`y k` of the unitary groups of the `Y k` be integral away from `q`. Then the pure tensor of the
vectors `evaluatedDatum ϑ y i` for `i ≤ D.ϱ` is a finite combination of the vectors
`C • D.gluedVacuum t`, where `t` is a tuple of matrices with denominator `star D.piM` away from `q`.
The coefficients times `D.residueMatrixCount ^ (2 * D.m)`, a power of the norm of `D.piM`, are
integral away from `q`, and if `ϑ.Q` is empty the absolute sum of their images under any
automorphism of `ℂ` is at most `1`. -/
lemma exists_isAdmissibleCombination_gluedVacuum :
    ∃ C : ℂ, ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination (fun t : D.Translations ↦ C • D.gluedVacuum t)
          (admissibleTranslations ϑ.normQ)
          ϑ.normQ (D.residueMatrixCount ^ (2 * D.m)) (ϑ.Q = ∅) 1
          (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) := by
  -- Tensor the combinations of the pairs, and divide each constant by the factors `κ` that relate
  -- the integral vacuum to the vacuum.
  let glued (i : ℕ) (t : D.Translations) :
      (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
    gluedTranslate D.N D.piNPlaces (t (2 * i), t (2 * i + 1))
  choose! C hC using fun (i : ℕ) (hi : i ≤ D.ϱ) ↦ D.exists_isAdmissibleCombination_evaluatedDatum hi
  -- `translateDatum t j` translates the integral vacuum, which is `κ j` times the vacuum.
  let κ (j : ℕ) : ℂ := P.vacuumScale D.towerExp ^ Fintype.card (D.X (j + 1) × D.X j)
  have h_datum (t : D.Translations) (j : ℕ) : D.translateDatum t j =
      κ j • (D.homX j).heisenbergFinPart (t j) ⟨vacElem _, vacElem_mem_finitePart⟩ :=
    ((D.homX j).heisenbergFinPart (t j)).map_smul (κ j) ⟨vacElem _, vacElem_mem_finitePart⟩
  let c (i : ℕ) : ℂ := C i / (κ (2 * i) * κ (2 * i + 1))
  have h_factor (t : D.Translations) (i : ℕ) :
      C i • glued i t = c i • D.gluedDoubleLiftDatum (D.translateDatum t) i := by
    have h_const : c i * (κ (2 * i) * κ (2 * i + 1)) = C i := div_mul_cancel₀ _ (by simp [κ])
    simp only [glued, gluedTranslate, gluedDoubleLiftDatum, h_datum, smul_tmul_smul, map_smul,
      smul_smul, h_const]
  have h_pure (t : D.Translations) : pure (fun i ↦ C i • glued i t) (D.ϱ + 1) =
      (∏ i ∈ range (D.ϱ + 1), c i) • D.gluedVacuum t :=
    pure_smul _ c _ fun i _ ↦ h_factor t i
  have h_den : (D.residueMatrixCount ^ 4) ^ (D.ϱ + 1) = D.residueMatrixCount ^ (2 * D.m) := by
    rw [← pow_mul, D.m_eq_two_mul_varrho_add_two]
    ring
  refine ⟨∏ i ∈ range (D.ϱ + 1), c i, fun ϑ y hy ↦ ?_⟩
  have h_tensor :
      IsAdmissibleCombination (fun t : D.Translations ↦ pure (fun i ↦ C i • glued i t) (D.ϱ + 1))
        (admissibleTranslations ϑ.normQ) ϑ.normQ ((D.residueMatrixCount ^ 4) ^ (D.ϱ + 1)) (ϑ.Q = ∅)
        (|1| ^ (D.ϱ + 1)) (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
    .pure (v := fun i x ↦ C i • gluedTranslate D.N D.piNPlaces x)
      (A := fun j ↦ translations (D.X (j + 1) × D.X j) ϑ.normQ (star (D.piM : 𝔸f D.E)))
      (D.residueMatrixCount ^ 4) 1 (D.ϱ + 1) fun i hi ↦ hC i (Nat.le_of_lt_succ hi) ϑ y hy
  simpa only [h_pure, h_den, abs_one, one_pow] using h_tensor

end New.Data

end GrhPort7
