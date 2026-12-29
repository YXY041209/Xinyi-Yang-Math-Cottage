module

public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import GrhPort.G246_9
public import Lib.Weil.DualPair.WeilAction
public import GrhPort.G364_8
public import GrhPort.G395_9
public import GrhPort.G351_7
public import Lib.DiscreteSeries.Theta.BlockRule
public import GrhPort.G389_6
public import GrhPort.G380_9
public import GrhPort.G010_9

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- New.UpperBound.Seesaw.AdmissibleCombinations
section GrhPort0

/-!
# Graded lattices, integrality away from q and admissible combinations of translates

This file provides tools for the computations at the finite places of the seesaw. A grading
(`New.Grading`) presents a hermitian space `V` as `X` plus a string of `s` basis vectors, and
`New.gradedLatticeBasis` is an explicit basis of a lattice in it, unimodular when `N = π π̄`.
Integrality lemmas handle numbers integral away from `q` and `l`-adic units.
`New.Seesaw.IsAdmissibleCombination v A n d p B z` says that `z = ∑ r(x) v(x)` with `r` finitely
supported in `A`, denominator `d` away from `n`, and size `B` when `p` holds. Moved vacua
(translates of the vacuum vector of the Weil representation, moved by a finite unitary element) and
the values of the operators `V.schrodingerOp` attached to functions modulo `𝔪` are such
combinations of translates.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.isUnimodular_gradedLatticeBasis_gram`: if `N = π π̄`, the Gram matrix of
  `New.gradedLatticeBasis` is hermitian and invertible over every subring.
* `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix`: for `N > 0` the form is
  congruent over `ℂ` to a diagonal of signs, `(s + 1) / 2` of them negative.
* `New.Seesaw.IsAdmissibleCombination.bind`: substitution; denominators and sizes multiply. The
  rules for scalars, bilinear maps and pure tensors follow from it.
* `New.Seesaw.isAdmissibleCombination_weil_vacElem`,
  `New.Seesaw.isAdmissibleCombination_schrodingerOp`: moved vacua and the values of
  `V.schrodingerOp` are admissible combinations of translates.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.gradedGram e N`: the Gram matrix of X plus a string of length s: the identity on X; string
  vectors a, b with a + b = s − 1 pair to 1, or to −N if a = b.
* `New.finMultiplier`: for g in the finite adelic unitary group `New.Gf`,
  Δ_f(g) = υ(det u)|det u|^(−1/2), with υ the splitting character of the Weil data and u a chosen
  invertible matrix with uÔⁿ = Ôⁿ ∩ g⁻¹Ôⁿ.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Lattices of graded spaces and admissible coefficients

* `New.Seesaw.IsSplitSquarefree`: `N = π π̄`, where `π` is a uniformiser at the places of `P` and a
  unit elsewhere, and no place of `P` has its conjugate in `P`.

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

section LatticeAndTorsionDefs

open Matrix Valued

namespace New

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

/-- A basis matrix (the basis vectors are its columns), for `X = X' ⊕ Unit` and a string of `s`
vectors, indexed by `ι` through `e`; write `π̄ = star π` and `ā = star a`. For odd `s`: the vectors
of `X'` are unchanged, the last vector `y` of `X` is replaced by `y / π̄ + u z / (π π̄)` with `z`
the middle vector of the string, and each string vector is multiplied by `u`. For even `s`:
diagonal, `1` on `X`, `u a⁻¹` on the first half of the string and `u ā` on the second half. -/
def gradedLatticeBasis (e : (X' ⊕ Unit) ⊕ Fin s ≃ ι) (a π : Rˣ) (u : unitary R) : Matrix ι ι R :=
  reindex e e
    (fromBlocks (if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1) 0
      (of fun b : Fin s ↦
        0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0)
      (diagonal fun b : Fin s ↦
        (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)))

/-- Let `Y` present the hermitian space `V` as `X' ⊕ Unit` plus a string of `s` vectors. The
condition says that the finite frame `V.xFin` spans the same `Ô`-lattice as the basis
`New.gradedLatticeBasis Y.indexEquiv a π u`: the two differ by some `k` in `GL(Ô)`. -/
def Grading.SpansLattice (Y : Grading V N (X' ⊕ Unit) s) (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) :
    Prop :=
  ∃ k ∈ intGL ι (Ô E), V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val

namespace Seesaw

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_l` is
integral (has norm at most `1`), for every prime `l` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1}
  mul_mem' hx hy l _ hl ι := by
    simpa using (mul_le_of_le_one_left (norm_nonneg _) (hx l hl ι)).trans (hy l hl ι)
  one_mem' := by simp
  add_mem' hx hy l _ hl ι := by
    grw [map_add, IsUltrametricDist.norm_add_le_max, hx l hl ι, hy l hl ι, max_self]
  zero_mem' := by simp
  neg_mem' := by simp

/-- The conditions on finitely supported coefficients `r`: the support lies in `A`, each `d * r x`
is integral away from `n` (`New.Seesaw.integralAway`) and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for
all automorphisms `σ` of `ℂ`. -/
structure IsAdmissibleCoeffs {X : Type*} (A : Set X) (n d : ℕ) (p : Prop) (B : ℝ) (r : X →₀ ℂ) :
    Prop where
  /-- The points with a nonzero coefficient lie in `A`. -/
  support_subset : ∀ x ∈ r.support, x ∈ A
  /-- Every coefficient, multiplied by `d`, is integral away from `n`. -/
  integral (x : X) : d * r x ∈ integralAway n
  /-- If `p` holds, then for every field automorphism `σ` of `ℂ` the sum of the absolute values of
  the `σ`-conjugates of the coefficients is at most `B`. -/
  sum_norm_le : p → ∀ σ : ℂ ≃+* ℂ, r.sum (fun (_ : X) (c : ℂ) ↦ ‖σ c‖) ≤ B

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) where
  carrier := {x : ι → 𝔸f E | ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v ((d i * x i) w) ≤ 1}
  add_mem' {x y} hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  zero_mem' := by simp
  neg_mem' := by simp

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

end

open scoped Classical in
/-- The element `N` of `E` factors as `π π̄` for the finite idele `π`, which is a uniformiser at the
places of `P` and a unit at all other places, and no place of `P` has its conjugate in `P`. -/
structure IsSplitSquarefree (P : Finset (FinPlace E)) (N : E) (π : (𝔸f E)ˣ) : Prop where
  /-- In the finite adeles `N = π π̄`. -/
  algebraMap_eq_mul_star : algebraMap E (𝔸f E) N = π * star (π : 𝔸f E)
  /-- The idele `π` is a uniformiser at the places of `P` and a unit at the others. -/
  v_apply (w : FinPlace E) : v ((π : 𝔸f E) w) = if w ∈ P then WithZero.exp (-1) else 1
  /-- No place of `P` has its conjugate in `P`. -/
  star_notMem : ∀ w ∈ P, star w ∉ P

end Seesaw

end New

end LatticeAndTorsionDefs

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

namespace New.Seesaw

open Matrix Fintype Exchange

variable {R X ι : Type _} [DecidableEq X] {s N : ℕ} [CommRing R]

/-- A form on `X ⊕ Unit` plus a string of `s` vectors, by blocks: identity on `X`; string vectors
paired antidiagonally to `1`, with `-p` in the middle; for odd `s` the vector of `Unit` has norm
`q` and pairs to `-1` with the middle vector (for even `s` it is a unit vector orthogonal to the
string). -/
def gluedGram {K : Type*} [CommRing K] (p q : K) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) K :=
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  fromBlocks (diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then q else 1)) C Cᵀ
    (of fun b c ↦ if b = c.rev then (if b = c then -p else 1) else 0)

/-- For odd `s`, the reversal `c ↦ s - 1 - c` of `Fin s` fixes exactly the middle index. -/
lemma eq_rev_iff_of_odd (hs : Odd s) (c : Fin s) : c = c.rev ↔ c = ⟨s / 2, by grind⟩ := by grind

/-- For even `s`, the reversal `c ↦ s - 1 - c` of `Fin s` has no fixed point. -/
lemma ne_rev_of_not_odd (hs : ¬ Odd s) (c : Fin s) : c ≠ c.rev := by grind

/-- A ring homomorphism carries `gluedGram p q` to the form with parameters `(f p, f q)`. -/
lemma map_gluedGram {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p q : K) :
    (gluedGram p q).map f = gluedGram (X := X) (s := s) (f p) (f q) := by
  ext ((i | i) | b) ((j | j) | c) <;> simp [gluedGram, apply_ite f, diagonal_apply, Function.swap]

/-- The matrices `gluedGram p 0` and `gluedGram 0 p` multiply to `1`. -/
lemma gluedGram_mul_eq_one [Fintype X] {K : Type*} [CommRing K] (p : K) :
    gluedGram (X := X) (s := s) p 0 * gluedGram 0 p = 1 := by
  -- The product is computed block by block, by cases on whether there is a middle vector; `A r`,
  -- `C` and `J r` name the blocks of `gluedGram`.
  let J (r : K) : Matrix (Fin s) (Fin s) K :=
    of fun b c ↦ if b = c.rev then (if b = c then -r else 1) else 0
  let A (r : K) : Matrix (X ⊕ Unit) (X ⊕ Unit) K :=
    diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then r else 1)
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  change fromBlocks (A 0) C Cᵀ (J p) * fromBlocks (A p) C Cᵀ (J 0) = 1
  suffices (A 0 * A p + C * Cᵀ = 1 ∧ A 0 * C + C * J 0 = 0 ∧ Cᵀ * C + J p * J 0 = 1) ∧
      Cᵀ * A p + J p * Cᵀ = 0 by
    simp only [fromBlocks_multiply, this, fromBlocks_one]
  by_cases hs : Odd s
  · constructor
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, diagonal, Function.swap]
      grind
    · simp [A, C, J, hs, eq_rev_iff_of_odd hs, ← ext_iff, Matrix.mul_apply, diagonal, ← Fin.rev_eq_iff, Function.swap]
      grind
  · simp [A, C, J, hs, ne_rev_of_not_odd hs, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, diagonal, Function.swap]
    grind

/-- A ring homomorphism carries the graded Gram matrix with parameter `r` to the one with `f r`. -/
lemma map_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S] (f : S →+* R) (r : S) :
    (gradedGram e r).map f = gradedGram e (f r) := by
  simp [gradedGram, ← ext_iff, reindex_equiv e, apply_ite f, Matrix.one_apply]

/-- The image of the graded Gram matrix `New.gradedGram e N`, with `N` a natural number, under a
ring homomorphism `f` into a star ring is hermitian. -/
lemma isHermitian_map_gradedGram_natCast (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] (f : S →+* R) :
    ((gradedGram e (N : S)).map f).IsHermitian := by
  -- The blocks are `1`, `0`, `0` and a symmetric matrix with entries fixed by `star`.
  rw [map_gradedGram, map_natCast]
  refine (isHermitian_one.fromBlocks (by simp) (.ext fun b c ↦ ?_)).submatrix e.symm
  have h_rev : c = b.rev ↔ b = c.rev := by rw [eq_comm, Fin.rev_eq_iff]
  have h_eq : c = b ↔ b = c := eq_comm
  change star (if c = b.rev then (if c = b then -(N : R) else 1) else 0) =
    if b = c.rev then (if b = c then -(N : R) else 1) else 0
  simp only [h_rev, h_eq, apply_ite star, star_neg, star_natCast, star_one, star_zero]

variable [Fintype X] [Fintype ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`; write `π̄ = star π` and
`ā = star a`. The columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors, changed as
follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of `Unit` becomes
`y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first half of the
string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`, then `Bᴴ J B`
is `gluedGram N 0`, reindexed by `e`. It agrees with `J` except that, for odd `s`, the vector of
`Unit` has norm `0` and pairs to `-1` with the middle vector. -/
lemma gram_gradedLatticeBasis_eq_gluedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] {f : S →+* R} (a : Rˣ) {π : Rˣ} (u : unitary R)
    (hN : f (N : S) = π * star (π : R)) :
    (gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f * gradedLatticeBasis e a π u =
      reindex e e (gluedGram (N : R) 0) := by
  -- The blocks of the basis are `T`, `0`, `Z`, `D`; the form is `G` on the string.
  let T : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
    if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1
  let Z : Matrix (Fin s) (X ⊕ Unit) R := of fun b : Fin s ↦
    0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0
  let D : Matrix (Fin s) (Fin s) R := diagonal fun b : Fin s ↦
    (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)
  let G : Matrix (Fin s) (Fin s) R :=
    of fun b c ↦ f (if b = c.rev then (if b = c then -(N : S) else 1) else 0)
  let C : Matrix (X ⊕ Unit) (Fin s) R := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  -- The unit `u` drops out as `ū u = 1`. For even `s` the factors `a⁻¹` and `ā` on partners in
  -- the string cancel; for odd `s` the last vector of `X ⊕ Unit` is glued, by `π π̄ = N`.
  have hu : star (u : R) * u = 1 := Unitary.coe_star_mul_self u
  have h_X : Tᴴ * T + Zᴴ * G * Z = diagonal (1 ⊕ᵥ fun _ ↦ if Odd s then 0 else 1) := by
    by_cases hs : Odd s
    · simp [T, Z, G, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff,
        Matrix.mul_apply]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [T, Z, G, hs, ne_rev_of_not_odd hs, diagonal, ← ext_iff, Matrix.one_apply, Matrix.mul_apply]
  have h_mixed : Zᴴ * G * D = C ∧ Dᴴ * G * Z = Cᵀ := by
    by_cases hs : Odd s
    · simp [Z, D, G, C, hs, eq_rev_iff_of_odd hs, apply_ite star, diagonal, ← ext_iff, Matrix.mul_apply, Function.swap]
      grind [star_mul, star_one, Units.mul_inv, map_natCast]
    · simp [Z, C, ne_rev_of_not_odd hs, ← ext_iff, Matrix.mul_apply, Function.swap]
  have h_string : Dᴴ * G * D =
      of fun b c ↦ if b = c.rev then (if b = c then -(N : R) else 1) else 0 := by
    simp [D, G, apply_ite star, diagonal, ← ext_iff, Matrix.mul_apply]
    grind [star_mul, star_one, Units.mul_inv, map_natCast]
  have h_basis : gradedLatticeBasis e a π u = reindex e e (fromBlocks T 0 Z D) := rfl
  have h_form : (gradedGram e (N : S)).map f = reindex e e (fromBlocks 1 0 0 G) := by
    simp [gradedGram, G, ← ext_iff, reindex_equiv e, apply_ite f, Matrix.one_apply]
  have h_blocks : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      fromBlocks (Tᴴ * T + Zᴴ * G * Z) (Zᴴ * G * D) (Dᴴ * G * Z) (Dᴴ * G * D) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have h_gram : (fromBlocks T 0 Z D)ᴴ * fromBlocks 1 0 0 G * fromBlocks T 0 Z D =
      gluedGram (N : R) 0 := by
    simp only [h_blocks, h_X, h_mixed, h_string, gluedGram, C]
  simp [h_basis, h_form, ← h_gram]

variable [DecidableEq ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`. For units `a`, `π` and a
unitary `u` of `R`, the columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors,
changed as follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of
`Unit` becomes `y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first
half of the string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`,
then `Bᴴ J B` is unimodular over every subring `O` of `R`: it is hermitian and lies in `GL(O)`. -/
lemma isUnimodular_gradedLatticeBasis_gram {s N : ℕ} (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*}
    {O : Subring R} [CommRing S] [StarRing R] {f : S →+* R} {a π : Rˣ} {u : unitary R}
    (hN : f (N : S) = π * star (π : R)) :
    IsUnimodular O ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f *
      gradedLatticeBasis e a π u) := by
  -- The Gram matrix is `gluedGram N 0`, reindexed by `e`; it and its inverse `gluedGram 0 N` have
  -- entries in `O`.
  let B : Matrix ι ι R := gradedLatticeBasis e a π u
  let J : Matrix ι ι R := (gradedGram e (N : S)).map f
  let H (p q : O) : Matrix ι ι O := reindex e e (gluedGram p q)
  have h_hermitian : (Bᴴ * J * B).IsHermitian :=
    isHermitian_conjTranspose_mul_mul B (isHermitian_map_gradedGram_natCast e f)
  have h_inv : H N 0 * H 0 N = 1 := by simp [H, gluedGram_mul_eq_one]
  have h_gram : (H N 0).map O.subtype = Bᴴ * J * B := by
    simp only [B, J, H, gram_gradedLatticeBasis_eq_gluedGram e a u hN, reindex_apply,
      ← submatrix_map, map_gluedGram, map_natCast, map_zero]
  let w : GL ι O := .mkOfMulEqOne (H N 0) (H 0 N) h_inv
  exact ⟨h_hermitian, GeneralLinearGroup.map O.subtype w, ⟨w, rfl⟩, h_gram⟩

/-- The signs on a string of `s` vectors: `-1` at the first `⌊(s + 1) / 2⌋` indices and `1` at
the others. -/
def stringSign (s : ℕ) (b : Fin s) : ℤˣ := if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- A complex frame for a string of `s` vectors `e_b`, with `σ = stringSign s`. Column `b` is
`(σ b • e_b + e_{s - 1 - b}) / √2`. At the middle index `b = s - 1 - b` these two terms cancel,
as `σ b = -1`, and `e_b / √N` is added. -/
def stringFrame (s N : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun a b : Fin s ↦
    (if a = b then ((stringSign s b / √2 : ℝ) : ℂ) else 0) +
      if a = b.rev then ((√2⁻¹ + if a = b then √N⁻¹ else 0 : ℝ) : ℂ) else 0

/-- On a string of `s` vectors `e_b`, take the form that pairs `e_b` and `e_{s - 1 - b}` to `1`, or
to `-N` if they are equal, with `N` a positive integer. Let `σ = stringSign s` be `-1` at the first
`⌊(s + 1) / 2⌋` indices and `1` at the others. The frame `stringFrame s N` has column `b` equal to
`(σ b • e_b + e_{s - 1 - b}) / √2`, or to `e_b / √N` if `b = s - 1 - b`. Its Gram matrix is the
diagonal matrix `New.signMatrix σ` of the signs `σ b`. -/
lemma gram_stringFrame_eq_signMatrix {s N : ℕ} (hN : 0 < N) :
    (stringFrame s N)ᴴ *
        (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -(N : ℂ) else 1) else 0) *
        stringFrame s N =
      signMatrix (stringSign s) := by
  -- Away from the middle, columns `a` and `a.rev` span a hyperbolic plane, are orthogonal as their
  -- signs are opposite, and have norms `± 1`; the middle column has norm `-N / N = -1`.
  let σ (b : Fin s) : ℂ := stringSign s b
  let t : ℂ := (√2⁻¹ : ℝ)
  let r : ℂ := (√N⁻¹ : ℝ)
  have ht : t * t = 2⁻¹ := by simp [t, ← mul_inv, ← Complex.ofReal_mul]
  have hr : r * r * N = 1 := by simp [r, ← mul_inv, ← Complex.ofReal_mul, hN.ne']
  have hσ_mid (a : Fin s) (ha : a = a.rev) : σ a = -1 := by
    have h_lt : (a : ℕ) < (s + 1) / 2 := by grind
    simp [σ, stringSign, h_lt]
  have hσ_rev (a : Fin s) (ha : a ≠ a.rev) : σ a * σ a.rev = -1 := by
    have h_iff : (a.rev : ℕ) < (s + 1) / 2 ↔ ¬ (a : ℕ) < (s + 1) / 2 := by grind
    simp only [σ, stringSign, h_iff]
    by_cases h_lt : (a : ℕ) < (s + 1) / 2 <;> simp [h_lt]
  have h_col_mid (b : Fin s) (hb : b = b.rev) (i : Fin s) :
      stringFrame s N i b = if i = b then r else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, ← hb, hi, r, σ, hσ_mid b hb, neg_div]
  have h_col (b : Fin s) (hb : b ≠ b.rev) (i : Fin s) :
      stringFrame s N i b = (if i = b then σ b * t else 0) + if i = b.rev then t else 0 := by
    by_cases hi : i = b <;> simp [stringFrame, hb, hi, t, σ, div_eq_mul_inv]
  have h_star (i b : Fin s) : star (stringFrame s N i b) = stringFrame s N i b := by
    simp [stringFrame, apply_ite star]
  ext a b
  suffices h_entry : ∑ i : Fin s, stringFrame s N i a *
      ((if i = i.rev then -(N : ℂ) else 1) * stringFrame s N i.rev b) = if a = b then σ a else 0 by
    rw [Matrix.mul_assoc]
    simpa [Matrix.mul_apply, h_star, signMatrix, diagonal_apply, ← Fin.rev_eq_iff] using h_entry
  by_cases ha : a = a.rev
  · simp only [h_col_mid a ha, ite_mul, zero_mul, Fintype.sum_ite_eq', ← ha, hσ_mid a ha]
    by_cases hb : b = b.rev
    · -- Both columns are the middle one, and `r * (-N * r) = -1` by `hr`.
      rw [h_col_mid b hb]
      grind
    · -- Column `b` vanishes at the middle index.
      rw [h_col b hb]
      grind
  · simp only [h_col a ha, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq',
      Fin.rev_rev]
    by_cases hb : b = b.rev
    · -- The middle column vanishes at `a` and `a.rev`.
      simp only [h_col_mid b hb]
      grind
    · -- The entry is `2 * σ a * t * t = σ a` if `b = a` (`ht`), `(σ a * σ b + 1) * t * t = 0` if
      -- `b = a.rev` (`hσ_rev`), and `0` otherwise.
      simp only [h_col b hb]
      grind

/-- For `N = 1` the frame `stringFrame s N` is unitary. -/
lemma conjTranspose_stringFrame_one_mul_self : (stringFrame s 1)ᴴ * stringFrame s 1 = 1 := by
  ext a b
  simp [stringFrame, stringSign, mul_add, apply_ite star, Matrix.one_apply, Matrix.mul_apply,
    Finset.sum_add_distrib]
  split_ifs <;> first | lia | (norm_cast; grind)

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`, and let `N` be a positive integer.
Let `J` be the image under `φ` of `New.gradedGram e N`, the form that is the identity on `X ⊕ Unit`
and pairs string vectors `b` and `s - 1 - b` to `1`, or to `-N` if they are equal. If exactly
`⌊(s + 1) / 2⌋` of the signs `ε i` are `-1`, then `yᴴ J y = diag(ε)` (`New.signMatrix ε`) for some
complex matrix `y`, which is unitary if `N = 1`. -/
lemma exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    (φ : R →+* ℂ) (hN : 0 < N) {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    ∃ y : Matrix ι ι ℂ, yᴴ * (gradedGram e (N : R)).map φ * y = signMatrix ε ∧
      (N = 1 → yᴴ * y = 1) := by
  -- Up to a bijection `f` of the indices the signs are `1` on `X ⊕ Unit` and `stringSign s` on
  -- the string. The frame is the identity on `X ⊕ Unit` and `stringFrame s N` on the string.
  let σ : (X ⊕ Unit) ⊕ Fin s → ℤˣ := 1 ⊕ᵥ stringSign s
  have h_card : negCount σ = (s + 1) / 2 := by
    rw [negCount_sumElim]
    simp [stringSign, negCount, card_fin_lt_of_le (show (s + 1) / 2 ≤ s by lia)]
  obtain ⟨f, rfl⟩ : ∃ f : ι ≃ (X ⊕ Unit) ⊕ Fin s, σ ∘ f = ε :=
    exists_equiv_comp_eq_of_negCount_eq (card_congr e.symm) (hε.trans h_card.symm)
  refine ⟨gradedBlocks e f.symm 1 (stringFrame s N), ?_, fun hN1 ↦ ?_⟩
  · rw [map_gradedGram, map_natCast, gradedGram]
    simp [σ, fromBlocks_conjTranspose, fromBlocks_multiply, gram_stringFrame_eq_signMatrix hN,
      signMatrix, ← ext_iff, reindex_equiv f.symm, diagonal_apply, Matrix.one_apply]
  · simp [hN1, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_stringFrame_one_mul_self]

end New.Seesaw

/-! ## Integrality away from q and above a prime l -/

namespace New

variable {E : Type} [Field E] [CMType E] {q l c d k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact l.Prime]

/-- For natural numbers `c`, `d`, `q` and `k`: if `c` divides `d * q ^ k`, then the complex number
`d / c` lies in `integralAway q`. -/
lemma Seesaw.div_mem_integralAway (h_dvd : c ∣ d * q ^ k) : (d / c : ℂ) ∈ integralAway q := by
  -- If `d * q ^ k = c * m` then `‖d‖ = ‖c‖ * ‖m‖` in `ℂ_[l]`, since `q` is a unit at `l`.
  -- So `‖d / c‖` is `‖m‖ ≤ 1`, or `0` if `c = 0`.
  obtain ⟨m, hm⟩ := h_dvd
  intro l _ hl ι
  have h_norm : ‖(d : ℂ_[l])‖ = ‖(c : ℂ_[l])‖ * ‖(m : ℂ_[l])‖ := by
    simpa [hl.norm_natCast_eq_one] using congrArg (fun a : ℕ ↦ ‖(a : ℂ_[l])‖) hm
  by_cases hc : c = 0 <;> simp [h_norm, hc, IsUltrametricDist.norm_natCast_le_one]

omit [Fact l.Prime] in
/-- If `l` is coprime to `q`, a finite adelic unitary point that is integral at all places not
dividing `q` is integral at the places above `l`. -/
lemma Seesaw.localLevel_le_integralAbove_of_coprime (hl : l.Coprime q) :
    localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal} ≤ integralAbove n l :=
  -- A place above `l` is not above `q`.
  fun _ hg w hw ↦ hg w (w.isPrime.notMem_of_isCoprime_of_mem hl.cast hw)

/-- Let `E` be a CM field with Weil data, of which only the splitting character `υ` (a Hecke
character of `E`) is used. For `g` in the finite adelic unitary group `New.Gf E n` of matrices
indexed by `n`, the multiplier `New.finMultiplier g` is `υ(det u) |det u|^(-1/2)`, where `u` is a
chosen invertible finite adelic matrix with `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. If `g` and `g⁻¹` are integral at
the places above the prime `l`, its image under every ring homomorphism `ι : ℂ → ℂ_l` has norm
`1`. -/
lemma Parameters.norm_finMultiplier_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} [WeilData E]
    (hg : g ∈ integralAbove n l) : ‖ι (finMultiplier g)‖ = 1 := by
  -- The factor is the value of the algebraic character `υ |·|^(-1/2)` at `det u`, with `u` the
  -- saturating matrix chosen by `saturatingElem`, so it is enough that `det u` is a unit above `l`.
  -- At such a place `g` is integral, so `1` is saturating as well, and `det u` has the valuation
  -- of `det 1` (`IsSaturating.v_det_saturatingElem`).
  rw [finMultiplier, glMultiplier, ← WeilData.chiFinAlgebraic_apply]
  refine WeilData.chiFinAlgebraic.norm_padic_eq_one _ ι fun w hw ↦ ?_
  have h_one : IsSaturating (LocInt w).matrix (g.atPlace w) 1 :=
    .of_mem (mem_subring_matrix_iff.2 (mem_intGL.1 (hg w hw)).1)
  simpa using IsSaturating.v_det_saturatingElem (b := g.val) h_one

/-- Let the automorphic character `a` of the norm-one adeles have weight `e` (its exponents at the
infinite places) and tame part `ψ` (its characters of the residue fields), and let the finite adelic
unitary point `g` be integral above `l`. Then the value of `a` at `New.detFin s g`, the determinant
of `(1, g)` in the unitary group of signature `s`, has norm `1` under every ring homomorphism
`ι : ℂ → ℂ_l`. -/
lemma AutChar.HasWeight.norm_apply_detFin_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} {a : AutChar E}
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {s : n → ℤˣ} [ha : a.HasWeight e ψ] (hg : g ∈ integralAbove n l) :
    ‖ι (a.val (detFin s g))‖ = 1 := by
  -- By `norm_padic_eq_prod` the norm is a product of powers of the norms of `det g` at primes above
  -- `l`, where `det g` is a unit.
  have h_unit (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ι.comp (Φ τ)) (detFin s g).val.2‖ = 1 := by
    let w : FinPlace E := placeOfEmb (ι.comp (Φ τ))
    have h_val : Valued.v ((detFin s g).val.2 w) = Valued.v ((1 : 𝔸f E) w) := by
      simp [mem_intGL_iff_det.1 (hg w (natCast_mem_placeOfEmb _))]
    simpa using (norm_adeleExtension_eq_iff _ 1).2 h_val
  simp only [ha.norm_padic_eq_prod ι (detFin s g) (by simp [funext_iff]), h_unit, one_zpow,
    Finset.prod_const_one]

end New

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

section AdmissibleComb

open Finsupp Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

/-- The statement that `z = ∑ r x • v x` for some finitely supported `r` with support in `A`,
denominator `d` away from `n` and, if `p` holds, size at most `B`
(`New.Seesaw.IsAdmissibleCoeffs`). -/
def New.Seesaw.IsAdmissibleCombination (A : Set α) (n d : ℕ) (p : Prop) (B : ℝ) (z : Z) : Prop :=
  ∃ r : α →₀ ℂ, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun (x : α) (c : ℂ) ↦ c • v x

namespace New.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

open scoped Classical in
/-- A finite sum `∑ i ∈ s, c i • v i` is an admissible combination over `s`, with denominator `d`
away from `n` and size `B` under `p`, if each `d * c i` is integral at the primes coprime to `n`
and, if `p` holds, `∑ i ∈ s, ‖σ (c i)‖ ≤ B` for all automorphisms `σ` of `ℂ`. -/
lemma of_sum {s : Finset α} {c : α → ℂ} (hc : ∀ i ∈ s, (d : ℂ) * c i ∈ integralAway n)
    (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    IsAdmissibleCombination v s n d p B (∑ i ∈ s, c i • v i) := by
  refine ⟨indicator s fun i _ ↦ c i, ⟨support_indicator_subset _ _, fun x ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ s <;> simp [hx, hc]
  · exact (sum_indicator_index _ (by simp)).trans_le (hB hp σ)
  · rw [sum_indicator_index _ (by simp)]

/-- A single term `c • v x` with `x ∈ A` is an admissible combination of size `1` if `d · c` is
integral away from `n` and, under `p`, all conjugates `σ c` have absolute value at most `1`. -/
lemma smul_single {c : ℂ} {x : α} (hx : x ∈ A) (hc_int : (d : ℂ) * c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p 1 (c • v x) := by
  classical
  refine ⟨.single x c, ⟨fun y hy ↦ ?_, fun y ↦ ?_, by simpa using hc_size⟩, by simp⟩
  · rwa [Finset.mem_singleton.1 (support_single_subset hy)]
  · by_cases hy : x = y <;> simp [hy, hc_int]

/-- Each vector `v x` with `x ∈ A` is an admissible combination of size `1`, for any
denominator `d`. -/
lemma single (x : α) (hx : x ∈ A) : IsAdmissibleCombination v A n d p 1 (v x) := by
  simpa using smul_single (v := v) (c := 1) hx (by simp) (by simp)

/-- Substitution. Fix a natural number `n` and a proposition `p`. A vector is an admissible
combination of the `v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • v x` over points of `A` in which each `d * r x` is integral at the primes coprime to `n`
and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a
combination, and let each `v x`, `x ∈ A`, be an admissible combination of the `v' y`, `y ∈ A'`, with
denominator `d'` and size `B'`. Then `z` is an admissible combination of the `v' y`, `y ∈ A'`, with
any denominator `e` divisible by `d d'` and any size `C` that is at least `B |B'|` if `p` holds. -/
lemma bind {v' : α' → Z} {e : ℕ} {C : ℝ} (hz : IsAdmissibleCombination v A n d p B z) (d' : ℕ)
    (B' : ℝ) (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n d' p B' (v x)) (hd : d * d' ∣ e)
    (hB : p → B * |B'| ≤ C) : IsAdmissibleCombination v' A' n e p C z := by
  classical
  -- If `z = ∑ c x • v x` and `v x = ∑ r x y • v' y`, take the coefficients `∑ c x • r x`.
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := hd
  have h_coeffs : ∀ x ∈ c.support, ∃ r : α' →₀ ℂ, IsAdmissibleCoeffs A' n d' p B' r ∧
      v x = linearCombination ℂ v' r := fun x hx ↦ hv x (hc.support_subset x hx)
  choose! r hr hv_eq using h_coeffs
  let t : α' →₀ ℂ := ∑ x ∈ c.support, c x • r x
  refine ⟨t, ⟨fun y hy ↦ ?_, fun y ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · -- A point `y` of the support lies in the support of some `r x`, so `y ∈ A'`.
    obtain ⟨x, hx, hy_mem⟩ := mem_support_finsetSum y hy
    exact (hr x hx).support_subset y (support_smul hy_mem)
  · have h_eq : ↑(d * d' * k) * t y = ∑ x ∈ c.support, k * (d * c x * (d' * r x y)) := by
      simp [t, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [h_eq]
    exact sum_mem fun x hx ↦ mul_mem (by simp) (mul_mem (hc.integral x) ((hr x hx).integral y))
  · -- Triangle inequality, then the size bounds of the `r x` and of `c`.
    let T : Finset α' := t.support
    have h_size (x : α) (hx : x ∈ c.support) : ∑ y ∈ T, ‖σ (r x y)‖ ≤ |B'| := by
      grw [← le_abs_self, ← (hr x hx).sum_norm_le hp σ, ← Finset.sum_filter_ne_zero, sum]
      gcongr
      simp [Finset.subset_iff]
    calc ∑ y ∈ T, ‖σ (t y)‖
      _ ≤ ∑ y ∈ T, ∑ x ∈ c.support, ‖σ (c x)‖ * ‖σ (r x y)‖ :=
        T.sum_le_sum fun y _ ↦ by simpa [t] using norm_sum_le c.support fun x ↦ σ (c x * r x y)
      _ = ∑ x ∈ c.support, ‖σ (c x)‖ * ∑ y ∈ T, ‖σ (r x y)‖ := by simp [Finset.mul_sum, T.sum_comm]
      _ ≤ ∑ x ∈ c.support, ‖σ (c x)‖ * |B'| := Finset.sum_le_sum fun x hx ↦ by grw [h_size x hx]
      _ ≤ C := by grw [← Finset.sum_mul, ← hB hp, ← hc.sum_norm_le hp σ, sum]
  · calc c.sum (fun x a ↦ a • v x)
      _ = ∑ x ∈ c.support, c x • linearCombination ℂ v' (r x) :=
        Finset.sum_congr rfl fun x hx ↦ congrArg (c x • ·) (hv_eq x hx)
      _ = t.sum fun y a ↦ a • v' y := by simp only [← linearCombination_apply, t, map_sum, map_smul]

/-- Substitution without loss: if each `v x`, `x ∈ A`, is an admissible combination of the `v' y`,
`y ∈ A'`, with denominator `1` and size `1`, then an admissible combination of the `v x` is one of
the `v' y`, with the same denominator and size. -/
lemma bind_one {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n 1 p 1 (v x)) :
    IsAdmissibleCombination v' A' n d p B z :=
  hz.bind 1 1 hv (by simp) (by simp)

/-- A linear map `L` sends an admissible combination of the `v x` to one of the `L (v x)`, with the
same coefficients. -/
lemma map (hz : IsAdmissibleCombination v A n d p B z) (L : Z →ₗ[ℂ] Z') :
    IsAdmissibleCombination (L ∘ v) A n d p B (L z) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by simp [sum]⟩

/-- Admissible combinations are stable under a scalar `c` that is integral away from `n` and, if
`p` holds, has all conjugates `σ c` of absolute value at most `1`. -/
lemma smul (hz : IsAdmissibleCombination v A n d p B z) {c : ℂ} (hc_int : c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p B (c • z) :=
  (hz.map (LinearMap.lsmul ℂ Z c)).bind_one fun _ hx ↦
    smul_single hx (by simpa using hc_int) hc_size

/-- Admissible combinations are stable under a scalar that is `0` or a root of unity. -/
lemma smul_of_eq_zero_or_isOfFinOrder (hz : IsAdmissibleCombination v A n d p B z) {ζ : ℂ}
    (hζ : ζ = 0 ∨ IsOfFinOrder ζ) : IsAdmissibleCombination v A n d p B (ζ • z) := by
  obtain rfl | hζ := hζ
  · exact hz.smul (zero_mem _) (by simp)
  · -- Every ring homomorphism sends a root of unity to a root of unity, which has norm `1`.
    exact hz.smul (fun l _ _ ι ↦ (ι.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le)
      fun _ σ ↦ (σ.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le

/-- If each `v x`, `x ∈ A`, is a root of unity times some `v' y`, `y ∈ A'`, then an admissible
combination of the `v x` is one of the `v' y`, with the same denominator and size. -/
lemma of_eq_isOfFinOrder_smul {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A', v x = ζ • v' y) :
    IsAdmissibleCombination v' A' n d p B z := by
  refine hz.bind_one fun x hx ↦ ?_
  obtain ⟨ζ, hζ, y, hy, hxy⟩ := hv x hx
  simpa only [hxy] using (single y hy).smul_of_eq_zero_or_isOfFinOrder (.inr hζ)

/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of the
`v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum `∑ r x • v x` over points of
`A` in which each `d * r x` is integral at the primes coprime to `n` and, if `p` holds,
`∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a combination, and let `z'` be
one of the `v' y`, `y ∈ A'`, with denominator `d'` and size `B'`. For a bilinear map `b`, the value
`b z z'` is an admissible combination of the `b (v x) (v' y)`, `(x, y) ∈ A × A'`, with denominator
`d d'` and size `B |B'|`. -/
lemma map_bilinear {v' : α' → Z'} {d' : ℕ} {B' : ℝ} {z' : Z'}
    (hz : IsAdmissibleCombination v A n d p B z) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W) (hz' : IsAdmissibleCombination v' A' n d' p B' z') :
    IsAdmissibleCombination (fun x : α × α' ↦ b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|)
      (b z z') := by
  -- Expand `z` in the first variable, then `z'` in the second.
  have h_left : IsAdmissibleCombination (fun x ↦ b (v x) z') A n d p B (b z z') :=
    hz.map (b.flip z')
  refine h_left.bind d' B' (fun x hx ↦ ?_) dvd_rfl fun _ ↦ le_rfl
  exact (hz'.map (b (v x))).bind_one fun y hy ↦ single (x, y) ⟨hx, hy⟩

/-- Let `z` be an admissible combination of the `v x`, `x ∈ A`, with denominator `d` away from `n`,
and let `l` be a prime coprime to `n`. Then `d z` lies in every module `M` that contains these `v x`
over `New.embValRing`, the ring of complex numbers whose image under the chosen homomorphism
`ιₚ : ℂ → ℂ_l` is integral. -/
lemma smul_mem (hz : IsAdmissibleCombination v A n d p B z) {l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hl : l.Coprime n) {M : Submodule embValRing Z} (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M := by
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [smul_sum, smul_smul]
  exact sum_mem fun x hx ↦
    M.smul_mem ⟨d * r x, hr.integral x l hl ιₚ⟩ (hv x (hr.support_subset x hx))

/-- Let `d ≠ 0` and let `z` be an admissible combination of the `C • v x`, `x ∈ A`, with denominator
`d` and size `B`. Then `a • z`, multiplied by `normUnit (a * C / d)` (which is `d / (a C)`, or `1`
if `a C = 0`), is an admissible combination of the `v x`, `x ∈ A`, with denominator `1` and size
`d B`. -/
lemma normUnit_smul {C : ℂ} (a : ℂ) (hd : d ≠ 0)
    (hz : IsAdmissibleCombination (fun x : α ↦ C • v x) A n d p B z) :
    IsAdmissibleCombination v A n 1 p (d * B) ((normUnit (a * C / d)).val • a • z) := by
  -- If `z` has coefficients `r`, the rescaled vector is `0` when `a * C = 0`, and otherwise the
  -- combination of the `v x` with coefficients `d • r`.
  obtain ⟨r, ⟨h_supp, h_int, h_size⟩, rfl⟩ := hz
  let z₀ : Z := r.sum fun x c ↦ c • v x
  have h_comb : IsAdmissibleCombination v A n 1 p (d * B) ((d : ℂ) • z₀) := by
    refine ⟨d • r, ⟨fun x hx ↦ h_supp x (support_smul hx), fun x ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
    · simpa using h_int x
    · simpa [sum_smul_index', ← mul_sum, hd.pos] using h_size hp σ
    · simp [z₀, sum_smul_index', smul_sum, smul_smul]
  have h_vec : (normUnit (a * C / d)).val • a • (r.sum fun x c ↦ c • C • v x) =
      ((normUnit (a * C / d)).val * (a * C)) • z₀ := by
    simp [z₀, smul_sum, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  rw [h_vec]
  by_cases haC : a * C = 0
  · simpa [haC] using h_comb.smul (zero_mem _) (c := 0) (by simp)
  · simpa [normUnit, haC, hd] using h_comb

end New.Seesaw.IsAdmissibleCombination

end AdmissibleComb

open Function in
/-- Fix a natural number `n` and a proposition `p`. A vector is an admissible combination of vectors
`w x`, over a set of indices `x`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • w x` over that set in which each `d * r x` is integral at the primes coprime to `n` and, if
`p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let each `f i`, `i < m`, be such a
combination of the vectors `v i (s, t)` with `s ∈ A (2 i)` and `t ∈ A (2 i + 1)`. Then the pure
tensor `f (m - 1) ⊗ ⋯ ⊗ f 0` is an admissible combination, over the families `y` with all
`y j ∈ A j`, of the pure tensors of the `v i (y (2 i), y (2 i + 1))`, with denominator `d ^ m` and
size `|B| ^ m`. -/
lemma New.Seesaw.IsAdmissibleCombination.pure {n : ℕ} {p : Prop} {α : ℕ → Type*} {F : ℕ → Type}
    [∀ j : ℕ, AddGroup (α j)] [∀ j : ℕ, AddCommGroup (F j)] [∀ j : ℕ, Module ℂ (F j)]
    {v : ∀ i : ℕ, α (2 * i) × α (2 * i + 1) → F i} {A : ∀ j : ℕ, AddSubgroup (α j)}
    {f : ∀ i : ℕ, F i} (d : ℕ) (B : ℝ) (m : ℕ)
    (hf : ∀ i < m, IsAdmissibleCombination (v i) (A (2 * i) ×ˢ A (2 * i + 1)) n d p B (f i)) :
    IsAdmissibleCombination
      (fun y : ∀ j : ℕ, α j ↦ TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m)
      {y : (j : ℕ) → α j | ∀ j : ℕ, y j ∈ A j} n (d ^ m) p (|B| ^ m) (TensorChain.pure f m) := by
  induction m with
  | zero =>
    -- The empty tensor is `1` for every family, in particular for `y = 0`.
    rw [pow_zero, pow_zero]
    exact single 0 (by simp)
  | succ m ih =>
    -- Tensor the first `m` factors with the last (`map_bilinear`), then merge a point `s` for the
    -- former and a pair `t` for the latter by updating the coordinates `2 m`, `2 m + 1` of `s`.
    let w (y : ∀ j : ℕ, α j) : TensorChain F m :=
      TensorChain.pure (fun i : ℕ ↦ v i (y (2 * i), y (2 * i + 1))) m
    have h_tensor : IsAdmissibleCombination
        (fun x : (∀ j : ℕ, α j) × α (2 * m) × α (2 * m + 1) ↦ v m x.2 ⊗ₜ[ℂ] w x.1)
        ({y | ∀ j : ℕ, y j ∈ A j} ×ˢ A (2 * m) ×ˢ A (2 * m + 1)) n (d ^ m * d) p (|B| ^ m * |B|)
        (f m ⊗ₜ[ℂ] TensorChain.pure f m) :=
      (ih fun i hi ↦ hf i (by lia)).map_bilinear (TensorProduct.mk ℂ _ _).flip (hf m (by lia))
    -- By definition, the pure tensor of length `m + 1` is `f m ⊗ₜ` the one of length `m`.
    rw [pow_succ, pow_succ]
    refine h_tensor.of_eq_isOfFinOrder_smul fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
    let y : ∀ j : ℕ, α j := update (update s (2 * m) t.1) (2 * m + 1) t.2
    have h_init : w y = w s := TensorChain.pure_congr (by grind)
    refine ⟨1, .one, y, by grind [SetLike.mem_coe], ?_⟩
    change v m t ⊗ₜ[ℂ] w s = (1 : ℂ) • v m (y (2 * m), y (2 * m + 1)) ⊗ₜ[ℂ] w y
    simp [h_init, y]

/-!
## Moved vacua as admissible combinations

A translate of the vacuum moved by a finite unitary element is a multiple of a sum, over lattice
classes, of translates of the vacuum times roots of unity.
-/

section MovedVacuumComb

open Matrix Complex AddSubgroup Finset

/-- Let `E` be a CM field with Weil data, `V` a hermitian space over `E` with coordinates `n` and
signs `s`, and `ω` its Weil representation. Let `g` be a finite adelic unitary matrix, and factor as
`c * C` its multiplier `finMultiplier g = υ(det u) |det u|^(-1/2)`, with `υ` the splitting character
of the Weil data and `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. Translate the vacuum `vacElem` by `x`, with the
Heisenberg operator `finHeisenbergOp x`, and apply `ω (1, g)`. The result is a finite sum
`∑ r y • C • finHeisenbergOp y vacElem` over `y` in `A`, for any set `A` that contains all
`g (x + z)` with `z` in the lattice `Ôⁿ`. If `d c / ‖finMultiplier g‖ ^ 2` is integral at the primes
coprime to `q`, so is each `d * r y`. The proposition `p` is arbitrary: if under `p` all conjugates
`σ c` have absolute value at most `1`, then under `p` all `∑ ‖σ (r y)‖ ≤ 1`. -/
lemma New.Seesaw.isAdmissibleCombination_weil_vacElem {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) {q d : ℕ} {g : Gf E n} {x : n → 𝔸f E}
    {A : Set (n → 𝔸f E)} {p : Prop} {C c : ℂ} (hcC : c * C = finMultiplier g)
    (h_mem : ∀ z ∈ stdLattice E n, (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ A)
    (h_int : (d : ℂ) * (c / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q)
    (h_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ C • V.finHeisenbergOp y V.vacElem) A q d p 1
      (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  -- Let `H` be the group of lattice vectors that `g` keeps in the lattice. Its index is
  -- `‖finMultiplier g‖ ^ 2`, and `ω g vacElem` is a multiple of the sum of the translates of
  -- `vacElem` by `g z`, over representatives `z` of the classes modulo `H`.
  let M : Matrix n n (𝔸f E) := g
  let L : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let H : AddSubgroup L := (L.comap M.mulVecLin).addSubgroupOf L
  have h_index : ‖finMultiplier g‖ ^ 2 = H.index := norm_finMultiplier_sq g
  have h_index_ne : H.index ≠ 0 := fun h_zero ↦ by simp [h_zero, finMultiplier_ne_zero] at h_index
  have : Fintype (L ⧸ H) := fintypeOfIndexNeZero h_index_ne
  -- `ζ z` is the root of unity in the product of the translations by `g x` and `g z`.
  let ζ (z : L ⧸ H) : ℂ :=
    stdLattice.selfDualAddChar E (star stdLattice.traceOneAdele * star (M *ᵥ z.out) ⬝ᵥ M *ᵥ x)
  set a : ℂ := c / (‖finMultiplier g‖ : ℂ) ^ 2 with ha
  have h_sum : V.ω (1, g) (V.finHeisenbergOp x V.vacElem) =
      ∑ z : L ⧸ H, a • ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem := by
    rw [V.omega_finHeisenbergOp, V.omega_vacElem_sum, finsum_eq_sum_of_fintype, map_smul, map_sum,
      smul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [V.finHeisenbergOp_finHeisenbergOp, mulVec_add, smul_comm (ζ z), smul_smul _ C,
      div_mul_eq_mul_div c, hcC]
  -- There are `‖finMultiplier g‖ ^ 2` terms, so the absolute sum of the coefficients is `‖σ c‖`.
  have h_total (hp : p) (σ : ℂ ≃+* ℂ) : ∑ _z : L ⧸ H, ‖σ a‖ ≤ 1 := by
    calc ∑ _z : L ⧸ H, ‖σ a‖
        = H.index * (‖σ c‖ / H.index) := by
          simp [ha, ← ofReal_pow, h_index, ← Nat.card_eq_fintype_card, ← H.index_eq_card]
      _ = ‖σ c‖ := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_index_ne)
      _ ≤ 1 := h_size hp σ
  have h_comb : IsAdmissibleCombination
      (fun z : L ⧸ H ↦ ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem)
      (univ : Finset (L ⧸ H)) q d p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
    simpa only [h_sum] using .of_sum (fun _ _ ↦ h_int) h_total
  exact h_comb.of_eq_isOfFinOrder_smul fun z _ ↦
    ⟨ζ z, isOfFinOrder_ψf _, M *ᵥ (x + z.out), h_mem _ z.out.property, rfl⟩

end MovedVacuumComb

/-!
## Values of `schrodingerOp` as admissible combinations

By finite Fourier inversion, the operator attached to a function modulo `𝔪` sends a vector to an
admissible combination of translates.
-/

namespace New.Seesaw

open Ideal Fintype NumberField Modulus

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `𝔪` be a modulus of `E` (a nonzero ideal of `𝓞 E` prime to its conjugate) that divides
`g q`, for `g` in `𝓞 E` and a natural number `q`. Then the number of vectors over `𝓞 E / 𝔪` divides
a power of `q` times `N(g) ^ card n`, where `N(g)` is the absolute norm of the ideal `(g)`. -/
lemma card_residueRing_pi_dvd {g : 𝓞 E} {q : ℕ} (𝔪 : Modulus E) (hg : g * q ∈ 𝔪.ideal) :
    card (n → 𝔪.ResidueRing) ∣
      absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n) := by
  have h_norm : absNorm (span {g * q}) = absNorm (span {g}) * q ^ Module.finrank ℤ (𝓞 E) := by
    rw [← span_singleton_mul_span_singleton, map_mul, absNorm_span_natCast]
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp [absNorm_apply, Submodule.cardQuot_apply]
  rw [card_fun, h_card, pow_mul, ← mul_pow, ← h_norm]
  exact pow_dvd_pow_of_dvd (map_dvd absNorm (dvd_span_singleton.2 hg)) (card n)

omit [Fintype n] [DecidableEq n] in
/-- Let `𝔪` be a modulus of the CM field `E`, with `𝔪.places` the primes dividing it,
`𝔪.reduction : Ô → 𝓞 E / 𝔪` the reduction of integral finite adeles and `𝔪.generator` a chosen
finite idele generating its kernel. Divide a vector `z` of integral finite adeles by `𝔪.generator`,
set the components outside `𝔪.places` to `0` (multiplication by the idempotent `idem 𝔪.places`), and
apply complex conjugation `star`. If `d q ≡ 0` modulo `𝔪`, the result times `star d` is integral at
all places not dividing `q`. -/
lemma star_idem_smul_mem_translations {q : ℕ} (𝔪 : Modulus E) {d : Ô E}
    (hd : 𝔪.reduction (d * q) = 0) (z : n → Ô E) :
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z : n → 𝔸f E) ∈
      translations n q (star (d : 𝔸f E)) := by
  intro i w hw
  have h_dq : (↑𝔪.generator⁻¹ : 𝔸f E) * (d * q) ∈ Ô E := by
    simpa using (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (d * q)).1 hd
  -- Let `t` be `star d` times the entry. Then `q t` is the conjugate of an integral adele, and
  -- `q` is a unit at `w`.
  let t : 𝔸f E := star (d : 𝔸f E) * star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (z i : 𝔸f E)))
  have h_eq : q * t = star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (d * q) * (z i : 𝔸f E))) := by
    simp only [t, star_mul', star_natCast]
    ring
  have h_int : q * t ∈ Ô E := by
    simpa only [h_eq] using star_mem_Ô (mul_mem (idem_mem_Ô _) (mul_mem h_dq (z i).2))
  have h_unit : Valued.v ((q : 𝔸f E) w) = 1 := by simpa using v_algebraMap_eq_one hw
  calc Valued.v (t w) = Valued.v ((q : 𝔸f E) w * t w) := by rw [map_mul, h_unit, one_mul]
    _ ≤ 1 := mem_Ô.1 h_int w

/-- Let `E` be a CM field with Weil data (the choices that fix the Weil representation), `V` a
hermitian space over `E` with coordinates `n` and signs `s`, and `𝒮 V` the space of its Weil
representation, on which a finite adelic vector `y` acts by the Heisenberg operator
`finHeisenbergOp y`. Let the modulus `𝔪` divide `g q` and `d q`. Let `v` be the image of `u` under
`projOn 𝔪.places`, the mean of the `finHeisenbergOp y` over the integral `y` supported at the primes
dividing `𝔪` and their conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral
away from `q`, read on finite adelic vectors by `liftFn`. The operator `V.schrodingerOp` attached to
it sends `u` to a finite sum `∑ r y • finHeisenbergOp y v` over vectors `y` with `star d • y`
integral away from `q`. Each `N(g) ^ card n * r y` is integral away from `q`, with `N(g)` the
absolute norm of `(g)`. If under the proposition `p` all `∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms
`σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp_of_reduction {g : 𝓞 E} {q : ℕ} [WeilData E]
    {s : n → ℤˣ} (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop}
    {B : ℝ} {u v : 𝒮 V} (hg : g * q ∈ 𝔪.ideal)
    (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) {d : Ô E} (hd : 𝔪.reduction (d * q) = 0) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (d : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
  -- Expand `Ψ` in indicators of points. The vector `δ a` given by the indicator of `a` is a mean
  -- of roots of unity times translates of `v` (`schrodingerOp_single_eq_mean_translate_projOn`).
  obtain ⟨z, hz⟩ : ∃ z : (n → 𝔪.ResidueRing) → n → Ô E, ∀ b, 𝔪.reduction ∘ z b = b :=
    𝔪.reduction_surjective.comp_left.hasRightInverse
  have h_root (c : 𝔪.ResidueRing) : IsOfFinOrder (𝔪.primAddChar c) := by
    obtain ⟨x, rfl⟩ := 𝔪.reduction_surjective c
    simpa only [primAddChar_reduction, stdLattice.selfDualAddChar_apply] using isOfFinOrder_ψf _
  let δ (a : n → 𝔪.ResidueRing) : 𝒮 V := V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) u
  let y (b : n → 𝔪.ResidueRing) : n → 𝔸f E :=
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z b)
  have hy (b : n → 𝔪.ResidueRing) : y b ∈ translations n q (star (d : 𝔸f E)) :=
    star_idem_smul_mem_translations 𝔪 hd (z b)
  let c : ℂ := (card (n → 𝔪.ResidueRing) : ℂ)⁻¹
  have hc_int : ↑(absNorm (span {g}) ^ card n) * c ∈ integralAway q :=
    div_mem_integralAway (card_residueRing_pi_dvd 𝔪 hg)
  have h_point (a : n → 𝔪.ResidueRing) :
      IsAdmissibleCombination (fun y ↦ V.finHeisenbergOp y v) (translations n q (star (d : 𝔸f E))) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
    let w (b : n → 𝔪.ResidueRing) : 𝒮 V := 𝔪.primAddChar (-a ⬝ᵥ b) • V.finHeisenbergOp (y b) v
    have h_mean : δ a = ∑ b : n → 𝔪.ResidueRing, c • w b := by
      simp only [δ, c, w, y, 𝔪.schrodingerOp_single_eq_mean_translate_projOn V u a hz, huv]
    have h_comb : IsAdmissibleCombination w (Finset.univ : Finset (n → 𝔪.ResidueRing)) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
      simpa only [h_mean] using .of_sum (fun _ _ ↦ hc_int) (by simp [c])
    exact h_comb.of_eq_isOfFinOrder_smul fun b _ ↦
      ⟨𝔪.primAddChar (-a ⬝ᵥ b), h_root _, y b, hy b, rfl⟩
  have h_sum : V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u = ∑ a : n → 𝔪.ResidueRing, Ψ a • δ a := by
    conv_lhs => rw [pi_eq_sum_univ' Ψ]
    simp [δ]
  have h_comb : IsAdmissibleCombination δ (Finset.univ : Finset (n → 𝔪.ResidueRing)) q 1 p B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
    simpa only [h_sum] using .of_sum (by simpa using fun a ↦ hΨ_int a) hΨ_size
  exact h_comb.bind _ 1 (fun a _ ↦ h_point a) (by simp) (by simp)

/-- The case `d = g` of `isAdmissibleCombination_schrodingerOp_of_reduction`. Let `V` be a hermitian
space over the CM field `E`, `u` a vector of its Weil representation `𝒮 V`, and `𝔪` a modulus that
divides `g q`. Let `v` be the mean `projOn 𝔪.places u` of the Heisenberg translates
`finHeisenbergOp y u` over the integral `y` supported at the primes dividing `𝔪` and their
conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral away from `q`. The
operator `V.schrodingerOp` attached to `Ψ` sends `u` to a finite sum `∑ r y • finHeisenbergOp y v`
over vectors `y` with `star g • y` integral away from `q`, and each `N(g) ^ card n * r y` is
integral away from `q`, with `N(g)` the absolute norm of `(g)`. If under the proposition `p` all
`∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms `σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp {g : 𝓞 E} {q : ℕ} [WeilData E] {s : n → ℤˣ}
    (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop} {B : ℝ} {u v : 𝒮 V}
    (hg : g * q ∈ 𝔪.ideal) (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (algebraMap (𝓞 E) (Ô E) g : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) :=
  isAdmissibleCombination_schrodingerOp_of_reduction V 𝔪 hg hΨ_int hΨ_size huv
    (by simpa using Quotient.eq_zero_iff_mem.2 hg)

end New.Seesaw

end

end GrhPort0

-- New.UpperBound.Objects.Columns
section GrhPort1

/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

namespace New

open Matrix GeneralLinearGroup Fintype WeilData Exchange Finset Gf stdLattice Space Seesaw
  SemilocalField
open scoped TensorProduct

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime]
  {m : Type} [Fintype m] [DecidableEq m]

omit [WeilData E] in
/-- The component at a finite place `w` of the scalar element `ν` is the scalar matrix `ν w`. -/
@[simp] lemma scalarFin_atPlace (ν : unitary (𝔸f E)) (w : FinPlace E) :
    ((scalarFin n ν).atPlace w).1 = diagonal fun _ : n ↦ ν.1 w :=
  diagonal_map rfl

/-- Let `ν`, `ν'` be finite adeles of norm one. The Weil action with characters `a`, `b` of the pair
of scalar matrices `(ν, ν')` on the finite part for the standard spaces on `n` and `n'` is the value
of the character `pairChar a b`, `(g, h) ↦ a (det h) * (b (det g))⁻¹`, at this pair, times the
action with trivial characters of the pair of scalar matrices `(1, ν' / ν)`. -/
lemma Seesaw.pairWeilFinite_scalarFin (a b : AutChar E) (ν ν' : unitary (𝔸f E)) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (scalarFin n ν, scalarFin n' ν') =
      pairChar (s := 1) (s' := 1) a b ((1, scalarFin n ν), 1, scalarFin n' ν') •
        pairWeilFinite (stdSpace E n) (stdSpace E n') 1 1 (1, scalarFin n' (ν' / ν)) := by
  -- The characters factor out, and on `Hom` both pairs of scalars act by the scalar `ν' / ν`.
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, scalarFin n ν), 1, scalarFin n' ν') =
      G.onHom (s := 1) (s' := 1) ((1, (1 : Gf E n)), 1, scalarFin n' (ν' / ν)) := by
    rw [← map_one (scalarFin n), G.onHom_scalarFin, G.onHom_scalarFin, div_one]
  ext v x
  simp [pairWeil, h_onHom]

variable {E n : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} in
variable (n) in
/-- The finite adelic matrix whose last column is `-y / N` at the places of `P` and zero at the
other places, and whose other columns are zero. -/
abbrev Seesaw.poleColumn (y : n' → P → ZMod N) : n' × (n ⊕ Unit) → 𝔸f E :=
  fun p ↦ if p.2.isRight then -residueOverN (y p.1) else 0

variable (m) in
/-- The finite adelic matrix whose last row is the conjugate of `-y / N`, supported at the
conjugates of the places of `P`, and whose other rows are zero. -/
abbrev Seesaw.poleRow (y : n' → P → ZMod N) : (m ⊕ Unit) × n' → 𝔸f E :=
  fun p ↦ if p.1.isRight then -star (residueOverN (y p.2)) else 0

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fact N.Prime] in
/-- The entries of `poleColumn n y` vanish at the places outside `P`. -/
lemma Seesaw.poleColumn_apply_eq_zero (y : n' → P → ZMod N) (k : n' × (n ⊕ Unit)) (w : FinPlace E)
    (hw : w ∉ P) : poleColumn n y k w = 0 := by
  simp [poleColumn, apply_ite, ite_apply, hw]

omit [WeilData E] [Fintype n'] [DecidableEq n'] [Fact N.Prime] [Fintype m] [DecidableEq m] in
/-- The entries of `poleRow m y` vanish at the places whose conjugate is outside `P`. -/
lemma Seesaw.poleRow_apply_eq_zero (y : n' → P → ZMod N) (k : (m ⊕ Unit) × n') (w : FinPlace E)
    (hw_star : star w ∉ P) : poleRow m y k w = 0 := by
  simp [poleRow, apply_ite, ite_apply, hw_star]

open scoped Classical in
variable (n n' P N m) in
/-- For a double lift, the sum over the vectors `y / N` with at most simple poles at `P`, modulo
integral vectors, of the translation of the first datum by the last column `-y / N` and of the
second by the last row `-ȳ / N`. -/
def Seesaw.doubleLiftGluing : Module.End ℂ
    (((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart ⊗[ℂ]
      ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :=
  ∑ y : n' → P → ZMod N,
    TensorProduct.map (heisenbergFinPart _ (poleColumn n y)) (heisenbergFinPart _ (poleRow m y))

/-- The projection `V.projOn S` on the vacuum at the places of `S` and their conjugates, restricted
to the finite part of the data space of `V`. -/
abbrev Space.vacuumProjFinPart {s : n → ℤˣ} (V : Space E n s) (S : Set (FinPlace E)) :
    Module.End ℂ V.finitePart :=
  (V.projOn S).toLinearMap.restrict fun _ ↦ projOn_mem_finitePart

namespace IsSplitLevel

/-- The character `g ↦ χ (det g) |det g| ^ (-k / 2)` of `GL n` over `LocProd P`, the product of the
completions of `E` at the places of `P`. -/
def detCharAt (χ : HeckeChar E) (k : ℕ) : GL n (LocProd P) →* ℂˣ :=
  (localChar P χ (-k)).toUnitHom.comp det

/-- The operator `v ↦ Ψ ⊗ v` of the Schrödinger model at `P` on the finite part for the standard
spaces on `n` and `n'`, as a linear function of the function `Ψ` of matrices over `LocProd P`. Here
`Ψ` is read as a function of finite adelic matrices through their components at `P`. -/
def schrodingerOpAt [_h : IsSplitLevel P N] : (Matrix n' n (LocProd P) → ℂ) →ₗ[ℂ]
    Module.End ℂ ((stdSpace E n).hom (stdSpace E n')).finitePart :=
  LinearMap.mk₂ ℂ
    (fun Ψ v ↦ ⟨_, schrodingerOp_mem_finitePart P (Ψ ∘ fun T ↦ (vecToMatrix T).map (evalPlaces P))
      v.2⟩)
    (by simp [Pi.add_comp]) (by simp [Pi.smul_comp]) (by simp) (by simp)

variable [h : IsSplitLevel P N]

/-- The element of the finite adelic unitary group that is supported above `N` and has the given
components at `P`. -/
def embedGL : GL n (LocProd P) →* Gf E n :=
  (ofSplitPlaces h.star_notMem).comp (.pi fun w ↦ map (Pi.evalRingHom _ w))

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma atPlaces_embedGL (g : GL n (LocProd P)) : atPlaces P (embedGL g) = g := by
  ext i j w : 3
  have h_at : (embedGL g).atPlace w = GeneralLinearGroup.map (Pi.evalRingHom _ w) g :=
    atPlace_ofSplitPlaces star_notMem _ w
  exact congrArg (fun k : GL n (LocField w.1) ↦ k i j) h_at

open scoped Classical in
omit [WeilData E] in
/-- At a place `w` of `P`, the component `atPlace w` of `embedGL (h.diagN n S)` is
`diag (1, …, 1, N)` if `w` is in `S`, and `1` otherwise. -/
lemma atPlace_embedGL_diagN (w : P) : (embedGL (h.diagN n S)).atPlace w =
    diagGL fun i : n ⊕ Unit ↦
      if i.isLeft then 1 else if ↑w ∈ S then .mk0 (N : LocField w.1) NeZero.out else 1 :=
  (atPlace_ofSplitPlaces star_notMem _ w).trans (by simp [diagN, Units.ext_iff])

omit [WeilData E] [Fact N.Prime] in
lemma embedGL_mem_supportedOn (g : GL n (LocProd P)) : embedGL g ∈ supportedOn n P :=
  ofSplitPlaces_mem_supportedOn star_notMem _

include h

section

omit [WeilData E] [Fact N.Prime]

lemma isConjDisjoint : Set.IsConjDisjoint (E := E) P := by grind [star_notMem]

lemma natCast_level_mem : ∀ w ∈ P, ↑N ∈ w.1 := fun w hw ↦ (h.natCast_mem_iff w).2 (.inl hw)

/-- Let `P` hold one place of each conjugate pair above the prime `N` (`IsSplitLevel P N`). An
element `g` of the finite adelic unitary group whose component at `P` is an integral invertible
matrix `a` (through `inclGL`) is integral at all places above `N`, that is,
`g ∈ integralAbove n N`. -/
lemma mem_integralAbove_of_inclGL_eq {g : Gf E n} {a : GL n (O (F := LocProd P))}
    (ha : inclGL a = atPlaces P g) : g ∈ integralAbove n N := by
  intro w hw
  have h_at (u : FinPlace E) (hu : u ∈ P) : g.atPlace u ∈ localIntGL n u :=
    let ⟨h_int, h_inv⟩ := mem_intGL.1 (⟨a, ha⟩ : atPlaces P g ∈ intGL n O)
    mem_intGL.2 ⟨fun i j ↦ h_int i j ⟨u, hu⟩ ⟨⟩, fun i j ↦ h_inv i j ⟨u, hu⟩ ⟨⟩⟩
  -- A place above `N` or its conjugate lies in `P`, and integrality passes to the conjugate.
  exact ((h.natCast_mem_iff w).1 hw).elim (h_at w) (atPlace_star_mem_iff.1 <| h_at _ ·)

end

section

omit [WeilData E]

/-- Let `x` be the component at `P` of `N u`, assumed integral. Its reduction modulo `N` is `c`
exactly when `u - c / N` is integral at `P`, with `c / N = residueOverN c`. -/
lemma reduction_eq_iff_idem_mul_mem {x : O (F := LocProd P)} {c : P → ZMod N} {u : 𝔸f E}
    (hx : x.1 = evalPlaces P (N * u)) :
    h.reduction x = c ↔ idem P * (u - residueOverN c) ∈ Ô E := by
  simp +contextual [hx, reduction_eq_iff, sub_div, idem_mul_mem_Ô, NeZero.ne]

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`), and let `w` be in `P`. Let `ν` be an integral finite adele of norm one that
is `1` away from `w` and `w̄`. Then there is a unit `x` of the integers at `P`, with reduction `1`
modulo `N` at the places of `P` other than `w`, such that the scalar matrix `ν` is the unitary
element `embedGL` supported above `N` whose component at `P` is the scalar matrix `x`. -/
lemma exists_embedGL_scalar_eq_scalarFin [h : IsSplitLevel P N] {ν : unitary (𝔸f E)} (w : P)
    (h_int : ν.1 ∈ Ô E) (h_supp : ∀ v : FinPlace E, v ≠ w.1 → star v ≠ w.1 → ν.1 v = 1) :
    ∃ x : (O (F := LocProd P))ˣ, (∀ v : P, v ≠ w → h.reduction x v = 1) ∧
      h.embedGL (inclGL (scalar n x)) = scalarFin n ν := by
  -- `x` is the component of `ν` at `P`; its inverse is the component of `star ν`.
  have h_inv : evalPlaces P ν.1 * evalPlaces P (star ν.1) = 1 := by
    rw [← map_mul, ν.property.right, map_one]
  let x : (O (F := LocProd P))ˣ :=
    .mkOfMulEqOne ⟨_, evalPlaces_mem_O _ h_int⟩ ⟨_, evalPlaces_mem_O _ (star_mem_Ô h_int)⟩
      (Subtype.ext h_inv)
  refine ⟨x, fun v hv ↦ ?_, eq_of_supportedOn (embedGL_mem_supportedOn _) ?_ ?_⟩
  · -- `P` contains no pair of conjugate places, so `v` is neither `w` nor its conjugate.
    have h_one : ν.1 v = 1 := h_supp v (by grind) (by grind [star_notMem])
    have h_residue : residueAt v (x : O (F := LocProd P)) = 1 :=
      (congrArg (IsLocalRing.residue (LocInt v.1)) (Subtype.ext h_one)).trans (map_one _)
    exact (residueEquiv v).map_eq_one_iff.2 h_residue
  · simp +contextual (disch := grind) [Units.ext_iff, h_supp]
  · simp [x, Subtype.forall', embedGL, Units.ext_iff]

omit h [DecidableEq n] [DecidableEq n'] in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`), so that `residueEquiv` identifies the residue fields at `P` with `ZMod N`.
Let `f` be a function of matrices modulo `N`, and `h.liftFn f` the function of matrices at `P` that
is `f` of the reduction on integral matrices and zero elsewhere. Evaluated on finite adelic matrices
through their components at `P`, it is the residue datum of `f`: the value of `f` at the residues
at `P` if the matrix is integral there, and zero otherwise. -/
lemma liftFn_eq_residueDatum [h : IsSplitLevel P N] (f : Matrix n' n (P → ZMod N) → ℂ) :
    (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦ (vecToMatrix T).map (evalPlaces P)) =
    residueDatum (fun w : P ↦ w.1) fun T : (w : P) → Matrix n' n (ResField w.1) ↦
      f (of fun (i : n') (j : n) (w : P) ↦ residueEquiv w (T w i j)) := by
  classical
  -- The conditions of integrality at `P` agree, and on integral entries so do the residue maps.
  refine funext fun x ↦ .symm (dite_congr ?_ (fun h_int ↦ ?_) (by simp))
  · simpa [mem_O_locProd] using
      ⟨fun h_int i j w hw ↦ h_int w hw i j, fun h_int w hw i j ↦ h_int i j w hw⟩
  · congr!
    exact congrArg _ (dite_eq_left _)

/-- The composite of `h.liftFn f` with the map sending `T` to the entrywise image of `vecToMatrix T`
under `evalPlaces P` is a Schwartz–Bruhat function at `P`. -/
instance isSchwartzBruhat_liftFn (f : Matrix n' n (P → ZMod N) → ℂ) :
    IsSchwartzBruhat P (h.liftFn f ∘ fun T : n' × n → 𝔸f E ↦
      (vecToMatrix T).map (evalPlaces P)) := by
  simpa [liftFn_eq_residueDatum] using
    isSchwartzBruhat_residueDatum (w := fun w : P ↦ w.1) _ (by grind [star_notMem])

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). Let `f` be a function of matrices modulo `N`, and `h.liftFn f` the function of
matrices at `P` that is `f` of the reduction on integral matrices and zero elsewhere. For invertible
matrices `g` and `k` at `P`, the function `T ↦ h.liftFn f (k⁻¹ T g)` of finite adelic matrices, read
through their components at `P`, is Schwartz–Bruhat at `P`. -/
lemma isSchwartzBruhat_liftFn_mul [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (k : GL n' (LocProd P)) :
    IsSchwartzBruhat P fun T : n' × n → 𝔸f E ↦
      h.liftFn f (k⁻¹.val * (vecToMatrix T).map (evalPlaces P) * g.val) := by
  rw [← atPlaces_embedGL g, ← atPlaces_embedGL k]
  -- The substitution `T ↦ k⁻¹ T g` is multiplication of the vector `T` by an invertible matrix.
  let M := (G.onHom (s := 1) (s' := 1) ((1, embedGL g), 1, embedGL k)).2⁻¹.1
  simpa only [M, onHom_snd_inv_mulVec, vecToMatrix_matrixToVec, Matrix.map_mul, Function.comp_def]
    using!
    (h.isSchwartzBruhat_liftFn f).comp_mulVec M

end

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). Let `Ψ = liftFn f` be `f` of the reduction modulo `N` on integral matrices at
`P` and zero elsewhere. Let `v` lie in the finite part of the Schwartz space of
`(stdSpace E n).hom (stdSpace E n')`, the matrices between the standard definite spaces, and let
`Ψ ⊗ v = schrodingerOpAt Ψ v` in the Schrödinger model at `P`. The Weil action `pairWeilFinite` with
characters `a`, `b` of the unitary elements above `N` with components `g`, `k` at `P` turns `Ψ ⊗ v`
into `(T ↦ Ψ (k⁻¹ T g)) ⊗ v`, times a scalar. The scalar is a quotient of values of
`detCharAt χ l : x ↦ χ (det x) |det x| ^ (-l / 2)`, for `χ = c.spaceChar l` the base change of `c`
divided by `υ ^ l`, with `υ` the splitting character: the value at `k` for `c = a`, `l = card n`,
over the value at `g` for `c = b`, `l = card n'`. -/
lemma pairWeilFinite_schrodingerOpAt [h : IsSplitLevel P N] (g : GL n (LocProd P))
    (f : Matrix n' n (P → ZMod N) → ℂ) (a b : AutChar E) (k : GL n' (LocProd P))
    (v : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    pairWeilFinite (stdSpace E n) (stdSpace E n') a b (h.embedGL g, h.embedGL k)
        (h.schrodingerOpAt (h.liftFn f) v) =
      ((detCharAt (b.spaceChar (card n')) (card n') g)⁻¹ *
          detCharAt (a.spaceChar (card n)) (card n) k) •
        h.schrodingerOpAt
          (fun T : Matrix n' n (LocProd P) ↦ h.liftFn f (k⁻¹.val * T * g.val)) v := by
  -- Read `g` and `k` on the right as the components at `P` of their lifts; then this is
  -- `pairWeil_schrodingerOp_of_mem_supportedOn`.
  nth_rw 2 3 [← atPlaces_embedGL g, ← atPlaces_embedGL k]
  ext1
  simp [schrodingerOpAt, detCharAt, pairWeil_schrodingerOp_of_mem_supportedOn, h.isConjDisjoint,
    embedGL_mem_supportedOn,
    -coe_units_inv, -atPlaces_embedGL]
  -- The two functions of matrices agree, and the two scalars differ only in notation.
  congr 1
  simp [-atPlaces_embedGL, field]

omit h [Fact N.Prime] in
/-- Let `P` hold one place of each conjugate pair above `N`, all unramified of degree one
(`IsSplitLevel P N`), and let the base change of `a` be unramified at every place of `P`. Let
`χ = a.spaceChar i` be this base change divided by the `i`-th power of the splitting character `υ`.
The character `detCharAt χ k: x ↦ χ (det x) |det x| ^ (-k / 2)` of the invertible matrices at `P` is
trivial on those that are invertible over the integers, which `inclGL` includes. -/
lemma detCharAt_inclGL [_h : IsSplitLevel P N] (a : AutChar E)
    (h_unr : ∀ w ∈ P, CharUnramifiedAt a.baseChange.finPart w) (i k : ℕ)
    (g : GL n (O (F := LocProd P))) : detCharAt (a.spaceChar i) k (inclGL g) = 1 := by
  -- The determinant is a unit at each place of `P`, where both characters in `spaceChar` are
  -- unramified.
  have h_unit : ∀ w : P, Valued.v ((g.val.det : LocProd P) w) = 1 :=
    isIntegralUnit_iff_v_eq_one.1 (isIntegralUnit_iff_isUnit.2 g.det.isUnit)
  have h_space (w : P) (u : (LocField w.1)ˣ) (hu : Valued.v u.val = 1) :
      (a.spaceChar i).finPart (locIdele w.1 u) = 1 := by
    simp [AutChar.spaceChar, h_unr w w.property u hu, charUnramifiedAt_upsilon w.1 u hu]
  ext
  simp [detCharAt, localChar, g.map_det, norm_locField_eq_q_zpow, h_unit, h_space]

section

omit [WeilData E]

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). The character `detCharAt χ k` is `g ↦ χ (det g) |det g| ^ (-k / 2)` over the
completions at `P`, and `h.diagN n S` is `diag (1, …, 1, N)` at `P ∩ S` and `1` at `P \ S`. For an
embedding `ι` of `ℂ` into `ℂ_[N]` and `k ≤ k'`, the `N`-adic size of `detCharAt χ k'` at this matrix
is at most that of `detCharAt χ k`, whatever the sizes of the two matrices. -/
lemma norm_detCharAt_diagN_anti [h : IsSplitLevel P N] {ι : ℂ →+* ℂ_[N]} {χ : HeckeChar E}
    {k k' : ℕ} (hk : k ≤ k') :
    ‖ι (detCharAt χ k' (h.diagN n S))‖ ≤ ‖ι (detCharAt χ k (h.diagN n' S))‖ := by
  classical
  -- The local determinant `d w` is `N` or `1`, of norm `N⁻¹` or `1`; the square root of this norm
  -- has `N`-adic size at least `1`, and it occurs with the exponent `-k`.
  let d (w : P) : (LocField w.1)ˣ := if ↑w ∈ S then .mk0 N NeZero.out else 1
  have hd_one_le (w : P) : 1 ≤ ‖ι √‖(d w).1‖‖ := by
    rw [← one_le_sq_iff₀ (by simp), ← norm_pow, ← map_pow]
    norm_cast
    by_cases hw : ↑w ∈ S
    · simp [d, hw, norm_locField_eq_q_zpow, h.q_eq, h.v_natCast, norm_p_eq_inv, NeZero.one_le,
        NeZero.ne]
    · simp [d, hw]
  -- In every rank the value is a product over `P` of local factors at the determinants `d w`.
  have h_norm {r : Type} [Fintype r] [DecidableEq r] (l : ℕ) :
      ‖ι (detCharAt χ l (h.diagN r S))‖ = ∏ w : P,
        ‖ι (χ.finPart (locIdele w.1 (d w)) : ℂ)‖ * (‖ι √‖(d w).1‖‖ ^ l)⁻¹ := by
    have h_det : (detCharAt χ l (h.diagN r S) : ℂ) =
        localChar P χ (-l) (MulEquiv.piUnits.symm d : (LocProd P)ˣ) := by
      simp [diagN, detCharAt, d]
    have h_component (w : P) : Units.map (Pi.evalMonoidHom (fun v : P ↦ LocField v.1) w)
        (MulEquiv.piUnits.symm d) = d w := rfl
    simp [h_det, localChar, h_component]
  rw [h_norm, h_norm]
  gcongr with w
  · simp
  · exact hd_one_le w

open scoped Classical in
/-- The matrix `diag (1, …, 1, N)` at all of `P` is the product of those at `P \ S` and at `S`. -/
lemma diagN_eq_sdiff_mul (S : Finset (FinPlace E)) : h.diagN n P = diagN n (P \ S) * diagN n S := by
  simp +contextual [diagN, ← map_mul, Pi.mul_def]

omit h in
/-- Let `P` hold one place of each conjugate pair above the prime `N`, all unramified of degree one
(`IsSplitLevel P N`). An adele is integral at `P` if it lies in the integral adeles `Ô E` after
multiplication by `idem P`, the adele that is `1` at `P` and `0` elsewhere. If `N z` is integral at
`P`, then `z - y / N` is integral at `P` for exactly one class `y` modulo `N`, and otherwise for
none. -/
lemma exists_sub_residueOverN_mem_iff [h : IsSplitLevel P N] (z : 𝔸f E) :
    ∃ b : P → ZMod N, ∀ y : P → ZMod N,
      idem P * (z - residueOverN y) ∈ Ô E ↔ idem P * ((N : 𝔸f E) * z) ∈ Ô E ∧ b = y := by
  -- `b` is the residue of `N z` at `P` when `N z` is integral there.
  let x : O (F := LocProd P) := Function.invFun Subtype.val (evalPlaces P (N * z))
  refine ⟨h.reduction x, fun y ↦ ?_⟩
  -- If `z - y / N` is integral at `P`, so is `N z = N (z - y / N) + y`.
  have h_int (hz : idem P * (z - residueOverN y) ∈ Ô E) : idem P * ((N : 𝔸f E) * z) ∈ Ô E := by
    simpa [mul_sub, mul_div_cancel₀, mem_O_locProd, idem_mul_mem_Ô, idem_apply, NeZero.ne] using
      add_mem (nsmul_mem (evalPlaces_mem_O _ hz) N)
        (mem_O_locProd.2 fun w ↦ natCast_mem (LocInt _) (y w).val)
  refine (iff_and_self.2 h_int).trans (and_congr_right fun hz ↦ ?_)
  have hx : x.1 = evalPlaces P (N * z) :=
    Function.invFun_eq (by simpa [mem_O_locProd, idem_mul_mem_Ô] using hz)
  exact (reduction_eq_iff_idem_mul_mem hx).symm

/-- The finite adele `residueOverN y`, which is `y w / N` at each `w ∈ P` and `0` elsewhere,
multiplied on the left by its conjugate `star (residueOverN y)`, is zero. -/
lemma star_residueOverN_mul_self (y : P → ZMod N) : star (residueOverN y) * residueOverN y = 0 := by
  rw [← idem_mul_residueOverN y, star_mul', mul_mul_mul_comm, mul_comm (star (idem _)),
    idem_mul_star h.isConjDisjoint, zero_mul]

end

section Glued

omit h

omit [WeilData E] [Fact N.Prime] in
/-- The idempotent of the places in `P` and their conjugates is that of the places in `S` and their
conjugates, both being the places above `N`. -/
lemma idem_add_star_eq [hP : IsSplitLevel P N] (hS : IsSplitLevel S N) :
    (idem P + star (idem P) : 𝔸f E) = idem S + star (idem S) := by
  ext w
  simp [idem_apply]
  grind [hP.star_notMem w, hS.star_notMem w, hP.natCast_mem_iff w, hS.natCast_mem_iff w]

omit [WeilData E] in
/-- Let `P` and `S` each hold one place of every conjugate pair above the prime `N`, all unramified
of degree one (`IsSplitLevel`). Let `y / N = residueOverN y` run over the classes with simple poles
at `S`. Let `p` be `N` at `S` and `1` elsewhere, so that `N + 1 - p` is `1` at `S` and `N`
elsewhere. If `t p` and `(N + 1 - p) s` are integral at `P`, then `t - y / N` and `s - ȳ / N` are
both integral at `P` for exactly one class `y`; otherwise for none. -/
lemma exists_sub_mem_and_sub_star_mem_iff [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    {p : 𝔸f E} (hp : p = 1 + idem S * ((N : 𝔸f E) - 1)) (t s : 𝔸f E) :
    ∃ b : S → ZMod N, ∀ y : S → ZMod N,
      idem P * (t - residueOverN y) ∈ Ô E ∧ idem P * (s - star (residueOverN y)) ∈ Ô E ↔
        (idem P * (t * p) ∈ Ô E ∧ idem P * (((N : 𝔸f E) + 1 - p) * s) ∈ Ô E) ∧ b = y := by
  -- Integrality of an adele and its conjugate at `P` means integrality at all places above `N`.
  have h_closure (x : 𝔸f E) : idem P * x ∈ Ô E ∧ idem P * star x ∈ Ô E ↔
      idem S * x ∈ Ô E ∧ idem S * star x ∈ Ô E := by
    grind [IsSplitLevel, star_star, idem_mul_mem_Ô, v_star_apply]
  -- `b` is the class at `S` of the adele `z` that is `t` on `P` and `s̄` on the conjugates of `P`.
  let z : 𝔸f E := idem P * t + star (idem P * s)
  obtain ⟨b, hb⟩ := hS.exists_sub_residueOverN_mem_iff z
  refine ⟨b, fun y ↦ ?_⟩
  -- Apply this to `z - y / N` and to `p z`.
  have h_sub := h_closure (z - residueOverN y)
  have h_mul := h_closure (p * z)
  simp only [z, hp, star_sub, star_add, star_mul', star_star, star_one, star_natCast] at h_sub h_mul
  grind [hb y, idem_mul_star hP.isConjDisjoint, idem_mul_star hS.isConjDisjoint,
    hP.idem_add_star_eq hS, idem_mul_residueOverN, idem_mul_self, star_mul']

open scoped Classical in
/-- Let `P` and `S` each hold one place of every conjugate pair above the prime `N`, all unramified
of degree one (`IsSplitLevel`); neither need contain the other. Translate the indicators of the
matrices integral at `P`, in the Schrödinger model at `P`, by `poleColumn` and `poleRow` (last
column `-y / N` at `S`, last row its conjugate). The products of their values at `T` and `R`, summed
over `y`, give `gluedDatum T' R'` at `T' = T diag (1, …, 1, N)_S` and
`R' = diag (1, …, 1, N)_{P \ S} R`. This is zero unless `T'` and `R'` are integral at `P`, and then
it is `ψ_N c`, where `c` is the residue modulo `N` at `P` of the entry of `R' T'` in the last row
and last column. Here `ψ_N c = ψ₀ (-c / N)` (`psiN`), with `ψ₀` the additive character
`stdLattice.selfDualAddChar E`. So the sum is supported on the pairs `(T, R)` that are integral at
`P` up to simple poles in the last column of `T` at `P ∩ S` and in the last row of `R` at
`P \ S`. -/
lemma sum_translate_eq_gluedDatum [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (T : n' × (n ⊕ Unit) → 𝔸f E) (R : (m ⊕ Unit) × n' → 𝔸f E) :
    ∑ y : n' → S → ZMod N,
        schrodingerAct P (poleColumn n y) (boxIndicator (n' × (n ⊕ Unit)) P) T *
          schrodingerAct P (poleRow m y) (boxIndicator ((m ⊕ Unit) × n') P) R =
      hP.gluedDatum ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
        ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P)) := by
  -- Let `t` be the last column of `T` and `r` the last row of `R`. At most one class `b` makes
  -- `t - b / N` and `r - b̄ / N` integral at `P`, and its term is `ψ₀ (-r ⬝ t)`.
  let j : 𝔸f E := idem P
  let p : 𝔸f E := 1 + idem S * ((N : 𝔸f E) - 1)
  have h_class (i : n') : ∃ b : S → ZMod N, ∀ y : S → ZMod N,
      j * (T (i, .inr ()) - residueOverN y) ∈ Ô E ∧
        j * (R (.inr (), i) - star (residueOverN y)) ∈ Ô E ↔
      (j * (T (i, .inr ()) * p) ∈ Ô E ∧ j * ((N + 1 - p) * R (.inr (), i)) ∈ Ô E) ∧ b = y :=
    hP.exists_sub_mem_and_sub_star_mem_iff hS rfl _ _
  choose b hb using h_class
  have hD_S : (diagN n S).val = diagonal fun i ↦ evalPlaces P (if i.isLeft then 1 else p) := by
    simp +contextual [diagN, funext_iff, apply_ite, p, idem_apply]
  have hD_PS : (diagN m (P \ S)).val =
      diagonal fun i ↦ evalPlaces P (if i.isLeft then 1 else N + 1 - p) := by
    simp +contextual [diagN, funext_iff, apply_ite, p, idem_apply]
  have h_int (x : 𝔸f E) : evalPlaces P x ∈ O ↔ j * x ∈ Ô E := by
    simp [j, mem_O_locProd, idem_mul_mem_Ô]
  have h_norm (i : n') : star (residueOverN (b i)) * residueOverN (b i) = 0 :=
    hS.star_residueOverN_mul_self (b i)
  have hj_idem : j * j = j := idem_mul_self _
  have hp_mul : p * (N + 1 - p) = N := by grind [idem_mul_self]
  -- Each term is a character value on a set given by integrality conditions, and zero off it.
  simp [gluedDatum, charDatum, poleColumn, poleRow, hD_S, hD_PS, h_int, ← map_mul, vecToMatrix,
    schrodingerAct, ← ite_and, mem_integralBox, ← AddChar.map_add_eq_mul, liftFn_apply, ← map_sum,
    sum_prod_type, dotProduct, mul_sum]
  -- Only the class `b` contributes.
  rw [Fintype.sum_eq_single b fun y hy ↦ ite_eq_right fun h_y ↦
    hy (funext fun i ↦ ((hb i (y i)).1 (by grind)).right.symm)]
  replace hb (i : n') := hb i (b i)
  repeat split
  · -- Let `c` be the residue of `N r ⬝ t`. The two phases differ by
    -- `(t - b / N) ⬝ (r - b̄ / N) - (r ⬝ t - c / N)` at `P`, which is integral.
    generalize hc : hP.reduction _ = c
    have h_prod : ∑ i, j * (T (i, .inr ()) - residueOverN (b i)) *
        (j * (R (.inr (), i) - star (residueOverN (b i)))) ∈ Ô E :=
      sum_mem fun i _ ↦ ((hb i).2 (by grind)).elim mul_mem
    have h_red : j * (∑ i, R (.inr (), i) * T (i, .inr ()) - residueOverN c) ∈ Ô E := by
      refine (reduction_eq_iff_idem_mul_mem ?_).1 hc
      simp [-map_mul, mul_sum]
      grind
    apply selfDualAddChar_congr 0 (sub_mem h_prod h_red)
    simp [← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, ← sub_add, mul_sub, mul_sum]
    grind [idem_mul_residueOverN]
  -- By `hb` the two supports agree.
  all_goals grind

open scoped Classical in
/-- **The glued datum in any model.** Let `P` and `S` each hold one place of every conjugate pair
above the prime `N`, all unramified of degree one (`IsSplitLevel`). Let `v`, `v'` be finite data of
`Hom (n + 1, n')` and `Hom (n', m + 1)`. Average each over the Heisenberg operators of the integral
vectors supported above `N` (`vacuumProjFinPart`), and apply `doubleLiftGluing`, the sum over `y`
modulo `N` at `S` of the translations by the last column `-y / N` and the last row `-ȳ / N`. The
result is given in the Schrödinger model at `P` by a sum over the vectors `z` modulo `N` at `P`.
Here `lastColDatum z` is the indicator of the matrices integral at `P` whose last column reduces to
`z` modulo `N`. The function `charDatum z` is zero off the integral matrices, and on these it is
`ψ_N (r ⬝ᵥ z)`, with `r` the reduction of the last row and `ψ_N c = ψ₀ (-c / N)` (`psiN`) for the
additive character `ψ₀ = stdLattice.selfDualAddChar E`. The matrices are first multiplied by
`hP.diagN n S` and `hP.diagN m (P \ S)`, which are `diag (1, …, 1, N)` at `P ∩ S` and at `P \ S`
respectively, and `1` at the other places of `P`. -/
lemma doubleLiftGluing_eq_sum_schrodingerOpAt [hP : IsSplitLevel P N] (hS : IsSplitLevel S N)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')).finitePart)
    (v' : ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))).finitePart) :
    doubleLiftGluing n n' S N m
        (vacuumProjFinPart ((stdSpace E (n ⊕ Unit)).hom (stdSpace E n')) S v ⊗ₜ[ℂ]
          vacuumProjFinPart ((stdSpace E n').hom (stdSpace E (m ⊕ Unit))) S v') =
      ∑ z : n' → P → ZMod N,
        hP.schrodingerOpAt (fun T : Matrix n' (n ⊕ Unit) (LocProd P) ↦
            hP.lastColDatum z (T * (hP.diagN n S).val)) v ⊗ₜ[ℂ]
          hP.schrodingerOpAt (fun R : Matrix (m ⊕ Unit) n' (LocProd P) ↦
            hP.charDatum z ((hP.diagN m (P \ S)).val * R)) v' := by
  -- Both sides come from tensors of functions, and these tensors have the same values.
  let F (y : n' → S → ZMod N) := schrodingerAct P (poleColumn n y) (boxIndicator _ P)
  let G (y : n' → S → ZMod N) := schrodingerAct P (poleRow m y) (boxIndicator _ P)
  let F' (z : n' → P → ZMod N) (T : n' × (n ⊕ Unit) → 𝔸f E) : ℂ :=
    hP.lastColDatum z ((vecToMatrix T).map (evalPlaces P) * (hP.diagN n S).val)
  let G' (z : n' → P → ZMod N) (R : (m ⊕ Unit) × n' → 𝔸f E) : ℂ :=
    hP.charDatum z ((hP.diagN m (P \ S)).val * (vecToMatrix R).map (evalPlaces P))
  have h_kernel : ∑ y, F y ⊗ₜ[ℂ] G y = ∑ z, F' z ⊗ₜ G' z := by
    refine sub_eq_zero.1
      (tensor_eq_zero_of_separating (f := .proj) funext _ fun T ↦ funext fun R ↦ ?_)
    simpa [sub_eq_zero, gluedDatum_eq_sum] using hP.sum_translate_eq_gluedDatum hS T R
  have h_supp (y : S → ZMod N) :
      (idem S + star (idem S)) * residueOverN y = residueOverN y ∧
      (idem S + star (idem S)) * star (residueOverN y) = star (residueOverN y) := by
    grind [idem_mul_star hS.isConjDisjoint, idem_mul_residueOverN, star_mul']
  let applyModel := TensorProduct.map
    ((ContinuousLinearMap.apply ℂ _ v.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
    ((ContinuousLinearMap.apply ℂ _ v'.val).toLinearMap ∘ₗ Space.schrodingerOp _ P)
  apply Module.Flat.tensorProduct_mapIncl_injective_of_left
  calc
    _ = applyModel (∑ y, F y ⊗ₜ G y) := by
      -- A translated indicator gives a translate of the projection on vacua, and this projection
      -- is the same for `P` and `S`.
      simp [applyModel, F, G, doubleLiftGluing, poleColumn, poleRow, hP.idem_add_star_eq hS, h_supp,
        hS.star_residueOverN_mul_self, mul_comm (residueOverN _), projOn, finHeisenbergOp, semichar,
        idem_conjClosure_eq_add_star, schrodingerOp_schrodingerAct_boxIndicator,
        isConjDisjoint (N := N), Pi.smul_def, apply_ite, dotProduct]
    _ = applyModel (∑ z, F' z ⊗ₜ G' z) := congrArg applyModel h_kernel
    _ = _ := by simp [applyModel, F', G', schrodingerOpAt, Function.comp_def]

end Glued

end IsSplitLevel

end New

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

section ColumnDefs

open Matrix Finset Subgroup Ideal Fintype

namespace New.Data

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-! ### The primes dividing `π` -/

@[simp] lemma piN_ne_zero : D.piN ≠ 0 := by grind [piN_mul_star, NeZero.natCast_ne]

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
def piNPlaces : Finset (FinPlace D.E) :=
  (finite_factors (span_singleton_eq_bot.ne.mpr D.piN_ne_zero)).toFinset

lemma mem_piNPlaces : w ∈ D.piNPlaces ↔ D.piN ∈ w.asIdeal := by simp [piNPlaces]

/-- Of a place `w` above the prime `D.N` and its conjugate `star w`, exactly one lies in
`D.piNPlaces`, that is, divides the integer `D.piN` of E. -/
lemma star_mem_piNPlaces_iff (hN_mem : ↑D.N ∈ w.asIdeal) :
    star w ∈ D.piNPlaces ↔ w ∉ D.piNPlaces := by
  rw [mem_piNPlaces, mem_piNPlaces, mem_star_place]
  exact P.star_mem_iff_notMem D.N_modEq_one hN_mem D.piN_mul_star_eq_N_mul_one D.N.coprime_one_right

/-- The primes `D.piNPlaces` dividing `π = D.piN`, the integer of `E` with `π π̄ = N`, are split of
degree one above `N = D.N` (`IsSplitLevel`): none is conjugate to one of them, each has norm `N`,
and `N` is a uniformiser at each. -/
protected lemma isSplitLevel_piNPlaces : IsSplitLevel D.piNPlaces D.N := by
  -- As `π * star π = N` and `N` splits completely, a place above `N` has norm `N` and contains
  -- exactly one of `π` and `star π`.
  have N_mem {w : FinPlace D.E} (hw : w ∈ D.piNPlaces) : ↑D.N ∈ w.asIdeal := by
    simpa only [piN_mul_star] using w.asIdeal.mul_mem_right (star D.piN) (D.mem_piNPlaces.1 hw)
  refine
    { star_notMem := fun w hw h_star ↦ (D.star_mem_piNPlaces_iff (N_mem hw)).1 h_star hw
      q_eq := fun w hw ↦ P.q_eq_of_modEq_one D.N_modEq_one (N_mem hw)
      v_natCast := fun w hw ↦ v_N_eq_exp_neg_one (N_mem hw)
      natCast_mem_iff := fun w ↦ ⟨fun hw ↦ by simp [D.star_mem_piNPlaces_iff hw, em], ?_⟩ }
  exact fun h_or ↦ h_or.elim N_mem fun h_star ↦ by
    simpa only [mem_star_place, star_natCast] using N_mem h_star

/-- The number of primes of E dividing π = `D.piN` (the set `D.piNPlaces`) equals `D.f`, the number
of infinite places of E. -/
lemma card_piNPlaces : #D.piNPlaces = D.f := by
  -- The infinite places are in bijection with the finite places containing both `π` and `N`.
  obtain ⟨e⟩ : Nonempty (D.Φ ≃ {w : FinPlace D.E // D.piN ∈ w.asIdeal ∧ ↑D.N ∈ w.asIdeal}) :=
    P.nonempty_infinitePlace_equiv_finPlace D.N_modEq_one D.piN_mul_star_eq_N_mul_one
      D.N.coprime_one_right
  simpa [and_iff_left_of_imp (D.isSplitLevel_piNPlaces.natCast_level_mem _), ← mem_piNPlaces] using
    e.cardinal_eq.symm

/-! ### The level of stage `j` -/

/-- The level of stage j: elements of the chosen level `New.Data.chosenLevel` on X_j whose last row
is congruent to (0, …, 0, 1) modulo π. -/
def levelX : Subgroup (Gf D.E (D.X j)) :=
  D.chosenLevel (n := D.X j) ⊓
    (congruenceGL (Ô D.E ∙ algebraMap (NumberField.RingOfIntegers D.E) (𝔸f D.E) D.piN)
        Sum.inr).subgroupOf (U 1)

lemma principalLevel_le_levelX : principalLevel (D.X j) (D.piM * D.piN) ≤ D.levelX j := by
  -- Level `piM * π` lies in level `piM` and in level `π`; the latter constrains every row.
  intro g hg
  have hg_π : g ∈ principalLevel (D.X j) D.piN := principalLevel_le_of_dvd (dvd_mul_left ..) hg
  exact ⟨D.principalLevel_le_chosenLevel (by simp) hg, hg_π.imp_right (by simp)⟩

/-- The level of stage j is a level: it lies in `New.stdLevel` and is open. -/
instance isLevel_levelX {j : ℕ} : IsLevel (D.levelX j) where
  le := inf_le_of_left_le levelOf_le_stdLevel
  isOpen := isOpen_mono (D.principalLevel_le_levelX j) (isOpen_principalLevel (by simp))

/-- A chosen bijection between the finite index sets Y_m and `InitIndex m`, which have the same
cardinality. -/
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  Fintype.equivOfCardEq <| by
    simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
    grind [ϱ, n]

lemma card_X : card (D.X j) = D.n j := by
  simpa using Nat.sub_add_cancel (by grind [n] : 1 ≤ D.n j)

lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 :=
  (card_congr D.lastIndexEquiv).trans (Fintype.card_fin _)

/-- For each `i`, the `i`-th row length of the diagram with `D.columnCount τ u` columns of each
height `u < n_{j+1}` (`New.diagramWeight`; `rankAt` gives the rank at `τ`) is row `i` of the diagram
`New.Data.liftDiagram` of lift `j + 1`. -/
lemma cast_diagramWeight_columnCount (τ : D.Φ) (i : ℕ) :
    (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) =
      D.liftDiagram j τ i := by
  rw [diagramWeight_apply, rankAt, card_X, liftDiagram_eq_sum_columnCount]

/-- The properties of a branching map from the Weyl module of the weight `μ(X_m)` to that of
`μ(Y_m)`. The weights have the column numbers `D.columnCount` and `D.columnsY`, and both have the
determinant exponents `D.lastEntry D.m`. -/
structure IsBranchingMap
    (br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ) :
      Prop where
  /-- Over every field of characteristic zero, `br` takes the action of `y = diag (g, z)` to
  `∏ τ, z τ ^ n_τ` times the action of `g`, where `n_τ = D.branchExponent τ` is the sum of the
  entries of `μ(X_m)` at `τ` less that of `μ(Y_m)`. -/
  mul_weylRep (R : Type) [Field R] [CharZero R] (g : D.Φ → GL (D.Y D.m) R) (z : D.Φ → Rˣ)
    (y : D.Φ → GL (D.X D.m) R)
    (hy : ∀ τ : D.Φ, (y τ).val = GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit))
      (fun τ : D.Φ ↦ (g τ).val) (fun τ : D.Φ ↦ (z τ).val) τ) :
    br.map ((↑) : ℤ → R) * weylRep D.columnCount (D.lastEntry D.m) y =
      (∏ τ : D.Φ, z τ ^ D.branchExponent τ) •
        (weylRep D.columnsY (D.lastEntry D.m) g * br.map ((↑) : ℤ → R))
  /-- The square of the operator norm of `br` is at most `exp (x ^ 70)`, with `x = D.x` the length
  of the prime sum. -/
  weylNormSq_le (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ) :
    weylNormSq (br.map (↑) *ᵥ ξ) ≤ Real.exp (D.x ^ 70) * weylNormSq ξ
  /-- Every complex matrix that is equivariant for the elements `diag (g, 1)`, `g` unitary, is a
  multiple of `br`. -/
  spans : SpansBranchingMaps (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) (D.lastEntry D.m)
    (D.lastEntry D.m) (br.map (↑))

/-- The weight on `Y_m` has `D.columnsY τ u` columns of height `u` at the infinite place `τ`. There
is a number `l` that bounds the boxes in the columns of height at least `k` and less than
`n_m - 1`, summed over `τ`, and satisfies `((l ^ l) ^ 3) ^ 2 ≤ exp (x ^ 70)`, with `x = D.x` the
length of the prime sum. -/
lemma exists_sum_columnsY_le_and_pow_le_exp :
    ∃ l : ℕ, (∑ τ : D.Φ, ∑ u ∈ Ico D.k (card (D.Y D.m)), u * D.columnsY τ u ≤ l) ∧
      (((l : ℝ) ^ l) ^ 3) ^ 2 ≤ Real.exp (D.x ^ 70) := by
  -- Take `l = f n_m² Δ`, with `Δ = D.gap`.
  refine ⟨∑ _ : D.Φ, D.n D.m * (D.n D.m * D.gap), sum_le_sum fun τ _ ↦ ?_, ?_⟩
  · -- at most `n_m` heights, each below `n_m`, and at most `Δ` columns of each height
    rw [card_Y_m]
    refine (sum_le_card_nsmul _ _ (D.n D.m * D.gap) fun u hu ↦ ?_).trans ?_
    · exact Nat.mul_le_mul (by grind) (D.columnsY_le τ (mem_Ico.1 hu).1)
    · exact Nat.mul_le_mul_right _ (by grind [Nat.card_Ico])
  · refine Real.le_exp_of_log_le ?_
    push_cast [sum_const, card_univ, smul_eq_mul, Real.log_pow]
    exact D.le_of_hasLogBound

/-- There is an integer matrix `br` from the Weyl module on `X_m` to that on `Y_m` that is a
branching map (`IsBranchingMap`). It is equivariant for the block matrices `diag (g, z)` up to the
character `∏ τ, z τ ^ n_τ`, where `n_τ = D.branchExponent τ` is the sum of the entries of the weight
on `X_m` at `τ` less that on `Y_m`. The square of its operator norm is at most `exp (x ^ 70)`, with
`x = D.x` the length of the prime sum. Over `ℂ` it spans the maps that are equivariant for
`diag (g, 1)`, `g` unitary. -/
lemma exists_isBranchingMap :
    ∃ br : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ,
      D.IsBranchingMap br := by
  -- The weights interlace: the columns counted by `keptColumns` keep their height, the others lose
  -- a box. As `keptColumns` vanishes below height `k`, the norm bound omits the heights below `k`.
  have h_split : (D.columnCount - fun _ ↦ D.keptColumns) + (fun _ ↦ D.keptColumns) =
    D.columnCount :=
    tsub_add_cancel_of_le fun τ u ↦ D.keptColumns_le_columnCount τ u
  have h_last (τ : D.Φ) :
      D.lastEntry D.m τ = D.lastEntry D.m τ + D.keptColumns (card (D.Y D.m)) := by
    rw [card_Y_m, keptColumns_n_sub_one, Nat.cast_zero, add_zero]
  have h_interlace (τ : D.Φ) (u : ℕ) (_ : u ∈ Ioo 0 (card (D.Y D.m))) :
      D.columnsY τ u = D.keptColumns u + (D.columnCount τ (u + 1) - D.keptColumns (u + 1)) := rfl
  obtain ⟨br, h_equivariant, h_norm, h_span⟩ := exists_branching_matrix
    (fun _ : D.Φ ↦ D.lastIndexEquiv.sumCongr (.refl Unit)) D.columnsY D.k (D.lastEntry D.m)
    (D.lastEntry D.m) h_split h_interlace (fun _ _ ↦ D.keptColumns_eq_zero_of_lt_k) h_last
  refine ⟨br, fun R _ _ g z y hy ↦ ?_, fun ξ ↦ ?_, h_span⟩
  · rw [h_equivariant R g z y hy]
    simp only [diagramWeight_apply, rankAt, card_X, branchExponent_eq_sum_columns, Pi.sub_apply]
  · obtain ⟨l, h_boxes, h_exp⟩ := D.exists_sum_columnsY_le_and_pow_le_exp
    exact (h_norm l h_boxes ξ).trans (mul_le_mul_of_nonneg_right h_exp (weylNormSq_nonneg ξ))

/-- A fixed branching map `br` from the Weyl module of `μ(X_m)` to that of `μ(Y_m)`. -/
def branching : Matrix (WeylIndex (D.Y D.m) D.columnsY) (WeylIndex (D.X D.m) D.columnCount) ℤ :=
  D.exists_isBranchingMap.choose

lemma isBranchingMap_branching : D.IsBranchingMap D.branching :=
  D.exists_isBranchingMap.choose_spec

/-- The level of stage 0 is free: for the group `Γ` of rational points and this level `K`, the
groups `Γ ∩ g K g⁻¹` are trivial. -/
lemma classAut_levelX_zero_eq_bot :
    ∀ g : Gf D.E (D.X 0), classAut stdRatPoints (D.levelX 0) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, n])

/-! ### Source forms and smooth forms -/

/-- The space of source forms: algebraic forms on X_0 of weight (`D.columnCount`, `D.lastEntry 0`)
(column numbers, determinant exponents) fixed by the level `New.Data.levelX` of stage 0. -/
abbrev SourceForm := levelSpace (algFormRep D.columnCount (D.lastEntry 0)) (D.levelX 0)

/-- The space of smooth algebraic forms on X_j of weight (`D.columnCount`, `D.lastEntry j`): column
numbers and determinant exponents. -/
abbrev FormX : Submodule ℂ (Gf D.E (D.X j) → WeylIndex (D.X j) D.columnCount → ℂ) :=
  AlgForm (D.X j) D.columnCount (D.lastEntry j)

/-! ### Restriction of forms from `X_m` to `Y_m` -/

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group on Y_m to that on X_m,
relabelling along `New.Data.lastIndexEquiv`. -/
def borderU :
    U (1 : Matrix (D.Y D.m) (D.Y D.m) (𝔸f D.E)) →*
      U (1 : Matrix (D.InitIndex D.m ⊕ Unit) (D.InitIndex D.m ⊕ Unit) (𝔸f D.E)) :=
  (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (Equiv.refl Unit))).comp
    (MonoidHom.inl (U 1) (U (1 : Matrix Unit Unit (𝔸f D.E))))

/-- The restriction of algebraic forms from X_m to Y_m: restrict to points diag(h,1), apply the
branching matrix, and multiply by ∏_τ τ(π̄)^{−n_τ}, τ read as its embedding in the CM type. -/
def restrictToY :
    AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m) →ₗ[ℂ]
      AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (∏ τ : NumberField.InfinitePlace D.E, Φ τ (star ↑D.piN) ^ (-D.branchExponent τ)) •
    ((D.branching.map (↑)).mulVecLin.compLeft (U 1) ∘ₗ
      .funLeft ℂ (WeylIndex (D.X D.m) D.columnCount → ℂ) D.borderU).restrict
      (p := AlgForm (D.InitIndex D.m ⊕ Unit) D.columnCount (D.lastEntry D.m))
      (q := AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m)) (by
    rintro ψ ⟨smooth, equivariant⟩
    refine ⟨?_, fun γ g ↦ ?_⟩
    · -- the stabiliser contains the preimage under `borderU` of the open stabiliser of `ψ`
      have cont : Continuous D.borderU := by
        refine (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 (.matrix_reindex ?_ ..)
        -- each entry of `diag (g, 1)` is a constant or an entry of `g`
        simp [U.sum]
        fun_prop
      exact ((rightStabilizer ψ).comap D.borderU).isOpen_mono (fun _ hk ↦ by simp [hk _])
        (smooth.preimage cont)
    -- `branching` intertwines the action of `diag (γ, 1)` with that of `γ`
    simp [stdSpace_weightRep_apply]
    -- `erw`: the index types of `borderU` and of `stdSpace` agree only up to unfolding.
    erw [block_embFin, equivariant, stdSpace_weightRep_apply]
    rw [mulVec_mulVec, D.isBranchingMap_branching.mul_weylRep _ _ 1, Finset.prod_eq_one,
      one_smul] <;>
      simp [← ext_iff, GL.blockScalar])

end New.Data

end ColumnDefs

namespace New.Data

/-!
## Kernels of the lifts of source forms, translated data and combinations of chains

* `New.Data.liftKernel`: the kernel of lift j + 1, built from `New.thetaKernel`.
* `New.Data.Translations`, `New.Data.translateDatum`: tuples of translations, and the translated
  vacua they define.
* `New.Data.restrictedChain`: a combination of chains with such data, restricted to `Y_m`.
-/

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The column numbers `D.columnCount` and determinant exponents `D.lastEntry j` form a lift weight
(`IsLiftWeight`) from `X_j = D.X j` to `X_{j+1}` along the exponent ⌊n_{j+1} / 2⌋ - κ_{j+1}. That
is, n_j < n_{j+1}, and no column has a height strictly between n_j and n_{j+1}. Also,
`D.lastEntry j τ` is this exponent plus the number of columns of height n_j at `τ`. -/
lemma isLiftWeight_columnCount (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.columnCount
    (fun τ : D.Φ ↦ (Fintype.card (D.X (j + 1)) / 2 : ℕ) - D.liftWeight (j + 1) τ)
      (D.lastEntry j) := by
  have h_rank : Fintype.card (D.X j) < Fintype.card (D.X (j + 1)) := by grind [card_X, n_succ]
  refine ⟨fun τ ↦ ⟨h_rank.le, fun u hu ↦ D.columnCount_eq_zero_of_mem_Ioo j τ ?_⟩, h_rank,
    funext fun τ ↦ ?_⟩
  · simpa only [rankAt, card_X] using hu
  · rw [lastEntry_eq, card_X, card_X, Int.natCast_ediv, Nat.cast_ofNat]

/-- The hermitian space Hom(X_j, X_{j+1}) of the standard definite spaces on the index sets X_j
and X_{j+1}. -/
abbrev homX : Space D.E (D.X (j + 1) × D.X j) (homSigns 1 1) :=
  (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))

/-- The theta kernel of lift j + 1, for a character ϑ of U(1)(𝔸) of weight 0 with given tame part
(`New.Data.TameChar`). It goes from forms on X_j to forms on X_{j+1}, and its level on X_j is
`D.levelX j`. Its two characters are the twists `New.rankTwist`, by the ranks of X_j and X_{j+1}, of
`D.chainChar ϑ (j + 1)`, the product of `D.untwistedLiftChar (j + 1)` and ϑ^{j+1}. Derivatives are
scaled by π_M times the period `P.jetScale D.towerExp`, where π_M is the conjugate of the integer
`D.piMBar` of K of norm `D.M`. -/
@[simps! -isSimp ω]
def liftKernel :
    Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j)
      (D.homX j).finitePart := by
  -- Both characters are twists of `chainChar ϑ (j + 1)`, whose weight is
  -- `-D.liftWeight (j + 1)`; the twist by the rank `n_j` raises this weight to `lastEntry (j + 1)`.
  obtain weight :
      (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
        (D.liftTamePart (ϑ.pow j.succ) j.succ) :=
    D.hasWeight_liftChar
  exact thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
    (by
      convert weight.hasWeight_rankTwist (n := D.X j)
      grind [lastEntry, card_X])
    weight.hasWeight_rankTwist (D.levelX j)

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Translations : Type := ∀ j : ℕ, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The j-th datum of the tuple x: the normalised vacuum `New.Parameters.intVacuum` of Hom(X_j,
X_{j+1}) translated by the finite Heisenberg operator of x_j. -/
def translateDatum (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j) ⟨P.intVacuum (homX j), SMulMemClass.smul_mem _ (by simp)⟩

/-- The linear map ∑_x Ψ(x)·C_x from algebraic forms of stage 0 to stage j, where C_x is the chain
(`New.chain`) of j theta lifts with data Φ x. -/
abbrev chainCombination (Ψ : D.Translations →₀ ℂ)
    (Φ : D.Translations → ∀ i : ℕ, (D.homX i).finitePart) (j : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX j :=
  Ψ.sum fun x c ↦ c • chain (D.liftKernel ϑ) (Φ x) j

/-- The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum,
followed by the restriction to `Y_m`. The composite lift of a chain datum has this form, with `Ψ`
obtained by expanding its glued tensor (`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`). -/
def restrictedChain (Ψ : D.Translations →₀ ℂ) :
    D.SourceForm →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  D.restrictToY ∘ₗ chainCombination ϑ Ψ D.translateDatum D.m ∘ₗ D.SourceForm.subtype

variable (D) in
/-- The number of lifts satisfies m = 2ϱ + 2, where ϱ = `New.Data.ϱ` is ⌊m/2⌋ − 1 truncated at
zero; so m is even and at least 2. -/
@[grind! .]
lemma m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by grind [ϱ]

end LiftKernelDefs

/-!
## Chain data

A chain datum is a finitely supported function `Ψ` on tuples of translations, with conditions on
denominators, integrality and size, whose glued tensor `Glue φ♭` is jointly invariant. Here `φ♭` is
the combination `Ψ` of translates of the integral vacuum, and `Glue` applies to each double lift a
sum of translates with simple poles above `N` (`gluedDoubleLiftDatum`).
-/

section GoodDatumDefs

open Seesaw Space
open scoped TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : D.Twist)

/-- The gluing for the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: the sum `doubleLiftGluing` of the
translates of `v (2 i) ⊗ v (2 i + 1)`, with simple poles at the places `w ∣ π` in the first factor
and at their conjugates in the second. -/
noncomputable def gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
  doubleLiftGluing (D.InitIndex (2 * i)) (D.X (2 * i + 1)) D.piNPlaces D.N
    (D.InitIndex (2 * i + 1 + 1))
    (v (2 * i) ⊗ₜ v (2 * i + 1))

/-- The tuples of translations that become integral at all places prime to `q` after multiplication
by the conjugate of `D.piM`. -/
def admissibleTranslations (q : ℕ) : Set D.Translations :=
  {t : D.Translations | ∀ j : ℕ, t j ∈ translations (D.X (j + 1) × D.X j) q (star ↑D.piM)}

/-- Tensors of finite data for the chain `X_0 → ⋯ → X_m`, grouped by double lifts. -/
abbrev ChainTensor (D : Data P) : Type :=
  TensorChain (fun i : ℕ ↦ (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart)
    (D.ϱ + 1)

/-- A tensor is jointly invariant if the levels of `X_0, …, X_{m-1}` fix it under the Weil actions
for `ϑ`, with the identity on `X_m`. -/
def ChainTensor.IsInvariant (ϑ : D.TameChar) (w : D.ChainTensor) : Prop :=
  ∀ b : ∀ j : ℕ, D.levelX j, b (2 * D.ϱ + 2) = 1 →
    TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j : ℕ ↦ b j) (D.ϱ + 1) w = w

variable (D) in
/-- The tensor of the translates of the integral vacuum by `t`, glued in each double lift. -/
noncomputable def gluedVacuum (t : D.Translations) : D.ChainTensor :=
  TensorChain.pure (D.gluedDoubleLiftDatum (D.translateDatum t)) (D.ϱ + 1)

/-- The tensor `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j`. -/
noncomputable def plainTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • TensorChain.pure
    (fun i : ℕ ↦ D.translateDatum x (2 * i) ⊗ₜ D.translateDatum x (2 * i + 1)) (D.ϱ + 1)

/-- The glued tensor `φ^ch = Glue φ♭`, with `Glue` applied to each term of `φ♭`. -/
noncomputable def gluedTensor (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.gluedVacuum x

/-- The tuples of translations that vanish at all places prime to `q`. -/
def supportedTranslations (q : ℕ) : Set D.Translations :=
  {t | ∀ (j : ℕ) (i : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑q ∉ w.asIdeal → t j i w = 0}

/-- `Ψ` is a chain datum for the twist `ϑ`, a character of weight 0 whose tame part is non-trivial
exactly at the places of the finite set `ϑ.Q`. Let `q` be the product of their norms and `M` the
principal level `D.M`. The translations in the support of `Ψ` vanish at the places prime to `M q`
and lie in `admissibleTranslations q`; the values of `Ψ` are integral away from `q`, with
denominator `1`; if `ϑ.Q` is empty, then `∑ x, |σ (Ψ x)| ≤ M ^ (3 f m n_m²)` for every automorphism
`σ` of `ℂ`; and the glued tensor is jointly invariant. -/
structure IsChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends IsAdmissibleCoeffs
    (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
    ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) Ψ where
  /-- The glued tensor is jointly invariant. -/
  isInvariant : (gluedTensor Ψ).IsInvariant ϑ

/-- The translations in the support of a chain datum for `ϑ` are admissible for the norm of its
set `Q` of places: times the conjugate of `D.piM` they are integral away from that norm. -/
lemma IsChainDatum.mem_admissibleTranslations {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) {x : D.Translations} (hx : x ∈ Ψ.support) :
    x ∈ D.admissibleTranslations ϑ.normQ :=
  Set.inter_subset_left (hΨ.support_subset x hx)

/-- The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. -/
noncomputable def restrictToYOfEq {l : ℕ} (hl : D.m = l) :
    D.FormX l →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) := by
  subst hl
  exact D.restrictToY

/-- At `F l` with `l = m`, the map `restrictToYOfEq` takes the value `restrictToY (F m)`. -/
lemma restrictToYOfEq_apply {l : ℕ} (hl : D.m = l) (F : ∀ j : ℕ, D.FormX j) :
    restrictToYOfEq hl (F l) = D.restrictToY (F D.m) := by
  subst hl
  rfl

/-- The chain of double lifts of a form on `X_0`, as a linear function of the tensor of data. -/
noncomputable abbrev chainOfTensor (ϑ : D.TameChar) (φ : D.FormX 0) :
    D.ChainTensor →ₗ[ℂ] D.FormX (2 * D.ϱ + 2) :=
  TensorChain.lift (TensorChain.liftInPairs fun j : ℕ ↦ (D.liftKernel ϑ j).lift) φ (D.ϱ + 1)

/-- The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by
the restriction of forms from `X_m` to `Y_m`. -/
noncomputable def compositeLift (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two (chainOfTensor ϑ φ (gluedTensor Ψ))

/-- A weak chain datum: the coefficients `Ψ` of a jointly invariant sum of translates of the
integral vacuum. The conditions are those of a chain datum, but there is no gluing, the translations
need not vanish anywhere and may have denominators above `N`, and the size is at most
`exp (D.x ^ 60)` if `ϑ.Q` is empty. For a chain datum, both `φ♭` and the expansion of `Glue φ♭` have
this form. -/
structure IsWeakChainDatum (Ψ : D.Translations →₀ ℂ) : Prop extends
    IsAdmissibleCoeffs (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      (Real.exp (D.x ^ 60)) Ψ where
  /-- The tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j` is jointly invariant. -/
  isJointlyInvariant : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
    (fun x : D.Translations ↦ Ψ x • .id) D.translateDatum

end GoodDatumDefs

end New.Data

end

end GrhPort1

-- New.UpperBound.Objects.InsertBlock
section GrhPort2

/-!
# Inserting a block into a parameter

The parameters of all chains and grids of spaces are built in one way. There are a stem and a finite
set C of centres, each with a length and a kind, down or up. For B ⊆ C the vector λ⁺_B consists of
the stem and the blocks c + [l_c], c ∈ B, and the sign of an entry is −1 to the power of the number
of centres outside B that are down and above it or up and below it. The parameter λ_B is λ⁺_B
lowered by ½ or by 0, as the parity of the rank requires. Everything is at one infinite place, and
entries are doubled.

* `New.CentreSystem`, `New.CentreSystem.IsSeparated`, `New.CentreSystem.IsParam`: the data, the
  conditions on parities and distances, and the parameter λ_B on a space with these signs, up to a
  common sign σ.
* `New.CentreSystem.IsParam.isBlockRule_insert_of_down`,
  `New.CentreSystem.IsParam.isBlockRule_neg_insert_of_up`: the parameters before and after the
  insertion of a block correspond (`New.IsBlockRule`): the parameters themselves for a down centre,
  their negatives for an up centre.

Notions from other files:
* `HCParam s`: integer vectors l = 2λ indexed by the coordinates of a space with signs s.
* `HCParam.HasGap l h`: the entries of λ are distinct and lie in (n − 1)/2 + ℤ, n the rank, and
  entries at coordinates of opposite signs are at least h apart.
* `centredBlock e d`: the doubled entries of e + [d], where [d] = ((d−1)/2, (d−3)/2, …, (1−d)/2).
* `IsBlockRule γ γ' l l'`, for spaces of ranks n, n': both parameters have a large gap; after
  shifting λ by n'/2 − γ' and λ' by n/2 − γ, the longer one is the shorter one together with a block
  centred at 0; and the two coordinates of a common shifted entry have equal signs if the entry is
  positive and opposite signs if it is negative.
-/

namespace New

open Fintype Finset

/-- A stem and a finite set of centres at one place. Each centre has a value, a length and a kind,
down or up. The entries of the stem are doubled; the values of the centres are not. -/
structure CentreSystem (ι : Type) where
  /-- The finite set C of centres. -/
  centres : Finset ι
  /-- The value of a centre. -/
  centre : ι → ℤ
  /-- The length of the block that belongs to a centre. -/
  length : ι → ℕ
  /-- The kind of a centre: `true` for up, `false` for down. -/
  isUp : ι → Bool
  /-- The doubled entries of the stem. -/
  stem : Finset ℤ

namespace CentreSystem

section Definitions

variable {ι : Type} [DecidableEq ι] (X : CentreSystem ι)

/-- The doubled entries of the block c + [l_c], centred at the value of c and of length l_c. -/
def block (c : ι) : Finset ℤ := centredBlock (X.centre c) (X.length c)

/-- The doubled entries of λ⁺_B: the stem and the blocks of the centres in B. -/
def entries (B : Finset ι) : Finset ℤ := X.stem ∪ B.biUnion X.block

/-- The rank n_B: the length of the stem plus the lengths of the blocks in B. -/
def rank (B : Finset ι) : ℕ := #X.stem + ∑ c ∈ B, X.length c

/-- The doubled difference of λ⁺_B and λ_B: it is 1 if the length of the stem and #B are odd, and
0 otherwise. -/
def lowering (B : Finset ι) : ℤ := if Odd #X.stem ∧ Odd #B then 1 else 0

/-- The centre c counts for the doubled entry y: it is down and above y/2, or up and below y/2. -/
def CountsFor (c : ι) (y : ℤ) : Prop :=
  if X.isUp c then 2 * X.centre c < y else y < 2 * X.centre c

instance (c : ι) (y : ℤ) : Decidable (X.CountsFor c y) := by
  unfold CountsFor
  infer_instance

/-- The sign of the doubled entry y of λ⁺_B: it is −1 exactly if an odd number of the centres
outside B count for y. -/
def sign (B : Finset ι) (y : ℤ) : ℤˣ := (-1) ^ #{c ∈ X.centres \ B | X.CountsFor c y}

/-- All lengths have one parity, the stem lies in ½ + ℤ or in ℤ as they are even or odd, and each
centre c is at a distance of at least (h + l_c)/2 from the stem and from the other blocks. -/
structure IsSeparated (h : ℕ) : Prop where
  /-- The blocks have lengths of the same parity as the stem. -/
  length_mod_two : ∀ c ∈ X.centres, X.length c % 2 = #X.stem % 2
  /-- The doubled entries of the stem are odd if its length is even, and even if it is odd. -/
  odd_add_card : ∀ y ∈ X.stem, Odd (y + #X.stem)
  /-- The centres are far from the stem. -/
  stem_far : ∀ c ∈ X.centres, ∀ y ∈ X.stem, (h + X.length c : ℤ) ≤ |y - 2 * X.centre c|
  /-- The centres are far from the blocks of the other centres. -/
  block_far : ∀ c ∈ X.centres, ∀ c' ∈ X.centres, c' ≠ c →
    ∀ y ∈ X.block c', (h + X.length c : ℤ) ≤ |y - 2 * X.centre c|

/-- The vector l lists 2λ_B on a space of rank n_B, whose signs are those of the entries of λ⁺_B
times the common sign σ. -/
structure IsParam (B : Finset ι) (σ : ℤˣ) {n : Type} [Fintype n] {s : n → ℤˣ} (l : HCParam s) :
    Prop where
  /-- The space has rank n_B. -/
  card_eq : card n = X.rank B
  /-- Before the lowering the entries are those of λ⁺_B. -/
  image_eq : univ.image (fun x : n ↦ l x + X.lowering B) = X.entries B
  /-- The sign of a coordinate is σ times the sign of its entry. -/
  sign_eq : ∀ x : n, s x = σ * X.sign B (l x + X.lowering B)

end Definitions

/-- Dropping centres keeps the separation: if `X` is separated with gap h, then so is the system
with the same data and a subset C of the centres. -/
lemma IsSeparated.subset {ι : Type} {X : CentreSystem ι} {h : ℕ} (hX : X.IsSeparated h)
    {C : Finset ι} (hC : C ⊆ X.centres) : IsSeparated { X with centres := C } h where
  length_mod_two c hc := hX.length_mod_two c (hC hc)
  odd_add_card := hX.odd_add_card
  stem_far c hc := hX.stem_far c (hC hc)
  block_far c hc c' hc' := hX.block_far c (hC hc) c' (hC hc')

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

lemma entries_insert : X.entries (insert c B) = X.entries B ∪ X.block c := by
  rw [entries, entries, biUnion_insert, union_comm (X.block c), union_assoc]

lemma rank_insert (hcB : c ∉ B) : X.rank (insert c B) = X.rank B + X.length c := by
  rw [rank, rank, sum_insert hcB, add_comm (X.length c), add_assoc]

/-- Inserting the block of a centre c outside B changes the sign of the doubled entry y exactly if
c counts for y (it is down and above y/2, or up and below y/2). -/
lemma sign_eq_ite_sign_insert (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.sign B y = if X.CountsFor c y then -X.sign (insert c B) y else X.sign (insert c B) y := by
  have h_missing : X.centres \ B = insert c (X.centres \ insert c B) := by
    rw [sdiff_insert, insert_erase (mem_sdiff.2 ⟨hc, hcB⟩)]
  rw [sign, sign, h_missing, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp), pow_succ, mul_neg_one]
  · rfl

omit [DecidableEq ι] in
/-- In a system with separation h, a centre c outside B is at a distance of at least (h + l_c)/2
from every entry y/2 of λ⁺_B (the stem and the blocks of the centres in B). -/
lemma IsSeparated.add_length_le_abs_sub_two_mul_centre (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) (hy : y ∈ X.entries B) :
    (h + X.length c : ℤ) ≤ |y - 2 * X.centre c| := by
  obtain hy_stem | hy_blocks := mem_union.1 hy
  · exact hX.stem_far c hc y hy_stem
  · obtain ⟨c', hc'B, hy_block⟩ := mem_biUnion.1 hy_blocks
    exact hX.block_far c hc c' (hB hc'B) (ne_of_mem_of_not_mem hc'B hcB) y hy_block

omit [DecidableEq ι] in
/-- In a separated system the block of a centre c outside B is disjoint from the entries of
λ⁺_B. -/
lemma IsSeparated.disjoint_entries_block (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) : Disjoint (X.entries B) (X.block c) := by
  refine disjoint_left.2 fun y hy_entries hy_block ↦ ?_
  have h_far : (h + X.length c : ℤ) ≤ |y - 2 * X.centre c| :=
    hX.add_length_le_abs_sub_two_mul_centre hB hc hcB hy_entries
  obtain ⟨b, hb, hy⟩ : ∃ b < X.length c, y = 2 * X.centre c + X.length c - 1 - 2 * b :=
    mem_centredBlock.1 hy_block
  grind

/-- In a separated system the stem and the blocks of the centres in B are pairwise disjoint, so the
number of entries of λ⁺_B is the rank n_B, the sum of the lengths of the stem and the blocks. -/
lemma IsSeparated.card_entries (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    #(X.entries B) = X.rank B := by
  induction B using Finset.induction_on with
  | empty => simp [entries, rank]
  | insert c B hcB ih =>
    obtain ⟨hc, hB⟩ := insert_subset_iff.1 hB
    rw [entries_insert, card_union_of_disjoint (hX.disjoint_entries_block hB hc hcB), ih hB,
      rank_insert hcB, block, card_centredBlock]

omit [DecidableEq ι] in
/-- In a separated system every doubled entry y of λ⁺_B (the stem and the blocks of the centres
in B) has the parity opposite to that of the length of the stem. -/
lemma IsSeparated.odd_add_card_of_mem_entries (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hy : y ∈ X.entries B) : Odd (y + #X.stem) := by
  obtain hy_stem | hy_blocks : y ∈ X.stem ∨ y ∈ B.biUnion X.block := mem_union.1 hy
  · exact hX.odd_add_card y hy_stem
  · obtain ⟨c, hcB, hy_block⟩ : ∃ c ∈ B, y ∈ X.block c := mem_biUnion.1 hy_blocks
    obtain ⟨b, -, hy_eq⟩ : ∃ b < X.length c, y = 2 * X.centre c + X.length c - 1 - 2 * b :=
      mem_centredBlock.1 hy_block
    have h_length : X.length c % 2 = #X.stem % 2 := hX.length_mod_two c (hB hcB)
    grind

/-- In a separated system the residue mod 2 of the rank n_B is that of the length of the stem minus
the lowering (1 if the length of the stem and #B are odd, 0 otherwise). -/
lemma IsSeparated.rank_mod_two (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    (X.rank B : ℤ) % 2 = #X.stem % 2 - X.lowering B := by
  induction B using Finset.induction_on with
  | empty => simp [rank, lowering]
  | insert c B hcB ih =>
    obtain ⟨hc, hB⟩ := insert_subset_iff.1 hB
    have h_length : X.length c % 2 = #X.stem % 2 := hX.length_mod_two c hc
    have h_rank : (X.rank B : ℤ) % 2 = #X.stem % 2 - X.lowering B := ih hB
    rw [rank_insert hcB]
    grind [lowering]

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- If l lists 2λ_B, each of its entries becomes an entry of 2λ⁺_B when the lowering is added. -/
lemma IsParam.add_lowering_mem (hl : X.IsParam B σ l) (x : n) :
    l x + X.lowering B ∈ X.entries B := by
  simp [← hl.image_eq]

/-- If l lists 2λ_B on the space with signs s and common sign σ, then it lists 2λ_B on the opposite
space, with signs −s and common sign −σ (`toHCParam (-s) l` is l, read for the signs −s). -/
lemma IsParam.neg_signs (hl : X.IsParam B σ l) : X.IsParam B (-σ) (toHCParam (-s) l) where
  card_eq := hl.card_eq
  image_eq := hl.image_eq
  sign_eq x := by rw [Pi.neg_apply, hl.sign_eq, neg_mul]

/-- If l lists 2λ_B and the coordinates x, x' have different signs, then some centre outside B
counts for exactly one of the two corresponding entries of 2λ⁺_B. -/
lemma IsParam.exists_not_countsFor_iff_of_sign_ne (hl : X.IsParam B σ l) {x x' : n}
    (h_sign_ne : s x ≠ s x') :
    ∃ c ∈ X.centres \ B,
      ¬(X.CountsFor c (l x + X.lowering B) ↔ X.CountsFor c (l x' + X.lowering B)) := by
  by_contra! h_same
  apply h_sign_ne
  rw [hl.sign_eq, hl.sign_eq, sign, sign, filter_congr h_same]

/-- Let X be a system with separation h and B a set of its centres. Let l list 2λ_B on a space of
rank n: λ_B consists of the stem and the blocks of the centres in B, lowered by ½ or 0, and the
sign of a coordinate is σ times −1 to the number of centres outside B that count for its entry.
Then l has gap h: its entries are distinct and congruent to n − 1 mod 2, and the entries of λ_B at
coordinates of opposite signs are at least h apart. -/
theorem IsParam.hasGap (hl : X.IsParam B σ l) (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    l.HasGap h where
  injective := by
    have h_inj : Set.InjOn (fun x : n ↦ l x + X.lowering B) (univ : Finset n) := by
      rw [← card_image_iff, hl.image_eq, hX.card_entries hB, card_univ, hl.card_eq]
    exact fun x x' hx ↦ h_inj (mem_univ x) (mem_univ x') (by simp [hx])
  parity x := by
    have h_entry : Odd (l x + X.lowering B + #X.stem) :=
      hX.odd_add_card_of_mem_entries hB (hl.add_lowering_mem x)
    have h_rank : (X.rank B : ℤ) % 2 = #X.stem % 2 - X.lowering B := hX.rank_mod_two hB
    rw [hl.card_eq]
    grind
  gap x x' h_sign_ne := by
    obtain ⟨c, hc_mem, h_sep⟩ : ∃ c ∈ X.centres \ B,
        ¬(X.CountsFor c (l x + X.lowering B) ↔ X.CountsFor c (l x' + X.lowering B)) :=
      hl.exists_not_countsFor_iff_of_sign_ne h_sign_ne
    obtain ⟨hc, hcB⟩ := mem_sdiff.1 hc_mem
    have h_far (z : n) : (h + X.length c : ℤ) ≤ |l z + X.lowering B - 2 * X.centre c| :=
      hX.add_length_le_abs_sub_two_mul_centre hB hc hcB (hl.add_lowering_mem z)
    -- The two entries lie on opposite sides of c, and both are far from it.
    grind [CountsFor, h_far x, h_far x']

/-- In a separated system let c be a centre outside B, and B' = B ∪ {c}. The lowering of either set
is the rank of the other mod 2: that for B is n_B' mod 2, and that for B' is n_B mod 2. So raising
a parameter by ½ if the other space has odd rank undoes the lowering. -/
lemma IsSeparated.lowering_eq_rank_emod_two (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.lowering B = (X.rank (insert c B) : ℤ) % 2 ∧
      X.lowering (insert c B) = (X.rank B : ℤ) % 2 := by
  have h_rank : (X.rank B : ℤ) % 2 = #X.stem % 2 - X.lowering B := hX.rank_mod_two hB
  have h_rank' : (X.rank (insert c B) : ℤ) % 2 = #X.stem % 2 - X.lowering (insert c B) :=
    hX.rank_mod_two (insert_subset hc hB)
  grind [lowering]

/-- If l lists 2λ_B and l' lists 2λ_B', for a centre c outside B and B' = B ∪ {c}, then the rank of
the space of l is at most that of the space of l'. -/
lemma IsParam.card_le_card_insert (hl : X.IsParam B σ l) (hl' : X.IsParam (insert c B) σ l')
    (hcB : c ∉ B) : card n ≤ card n' := by
  simp [hl.card_eq, hl'.card_eq, rank_insert hcB]

/-- Let l and l' list 2λ_B and 2λ_B' (`X.IsParam`, common sign `σ`) with coordinate signs `s` and
`t`. Here X is separated with bound h (`X.IsSeparated h`), and B' = B ∪ {c} for a centre
c ∈ `X.centres` outside B ⊆ `X.centres`. Raise each entry of l by `card n'` % 2 and each entry of l'
by `card n` % 2. Then the raised entries of l' are those of l together with
`centredBlock (X.centre c) (card n' - card n)`. Take coordinates x of l and r of l' with equal
raised entries. Then `s x ≠ t r` exactly if `X.CountsFor c` holds for that entry. -/
lemma IsParam.image_eq_union_and_sign_ne_iff (hl : X.IsParam B σ l)
    (hl' : X.IsParam (insert c B) σ l') (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) :
    univ.image (fun r : n' ↦ l' r + (card n : ℤ) % 2) =
        univ.image (fun x : n ↦ l x + (card n' : ℤ) % 2) ∪
          centredBlock (X.centre c) (card n' - card n) ∧
      ∀ (x : n) (r : n'), l x + (card n' : ℤ) % 2 = l' r + (card n : ℤ) % 2 →
        (s x ≠ t r ↔ X.CountsFor c (l x + (card n' : ℤ) % 2)) := by
  obtain ⟨h_low, h_low'⟩ : X.lowering B = (X.rank (insert c B) : ℤ) % 2 ∧
      X.lowering (insert c B) = (X.rank B : ℤ) % 2 := hX.lowering_eq_rank_emod_two hB hc hcB
  rw [hl.card_eq, hl'.card_eq, ← h_low, ← h_low']
  refine ⟨?_, fun x r h_eq ↦ ?_⟩
  · rw [hl.image_eq, hl'.image_eq, rank_insert hcB, Nat.add_sub_cancel_left, entries_insert, block]
  · rw [hl.sign_eq, hl'.sign_eq, ← h_eq, sign_eq_ite_sign_insert hc hcB]
    split_ifs with h_counts <;> simp [h_counts]

/-- Let X be separated with bound h (`IsSeparated h`), B ⊆ `X.centres`, c a centre outside B with
`X.isUp c = false`, B' = B ∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of
ranks `card n`, `card n'`. Here λ_B is the stem of X together with the blocks of the centres in B,
lowered by ½ or 0. If h ≥ 500(`card n` + `card n'`)³, then l and l' satisfy the block rule with
γ = `X.centre c` + ⌊`card n`/2⌋ and γ' = `X.centre c` + ⌊`card n'`/2⌋. -/
theorem IsParam.isBlockRule_insert_of_down {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_down : X.isUp c = false) :
    IsBlockRule (X.centre c + (card n : ℤ) / 2) (X.centre c + (card n' : ℤ) / 2) l l' := by
  subst h_insert
  obtain ⟨h_entries, h_signs⟩ := hl.image_eq_union_and_sign_ne_iff hl' hX hB hc hcB
  rw [isBlockRule_iff_of_character (hl.card_le_card_insert hl' hcB) rfl rfl]
  refine ⟨(hl.hasGap hX hB).mono h_gap, (hl'.hasGap hX (insert_subset hc hB)).mono h_gap,
    h_entries, fun x r h_eq ↦ ?_⟩
  -- For a down centre, c counts for the entries below it.
  simp [h_signs x r h_eq, CountsFor, h_down]

/-- Let X have separation h, let B be a set of its centres, c a centre outside B that is up, B' = B
∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of ranks n, n', where λ_B is the
stem with the blocks of B, lowered by ½ or 0. If h ≥ 500(n + n')³, then −l and −l' satisfy the block
rule with γ = −c + ⌈n/2⌉, γ' = −c + ⌈n'/2⌉: both have the gap 500(n + n')³, the shifted entries of
−l' are those of −l and a block centred at 0, and the coordinates of a common shifted entry have
equal signs if it is positive and opposite signs if it is negative. -/
theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.centre c + ((card n : ℤ) + 1) / 2) (-X.centre c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by
  subst h_insert
  obtain ⟨h_entries, h_signs⟩ := hl.image_eq_union_and_sign_ne_iff hl' hX hB hc hcB
  rw [isBlockRule_iff_of_character_conj (hl.card_le_card_insert hl' hcB) rfl rfl]
  refine ⟨((hl.hasGap hX hB).mono h_gap).neg,
    ((hl'.hasGap hX (insert_subset hc hB)).mono h_gap).neg, ?_, fun x r h_eq ↦ ?_⟩
  · have h_neg : (univ.image fun r : n' ↦ l' r + (card n : ℤ) % 2).image Neg.neg =
        (univ.image fun x : n ↦ l x + (card n' : ℤ) % 2).image Neg.neg ∪
          centredBlock (-X.centre c) (card n' - card n) := by
      rw [h_entries, image_union, image_neg_centredBlock]
    simpa only [image_image, Function.comp_def, neg_add, sub_eq_add_neg, Pi.neg_apply,
      centredBlock] using h_neg
  · change -l x - (card n' : ℤ) % 2 = -l' r - (card n : ℤ) % 2 at h_eq
    change s x ≠ t r ↔ -l x - (card n' : ℤ) % 2 < 2 * -X.centre c
    -- For an up centre, c counts for the entries above it.
    simp only [h_signs x r (by omega), CountsFor, h_up, ite_eq_left]
    omega

end CentreSystem

end New

end GrhPort2

-- New.UpperBound.Objects.Parameters
section GrhPort3

/-!
# Index sets, signs and parameters of the grids; the parameters of every step correspond

Two grids of unitary groups, `Y` and `Ỹ`, with nodes `(i, j)`, are treated together by a flag `z`
(`false` for `Y`, `true` for `Ỹ`). A node has a base block of `r` (in `Ỹ`, `r + 1`) indices, `i`
added blocks of one kind and `j` of another (`New.BlockIndex`). For `z = false` the node `(i, j)` is
`Y^i_j` with its parameter. For `z = true` it is `Ỹ^j_i` with the negative of its parameter, so that
one formula serves both grids. An offset `o` shifts the second kind of block; the grids have
`o = 0`, and the nodes with `i = 0` are the intervals `[o + 1, o + j]` of the triangles.

* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: index set, signs and doubled
  parameter of a node.
* `New.Data.gridDiagEquiv`: at `(j, j)`, `j ≤ m`, `Ỹ` is `Y` plus one vector of sign `(-1)^j`.
* `New.Data.gridParam_interlace`: at the node `(m, m)` the parameter of `Y` and that of `Ỹ`
  (`-gridParam true`) interlace.
* `New.Data.gridCentres`, `New.Data.isParam_gridParam`: the parameter of a node consists of a stem
  and the blocks of a set of centres (`New.CentreSystem`).
* `New.Data.paramsCorrespond_grid_succ_left`, `New.Data.paramsCorrespond_grid_succ_right`,
  `New.Data.paramsCorrespond_leftPair`: each step inserts a block, so the parameters correspond
  (`New.ParamsCorrespond`).

Notions from other files:
* `New.Data`: the admissible data `D`, with `m` (even) lifts, the rank `r` (odd), `k = r + 1 - m`,
  `t = 5 r`, the gap `Δ = D.gap = 2 halfGap` and the set `D.Φ` of infinite places.
* `New.Data.RowIndex`: an index set with `r` elements, numbered by `New.Data.basisNumber`.
* `New.Data.liftWeight`: the centre `w_j = κ_j = κ + (j + 1/2) Δ` at an infinite place, with
  `κ = D.weight`, the gap `Δ = D.gap` and `Δ / 2 = D.halfGap`.
* `New.Data.targetParameter`: the target parameter, the vector
  `λ^Y = ([k - 1]; -κ_{1/2}, -κ_{3/2}, …)`, with entries numbered from `0`; the entry `r` is
  `-κ_{m+1/2}`.
* `New.ParamsCorrespond γ γ' l l' s s'`: at each infinite place, the doubled parameters `l` (signs
  `s`) and `l'` (signs `s'`) satisfy the block rule (`New.IsBlockRule`) for the weights `γ`, `γ'`.
-/

noncomputable section

namespace New.Data

open Fintype Function Finset BlockIndex Exchange

section Nodes

variable {j : ℕ} {P : Parameters} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

/-- The index set of the node `(i, j)`. For `z = false` (grid `Y`) it is `D.RowIndex` with `i`
and then `j` blocks of length `t`. For `z = true` (grid `Ỹ`) it is `D.RowIndex ⊕ Unit` with `i`
blocks of length `t + 1` and `j` blocks of length `t - 1`. -/
protected def GridIndex (j : ℕ) : Type :=
  BlockIndex (BlockIndex (BlockIndex D.RowIndex Unit z.toNat) (Fin (D.t + z.toNat)) i)
    (Fin (D.t - z.toNat)) j
  deriving Fintype, DecidableEq

lemma gridIndex_false (j : ℕ) :
    D.GridIndex false i j = BlockIndex (BlockIndex D.RowIndex (Fin D.t) i) (Fin D.t) j := rfl

/-- The index set `D.GridIndex true i j` of the node `(i, j)` of grid `Ỹ` is `D.RowIndex ⊕ Unit`
with `i` blocks `Fin (D.t + 1)` and then `j` blocks `Fin (D.t - 1)`. -/
lemma gridIndex_true (j : ℕ) : D.GridIndex true i j =
    BlockIndex (BlockIndex (D.RowIndex ⊕ Unit) (Fin (D.t + 1)) i) (Fin (D.t - 1)) j := rfl

/-- The numbering of the base index set: `D.basisNumber` on `D.RowIndex`, and `r` for the extra
point of grid `Ỹ`. -/
def gridNumber : ∀ z : Bool, BlockIndex D.RowIndex Unit z.toNat ≃ Fin (D.r + z.toNat)
  | false => D.basisNumber
  | true => (D.basisNumber.sumCongr finOneEquiv.symm).trans finSumFinEquiv

/-- A chosen splitting of the index set of the node `(i, j)` into blocks. An index becomes either a
base number or a pair `(l, b)` of a block of the first or second kind and a position in that block.
At the node `(0, 0)` the base number is the one under `D.gridNumber z`; otherwise the bijection is
arbitrary (`New.BlockIndex.equivSum`). -/
def gridBlockEquiv {z : Bool} {i : ℕ} : D.GridIndex z i j ≃
    (Fin (D.r + z.toNat) ⊕ Fin i × Fin (D.t + z.toNat)) ⊕ Fin j × Fin (D.t - z.toNat) :=
  equivSum (equivSum (D.gridNumber z) i) j

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise, the
subtraction being truncated at `0`. -/
lemma entrySign_eq_ite (j a : ℕ) :
    entrySign o j a = (if (o + a + min (a - o) j) % 2 = 1 then -1 else 1) := by
  grind [entrySign_eq_neg_one_pow, neg_one_pow_eq_ite]

/-- The signs at the node `(i, j)` with offset `o`; the grids are the case `o = 0`, the triangles
the case `i = 0`. The base index with number `n` has the sign `entrySign o j (n + 1 - k)`, and the
added blocks have the sign `+1`. -/
def gridSigns (j : ℕ) (x : D.GridIndex z i j) : ℤˣ :=
  (D.gridBlockEquiv x).elim
    (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ entrySign o j (n.val + 1 - D.k)) 1) 1

/-- The doubled parameter at the node `(i, j)` with offset `o` and the infinite place `τ`: an
integer vector on the index set (`HCParam`). For `o = 0` it is twice the
parameter of `Y^i_j` if `z = false`, and minus twice the parameter of `Ỹ^j_i` if `z = true`; see
`gridParam_false` and `neg_gridParam_true`. A block of length `s` centred at `c` has the doubled
entries `2c + s - 1, 2c + s - 3, …, 2c - s + 1`. -/
def gridParam (j : ℕ) (τ : D.Φ) : HCParam (D.gridSigns z o i j) := fun x : D.GridIndex z i j ↦
  let y : ℤ := (D.gridBlockEquiv x).elim
    (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val)
      fun (l, b) ↦ 2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b)
    fun (l, b) ↦ D.t - 1 - 2 * (D.liftWeight (l + 1 + o) τ + z.toNat) - 2 * b
  bif z then y + 1 else if (j + i) % 2 = 1 then y - 1 else y

/-- Grid `Y`: `D.gridParam false o i j τ` is twice `D.targetParameter τ` on the base, with blocks of
length `t` centred at `w_l` (`1 ≤ l ≤ i`) and at `-w_(o+l)` (`1 ≤ l ≤ j`). All entries are lowered
by `1` if `i + j` is odd. -/
lemma gridParam_false (x : D.GridIndex false i j) :
    D.gridParam false o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + false.toNat) ↦ 2 * D.targetParameter τ n.val)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + D.t - 1 - 2 * b : ℤ))
        (fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + D.t - 1 - 2 * b : ℤ)) -
      (if (j + i) % 2 = 1 then 1 else 0) := by
  rw [gridParam, Bool.cond_false]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- Grid `Ỹ`: `D.gridParam true o i j τ` is twice `D.targetParameter τ`, plus `1`, on the base, with
blocks of length `t + 1` centred at `w_l` (`1 ≤ l ≤ i`) and blocks of length `t - 1` centred at
`-w_(o+l)` (`1 ≤ l ≤ j`). -/
lemma gridParam_true (x : D.GridIndex true i j) :
    D.gridParam true o i j τ x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ 2 * D.targetParameter τ n.val + 1)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + 1) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (-2 * D.liftWeight (l + 1 + o) τ + (D.t - 1) - 1 - 2 * b : ℤ) := by
  rw [gridParam, Bool.cond_true]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The doubled parameter of `Ỹ^j_i` is minus `gridParam true 0 i j`, entry by entry: minus twice
`D.targetParameter τ`, minus `1`, on the base, and rising blocks of length `t + 1` centred at `-w_l`
(`1 ≤ l ≤ i`) and of length `t - 1` centred at `w_l` (`1 ≤ l ≤ j`). -/
lemma neg_gridParam_true (x : D.GridIndex true i j) :
    (-D.gridParam true 0 i j τ) x =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + true.toNat) ↦ -(2 * D.targetParameter τ n.val) - 1)
          fun (l, b) ↦ (-2 * D.liftWeight (l + 1) τ - (D.t + 1) + 1 + 2 * b : ℤ))
        fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ - (D.t - 1) + 1 + 2 * b : ℤ) := by
  rw [Pi.neg_apply, gridParam_true]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- The signs of the space `Y_j` on its index type `D.Y j` (`D.RowIndex` and `j` blocks of length
`t`), which is the node `(0, j)` of grid `Y` with offset `0`. -/
def signsY (j : ℕ) : D.Y j → ℤˣ := D.gridSigns false 0 0 j

/-- Twice the parameter of the space `Y_j` at each infinite place, on the index type `D.Y j`
(`D.RowIndex` and `j` blocks of length `t`): the node `(0, j)` of grid `Y` with offset `0`. -/
def paramY (j : ℕ) : D.Φ → D.Y j → ℤ := D.gridParam false 0 0 j

variable {z o i}

/-- A step between two nodes inserts the block of a centre `±w_{l+1}`, and each of the two nodes has
a weight: if its index type `n` has cardinality `N`, the weight at `τ` is `⌊N/2⌋ - w_{l+1}(τ)` for
`c = true` and `⌈N/2⌉ - w_{l+1}(τ)` for `c = false`. The ceiling is written `(N + 1) / 2`. -/
def gridWeight (c : Bool) (l : ℕ) (n : Type) [Fintype n] (τ : D.Φ) : ℤ :=
  (((Fintype.card n + (!c).toNat) / 2 : ℕ) - D.liftWeight (l + 1) τ : ℤ)

/-- The product over the infinite places of the field `D.E` of the chosen joint harmonic
polynomials (`New.jointHarmonic`) for the nodes `(a, b)` and `(i, j)` of grid `z` with offset `o`.
The weights are `D.gridWeight c l`, where `l` gives the centre `±w_{l+1}` of the step and `c` the
rounding. The parameters are negated (`negIf`) if `d` is true, as for the step from `(i, j)` to
`(i + 1, j)` (see `paramsCorrespond_grid`). -/
def gridHarmonic (o : ℕ) (d c : Bool) (l : ℕ) (z : Bool) (a b i j : ℕ) :
    MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z i j × D.GridIndex z a b) ℂ :=
  jointHarmonic (D.gridWeight c l (D.GridIndex z a b)) (D.gridWeight c l (D.GridIndex z i j))
    (negIf d (D.gridParam z o a b)) (negIf d (D.gridParam z o i j)) (D.gridSigns z o a b)
    (D.gridSigns z o i j)

/-! ### Ranks and numbers of negative signs -/

/-- The node `(i, j)` has rank `r + i t + j t` in grid `Y`, and `r + 1 + i (t + 1) + j (t - 1)` in
grid `Ỹ`, where it is the space `Ỹ^j_i`. -/
lemma card_gridIndex : Fintype.card (D.GridIndex z i j) =
    D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := by
  simp [card_congr D.gridBlockEquiv]

/-- The negative signs of the node `(i, j)` with offset `o` all lie on the base, so their number
is that of the `n < r + z` with `entrySign o j (n + 1 - k) = -1`. -/
lemma negCount_gridSigns_eq_sum : negCount (D.gridSigns z o i j) =
    ∑ n ∈ range (D.r + z.toNat), (if (entrySign o j (n + 1 - D.k) = -1) then 1 else 0) := by
  rw [negCount, Fintype.card_subtype, card_filter, ← D.gridBlockEquiv.symm.sum_comp, sum_range]
  -- the added blocks have the sign `+1` and contribute nothing
  simp [gridSigns, -sum_boole]
  rfl

/-- With offset `0`, the node `(i, j)` has `⌊(m - j)/2⌋` negative signs in grid `Y` and
`⌊(m - j + 1)/2⌋` in grid `Ỹ` (the space `Ỹ^j_i`), where `m - j` is truncated at `0`. -/
lemma negCount_gridSigns (z : Bool) (i j : ℕ) :
    negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 := by
  -- `entrySign 0 j a = -1` exactly for `a = j + 1, j + 3, …`
  have h_count (N : ℕ) : ∑ n ∈ range N, (if entrySign 0 j (n + 1 - D.k) = -1 then 1 else 0) =
      (N + 1 - D.k - j) / 2 := by
    induction N with
    | zero => grind [sum_range_zero]
    | succ N ih => grind [entrySign_eq_ite, units_ne_neg_self, sum_range_succ]
  rw [negCount_gridSigns_eq_sum, h_count]
  grind [Bool, D.r_add_one]

/-- With offset `0`, the signs of grid `Ỹ` at the node `(0, 0)` are those of `D.Y 0` (`D.signsY 0`),
with the sign `+1` at the extra point. -/
lemma gridSigns_true_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 := by
  ext1 (x | x)
  · rfl
  · -- the extra point has the number `r`, and `r + 1 - k = m` is even
    change entrySign 0 0 (D.r + (finOneEquiv.symm x : ℕ) + 1 - D.k) = 1
    simp [entrySign_eq_ite, show (D.r + 1 - D.k) % 2 = 0 by grind]

/-- On the diagonal, with offset `0`, the signs of `Ỹ` are, up to a bijection of the index types,
the signs of `Y` together with one more sign `(-1) ^ min j m`. -/
lemma exists_equiv_diagonal_signs (j : ℕ) :
    ∃ e : D.GridIndex true j j ≃ D.GridIndex false j j ⊕ Unit,
      Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ min j D.m) ∘ e =
        D.gridSigns true 0 j j := by
  -- It suffices to compare the cardinalities and the numbers of negative signs.
  have h_card :
      Fintype.card (D.GridIndex true j j) = Fintype.card (D.GridIndex false j j ⊕ Unit) := by
    have h_blocks : j * (D.t + 1) + j * (D.t - 1) = j * D.t + j * D.t := by
      zify [D.t_odd.pos]
      ring
    simp only [card_sum, card_unit, card_gridIndex, Bool.toNat_true, Bool.toNat_false, add_zero,
      tsub_zero]
    omega
  -- the extra point counts as negative exactly when `min j m` is odd
  have h_extra : negCount (fun _ : Unit ↦ (-1) ^ min j D.m) = min j D.m % 2 := by
    rcases Nat.even_or_odd (min j D.m) with h_even | h_odd
    · simp [negCount, h_even.neg_one_pow, Nat.even_iff.1 h_even]
    · simp [negCount, h_odd.neg_one_pow, Nat.odd_iff.1 h_odd]
  have h_neg : negCount (D.gridSigns true 0 j j) =
      negCount (Sum.elim (D.gridSigns false 0 j j) fun _ : Unit ↦ (-1) ^ min j D.m) := by
    rw [negCount_sumElim, negCount_gridSigns, negCount_gridSigns, h_extra]
    grind
  exact exists_equiv_comp_eq_of_negCount_eq h_card h_neg

/-- A bijection from the index set of `Y` at `(j, j)` plus one point to that of `Ỹ`. It is the
identity for `j = 0`. Otherwise it is chosen to match the signs (`exists_equiv_diagonal_signs`). -/
def gridDiagEquiv : ∀ j : ℕ, D.GridIndex false j j ⊕ Unit ≃ D.GridIndex true j j
  | 0 => Equiv.refl (D.GridIndex false 0 0 ⊕ Unit)
  | j + 1 => (D.exists_equiv_diagonal_signs (j + 1)).choose.symm

/-- For `j ≤ m` and offset `0`, the signs of `Ỹ` at `(j, j)` are, through `D.gridDiagEquiv j`,
those of `Y` together with the sign `(-1)^j` at the extra point. -/
lemma sumElim_gridSigns_comp_gridDiagEquiv_symm (hj : j ≤ D.m) :
    Sum.elim (D.gridSigns false 0 j j) (fun _ : Unit ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
      D.gridSigns true 0 j j := by
  cases j with
  | zero => exact D.gridSigns_true_zero.symm
  | succ j =>
    rw [gridDiagEquiv, Equiv.symm_symm]
    simpa only [min_eq_left hj] using (D.exists_equiv_diagonal_signs (j + 1)).choose_spec

/-! ### Gaps, interlacing and sizes of the parameters -/

/-- The parity of the size of the index set `D.GridIndex z i j` of the node `(i, j)`: it is even in
grid `Ỹ` (`z = true`), and in grid `Y` (`z = false`) it is odd iff `i + j` is even. -/
lemma card_gridIndex_mod_two (z : Bool) (i j : ℕ) :
    Fintype.card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) := by
  -- each added block has odd length in grid `Y` and even length in grid `Ỹ`
  rw [card_gridIndex]
  induction i with
  | zero => induction j <;> grind [D.r_odd, D.t_odd]
  | succ i ih => grind [D.t_odd]

/-- The weights `D.liftWeight a τ` increase by at least `D.gap` from `a` to any `b > a`, and by at
least `2 * D.gap` if `b > a + 1`. -/
lemma liftWeight_add_gap_le (a b : ℕ) (hab : a < b) :
    D.liftWeight a τ + (if a + 1 < b then 2 else 1) * D.gap ≤ D.liftWeight b τ := by
  have h_succ (c : ℕ) : D.liftWeight (c + 1) τ = D.liftWeight c τ + D.gap := by grind
  induction hab with
  | refl => simp [h_succ]
  | step hab ih => grind

local grind_pattern liftWeight_add_gap_le => D.liftWeight a τ, D.liftWeight b τ

/-- For `m ≤ j` and offset `0`, all signs at the node `(i, j)` are `+1`. -/
lemma gridSigns_eq_one (hj : D.m ≤ j) : D.gridSigns z 0 i j = 1 := by
  funext x
  rw [gridSigns]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | y) | y
  · -- here `n + 1 - k ≤ m ≤ j`, so the exponent of `-1` is `2 (n + 1 - k)`
    have h_le : n + 1 - D.k ≤ j := by grind [Bool]
    simp [entrySign_eq_neg_one_pow, h_le, ← two_mul]
  all_goals rfl

/-- The number of entries above `x` of the falling block `A, A - 2, …` of length `n` is
`⌊(A + 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - 2 * b then 1 else 0 : ℤ) = max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- The number of entries above `x` of the rising block `A, A + 2, …` of length `n` is
`⌊(A + 2 n - 1 - x) / 2⌋`, clamped to the interval `[0, n]`. -/
lemma sum_ite_lt_add_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + 2 * b then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 2 * n - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih => grind [Fin.sum_univ_castSucc]

/-- Two blocks with step `2` and the same centre `c`, of lengths `n + 1` and `n`, interlace. The
left side is the number of entries above `x` of the longer block, less that of the shorter one. It
is `1` if `x` is below an integer `low ≤ c - n`, it is `0` if `x` is not below an integer
`high ≥ c + n`, and it is always `0` or `1`. -/
lemma max_min_succ_sub_max_min_mem_Icc (x : ℤ) {n c low high : ℤ} (hn : 0 ≤ n)
    (h_low : low ≤ c - n) (h_high : c + n ≤ high) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Icc (if x < low then 1 else 0 : ℤ) (if x < high then 1 else 0) := by
  grind

/-- The entry `D.k - 1 + a` of `D.targetParameter τ` is `D.halfGap - D.liftWeight (a + 1) τ`. -/
lemma targetParameter_sub_one_add (a : ℕ) :
    D.targetParameter τ (D.k - 1 + a) = D.halfGap - D.liftWeight (a + 1) τ := by
  grind [targetParameter_eq, D.k_pos]

/-- The base case of `gridParam_interlace`. Let `λ_n = D.targetParameter τ n` be the entries of the
target parameter and `s = 2 λ_(k-1)`. The number of `n < k` with `x < -2 λ_n - 1`, less the number
of `n < k - 1` with `x < 2 λ_n`, is `1` if `x < s`, is `0` if `-s - 1 ≤ x`, and is always `0` or
`1`. -/
lemma sum_ite_targetParameter_sub_sum_ite_mem_Icc (x : ℤ) :
    ∑ n ∈ range (D.k - 1 + 1), (if x < -(2 * D.targetParameter τ n) - 1 then 1 else 0 : ℤ) -
        ∑ n ∈ range (D.k - 1), (if x < 2 * D.targetParameter τ n then 1 else 0 : ℤ) ∈
      Icc (if x < 2 * D.targetParameter τ (D.k - 1) then 1 else 0 : ℤ)
        (if x < -(2 * D.targetParameter τ (D.k - 1)) - 1 then 1 else 0) := by
  -- The first `k - 1` entries of twice the target parameter form the block `k - 2, k - 4, …`.
  have h_k : D.k % 2 = 0 := Nat.even_iff.1 D.k_even
  have h_falling (n : Fin (D.k - 1)) : 2 * D.targetParameter τ n = D.k - 2 - 2 * n := by
    rw [targetParameter_eq, ite_eq_left (by omega)]
    omega
  have h_rising (n : Fin (D.k - 1)) : -(D.k - 2 - 2 * n : ℤ) - 1 = 1 - D.k + 2 * n := by ring
  -- The next entry lies far below this block.
  have h_next : D.targetParameter τ (D.k - 1) = D.halfGap - D.liftWeight 1 τ :=
    D.targetParameter_sub_one_add τ 0
  have h_centre : D.gap ≤ D.liftWeight 1 τ := D.nat_le_of_hasLogBound
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  rw [sum_range_succ, sum_range, sum_range, mem_Icc]
  simp only [h_falling, h_rising, sum_ite_lt_sub_two_mul, sum_ite_lt_add_two_mul, h_next]
  omega

/-- At the infinite place `τ` and with offset `0`, the entries of the parameters of the node
`(m, m)` of grid `Ỹ` (doubled, these are `-gridParam true`) and of grid `Y` (flag `false`)
alternate in decreasing order, the
first coming from `Ỹ`: for every integer `x`, the number of doubled entries above `x` on `Ỹ^m_m`,
less that on `Y^m_m`, is `0` or `1`. -/
lemma gridParam_interlace (x : ℤ) :
    (#{y' : D.GridIndex true D.m D.m | x < -D.gridParam true 0 D.m D.m τ y'} -
      #{y : D.GridIndex false D.m D.m | x < D.gridParam false 0 D.m D.m τ y} : ℤ) ∈ Icc 0 1 := by
  -- Count with the indicator `φ` of `x < y`, block by block. The difference lies between `φ s` and
  -- `φ (-s - 1)` for `s` twice the entry `r` of the target parameter; this sharper bound allows
  -- induction on `m`.
  have h_rank : D.r = D.k - 1 + D.m := by grind [D.r_add_one, D.k_pos]
  let φ (y : ℤ) : ℤ := if x < y then 1 else 0
  -- `g n y` is `⌊(y - x) / 2⌋` clamped to the interval `[0, n]`
  let g (n y : ℤ) : ℤ := max 0 (min n ((y - x) / 2))
  -- the counts over the blocks `A, A - 2, …` and `A, A + 2, …` of length `n`
  have h_falling (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A - 2 * b) = g n (A + 1) :=
    sum_ite_lt_sub_two_mul x A n
  have h_rising (A : ℤ) (n : ℕ) : ∑ b : Fin n, φ (A + 2 * b) = g n (A + 2 * n - 1) :=
    sum_ite_lt_add_two_mul x A n
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  -- the counts on `Y^m_m` and on `Ỹ^m_m`, for a base of `Y` with `r` entries
  let countY (r m : ℕ) : ℤ := ∑ n ∈ range r, φ (2 * D.targetParameter τ n) +
    ∑ l ∈ range m, g D.t (2 * D.liftWeight (l + 1) τ + D.t) + ∑ l ∈ range m,
      g D.t (-2 * D.liftWeight (l + 1) τ + D.t)
  let countYTilde (r m : ℕ) : ℤ := ∑ n ∈ range (r + 1), φ (-(2 * D.targetParameter τ n) - 1) +
    ∑ l ∈ range m, g (D.t + 1) (-2 * D.liftWeight (l + 1) τ + D.t + 1) +
    ∑ l ∈ range m, g (D.t - 1) (2 * D.liftWeight (l + 1) τ + D.t - 1)
  have h_bound (m : ℕ) : countYTilde (D.k - 1 + m) m - countY (D.k - 1 + m) m ∈
      Icc (φ (2 * D.targetParameter τ (D.k - 1 + m)))
        (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1)) := by
    induction m with
    | zero => simpa [countY, countYTilde, φ] using D.sum_ite_targetParameter_sub_sum_ite_mem_Icc τ x
    | succ m ih =>
      -- The down blocks at `-w_(m+1)` lie between the entries `k - 1 + m` and `k + m` of the target
      -- parameter, and the up blocks at `w_(m+1)` between their negatives.
      have h_succ : D.liftWeight (m + 1 + 1) τ = D.liftWeight (m + 1) τ + D.gap := by grind
      have h_down :
          g (D.t + 1) (-2 * D.liftWeight (m + 1) τ + D.t + 1) - g D.t
            (-2 * D.liftWeight (m + 1) τ + D.t) ∈
            Icc (φ (2 * D.targetParameter τ (D.k - 1 + (m + 1))))
              (φ (2 * D.targetParameter τ (D.k - 1 + m))) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        exact max_min_succ_sub_max_min_mem_Icc x (by omega) (by omega) (by omega)
      have h_up : g D.t (2 * D.liftWeight (m + 1) τ + D.t) - g (D.t - 1)
        (2 * D.liftWeight (m + 1) τ + D.t - 1) ∈
          Icc (φ (-(2 * D.targetParameter τ (D.k - 1 + m)) - 1))
            (φ (-(2 * D.targetParameter τ (D.k - 1 + (m + 1))) - 1)) := by
        rw [targetParameter_sub_one_add, targetParameter_sub_one_add]
        simpa only [sub_add_cancel, ← add_sub_assoc] using
          max_min_succ_sub_max_min_mem_Icc x (n := D.t - 1) (c := 2 * D.liftWeight (m + 1) τ)
            (by grind [D.t_odd.pos]) (by omega) (by omega)
      simp only [countY, countYTilde, ← add_assoc, sum_range_succ, mem_Icc] at ih h_down h_up ⊢
      omega
  have h_false : ∑ y, φ (D.gridParam false 0 D.m D.m τ y) = countY D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp [countY, gridParam_false, ← two_mul D.m, sum_prod_type, sum_range, h_falling]
  have h_true : ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') = countYTilde D.r D.m := by
    rw [← D.gridBlockEquiv.symm.sum_comp]
    simp only [countYTilde, neg_gridParam_true, Equiv.apply_symm_apply, sum_sum_type, sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, h_rising, sum_range, Bool.toNat_true,
      Nat.cast_pred D.t_odd.pos, Nat.cast_succ]
    ring_nf
  push_cast [card_filter]
  change ∑ y', φ ((-D.gridParam true 0 D.m D.m τ) y') -
    ∑ y, φ (D.gridParam false 0 D.m D.m τ y) ∈ Icc 0 1
  rw [h_true, h_false, h_rank]
  exact Icc_subset_Icc (ite_nonneg zero_le_one le_rfl) (ite_le_one le_rfl zero_le_one) (h_bound D.m)

/-- For `i, j ≤ m` and offset `0`, all entries of the doubled parameter at the node `(i, j)` have
absolute value at most `⌈20 b⌉`, where `b = D.b = exp D.logB`. -/
lemma abs_gridParam_le (hi : i ≤ D.m) (hj : j ≤ D.m) (x : D.GridIndex z i j) :
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  -- each entry is bounded by `10 * w (2 * m)`
  have h_top : 10 * D.liftWeight (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    linarith [D.liftWeight_le_two_mul_b (le_refl (2 * D.m)) τ, Nat.le_ceil (20 * D.b)]
  grw [← h_top, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind [targetParameter_eq]

/-- For `i, j ≤ m`, the node `(i, j)` of either grid has rank at most `2 * D.n m`, where
`D.n m = k + m (t + 1)`. -/
lemma card_gridIndex_le (hi : i ≤ D.m) (hj : j ≤ D.m) :
    Fintype.card (D.GridIndex z i j) ≤ 2 * D.n D.m :=
  calc
    _ = D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := D.card_gridIndex
    _ ≤ D.r + z.toNat + D.m * (D.t + z.toNat) + D.m * (D.t - z.toNat) := by gcongr
    _ ≤ 2 * (D.k + D.m * (D.t + 1)) := by grind [mul_tsub, Bool]

instance : Nonempty (D.GridIndex z i j) := by
  rw [← card_pos_iff, D.card_gridIndex]
  grind

/-! ### The centres of a grid and the blocks of its nodes -/

/-- The entries of the target parameter at `τ` are strictly decreasing. -/
lemma targetParameter_strictAnti : StrictAnti (D.targetParameter τ) := by
  grind [strictAnti_nat_of_succ_lt, targetParameter_eq]

/-- The entries of the target parameter are at most `k / 2`. -/
lemma two_mul_targetParameter_le (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := by
  grind [targetParameter_eq]

lemma gap_le_liftWeight_succ (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound

/-- For `l < l'`, the weight `D.liftWeight (l' + 1) τ` exceeds `D.liftWeight (l + 1) τ` by at least
the gap `D.gap`. -/
lemma liftWeight_succ_add_gap_le {l l' : ℕ} (h_lt : l < l') :
    D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ := by
  have h_mul : (l + 1 + 1) * D.gap ≤ (l' + 1) * D.gap := Nat.mul_le_mul_right D.gap (by omega)
  grind

/-- For `p < D.posRank j = D.k + j - 1`, the entry `p` of the target parameter at the infinite place
`τ` lies at least `D.halfGap` above the centre `-D.liftWeight j τ`: `D.halfGap ≤ D.targetParameter τ
p + D.liftWeight j τ`. -/
lemma halfGap_le_targetParameter_add_liftWeight {p : ℕ} (hp : p < D.posRank j) :
    D.halfGap ≤ D.targetParameter τ p + D.liftWeight j τ := by
  rw [posRank] at hp
  rw [targetParameter_eq]
  split_ifs with h_first
  · -- The entry is at least `-k`, small against `w_j ≥ D.gap = 2 halfGap`.
    have h_large : D.gap ≤ D.liftWeight j τ := D.nat_le_of_hasLogBound
    have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
    have h_gap : D.gap = 2 * D.halfGap := rfl
    omega
  · -- The entry is `halfGap - w_a` with `a = p + 2 - k ≤ j`.
    have h_index : p + 2 - D.k ≤ j := by omega
    rcases h_index.eq_or_lt with h_eq | h_lt
    · rw [h_eq, sub_add_cancel]
    · have h_below : D.liftWeight (p + 2 - D.k) τ + (if p + 2 - D.k + 1 < j then 2 else 1) * D.gap ≤
          D.liftWeight j τ := D.liftWeight_add_gap_le τ (p + 2 - D.k) j h_lt
      split_ifs at h_below <;> omega

/-- For `D.posRank j = D.k + j - 1 ≤ p`, the entry `p` of the target parameter lies at least
`D.halfGap` below the centre `-D.liftWeight j τ`. -/
lemma targetParameter_add_liftWeight_le_neg_halfGap {p : ℕ} (hp : D.posRank j ≤ p) :
    D.targetParameter τ p + D.liftWeight j τ ≤ -D.halfGap := by
  -- The entry is `halfGap - w_a` with `a = p + 2 - k > j`, and `w_a ≥ w_j + D.gap` with
  -- `D.gap = 2 halfGap`.
  rw [posRank] at hp
  have h_k : 0 < D.k := D.k_pos
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_above : D.liftWeight j τ + (if j + 1 < p + 2 - D.k then 2 else 1) * D.gap ≤ D.liftWeight
    (p + 2 - D.k) τ :=
    D.liftWeight_add_gap_le τ j (p + 2 - D.k) (by omega)
  rw [targetParameter_eq, ite_eq_right (by omega)]
  split_ifs at h_above <;> omega

/-- The centre `-D.liftWeight j τ` is at distance at least `D.halfGap` from the entries of
`D.targetParameter τ`. The entry `p` lies above it if `p < D.posRank j = k + j - 1`, and below it
otherwise. The two cases are `halfGap_le_targetParameter_add_liftWeight` and
`targetParameter_add_liftWeight_le_neg_halfGap`. -/
lemma targetParameter_add_liftWeight_gap (j : ℕ) (τ : D.Φ) (p : ℕ) :
    if p < D.posRank j then D.halfGap ≤ D.targetParameter τ p + D.liftWeight j τ
    else D.targetParameter τ p + D.liftWeight j τ ≤ -D.halfGap := by
  split_ifs with hp
  · exact D.halfGap_le_targetParameter_add_liftWeight τ hp
  · exact D.targetParameter_add_liftWeight_le_neg_halfGap τ (not_lt.1 hp)

/-- The centres of the grid `z` at `τ`: for `l < m` an up centre `w_(l+1)`, named `inl l`, and a
down centre `-w_(l+1)`, named `inr l`. The lengths are `t` in grid `Y`, and `t + 1` and `t - 1` in
grid `Ỹ`. The stem is the parameter on the base. In grid `Ỹ` this is the negative of the system of
the spaces `Ỹ^i_j`, whose up and down centres are exchanged. -/
def gridCentres (z : Bool) : CentreSystem (ℕ ⊕ ℕ) where
  centres := (range D.m).disjSum (range D.m)
  centre := Sum.elim (fun l : ℕ ↦ D.liftWeight (l + 1) τ) fun l : ℕ ↦ -D.liftWeight (l + 1) τ
  length := Sum.elim (fun _ : ℕ ↦ D.t + z.toNat) fun _ : ℕ ↦ D.t - z.toNat
  isUp := Sum.isLeft
  stem := (range (D.r + z.toNat)).image fun n : ℕ ↦ 2 * D.targetParameter τ n + z.toNat

/-- The centres whose blocks are present at the node `(i, j)` with offset `o`: the up centres
`l < i` and the down centres `o ≤ l < o + j`. -/
def gridBlocks (o i j : ℕ) : Finset (ℕ ⊕ ℕ) := (range i).disjSum (Ico o (o + j))

/-- The step from `(i, j)` to `(i + 1, j)` adds the up centre `i`. -/
lemma gridBlocks_succ_left (o i j : ℕ) :
    gridBlocks o (i + 1) j = insert (.inl i) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The step from `(i, j)` to `(i, j + 1)` adds the down centre `j + o`. -/
lemma gridBlocks_succ_right (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr (j + o)) (gridBlocks o i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

/-- The node `(i, j + 1)` with offset `o` has the centres of the node `(i, j)` with offset `o + 1`
and the down centre `o`. -/
lemma gridBlocks_succ_right_eq_insert_first (o i j : ℕ) :
    gridBlocks o i (j + 1) = insert (.inr o) (gridBlocks (o + 1) i j) := by
  ext (l | l) <;> grind [gridBlocks, inl_mem_disjSum, inr_mem_disjSum]

lemma card_stem_gridCentres (z : Bool) : #(D.gridCentres τ z).stem = D.r + z.toNat := by
  have h_inj : Injective fun n : ℕ ↦ 2 * D.targetParameter τ n + z.toNat :=
    fun a b hab ↦ (D.targetParameter_strictAnti τ).injective (by simpa using hab)
  rw [gridCentres, card_image_of_injective _ h_inj, card_range]

/-- For `i ≤ D.m` and `o + j ≤ D.m`, the centres `gridBlocks o i j` of the node `(i, j)` with offset
`o` lie in the centres `(D.gridCentres τ z).centres` of the grid `z` at `τ`. -/
lemma gridBlocks_subset (z : Bool) (hi : i ≤ D.m) (hj : o + j ≤ D.m) :
    gridBlocks o i j ⊆ (D.gridCentres τ z).centres :=
  disjSum_mono (range_subset_range.2 hi) (by grind)

end Nodes

/-- At an infinite place `τ` of the field `D.E`, the centres `±w_(l+1)(τ)`, `l < m`, of the grid `z`
are separated by `Δ - t - 2`. The block lengths have the parity of the size of the stem, the
parameter on the base. For each centre `c`, the doubled entries of the stem and of the blocks of the
other centres are at distance at least `Δ - t - 2` plus the block length of `c` from `2c`. -/
lemma isSeparated_gridCentres {P : Parameters} (D : Data P) (τ : D.Φ) (z : Bool) :
    (D.gridCentres τ z).IsSeparated (D.gap - D.t - 2) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  refine ⟨?length_mod_two, ?odd_add_card, ?stem_far, ?block_far⟩
  case length_mod_two =>
    rw [card_stem_gridCentres]
    simp only [gridCentres]
    rintro (l | l) - <;> grind [D.t_odd, D.r_odd]
  case odd_add_card =>
    rw [card_stem_gridCentres, gridCentres]
    grind [D.r_odd]
  case stem_far =>
    rintro c - y hy
    obtain ⟨n, -, rfl⟩ := mem_image.1 hy
    rcases c with l | l
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      simp only [gridCentres, Sum.elim_inl, le_abs]
      omega
    · have h_far : D.halfGap ≤ D.targetParameter τ n + D.liftWeight (l + 1) τ ∨
          D.targetParameter τ n + D.liftWeight (l + 1) τ ≤ -D.halfGap :=
        (lt_or_ge n (D.posRank (l + 1))).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
          (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
      simp only [gridCentres, Sum.elim_inr, le_abs]
      omega
  case block_far =>
    -- in all four cases the two centres are at least `D.gap` apart
    rintro (l | l) - (l' | l') - hne y hy
    all_goals
      obtain ⟨b, hb, rfl⟩ := mem_centredBlock.1 hy
      have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      have h_centre' : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      simp only [gridCentres, Sum.elim_inl, Sum.elim_inr, le_abs, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq] at hb hne ⊢
      omega

section Entries

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- The sign `entrySign o j a` is `-1` if `o + a + min (a - o) j` is odd and `1` otherwise. Let
`a ≤ D.m`. Let `y` be a doubled entry with `y ≤ 2 * D.liftWeight (l + 1) τ` for all `l ≥ i`. For `l`
outside `[o, o + j)`, let `y < -2 * D.liftWeight (l + 1) τ` hold exactly if `l < a`. Then
`entrySign o j a` is `(-1) ^ o` times the sign of `y` in `D.gridCentres τ z`, the centres of grid
`z` at the place `τ` (`CentreSystem.sign`). -/
lemma entrySign_eq_mul_sign {a : ℕ} {y : ℤ} (ha : a ≤ D.m)
    (h_up : ∀ l : ℕ, i ≤ l → y ≤ 2 * D.liftWeight (l + 1) τ)
    (h_down : ∀ l : ℕ, l ∉ Ico o (o + j) → (y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔ l < a)) :
    entrySign o j a = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j) y := by
  have h_set : {c ∈ (D.gridCentres τ z).centres \ gridBlocks o i j |
      (D.gridCentres τ z).CountsFor c y} = (range a \ Ico o (o + j)).map .inr := by
    ext c
    rw [mem_filter, mem_sdiff]
    rcases c with l | l
    · simpa [gridCentres, gridBlocks, CentreSystem.CountsFor] using fun _ ↦ h_up l
    · suffices (l < D.m ∧ l ∉ Ico o (o + j)) ∧ y < 2 * -(D.liftWeight (l + 1) τ : ℤ) ↔
          l < a ∧ l ∉ Ico o (o + j) by
        simpa [gridCentres, gridBlocks, CentreSystem.CountsFor, -mem_Ico]
      grind
  have h_count : #(range a \ Ico o (o + j)) + min (a - o) j = a := by
    rw [card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
    omega
  rw [CentreSystem.sign, h_set, card_map, entrySign_eq_neg_one_pow, ← pow_add]
  exact neg_one_pow_congr (by grind)

/-- The doubled entries at the node `(i, j)` of grid `z` with offset `o` and the infinite place `τ`,
after the lowering is undone; the lowering is `1` in grid `Y` for odd `i + j`, else `0`. Read `z` as
`0` or `1`, and put `λ_n = D.targetParameter τ n` and `w_a = D.liftWeight a τ`. The base entry with
number `n` is `2 λ_n + z`. The entry at the position `b` of the block `l` is
`2 w_(l+1) + (t + z) - 1 - 2 b` for a block of the first kind (`l < i`) and
`-2 w_(o+l+1) + (t - z) - 1 - 2 b` for a block of the second kind (`l < j`). -/
lemma gridParam_add_lowering (τ : D.Φ) (x : D.GridIndex z i j) :
    D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      (D.gridBlockEquiv x).elim
        (Sum.elim (fun n : Fin (D.r + z.toNat) ↦ 2 * D.targetParameter τ n.val + z.toNat)
          fun (l, b) ↦ (2 * D.liftWeight (l + 1) τ + (D.t + z.toNat : ℕ) - 1 - 2 * b : ℤ))
        fun (l, b) ↦ (2 * -D.liftWeight (o + l + 1) τ + (D.t - z.toNat : ℕ) - 1 - 2 * b : ℤ) := by
  have h_lowering : (D.gridCentres τ z).lowering (gridBlocks o i j) =
      if z = false ∧ (j + i) % 2 = 1 then 1 else 0 := by
    simp only [CentreSystem.lowering, card_stem_gridCentres, gridBlocks, card_disjSum, card_range,
      Nat.card_Ico]
    grind
  rw [h_lowering, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- Take two entries of the target parameter with numbers `n` and `n'`, where
`n + 1 - D.k ≠ n' + 1 - D.k` (truncated subtraction). They differ by at least the gap `D.gap`. -/
lemma gap_le_abs_targetParameter_sub {n n' : ℕ} (hne : n + 1 - D.k ≠ n' + 1 - D.k) :
    D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| := by
  wlog h_lt : n + 1 - D.k < n' + 1 - D.k generalizing n n' with h_main
  · rw [abs_sub_comm]
    exact h_main hne.symm (by omega)
  -- The later entry is `halfGap - w_(a+1)` with `a = n' + 1 - k` positive.
  have h_step : D.liftWeight (n + 1 - D.k + 1) τ + D.gap ≤ D.liftWeight (n' + 1 - D.k + 1) τ :=
    D.liftWeight_succ_add_gap_le τ h_lt
  have h_centre : D.gap ≤ D.liftWeight (n + 1 - D.k + 1) τ :=
    D.gap_le_liftWeight_succ τ (n + 1 - D.k)
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  grind [targetParameter_eq]

/-- For `l < j`, if the base entry with number `n` at the node `(i, j)` with offset `o` has sign
`entrySign o j (n + 1 - D.k) ≠ 1`, then `D.targetParameter τ n` is at distance at least
`3 * D.halfGap` from the block centre `-D.liftWeight (o + l + 1) τ`. The reason is that the two
entries of the target parameter next to this centre have the sign `+1`. -/
lemma three_mul_halfGap_le_abs_targetParameter_add_liftWeight {n l : ℕ} (hl : l < j)
    (h_sign : entrySign o j (n + 1 - D.k) ≠ 1) :
    3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| := by
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_ne : n + 1 - D.k ≠ o + l ∧ n + 1 - D.k ≠ o + l + 1 := by grind [entrySign_eq_ite]
  have h_above : n + 2 - D.k < o + l + 1 →
      D.liftWeight (n + 2 - D.k) τ + D.gap ≤ D.liftWeight (o + l + 1) τ := by
    intro h_lt
    have h_le := D.liftWeight_add_gap_le τ _ _ h_lt
    split_ifs at h_le <;> omega
  have h_below : o + l + 2 < n + 2 - D.k →
      D.liftWeight (o + l + 1) τ + 2 * D.gap ≤ D.liftWeight (n + 2 - D.k) τ := by
    intro h_lt
    have h_le := D.liftWeight_add_gap_le τ (o + l + 1) (n + 2 - D.k) (by omega)
    rwa [ite_eq_left h_lt] at h_le
  have h_far : 2 * D.gap ≤ D.liftWeight (o + l + 1) τ := D.nat_le_of_hasLogBound
  rw [targetParameter_eq, le_abs]
  split_ifs <;> omega

end Entries

/-- At an infinite place `τ` the doubled parameter of the node `(i, j)` of grid `z` with offset `o`
takes distinct values at distinct indices. -/
lemma gridParam_injective {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ) :
    Injective (D.gridParam z o i j τ) := by
  intro x y hxy
  have h_eq : D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j) =
      D.gridParam z o i j τ y + (D.gridCentres τ z).lowering (gridBlocks o i j) := by rw [hxy]
  rw [gridParam_add_lowering, gridParam_add_lowering] at h_eq
  -- The base entries are distinct. The blocks are short against the distance of their centres
  -- from each other and from the base entries.
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  have h_base (n n' : ℕ) (h_row : D.targetParameter τ n = D.targetParameter τ n') : n = n' :=
    (D.targetParameter_strictAnti τ).injective h_row
  have h_stem (n : ℕ) : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
  have h_centre (l : ℕ) : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
  have h_apart (l l' : ℕ) (h_near : |(D.liftWeight (l + 1) τ - D.liftWeight (l' + 1) τ : ℤ)| <
    D.gap) : l = l' := by
    have h_lt : l < l' → D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    have h_gt : l' < l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (l + 1) τ :=
      D.liftWeight_succ_add_gap_le τ
    rw [abs_lt] at h_near
    omega
  have h_far (n l : ℕ) :
      D.halfGap ≤ D.targetParameter τ n + D.liftWeight l τ ∨ D.targetParameter τ n + D.liftWeight l
        τ ≤
        -D.halfGap :=
    (lt_or_ge n (D.posRank l)).imp (D.halfGap_le_targetParameter_add_liftWeight τ)
      (D.targetParameter_add_liftWeight_le_neg_halfGap τ)
  refine D.gridBlockEquiv.injective ?_
  revert h_eq
  -- Each index lies in the base, in an up block or in a down block.
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    rcases D.gridBlockEquiv y with (⟨n', hn'⟩ | ⟨⟨l', hl'⟩, b', hb'⟩) | ⟨⟨l', hl'⟩, b', hb'⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.mk.injEq, reduceCtorEq]
  · grind only [h_base n n']
  · grind only [h_stem n, h_centre l']
  · grind only [h_far n (o + l' + 1)]
  · grind only [h_stem n', h_centre l]
  · grind [h_apart l l']
  · grind only [h_centre l, h_centre (o + l')]
  · grind only [h_far n' (o + l + 1)]
  · grind only [h_centre l', h_centre (o + l)]
  · grind [h_apart (o + l) (o + l')]

section Steps

variable {j : ℕ} {P : Parameters} (D : Data P) {z : Bool} {o i : ℕ} (τ : D.Φ)

/-- Each entry of the doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` has the parity
of `card (D.GridIndex z i j) - 1`, the size of the index set minus one. -/
lemma even_gridParam_add_card_sub_one (x : D.GridIndex z i j) :
    Even (D.gridParam z o i j τ x + card (D.GridIndex z i j) - 1) := by
  have h_t : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
  have h_rank : card (D.GridIndex z i j) % 2 = (if z then 0 else (i + j + 1) % 2) :=
    D.card_gridIndex_mod_two z i j
  generalize card (D.GridIndex z i j) = N at h_rank ⊢
  rw [Int.even_iff, gridParam]
  rcases D.gridBlockEquiv x with (n | ⟨l, b⟩) | ⟨l, b⟩ <;> grind

/-- At the infinite place `τ`, two entries of the doubled parameter at a node whose signs differ
are at least `2 * D.gap = 4 * D.halfGap` apart. -/
lemma two_mul_gap_le_abs_gridParam_sub {x y : D.GridIndex z i j}
    (h_sign : D.gridSigns z o i j x ≠ D.gridSigns z o i j y) :
    2 * D.gap ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y| := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  wlog h_neg : D.gridSigns z o i j x ≠ 1 generalizing x y with h_main
  · rw [abs_sub_comm]
    exact h_main h_sign.symm (by grind)
  -- The added blocks have the sign `+1`, so `x`, of sign `-1`, is a base index.
  obtain ⟨n, hx⟩ : ∃ n : Fin (D.r + z.toNat), D.gridBlockEquiv x = .inl (.inl n) := by
    rcases hx : D.gridBlockEquiv x with (n | p) | p <;> simp_all [gridSigns]
  rw [← add_sub_add_right_eq_sub _ _ ((D.gridCentres τ z).lowering (gridBlocks o i j)),
    gridParam_add_lowering, gridParam_add_lowering]
  rcases hy : D.gridBlockEquiv y with (n' | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩ <;>
    simp only [gridSigns, hx, hy, Sum.elim_inl, Sum.elim_inr, le_abs] at h_sign h_neg ⊢
  · -- `y` lies in the base
    have h_far : D.gap ≤ |D.targetParameter τ n - D.targetParameter τ n'| :=
      D.gap_le_abs_targetParameter_sub τ fun h_eq ↦ h_sign (by rw [h_eq])
    grind
  · -- `y` lies in an up block
    have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
    have h_centre : 2 * D.gap ≤ D.liftWeight (l + 1) τ := D.nat_le_of_hasLogBound
    omega
  · -- `y` lies in a down block
    have h_far : 3 * D.halfGap ≤ |D.targetParameter τ n + D.liftWeight (o + l + 1) τ| :=
      D.three_mul_halfGap_le_abs_targetParameter_add_liftWeight τ hl h_neg
    grind

/-- The doubled parameter `D.gridParam z o i j τ` at the node `(i, j)` with offset `o` has, at the
infinite place `τ`, the gap `D.gap` for the signs of the node (`HasGap`): its entries are distinct,
have the parity of the rank minus one, and differ by at least `2 * D.gap` where the signs differ. -/
lemma hasGap_gridParam (z : Bool) (o i j : ℕ) : (D.gridParam z o i j τ).HasGap D.gap where
  injective := D.gridParam_injective τ
  parity := D.even_gridParam_add_card_sub_one τ
  gap _ _ := D.two_mul_gap_le_abs_gridParam_sub τ

/-- Let `o + j ≤ m`, with `o = 0` (the grids) or `i = 0` (the triangles). For every infinite place
`τ`, the sign at the index `x` of the node `(i, j)` with offset `o` is `(-1) ^ o * (-1) ^ N`. Let
`y` be the doubled entry `gridParam` at `τ` and `x`, plus `1` if the stem of `D.gridCentres τ z` and
the set `gridBlocks o i j` both have odd size. Then `N` is the number of centres outside
`gridBlocks o i j` that are up and below `y / 2`, or down and above `y / 2`. -/
lemma gridSigns_eq_mul_sign (hj : o + j ≤ D.m) (h_zero : o = 0 ∨ i = 0) (x : D.GridIndex z i j) :
    D.gridSigns z o i j x = (-1) ^ o * (D.gridCentres τ z).sign (gridBlocks o i j)
      (D.gridParam z o i j τ x + (D.gridCentres τ z).lowering (gridBlocks o i j)) := by
  have h_z : z.toNat ≤ 1 := z.toNat_le
  have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_gap : D.gap = 2 * D.halfGap := rfl
  rw [gridParam_add_lowering, gridSigns]
  rcases D.gridBlockEquiv x with (⟨n, hn⟩ | ⟨⟨l, hl⟩, b, hb⟩) | ⟨⟨l, hl⟩, b, hb⟩
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
  · -- A base entry with number `n` lies below the down centres `l' < n + 1 - k`.
    have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
    refine D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' _ ↦ ?_
    · have h_stem : 2 * D.targetParameter τ n ≤ D.k := D.two_mul_targetParameter_le τ n
      have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_above : n < D.k + (l' + 1) - 1 → D.halfGap ≤ D.targetParameter τ n + D.liftWeight
        (l' + 1)
        τ :=
        D.halfGap_le_targetParameter_add_liftWeight τ
      have h_below : D.k + (l' + 1) - 1 ≤ n → D.targetParameter τ n + D.liftWeight (l' + 1) τ ≤
        -D.halfGap :=
        D.targetParameter_add_liftWeight_le_neg_halfGap τ
      omega
  · -- An up block lies above all down centres, and it occurs only for `o = 0`.
    obtain rfl : o = 0 := by omega
    have h_sign : entrySign 0 j 0 = 1 := by simp [entrySign_eq_neg_one_pow]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ D.m.zero_le (fun l' hl' ↦ ?_) fun l' _ ↦ ?_)
    · have h_far : D.liftWeight (l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ (by omega)
      omega
    · have h_centre : D.gap ≤ D.liftWeight (l + 1) τ := D.gap_le_liftWeight_succ τ l
      omega
  · -- The missing down centres above a down block are those with `l' < o`.
    have h_sign : entrySign o j o = 1 := by simp [entrySign_eq_neg_one_pow, ← two_mul]
    refine h_sign.symm.trans
      (D.entrySign_eq_mul_sign τ (by omega) (fun l' _ ↦ ?_) fun l' hl' ↦ ?_)
    · have h_centre : D.gap ≤ D.liftWeight (l' + 1) τ := D.gap_le_liftWeight_succ τ l'
      omega
    · have h_lt : l' < o + l → D.liftWeight (l' + 1) τ + D.gap ≤ D.liftWeight (o + l + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      have h_gt : o + l < l' → D.liftWeight (o + l + 1) τ + D.gap ≤ D.liftWeight (l' + 1) τ :=
        D.liftWeight_succ_add_gap_le τ
      rw [mem_Ico] at hl'
      omega

/-- Let `τ` be an infinite place of the field `D.E`, let `o + j ≤ m`, and let `o = 0` or `i = 0`.
The doubled parameter at `τ` of the node `(i, j)` of grid `z` with offset `o` is the parameter of
the set `gridBlocks o i j` in the system `D.gridCentres τ z`. -/
lemma isParam_gridParam (τ : D.Φ) (z : Bool) (hj : o + j ≤ D.m) (h_zero : o = 0 ∨ i = 0) :
    (D.gridCentres τ z).IsParam (gridBlocks o i j) ((-1) ^ o) (D.gridParam z o i j τ) := by
  refine ⟨?_, ?_, D.gridSigns_eq_mul_sign τ hj h_zero⟩
  · rw [card_gridIndex, CentreSystem.rank, card_stem_gridCentres]
    simp [gridBlocks, gridCentres, add_assoc]
  · have h_shift (p : ℕ → Prop) :
        (∃ l : ℕ, (o ≤ l ∧ l < o + j) ∧ p l) ↔ ∃ l < j, p (o + l) :=
      ⟨fun ⟨l, hl, hp⟩ ↦ ⟨l - o, by grind⟩, fun ⟨l, h_lt, hp⟩ ↦ ⟨o + l, by omega, hp⟩⟩
    ext y
    simp only [gridParam_add_lowering, mem_image, mem_univ, true_and]
    rw [D.gridBlockEquiv.exists_congr_left]
    simp [CentreSystem.entries, CentreSystem.block, gridCentres, gridBlocks, mem_centredBlock,
      Fin.exists_iff, h_shift, or_assoc, eq_comm (a := y)]

/-! ### The parameters at the two ends of a step correspond -/

/-- The separation `D.gap - D.t - 2` of the centres is at least `500 (N + N') ^ 3` for the ranks
`N`, `N'` of two nodes `(i, j)`, `(i', j')` of a grid with `i, j, i', j' ≤ m`. -/
lemma mul_card_gridIndex_add_pow_three_le {i' j' : ℕ} (hi : i ≤ D.m) (hj : j ≤ D.m) (hi' : i' ≤ D.m)
    (hj' : j' ≤ D.m) :
    500 * (card (D.GridIndex z i j) + card (D.GridIndex z i' j')) ^ 3 ≤ D.gap - D.t - 2 := by
  have h_size : 500 * (2 * D.n D.m + 2 * D.n D.m) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
  grw [D.card_gridIndex_le hi hj, D.card_gridIndex_le hi' hj']
  omega

/-- For `i + 1 ≤ D.m`, `j ≤ D.m` and offset `0`, the negated parameters of the nodes `(i, j)` and
`(i + 1, j)` correspond (`ParamsCorrespond`). The weight of a node with `N` indices is
`D.gridWeight z i`. The step inserts the block of the up centre `D.liftWeight (i + 1) τ`. -/
lemma paramsCorrespond_grid_succ_left (z : Bool) (i j : ℕ) (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    ParamsCorrespond (D.gridWeight z i (D.GridIndex z i j))
      (D.gridWeight z i (D.GridIndex z (i + 1) j))
      (-D.gridParam z 0 i j) (-D.gridParam z 0 (i + 1) j)
      (D.gridSigns z 0 i j) (D.gridSigns z 0 (i + 1) j) := by
  intro τ
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  have h_weight (a : ℕ) : D.gridWeight z i (D.GridIndex z a j) τ =
      -(D.gridCentres τ z).centre (.inl i) + ((card (D.GridIndex z a j) : ℤ) + 1) / 2 := by
    simp only [gridWeight, gridCentres, Sum.elim_inl]
    grind [D.card_gridIndex_mod_two z a j]
  have h_param (a : ℕ) :
      (D.gridCentres τ z).IsParam (gridBlocks 0 a j) ((-1) ^ 0) (D.gridParam z 0 a j τ) :=
    D.isParam_gridParam τ z (by omega) (.inl rfl)
  rw [h_weight, h_weight]
  exact (h_param i).isBlockRule_neg_insert_of_up (h_param (i + 1)) (gridBlocks_succ_left 0 i j)
    (D.isSeparated_gridCentres τ z) (D.gridBlocks_subset τ z (by omega) (by omega))
    (inl_mem_disjSum.2 (mem_range.2 hi)) (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le (by omega) hj hi hj) rfl

/-- The weight of the character of a step that inserts the block of the down centre `-w_(l+1)` is
this centre plus half the rank of the node, rounded down. -/
lemma gridWeight_not (z : Bool) (l i j : ℕ) :
    D.gridWeight (!z) l (D.GridIndex z i j) τ =
      (D.gridCentres τ z).centre (.inr l) + (card (D.GridIndex z i j) : ℤ) / 2 := by
  -- In grid `Ỹ` (`z = true`) the ranks are even, so the two roundings of half the rank agree.
  simp only [gridWeight, gridCentres, Sum.elim_inr]
  grind [D.card_gridIndex_mod_two z i j]

/-- The parameters correspond along the edge from `(i, j)` to `(i, j + 1)`, in the grids (`o = 0`)
and in the triangles (`i = 0`). At each infinite place `τ` they satisfy the block rule `IsBlockRule`
for the weights `D.gridWeight (!z) (j + o)` of the two nodes (see `gridWeight_not`). The step
inserts the block of the down centre `-D.liftWeight (j + o + 1) τ`. -/
lemma paramsCorrespond_grid_succ_right (z : Bool) (o i j : ℕ) (hi : i ≤ D.m)
    (hj : j + 1 + o ≤ D.m) (h_zero : o = 0 ∨ i = 0) :
    ParamsCorrespond (D.gridWeight (!z) (j + o) (D.GridIndex z i j))
      (D.gridWeight (!z) (j + o) (D.GridIndex z i (j + 1)))
      (D.gridParam z o i j) (D.gridParam z o i (j + 1))
      (D.gridSigns z o i j) (D.gridSigns z o i (j + 1)) := by
  intro τ
  have h_param (b : ℕ) (hb : b ≤ j + 1) :
      (D.gridCentres τ z).IsParam (gridBlocks o i b) ((-1) ^ o) (D.gridParam z o i b τ) :=
    D.isParam_gridParam τ z (by omega) h_zero
  have h_centre : .inr (j + o) ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact (h_param j j.le_succ).isBlockRule_insert_of_down (h_param (j + 1) le_rfl)
    (gridBlocks_succ_right o i j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z hi (by omega)) h_centre (by simp [gridBlocks, add_comm])
    (D.mul_card_gridIndex_add_pow_three_le hi (by omega) hi (by omega)) rfl

/-- Both kinds of step in one statement, for arguments that treat them together: `isLeft = true` is
`paramsCorrespond_grid_succ_left` and `isLeft = false` is `paramsCorrespond_grid_succ_right`. The
equation `h_step` fixes the target `(i', j')` and the weights: at a node of rank `N` the weight
`D.gridWeight weightGrid weightIdx` is `N / 2`, rounded down if `weightGrid` is true and up
otherwise, less `w_(weightIdx+1)`. The target satisfies `i' ≤ m` and `j' + o ≤ m`, and it lies in a
grid (`o = 0`) or in a triangle (`i' = 0`). -/
lemma paramsCorrespond_grid (isLeft z : Bool) (o i j : ℕ) {weightGrid : Bool} {weightIdx i' j' : ℕ}
    (h_step : (weightGrid, weightIdx, i', j') =
      bif isLeft then (z, i, i + 1, j) else (!z, j + o, i, j + 1))
    (hi : i' ≤ D.m) (hj : j' + o ≤ D.m) (h_zero : o = 0 ∨ i' = 0) :
    ParamsCorrespond (D.gridWeight weightGrid weightIdx (D.GridIndex z i j))
      (D.gridWeight weightGrid weightIdx (D.GridIndex z i' j'))
      (negIf isLeft (D.gridParam z o i j)) (negIf isLeft (D.gridParam z o i' j'))
      (D.gridSigns z o i j) (D.gridSigns z o i' j') := by
  cases isLeft <;> cases h_step
  · exact D.paramsCorrespond_grid_succ_right z o i j hi hj h_zero
  · obtain rfl : o = 0 := h_zero.resolve_right i.succ_ne_zero
    exact D.paramsCorrespond_grid_succ_left z i j hi hj

end Steps

/-- Adding the first block of an interval, for `i + j < m`: the node `(0, j)` with offset `i + 1`
and the node `(0, j + 1)` with offset `i` have corresponding negated parameters: at each infinite
place they satisfy the block rule `IsBlockRule` for the weight that is, at each end, the rank `N`
minus `D.gridWeight (!z) i`. -/
lemma paramsCorrespond_neg_gridParam_insert_first {j : ℕ} {P : Parameters} (D : Data P) {z : Bool}
    {i : ℕ} (hij : i + j < D.m) :
    ParamsCorrespond
      (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
      (fun τ : D.Φ ↦
        card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
      (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
      (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) := by
  -- The signs at the offsets `i + 1` and `i` carry opposite common factors. So insert the block of
  -- `-w_(i+1)` on the opposite of the smaller space, and negate.
  suffices h_opposite : ParamsCorrespond (D.gridWeight (!z) i (D.GridIndex z 0 j))
      (D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)))
      (D.gridParam z (i + 1) 0 j) (D.gridParam z i 0 (j + 1))
      (-D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) by
    simpa only [neg_neg] using h_opposite.neg
  intro τ
  have h_small : (D.gridCentres τ z).IsParam (gridBlocks (i + 1) 0 j) ((-1) ^ i)
      (toHCParam (-D.gridSigns z (i + 1) 0 j) (D.gridParam z (i + 1) 0 j τ)) := by
    simpa only [pow_succ, mul_neg_one, neg_neg] using
      (D.isParam_gridParam τ z (o := i + 1) (j := j) (by omega) (.inr rfl)).neg_signs
  have h_large : (D.gridCentres τ z).IsParam (gridBlocks i 0 (j + 1)) ((-1) ^ i)
      (D.gridParam z i 0 (j + 1) τ) := D.isParam_gridParam τ z (by omega) (.inr rfl)
  have h_centre : .inr i ∈ (D.gridCentres τ z).centres :=
    inr_mem_disjSum.2 (mem_range.2 (by omega))
  rw [gridWeight_not, gridWeight_not]
  exact h_small.isBlockRule_insert_of_down h_large
    (gridBlocks_succ_right_eq_insert_first i 0 j) (D.isSeparated_gridCentres τ z)
    (D.gridBlocks_subset τ z D.m.zero_le (by omega)) h_centre (by simp [gridBlocks])
    (D.mul_card_gridIndex_add_pow_three_le D.m.zero_le (by omega) D.m.zero_le (by omega)) rfl

/-- Adding or removing the first block of an interval, for `i + j < m`: the negated parameters of
the node `(0, j)` with offset `i + 1` and of the node `(0, j + 1)` with offset `i` correspond, in
both directions. -/
lemma paramsCorrespond_leftPair {j : ℕ} {P : Parameters} (D : Data P) {i : ℕ} (z : Bool)
    (hij : i + j < D.m) :
    ParamsCorrespond
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (-D.gridParam z (i + 1) 0 j) (-D.gridParam z i 0 (j + 1))
        (D.gridSigns z (i + 1) 0 j) (D.gridSigns z i 0 (j + 1)) ∧
      ParamsCorrespond
        (fun τ : D.Φ ↦
          card (D.GridIndex z 0 (j + 1)) - D.gridWeight (!z) i (D.GridIndex z 0 (j + 1)) τ)
        (fun τ : D.Φ ↦ card (D.GridIndex z 0 j) - D.gridWeight (!z) i (D.GridIndex z 0 j) τ)
        (-D.gridParam z i 0 (j + 1)) (-D.gridParam z (i + 1) 0 j)
        (D.gridSigns z i 0 (j + 1)) (D.gridSigns z (i + 1) 0 j) :=
  ⟨D.paramsCorrespond_neg_gridParam_insert_first hij,
    (D.paramsCorrespond_neg_gridParam_insert_first hij).symm⟩

end New.Data

end

end GrhPort3

-- New.UpperBound.Objects.Rows
section GrhPort4

/-!
# Spaces Y_j and W_j, the forms on them, and the target parameter

This file treats the hermitian spaces Y_j and W_j and the forms on them, for admissible data
`New.Data` and a tame character ϑ with modulus Q. The chosen places are the prime divisors of
`New.Data.piM`, written π̄₀π̄₁ as one symbol, with conjugate `New.Data.piMBar` written π₀π₁. These
are one half of the places above M = p₀p₁, and N = ππ̄ is the level. The target parameter ς
(`New.Data.targetParameter`) is a staircase whose lower steps are at least the gap h = 2h₂ apart, so
the spaces of forms `New.Data.principalForms` are finite-dimensional. This file also sets up the
levels and Weil representation data along the spaces Y_j, the gaps of the target parameter, and the
Harish-Chandra parameters on the descent pairs (W_j, V_j).

## Main definitions and results

* `New.Data.spaceY`: the spaces Y_j with their lattices; `New.Data.spaceW`: the diagonal spaces W_j.
* `New.Data.goodForms`: the image of the idempotent e₀ on forms of principal level at the chosen
  places.
* `New.Data.isCuspKernel_typeKernel_paramW`: for signs such that entries of ς at indices of opposite
  sign differ by at least h, the kernel of this parameter (`New.Data.paramW` = 2ς) is a cusp kernel
  of order h₂.
* `New.Data.paramsCorrespond_descentPair`, `New.Data.fitsParams_descentPair`: the parameters on W_j
  and V_j correspond, by insertion of the block of the centre −w_j, and the descent pair (W_j, V_j)
  satisfies `New.DescentPair.FitsParams`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.Data.liftWeight`: the weight w_j = κ(σ) + j·h + h₂ at the infinite place σ, with
  κ = `New.Data.weight`, h the gap and h₂ half the gap.
-/

noncomputable section

/-- The bijection from κ plus a string of length 2ϱ + 1 to the basis indices
`New.Shape.BesselIndex`: κ goes to the x_i, and the string index a goes to e_a if a < ϱ, to z if
a = ϱ and to e*_{2ϱ−a} if a > ϱ (e and e* numbered from 0). -/
def New.Shape.besselIndexEquiv (𝔰 : Shape) : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex :=
  -- The inverse sends `e_i` to `i`, keeps `κ`, sends `z` to `ϱ` and `e*_i` to `2 ϱ - i`.
  Equiv.symm <|
    Equiv.ofBijective
        (Sum.elim (fun i ↦ Sum.inr ⟨i, by grind⟩)
          (Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ⟨𝔰.ϱ, by grind⟩) fun i ↦
            Sum.inr ⟨2 * 𝔰.ϱ - i, by grind⟩)) <| by
      -- an injection between finite sets of the same size
      simp [↓Fintype.bijective_iff_injective_and_card, Function.Injective]
      grind

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Sizes and places -/

/-- The number ϱ lies between m/4 and m, so that `exp (logX / 2 - 4) ≤ ϱ ≤ exp (logX / 2 + 2)`;
`u` chooses between the upper and the lower bound. -/
instance {u : Bool} : D.HasLogBound u D.ϱ (D.logX / 2 + (if u then 2 else -4)) := by
  have h_mem : (D.ϱ : ℝ) ∈ Set.Icc (D.m / 4 : ℝ) D.m := by
    have h_nat : D.m ≤ 4 * D.ϱ ∧ D.ϱ ≤ D.m := by grind [ten_thousand_le_m]
    simpa [field] using mod_cast h_nat
  exact .of_mem_Icc (D.m / 4) D.m h_mem (by cases u <;> grind [D.scale_inequalities])

/-- A place w of the modulus Q of ϑ, or the conjugate of one, divides the product `ϑ.normQ` of
the norms of the places of Q, and divides neither π̄₀π̄₁ (`D.piM`) nor the level N. -/
lemma normQ_mem_and_notMem_of_mem_Q (hw : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) :
    (ϑ.normQ : NumberField.RingOfIntegers D.E) ∈ w.asIdeal ∧
      D.piM ∉ w.asIdeal ∧
      (D.N : NumberField.RingOfIntegers D.E) ∉ w.asIdeal := by
  -- `w` contains its norm `q w = q (star w)`, a factor of `ϑ.normQ`.
  have h_dvd : w.q ∣ ϑ.normQ := by grind [Finset.dvd_prod_of_mem, q_star]
  have h_mem : (ϑ.normQ : NumberField.RingOfIntegers D.E) ∈ w.asIdeal :=
    mem_of_dvd _ (Nat.cast_dvd_cast h_dvd) (absNorm_mem _)
  -- `ϑ.normQ` is prime to `D.M * D.N`, where `D.M = D.piM * star D.piM`.
  have h_notMem : D.piM * star D.piM * D.N ∉ w.asIdeal := by
    grind [piM_mul_star, w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.cast]
  exact ⟨h_mem, fun h ↦ h_notMem (mul_mem_right _ _ (mul_mem_right _ _ h)),
    fun h ↦ h_notMem (mul_mem_left _ _ h)⟩

/-- The system of places (`New.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places
of the modulus Q of ϑ. -/
def levelPlaces : LevelPlaces D.E where
  ChosenIndex := (i : Fin 2) × D.ChosenPlace i
  TwistIndex := ϑ.Q
  chosenPlace := D.chosenPlace
  twistPlace := (↑)
  -- A chosen place contains `D.piM`; by `normQ_mem_and_notMem_of_mem_Q` a place of `ϑ.Q` or
  -- its conjugate does not.
  apart :=
    { injective := by
        have h_ne (x : Σ i : Fin 2, D.ChosenPlace i) (u : ϑ.Q) : D.chosenPlace x ≠ u := by
          grind [→ normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace]
        exact D.isConjApart_chosenPlace.injective.sumElim Subtype.val_injective h_ne
      star_ne := by
        grind [D.isConjApart_chosenPlace.star_ne, → normQ_mem_and_notMem_of_mem_Q, Data.chosenPlace,
          ϑ.star_notMem, star_star] }

/-- The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. Here `ϖ` is the
product of the chosen places above p₀, p₁, and `Q` is the product of the places of the modulus of
`ϑ` (`New.LevelPlaces.levelModulus`). -/
abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

/-- For `c ≠ 0` some place divides the modulus `D.twistModulus ϑ c b`, which is `ϖ^c Q` or `ϖ^c`
with `ϖ` the product of the chosen places. -/
lemma nonempty_modulus_places {D : Data P} {ϑ : D.TameChar} {c : ℕ} {b : Bool} [NeZero c] :
    Nonempty (D.twistModulus ϑ c b).places := by
  -- Any chosen place `x` above `D.levelPrime 0` divides the product of the chosen places.
  let x : Σ i : Fin 2, D.ChosenPlace i := ⟨0, chosenEquiv 0 1⟩
  refine ⟨D.chosenPlace x, ?_⟩
  calc
    (D.twistModulus ϑ c b).ideal ≤ (∏ i, (D.chosenPlace i).asIdeal) ^ c := mul_le_left
    _ ≤ ∏ i, (D.chosenPlace i).asIdeal := pow_le_self NeZero.out
    _ ≤ (D.chosenPlace x).asIdeal := Rows.prod_places_le_iff.2 ⟨x, rfl⟩

/-! ### Ideles, lattices and spaces -/

/-- A finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from the chosen places;
see `valued_chosenIdele` and `chosenIdele_apply_of_not_isChosen`. The ideal is a modulus because
the conjugate of a chosen place is not chosen. -/
def chosenIdele : (𝔸f D.E)ˣ :=
  Modulus.generator
    { ideal := span {D.piM}
      ne_bot := by simp
      not_le_star := by simpa [IsChosen] using fun _ ↦ IsChosen.not_star }

/-- The order of `chosenIdele` at `w` is the multiplicity of `w` in the ideal `(π̄₀ π̄₁)`, where
`π̄₀ π̄₁` is `D.piM`. -/
lemma valued_chosenIdele (w : FinPlace D.E) :
    Valued.v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) :=
  Modulus.valued_generator _ w

lemma chosenIdele_apply_of_not_isChosen (hw : ¬D.IsChosen w) : D.chosenIdele.val w = 1 := by
  have h_not_le : ¬span {D.piM} ≤ w.asIdeal := by rwa [span_singleton_le_iff_mem]
  exact (Modulus.generator_spec _).right.left w h_not_le

/-- The finite idele α/β, with α the idele of the Weil data (`New.WeilData`) and β the
conjugate of `chosenIdele`, which generates the ideal (π₀π₁); it generates the fractional ideal
𝔞 = 𝔞₀/π₀π₁, where 𝔞₀ is the ideal of α. -/
def ideleA : (𝔸f D.E)ˣ := WeilData.α / star D.chosenIdele

/-- The principal finite idele of E given by the nonzero element π. -/
def piNIdele : (𝔸f D.E)ˣ := principalIdele (Units.mk0 D.piN (by simp) : D.Eˣ)

/-- The principal idele of `π` satisfies `N = π π̄`, is a uniformiser at the places `D.piNPlaces`
that divide `π` and a unit elsewhere, and no place of `D.piNPlaces` has its conjugate there. -/
lemma isSplitSquarefree_piNIdele : IsSplitSquarefree D.piNPlaces D.N D.piNIdele := by
  refine ⟨?_, fun w ↦ ?_, D.isSplitLevel_piNPlaces.star_notMem⟩
  · simp [piNIdele, ← map_mul, ← coe_star_ringOfIntegers, piN_mul_star]
  · have h_val : Valued.v (D.piNIdele.val w) = w.intValuation D.piN :=
      v_algebraMap_eq_intValuation _
    rw [h_val]
    split_ifs with hw
    · exact D.intValuation_piN (by simpa [piNPlaces] using hw)
    · simpa [piNPlaces] using hw

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `New.Data.ideleA`. -/
def latticeScale : unitary (𝔸f D.E) := divStar D.ideleA ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`New.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv
  | _ + 1, _ =>
    Fintype.equivOfCardEq <| by
      simp
      grind [n]

/-- There is a hermitian space with the signs of `Y_j` that is standard for `D.m ≤ j` and that, for
`j < D.m`, has the Gram matrix `gradedGram` (identity on `X_j`, antidiagonal on the string) and, up
to an integral change of basis that is trivial at the chosen places, the lattice basis
`gradedLatticeBasis`. The lattice basis of `V` is the finite part `V.xFin` of its point. -/
lemma exists_space_isStd_of_le_and_gram_eq_of_lt :
    ∃ V : Space D.E (D.Y j) (D.signsY j),
      -- (a) for `D.m ≤ j` the space is standard
      (D.m ≤ j → V.IsStd) ∧
      ∀ hj : j < D.m,
        -- (b) for `j < D.m` its Gram matrix is `gradedGram`
        V.J = gradedGram (D.indexEquivY j hj) (D.N : D.E) ∧
        -- (c) and its lattice basis is `gradedLatticeBasis` times an integral `k` that reduces
        -- to `1` at the chosen places
        ∃ k : intGL (D.Y j) (Ô D.E),
          (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
          V.xFin.val =
            gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
              (k : GL (D.Y j) (𝔸f D.E)).val := by
  by_cases! hj : D.m ≤ j
  · -- For `D.m ≤ j` all signs are `1` and the standard space does it.
    exact ⟨signedSpace D.E (D.signsY j), fun _ ↦ isStd_signedSpace (D.gridSigns_eq_one hj),
      fun h_lt ↦ absurd hj h_lt.not_ge⟩
  let J : Matrix (D.Y j) (D.Y j) D.E := gradedGram (D.indexEquivY j hj) (D.N : D.E)
  let L : Matrix (D.Y j) (D.Y j) (𝔸f D.E) :=
    gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j)
  -- The number of signs `-1` is half the length `2 * D.ϱ + 1 - j` of the string, rounded up; so at
  -- each infinite place there is a frame `y w` for `J` with the right signs.
  have h_frame (w : D.Φ) : ∃ y : GL (D.Y j) ℂ,
      y.val.conjTranspose * J.map (New.Φ w) * y.val = signMatrix (D.signsY j) := by
    have h_card : Exchange.negCount (D.signsY j) = (2 * D.ϱ + 1 - j + 1) / 2 :=
      (D.negCount_gridSigns false 0 j).trans (by grind)
    obtain ⟨y, hy, -⟩ :=
      exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix (D.indexEquivY j hj) (New.Φ w)
        D.N_prime.pos h_card
    have hy_unit : IsUnit y :=
      isUnit_of_mul_isUnit_right (.of_mul_eq_one _ (by rw [hy, signMatrix_mul_self]))
    exact ⟨hy_unit.unit, hy⟩
  choose y hy using h_frame
  -- At the finite places, the lattice with basis `L` is unimodular, so has an orthonormal basis
  -- `L * l` with `l` integral.
  obtain ⟨l, hl, hl_orth⟩ : ∃ l ∈ intGL (D.Y j) (Ô D.E),
      l.val.conjTranspose * (L.conjTranspose * J.map (algebraMap D.E (𝔸f D.E)) * L) * l.val = 1 :=
    exists_orthonormal_Ô
      (isUnimodular_gradedLatticeBasis_gram _ D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star)
  have hL_unit : IsUnit L :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (.of_mul_eq_one _ hl_orth))
  -- Correct `l` by an integral unitary `k` with the inverse reductions at the chosen places.
  obtain ⟨k, hk⟩ : ∃ k : stdLevel D.E (D.Y j),
      stdLevel.reduceFamily D.chosenPlace k = fun x ↦
        (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    ⟨liftResidue _, reduceFamily_liftResidue _⟩
  let k' : intGL (D.Y j) (Ô D.E) := ⟨k.val.val, k.prop⟩
  let V : Space D.E (D.Y j) (D.signsY j) :=
    { J
      x := mkAdelicGL (y, hL_unit.unit * (l * k'.val))
      gram_point :=
        gram_mkAdelicGL hy (gram_mul_of_gram_eq rfl (gram_mul_of_gram_eq hl_orth k.val.prop)) }
  refine ⟨V, fun h_le ↦ absurd h_le hj.not_ge, fun _ ↦ ⟨rfl, ⟨l, hl⟩ * k', fun x ↦ ?_, by rfl⟩⟩
  have hk' : intGL.map (reduceAt (D.chosenPlace x)) k' =
      (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    congrFun hk x
  rw [map_mul, hk', mul_inv_cancel]

/-- The hermitian space `Y_j` with its lattice `𝖬_j`, chosen as in
`exists_space_isStd_of_le_and_gram_eq_of_lt`. Its properties are `isStd_spaceY_of_le`,
`spaceY_gram_eq` and `exists_spaceY_xFin_eq`. -/
def spaceY : Space D.E (D.Y j) (D.signsY j) :=
  (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose

/-- For `D.m ≤ j` the space `Y_j` is standard: all its signs are `1` and its point is `1`. -/
lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd :=
  (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.left hj

/-- For `j < D.m` the Gram matrix of `Y_j` is `gradedGram`: the identity on `X_j` and antidiagonal
on a string of `2 ϱ + 1 - j` further vectors, with entries `1` except for `-N` at the middle vector
if there is one. -/
lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) :=
  ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).left

/-- For `j < D.m` the lattice basis `xFin` of `Y_j` is `gradedLatticeBasis` times a matrix `k` in
`intGL`, invertible over the integral finite adeles `Ô`, whose reduction (`reduceAt`) at each chosen
place is `1`. -/
lemma exists_spaceY_xFin_eq (hj : j < D.m) :
    ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
          (k : GL (D.Y j) (𝔸f D.E)).val :=
  ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right

/-- The last space Y_m is standard: all its signs are +1 and its point is 1. -/
instance isStd_spaceY_last : (D.spaceY D.m).IsStd := D.isStd_spaceY_of_le D.m le_rfl

/-- For index j, the diagonal hermitian space W_j of rank r over E whose diagonal entries are the
signs `D.signsW j`. -/
abbrev spaceW : Space D.E D.RowIndex (D.signsW j) := signedSpace D.E (D.signsW j)

/-! ### Forms and descent pairs -/

/-- The forms on V of parameter ς (`New.Data.paramW` is 2ς) that are fixed by the principal level
`levelOf D.chosenPlace ⊥` at the chosen places above p₀, p₁. The character is the trivial one,
written as a composite with the reduction map of the level. -/
abbrev principalForms : Submodule ℂ (V.Form (typeKernel D.paramW s)) :=
  levelSpace (V.formRep (typeKernel D.paramW s)) (levelOf D.chosenPlace ⊥)
    (MonoidHom.comp 1 (levelOf.reduction D.chosenPlace ⊥))

/-- The complex representation of 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w, on the forms on V of
principal level: an element acts through an integral lift with the given reductions. -/
def principalRep : Representation ℂ D.chosenGL (D.principalForms V) :=
  levelRep (V.formRep (typeKernel D.paramW s)) 1 (MonoidHom.id D.chosenGL) (by simp)

/-- The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms of principal
level at the chosen places above p₀, p₁. -/
def goodForms : Submodule ℂ (D.principalForms V) :=
  ((D.principalRep V).asAlgebraHom D.e₀).range

/-- The target forms: the good forms (`New.Data.goodForms`) on the space Y₀. -/
abbrev targetForms : Submodule ℂ (D.principalForms (D.spaceY 0)) := D.goodForms (D.spaceY 0)

/-- The complex dimension of the space of target forms (`New.Data.targetForms`), the good forms on
Y₀. -/
abbrev targetDim : ℕ := Module.finrank ℂ D.targetForms

/-- The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r, V = I_{r+t}, the character
μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`. The basis vectors of sign + are
numbered by `New.Data.basisNumber`, those of sign − in the reverse order. Let ς_τ denote the target
parameter `New.Data.targetParameter`. The column count `colsPlus` at height i (the bound variable
`gap` below) is the positive part of ς_τ(i − 1) − max(ς_τ(i), (t − 1)/2 − w_j(τ)) − 1. The column
count `colsMinus` at height i is the positive part of
min(ς_τ(r − i − 1), −w_j(τ) − (t − 1)/2) − ς_τ(r − i) − 1. -/
def descentPair : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) where
  toLevelPlaces := D.levelPlaces ϑ
  signs := D.signsW j
  W := D.spaceW j
  incl := Function.Embedding.inl
  numbering c := if D.signsW j c = 1 then D.basisNumber c else D.r - 1 - D.basisNumber c
  colsPlus τ gap := (D.targetParameter τ (gap - 1) - D.targetParameter τ gap ⊔
    (D.t / 2 - D.liftWeight j τ) - 1).toNat
  colsMinus τ gap :=
      (D.targetParameter τ (D.r - gap - 1) ⊓ (-D.liftWeight j τ - D.t / 2) - D.targetParameter τ
        (D.r - gap) - 1).toNat
  u1Char := D.liftChar ϑ j
  weight := (-D.liftWeight j ·)
  tamePart := D.liftTamePart ϑ j
  hasWeight := D.hasWeight_liftChar
  -- Off the chosen places and `ϑ.Q` both factors of `D.liftTamePart ϑ j w` are trivial.
  tame_eq_one := by simp_all [liftTamePart, levelPlaces, ϑ.tamePart_eq_one, range_chosenPlace]
  rank_lt := by simp [D.t_odd.pos]

end New.Data

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The inclusion of the basis index set of Y_j in that of Y_{j+1} as the first summand. -/
abbrev inclY : D.Y j ↪ D.Y (j + 1) := Function.Embedding.inl

/-- At a place w of the modulus Q of ϑ the character `D.liftTamePart ϑ j w` = ω_w^j ψ_w equals the
tame part ψ_w = `ϑ.tamePart w` of ϑ, since w is not chosen and ω = `D.chiMLocal` is trivial at such
places. -/
lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w = ϑ.tamePart w := by
  simp [liftTamePart, IsChosen, (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl w.prop)).right.left]

/-- The subgroup of the lattice stabiliser K₀ for Y_j of elements reducing to 1 at every level
place: the chosen places and the places of the modulus Q of ϑ. -/
abbrev levelY : Subgroup (Gf D.E (D.Y j)) := levelOf (n := D.Y j) (D.levelPlaces ϑ).placeAt ⊥

/-- The group `levelY ϑ j` is contained in `D.chosenLevel`, that is, its elements reduce to 1 at the
chosen places. -/
lemma levelY_le_chosenLevel : levelY ϑ j ≤ D.chosenLevel :=
  Subgroup.map_mono fun _ hk ↦ funext fun i ↦ congrFun hk (.inl i)

/-- The group ∏_w GL(Y_j mod w) of families of invertible matrices indexed by the basis of Y_j, one
over the residue field of each level place w: the chosen places (the left summand of the index set)
and the places of the modulus Q of ϑ (the right summand). The reductions of an integral point of
U(Y_j) at the level places form such a family. -/
abbrev LevelReductionsY : Type :=
  ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    GL (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x))

/-- The datum `Υ_{j+1}` on `Hom(Y_j, Y_{j+1})`: at the level places (the chosen places and those of
`ϑ.Q`) it is the indicator function of the inclusion matrix modulo their product, and at the other
finite places it is the vacuum (`New.vacuumDatum`). -/
def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  delta% vacuumDatum (D.spaceY j) (D.spaceY (j + 1)) (D.twistModulus ϑ 1)
    (Pi.single (inclMatrix (D.twistModulus ϑ 1).ResidueRing (D.inclY j)) 1)

/-- The Weil representation of U(Y_j) × U(Y_{j+1}) on data on Hom(Y_j, Y_{j+1}), with splitting
characters νυ^⌊n/2⌋ for the two ranks n, ν = μ⁰_{j+1}ϑ^{j+1}. -/
abbrev thetaKernelY :
    ThetaKernel (𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) (D.spaceY j) (D.spaceY (j + 1)) :=
  pairThetaKer (D.spaceY j) (D.spaceY (j + 1)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
residue fields. -/
abbrev chainTamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.liftTamePart (TameChar.pow ϑ (j + 1)) (j + 1)

/-- Let `k`, `k'` be integral finite points of `U(Y_j)`, `U(Y_{j+1})` with reductions `g`, `g'` at
the level places. Assume `g' ι = ι g` at each of them, where `ι = inclMatrix _ (D.inclY j)` is the
matrix of the inclusion `Y_j → Y_{j+1}`, so that `g' ι` is the submatrix of the columns of `g'`
indexed by `Y_j`. Then in the Weil representation `New.Data.thetaKernelY` the pair `(k, k')`
multiplies the datum `New.Data.pointDatumY` by the product over the level places of
`ψ (det g') / ψ (det g)`, for `ψ` the tame character `New.Data.chainTamePart`. -/
lemma thetaKernelY_omega_pointDatumY_eq_smul {k : stdLevel D.E (D.Y j)}
    {k' : stdLevel D.E (D.Y (j + 1))} {g : LevelReductionsY ϑ j} {g' : LevelReductionsY ϑ (j + 1)}
    (hk : reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g' x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g x).val) :
    (thetaKernelY ϑ j).ω ((1, k), 1, k') (pointDatumY ϑ j) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det) •
        pointDatumY ϑ j := by
  subst hk hk'
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- `(k, k')` fixes the inclusion matrix modulo `𝔪`: check it at each place.
  have h_fixes :
      inclMatrix 𝔪.ResidueRing (D.inclY j) =
        (𝔪.reductionGL k')⁻¹.val * inclMatrix 𝔪.ResidueRing (D.inclY j) *
          (𝔪.reductionGL k).val := by
    refine (Modulus.matrix_eq_iff_map_modulusResidue_eq (𝔪 := D.twistModulus ϑ 1)
      (D.levelPlaces ϑ).apart.injective (D.levelPlaces ϑ).ideal_levelModulus_one).2 fun x ↦ ?_
    let w : New.FinPlace D.E := (D.levelPlaces ϑ).placeAt x
    have h_comm :
        inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val =
          (stdLevel.reduceAt w k').val * inclMatrix (ResField w) (D.inclY j) := by
      rw [mul_inclMatrix]
      exact (h_incl x).symm
    have h_place : inclMatrix (ResField w) (D.inclY j) = (stdLevel.reduceAt w k'⁻¹).val *
        (inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val) := by
      simp [h_comm]
    simpa [𝔪, ← map_inv, map_inclMatrix, Matrix.mul_assoc] using h_place
  have h_datum :
      (pointDatumY ϑ j : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) =
        modDatum (D.spaceY j) (D.spaceY (j + 1)) 𝔪
          (Pi.single (inclMatrix 𝔪.ResidueRing (D.inclY j)) 1) Fock.vacVector :=
    (modDatum_vacVector (D.spaceY j) (D.spaceY (j + 1)) _).symm
  -- The tame part of the character is trivial away from the level places, so on integral points
  -- the character of the determinant is the product of the tame parts at the level places.
  have h_tame : ∀ u ∉ Set.range (D.levelPlaces ϑ).placeAt, chainTamePart ϑ j u = 1 :=
    (D.descentPair (TameChar.pow ϑ (j + 1)) (j + 1)).tame_eq_one
  have h_char :
      pairChar (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
          (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))
          (((1, k.val), 1, k'.val) : New.G D.E (D.signsY j) × New.G D.E (D.signsY (j + 1))) =
        ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k x).val.det := by
    rw [Finset.prod_div_distrib]
    simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod
      (D.levelPlaces ϑ).apart.injective h_tame, reduceFamily, chainTamePart, div_eq_mul_inv]
  rw [← h_char, h_datum]
  exact Exchange.pairWeil_modDatum_single k k' h_fixes

end ChainData

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

instance : (D.spaceW D.m).IsStd :=
  -- `D.posRank D.m = D.r`, so that every index has the sign `+1`
  isStd_signedSpace (funext fun i ↦ by simp [signsW, ← r_add_one])

grind_pattern targetParameter_add_liftWeight_gap => D.targetParameter τ p, D.liftWeight j τ

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsY` of Y₀. -/
instance hasGap_signsY_paramW :
    (toHCParam (n := D.RowIndex) (D.signsY 0) (D.paramW v)).HasGap D.gap :=
  D.hasGap_gridParam v false 0 0 0

/-- At each infinite place, the doubled target parameter 2ς is a parameter of gap h for the signs
`New.Data.signsW` of W_j. -/
instance hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.gap :=
  { D.hasGap_signsY_paramW v with
    gap := by
      -- Entries of `targetParameter` at indices of opposite sign lie on either side of `-w_j`, at
      -- least `D.halfGap` from it.
      have h_far (p : ℕ) :
          if p < D.posRank j then D.halfGap ≤ D.targetParameter v p + D.liftWeight j v
          else D.targetParameter v p + D.liftWeight j v ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j v p
      grind [paramW, signsW] }

variable {s : D.RowIndex → ℤˣ}

/-- If at each infinite place `v` the doubled parameter `D.paramW v` (twice the target parameter)
has gap `D.gap` for the signs `s`, then the product kernel `typeKernel D.paramW s` is a cusp kernel
of order `D.halfGap`, half the gap. -/
theorem isCuspKernel_typeKernel_paramW [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] :
    IsCuspKernel D.halfGap (typeKernel D.paramW s) := by
  -- `isCuspKernel_typeKernel` asks for the gap `500 r³ + halfGap`, and `500 r³ ≤ halfGap`.
  have h_size : 500 * D.r ^ 3 ≤ D.halfGap := D.nat_le_of_hasLogBound
  refine isCuspKernel_typeKernel fun v ↦ (hs v).mono ?_
  rw [gapThreshold, card_rowIndex, gap]
  omega

variable [∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap] in
/-- If at each infinite place 2ς is a parameter of gap h for the signs s of V, the forms on V of
parameter ς and principal level at the chosen places make up a finite-dimensional space. -/
instance {V : Space D.E D.RowIndex s} : Module.Finite ℂ (D.principalForms V) :=
  V.finite_levelSpace D.isCuspKernel_typeKernel_paramW ⟨levelOf D.chosenPlace ⊥, isOpen_levelOf⟩

end RowKernel

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- For `j ≤ m` the rank of `Y_j` is at most `n_m = k + m (t + 1)`. -/
lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  have h_card : Fintype.card (D.Y j) = D.r + j * D.t := by simp [← D.card_rowIndex]
  grind [n, D.r_add_one, Nat.mul_le_mul_right D.t hj]

/-- The doubled parameter `D.paramY D.m` of `Y_m` lists, in some order, the entries of twice the
Harish-Chandra parameter λ + ρ of the weight λ with column numbers `D.columnsY` and determinant
exponent `D.lastEntry D.m`. -/
lemma isHCParam_paramY : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := by
  intro τ
  -- The decreasing list `sortedParamY` is twice the Harish-Chandra parameter of the weight.
  have h_sorted (p : ℕ) (hp : p < D.n D.m - 1) :
      D.sortedParamY τ p = hcParameter D.columnsY (D.lastEntry D.m) (D.n D.m - 1) τ p := by
    have h_weight : 2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p :=
      D.two_mul_weightY τ
    rw [D.weightY_eq τ hp, twiceBlockEntry] at h_weight
    rw [hcParameter, diagramWeight_apply]
    linarith
  -- It remains to find every entry of the parameter in the decreasing list.
  suffices h_occurs : ∀ i : D.Y D.m, ∃ p < D.n D.m - 1, D.paramY D.m τ i = D.sortedParamY τ p by
    refine ⟨(D.hasGap_gridParam τ false 0 0 D.m).injective, fun i ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ := h_occurs i
    rw [card_Y_m]
    exact ⟨p, hp, h_eq.trans (h_sorted p hp)⟩
  have h_rank (l : ℕ) (hl : l < D.m) : D.n l + (D.t + 1) ≤ D.n D.m :=
    (D.n_succ l).ge.trans (D.n_mono hl)
  have h_even : D.m % 2 = 0 := even_iff.1 D.m_even -- nothing is lowered
  refine (D.gridBlockEquiv (z := false) (i := 0)).forall_congr_left.2 ?_
  rintro ((⟨y, hy⟩ | ⟨⟨-, ⟨⟩⟩, -⟩) | ⟨l, b⟩)
  · -- The entry `y` of the target parameter; the summand indexed by `Fin 0` is empty.
    suffices h_row : ∃ p < D.n D.m - 1, 2 * D.targetParameter τ y = D.sortedParamY τ p by
      simpa [paramY, gridParam, h_even] using h_row
    by_cases h_head : y + 1 < D.k
    · -- An entry of `[k - 1]` keeps its position.
      exact ⟨y, by grind [D.k_le_n D.m], (ite_eq_left h_head).symm⟩
    · -- The entry `halfGap - w_{i + 1}` of the target parameter stands just above block `i + 1`.
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, y = D.k - 1 + i := Nat.exists_eq_add_of_le (by omega)
      have hi : i < D.m := by grind [D.r_add_one]
      exact ⟨D.n i - 1, by grind [D.n_pos i, h_rank i hi], (D.sortedParamY_n_sub_one i τ).symm⟩
  · -- Entry `b` of block `l + 1`.
    refine ⟨D.n l + b, by grind [h_rank l l.isLt], ?_⟩
    have h_entry : D.paramY D.m τ ((D.gridBlockEquiv (z := false) (i := 0) (j := D.m)).symm
        (.inr ⟨l, b⟩)) = twiceBlockEntry D.t b - 2 * D.liftWeight (l + 1) τ := by
      simp [paramY, gridParam, h_even, twiceBlockEntry]
      ring
    rw [h_entry, D.sortedParamY_block l τ b.isLt]

lemma card_rowIndex_sum_fin : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by
  rw [Fintype.card_sum, card_rowIndex, Fintype.card_fin]

/-- If q singles out the basis indices whose number lies in [a, b), and b ≤ r, there are b − a of
them (natural subtraction). -/
lemma card_filter_basisNumber {q : D.RowIndex → Prop} [DecidablePred q] (a b : ℕ)
    (hq : ∀ x : D.RowIndex, q x ↔ ↑(D.basisNumber x) ∈ Ico a b) (hb : b ≤ D.r) :
    #{x : D.RowIndex | q x} = b - a := by
  -- The numbering `D.basisNumber` matches the set with the interval `Ico a b` inside `Fin D.r`.
  have h_lt : ∀ p ∈ Ico a b, p < D.r := fun p hp ↦ (mem_Ico.1 hp).right.trans_le hb
  calc #{x : D.RowIndex | q x}
    _ = #((Ico a b).attachFin h_lt) := card_equiv D.basisNumber (by simp [hq])
    _ = b - a := by rw [card_attachFin, card_Ico]

/-- At `τ`, the doubled parameter 2ς = `D.paramW τ` is strictly decreasing in the basis number:
`D.paramW τ a < D.paramW τ b` exactly when `D.basisNumber b < D.basisNumber a`. -/
lemma paramW_lt_iff (τ : D.Φ) {a b : D.RowIndex} :
    D.paramW τ a < D.paramW τ b ↔ D.basisNumber b < D.basisNumber a := by
  simp [paramW, (D.targetParameter_strictAnti τ).lt_iff_gt]

/-- For 1 ≤ j ≤ m, the space W_j has exactly m − j minus signs. -/
lemma negCount_signsW (j : D.LiftIndex) : negCount (D.signsW j) = D.m - j := by
  have h_neg (x : D.RowIndex) :
      D.signsW j x = -1 ↔ (D.basisNumber x : ℕ) ∈ Ico (D.posRank j) D.r := by
    simp [signsW]
  have h_rank : D.r + 1 = D.k + D.m := D.r_add_one
  have h_j : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  rw [negCount, Fintype.card_subtype, D.card_filter_basisNumber _ _ h_neg le_rfl, posRank]
  omega

/-- Let `ϑ` be a tame character, `τ` an infinite place and `1 ≤ j ≤ m`. The weight at `τ` of the
forms on the space `V_j` of the `j`-th descent pair, of rank `r + t = card (D.RowIndex ⊕ Fin D.t)`,
has `columnCount τ i = colsPlus τ i + colsMinus τ (r + t - i)` columns of height `i`. The number of
columns of height `i` with `D.posRank j < i < r + t`, where `D.posRank j = k + j - 1` is the number
of plus signs of `W_j`, is the sum of `colsMinus τ i` over `1 ≤ i < r + t`. -/
lemma sum_Ioo_posRank_columnCount_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i =
      ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  calc ∑ i ∈ Ioo (D.posRank j) (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).columnCount τ i
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)),
          (D.descentPair ϑ j).colsMinus τ (D.r + D.t - i) := by
      refine sum_subset_zero_on_sdiff (by grind) (fun i hi ↦ ?_) fun i hi ↦ ?_
      · -- For `i ≤ D.posRank j` the count `colsMinus` vanishes at height `r + t - i`.
        grind [descentPair]
      · -- For `D.posRank j < i` the count `colsPlus` vanishes at height `i`.
        grind [descentPair]
    _ = ∑ i ∈ Ico 1 (card (D.RowIndex ⊕ Fin D.t)), (D.descentPair ϑ j).colsMinus τ i := by
      rw [sum_Ico_reflect ((D.descentPair ϑ j).colsMinus τ) 1 h_card.le.step, h_card]
      simp

/-- Let `ϑ` be a tame character, `τ` an infinite place, `j` a lift index and `p < r + t`. At `τ`,
entry `p` of twice the Harish-Chandra parameter (`hcParameter`) of the weight of forms on
`V = I_{r+t}` of the `j`-th descent pair `D.descentPair ϑ j` is `r - 2 a + 2 ℓ`. With
`a = D.posRank j`, `ς = D.targetParameter τ` and `w = D.liftWeight j τ`:
* `ℓ = ς_p + w` for `p < a`;
* `ℓ = ⌊t / 2⌋ - (p - a)` for `a ≤ p < a + t`;
* `ℓ = ς_{p - t} + w` for `a + t ≤ p`. -/
lemma hcParameter_descentPair (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < card (D.RowIndex ⊕ Fin D.t)) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p =
      D.r - 2 * D.posRank j +
        2 * (if p < D.posRank j then D.targetParameter τ p + D.liftWeight j τ
          else if p < D.posRank j + D.t then D.t / 2 - (p - D.posRank j)
          else D.targetParameter τ (p - D.t) + D.liftWeight j τ : ℤ) := by
  have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
  let a : ℕ := D.posRank j
  let ℓ (p : ℕ) : ℤ :=
    if p < a then D.targetParameter τ p + D.liftWeight j τ
    else if p < a + D.t then D.t / 2 - (p - a)
    else D.targetParameter τ (p - D.t) + D.liftWeight j τ
  let L (p : ℕ) : ℤ := D.r - 2 * a + 2 * ℓ p
  have ha : a < card (D.RowIndex ⊕ Fin D.t) := by grind [j.prop, D.t_odd.pos, D.r_add_one]
  -- The columns of `descentPair` are defined as the steps of the list `L`.
  have h_step (p : ℕ) (hp : p + 1 < card (D.RowIndex ⊕ Fin D.t)) :
      L p = L (p + 1) + 2 * (D.descentPair ϑ j).columnCount τ (p + 1) + 2 := by
    -- Entries `ς_q + w` are at least `halfGap` for `q < a` and at most `-halfGap` otherwise, and
    -- `t / 2 < halfGap`. This decides each maximum, minimum and positive part in the column counts.
    have h_far (q : ℕ) : if q < a then D.halfGap ≤ D.targetParameter τ q + D.liftWeight j τ
        else D.targetParameter τ q + D.liftWeight j τ ≤ -D.halfGap :=
      D.targetParameter_add_liftWeight_gap j τ q
    have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
    have h_columnCount : (D.descentPair ϑ j).columnCount τ (p + 1) =
        (D.descentPair ϑ j).colsPlus τ (p + 1) +
          (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) := by
      grind
    rw [h_columnCount]
    by_cases h_above : p < a
    · -- Only `colsPlus` counts: the step from `ς_p + w` to `ς_{p+1} + w` or to the string.
      have h_anti : D.targetParameter τ (p + 1) < D.targetParameter τ p :=
        D.targetParameter_strictAnti τ p.lt_add_one
      have h_minus : (D.descentPair ϑ j).colsMinus τ (D.r + D.t - (p + 1)) = 0 := by
        grind [descentPair]
      rw [h_minus]
      grind [descentPair]
    have h_plus : (D.descentPair ϑ j).colsPlus τ (p + 1) = 0 := by grind [descentPair]
    rw [h_plus]
    -- Only `colsMinus` counts: inside the string there are no columns, and below it the step is to
    -- `ς_{p+1-t} + w` from the string or `ς_{p-t} + w`.
    have h_anti : D.targetParameter τ (p - D.t + 1) < D.targetParameter τ (p - D.t) :=
      D.targetParameter_strictAnti τ (p - D.t).lt_add_one
    grind [descentPair]
  have h_agree : L a =
      hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
        (card (D.RowIndex ⊕ Fin D.t)) τ a := by
    -- The columns above height `a` cancel the exponent `detExp`.
    have h_odd : D.t % 2 = 1 := Nat.odd_iff.1 D.t_odd
    have hL : L a = D.r - 2 * a + 2 * (D.t / 2) := by
      simp [L, ℓ, D.t_odd.pos]
    rw [hL, hcParameter, diagramWeight_apply, sum_Ioo_posRank_columnCount_descentPair,
      DescentPair.detExp, h_card]
    omega
  exact hcParameter_eq_of_steps τ L h_step ha h_agree p hp

/-- The system of centres (`New.CentreSystem`) at τ for the j-th descent pair: its stem is the
doubled target parameter {2ς_p : p < r}, and its only centre is the down centre `.inr (j - 1)`, at
−w_j and with a block of length t. -/
def descentCentres (τ : D.Φ) (j : D.LiftIndex) : CentreSystem (ℕ ⊕ ℕ) :=
  { D.gridCentres τ false with centres := {.inr (j - 1)} }

/-- The value of the centre `.inr (j - 1)` of `D.descentCentres τ j` is `-D.liftWeight j τ`, minus
the weight at `τ` of the character of the `j`-th lift. -/
lemma descentCentres_centre (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).centre (.inr (j - 1)) = -D.liftWeight j τ := by
  simp [descentCentres, gridCentres, Nat.sub_add_cancel j.prop.1]

/-- When the block of the only centre of `New.Data.descentCentres` is present, every entry has the
sign +. -/
lemma sign_descentCentres (τ : D.Φ) (j : D.LiftIndex) (y : ℤ) :
    (D.descentCentres τ j).sign (insert (.inr (j - 1)) ∅) y = 1 := by
  simp [CentreSystem.sign, descentCentres]

/-- The doubled parameter `D.paramW τ` (2ς on W_j), with signs `D.signsW j` and read as a vector by
`toHCParam`, is a parameter of the centre system `D.descentCentres τ j` with no block (∅) and global
sign 1. Its entries are those of the stem {2ς_p : p < r}, and the sign is − exactly at the entries
below −2w_j, with w_j = `D.liftWeight j τ`. -/
lemma isParam_paramW (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam ∅ 1 (toHCParam (D.signsW j) (D.paramW τ)) := by
  have h_lowering : (D.descentCentres τ j).lowering ∅ = 0 := by simp [CentreSystem.lowering]
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [card_rowIndex, CentreSystem.rank, Finset.sum_empty]
    exact (D.card_stem_gridCentres τ false).symm
  · rw [h_lowering]
    ext y
    simp [CentreSystem.entries, descentCentres, gridCentres, paramW,
      D.basisNumber.exists_congr_left, Fin.exists_iff]
  · have h_pos : 0 < D.halfGap := D.nat_le_of_hasLogBound
    have h_counts : (D.descentCentres τ j).CountsFor (.inr (j - 1)) (D.paramW τ x) ↔
        D.posRank j ≤ D.basisNumber x := by
      have h_far : if D.basisNumber x < D.posRank j then
            D.halfGap ≤ D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ
          else D.targetParameter τ (D.basisNumber x) + D.liftWeight j τ ≤ -D.halfGap :=
        D.targetParameter_add_liftWeight_gap j τ (D.basisNumber x)
      rw [CentreSystem.CountsFor, descentCentres_centre,
        ite_eq_right (by simp [descentCentres, gridCentres]), paramW]
      split_ifs at h_far <;> omega
    rw [h_lowering, add_zero, one_mul, signsW,
      CentreSystem.sign_eq_ite_sign_insert (mem_singleton_self _) (notMem_empty _),
        sign_descentCentres]
    exact if_congr h_counts.symm rfl rfl

/-- For p < r + t: entry p of the doubled parameter `hcParameter` of `D.descentPair ϑ j` at τ, in
decreasing order, lowered by 2u − 1 for u = m − j + w_j − (r − 1)/2. With a = `D.posRank j` and
ς = `D.targetParameter τ`, the entries are: first 2ς_p for p < a, then the t entries
2(−w_j) + t − 1 − 2(p − a) (the doubled block of length t centred at −w_j), then 2ς_(p−t). -/
lemma hcParameter_descentPair_sub (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) {p : ℕ}
    (hp : p < D.r + D.t) :
    hcParameter (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
      (card (D.RowIndex ⊕ Fin D.t)) τ p -
        2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1 =
      if p < D.posRank j then 2 * D.targetParameter τ p
      else if p < D.posRank j + D.t then
        2 * -(D.liftWeight j τ : ℤ) + D.t - 1 - 2 * (p - D.posRank j : ℕ)
      else 2 * D.targetParameter τ (p - D.t) := by
  rw [D.hcParameter_descentPair ϑ τ j (hp.trans_eq D.card_rowIndex_sum_fin.symm)]
  grind [D.r_add_one, D.r_odd, D.t_odd]

/-- Let ϑ be a tame character, τ an infinite place, 1 ≤ j ≤ m, w_j = `D.liftWeight j τ` and
u = m − j + w_j − ⌊r/2⌋. Let l = `paramV τ` − 2u, where `paramV τ` is twice the Harish-Chandra
parameter at τ on the positive definite space V_j of rank r + t of the j-th descent pair. The system
`New.Data.descentCentres` has the stem {2ς_p : p < r}, with ς = `D.targetParameter τ`, and one
centre, with index `.inr (j - 1)`, value −w_j and block {−2w_j + t − 1 − 2b : b < t}. Then l is the
parameter of this system with the block present and common sign 1: the ranks agree, the numbers l
x + 1 are the entries of the stem and of the block, and each of them has the sign +. -/
lemma isParam_paramV (ϑ : D.TameChar) (τ : D.Φ) (j : D.LiftIndex) :
    (D.descentCentres τ j).IsParam (insert (.inr (j - 1)) ∅) 1
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦
        (D.descentPair ϑ j).paramV τ x - 2 * (D.m - j + D.liftWeight j τ - D.r / 2)) := by
  have h_stem : #(D.descentCentres τ j).stem = D.r := D.card_stem_gridCentres τ false
  have h_lowering : (D.descentCentres τ j).lowering (insert (.inr (j - 1)) ∅) = 1 := by
    simp [CentreSystem.lowering, h_stem, D.r_odd]
  refine ⟨?_, ?_, fun x ↦ by rw [sign_descentCentres, one_mul, Pi.one_apply]⟩
  · rw [card_rowIndex_sum_fin, CentreSystem.rank, h_stem]
    simp [descentCentres, gridCentres]
  · have h_posRank : D.posRank j ≤ D.r := by grind [j.prop, D.r_add_one]
    have h_card : card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := D.card_rowIndex_sum_fin
    let shift (y : ℤ) : ℤ := y - 2 * (D.m - j + D.liftWeight j τ - D.r / 2) + 1
    have h_image : univ.image (shift ∘ (D.descentPair ϑ j).paramV τ) =
        (range (card (D.RowIndex ⊕ Fin D.t))).image
          (shift ∘ hcParameter (D.descentPair ϑ j).columnCount
          (D.descentPair ϑ j).detExp (card (D.RowIndex ⊕ Fin D.t)) τ) := by
      rw [← image_image, ← image_image, (D.descentPair ϑ j).isHCParam_paramV.image_eq τ]
    rw [h_lowering, CentreSystem.entries_insert, CentreSystem.block, descentCentres_centre]
    refine h_image.trans (Finset.ext fun y ↦ ?_)
    -- Unfold both sides to entries of the shifted parameter, of the stem and of the block.
    simp only [CentreSystem.entries, biUnion_empty, union_empty, descentCentres, gridCentres,
      mem_union, mem_image, Finset.mem_range, mem_centredBlock, Function.comp_apply, Sum.elim_inr,
      Bool.toNat_false, Nat.sub_zero, Nat.cast_zero, add_zero, shift]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [D.hcParameter_descentPair_sub ϑ τ j (hp.trans_eq h_card)]
      split_ifs
      · exact .inl ⟨p, by omega, rfl⟩
      · exact .inr ⟨p - D.posRank j, by omega, rfl⟩
      · exact .inl ⟨p - D.t, by omega, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨b, hb, rfl⟩)
      · -- An entry of `ς` keeps its position above the block and moves down by `t` below it.
        by_cases h_above : p < D.posRank j
        · refine ⟨p, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega), ite_eq_left h_above]
        · refine ⟨p + D.t, by omega, ?_⟩
          rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
          grind
      · refine ⟨D.posRank j + b, by omega, ?_⟩
        rw [D.hcParameter_descentPair_sub ϑ τ j (by omega)]
        grind

/-- Let `ϑ` be a tame character and 1 ≤ j ≤ m. The doubled parameter 2ς = `D.paramW` on W_j (signs
`D.signsW j`) and the doubled parameter `paramV` of the j-th descent pair `D.descentPair ϑ j` on V_j
(all signs +) correspond: at every infinite place τ they satisfy the block rule `New.IsBlockRule`
for two weights. The first is the number `negCount (D.signsW j)` of minus signs of W_j, which is
m − j (`negCount_signsW`). The second is ⌊(r + t)/2⌋ − w_j(τ). -/
lemma paramsCorrespond_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    ParamsCorrespond (fun _ : D.Φ ↦ negCount (D.signsW j))
      (fun τ : D.Φ ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + -(D.liftWeight j τ : ℤ))
      D.paramW (D.descentPair ϑ j).paramV (D.signsW j) 1 := by
  intro τ
  obtain ⟨h_one_le, h_le⟩ : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ D.m := j.prop
  let u : ℤ := D.m - j + D.liftWeight j τ - D.r / 2
  have h_centre : Sum.inr (j - 1 : ℕ) ∈ (D.gridCentres τ false).centres := by
    simpa [gridCentres] using Nat.sub_one_lt_of_le h_one_le h_le
  have h_gap : 500 * (card D.RowIndex + card (D.RowIndex ⊕ Fin D.t)) ^ 3 ≤ D.gap - D.t - 2 := by
    have h_size : 500 * (D.r + (D.r + D.t)) ^ 3 + D.t + 2 ≤ D.gap := D.nat_le_of_hasLogBound
    grind [card_rowIndex_sum_fin, card_rowIndex]
  -- Insert the block of the centre `-w_j`, then raise the first weight by `u`.
  have h_rule : IsBlockRule (-D.liftWeight j τ + card D.RowIndex / 2)
      (-D.liftWeight j τ + card (D.RowIndex ⊕ Fin D.t) / 2) (toHCParam (D.signsW j) (D.paramW τ))
      (toHCParam 1 fun x : D.RowIndex ⊕ Fin D.t ↦ (D.descentPair ϑ j).paramV τ x - 2 * u) := by
    rw [← descentCentres_centre]
    exact (D.isParam_paramW τ j).isBlockRule_insert_of_down (D.isParam_paramV ϑ τ j) rfl
      ((D.isSeparated_gridCentres τ false).subset (singleton_subset_iff.2 h_centre))
      (empty_subset _) (mem_singleton_self _) (notMem_empty _) h_gap rfl
  have h_weight : (negCount (D.signsW j) : ℤ) = -D.liftWeight j τ + card D.RowIndex / 2 + u := by
    grind [negCount_signsW, card_rowIndex]
  rw [h_weight]
  simpa [add_comm] using h_rule.shift u 0

/-- The doubled parameter 2ς = `D.paramW` on W_j fits the j-th descent pair (W_j, V_j), that is:
* it corresponds to the doubled parameter `paramV` on V_j;
* at every infinite place, `numbering c` is the position, counted from 0, of the basis vector c of
  W_j among those of its sign, ordered by decreasing ς for the sign + and increasing ς for −;
* `colsPlus τ i` vanishes if i exceeds the number of basis vectors of sign +, and `colsMinus τ i`
  vanishes if i exceeds the number of basis vectors of sign −. -/
lemma fitsParams_descentPair (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).FitsParams D.paramW := by
  let a : ℕ := D.posRank j
  refine ⟨D.paramsCorrespond_descentPair ϑ j, fun τ c ↦ ?_, fun τ i hi ↦ ?_, fun τ i hi ↦ ?_⟩
  · -- As ς decreases, the vectors that precede c are those of its sign with a smaller number
    -- (sign 1) or a larger number (sign -1).
    dsimp [descentPair, signsW]
    split
    · have h_count :
          #{x : D.RowIndex | a ≤ D.basisNumber x ∧ D.basisNumber c < D.basisNumber x} =
            D.r - (D.basisNumber c + 1) :=
        D.card_filter_basisNumber _ _ (by grind) le_rfl
      simpa [a, paramW_lt_iff, tsub_tsub, add_comm] using h_count.symm
    · have h_count : #{x : D.RowIndex | D.basisNumber x < a ∧ D.basisNumber x < D.basisNumber c} =
          D.basisNumber c :=
        D.card_filter_basisNumber 0 _ (by grind) (D.basisNumber c).isLt.le
      simpa [a, paramW_lt_iff, lt_tsub_iff_right] using h_count.symm
  · -- There are `a` vectors of sign 1; above that height `ς_(i-1)` is at most `(t - 1) / 2 - w_j`.
    have h_card : Fintype.card {c : D.RowIndex // D.signsW j c = 1} = a := by
      grind [D.card_filter_basisNumber 0 a, signsW, units_ne_neg_self, Fintype.card_subtype]
    have h_above : a < i := h_card.symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind
  · -- There are `m - j` vectors of sign -1; above that height `ς_(r-i)` is at least
    -- `-w_j - (t - 1) / 2`.
    have h_above : D.m - j < i := (D.negCount_signsW j).symm.trans_lt hi
    simp only [descentPair, Int.toNat_eq_zero]
    grind

end Parameters

end New.Data

end

end GrhPort4

-- New.Congruences.GaloisRepresentations.SelmerHypotheses
section GrhPort5

/-!
# Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file introduces the bad places and the `ℓ`-adic avatars of characters of
`U(1)`. It states the hypotheses on conjugate self-dual `ℓ`-adic representations `R` of the
absolute Galois group of the CM field `D.E` under which Selmer groups are bounded: conjugate
self-dual representations of given level, main summands and representations of a type. It also
defines lift settings and the idempotents of tuples of types acting on forms. The two primes
`p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

* `New.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `New.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `ℓ p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

namespace New.Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

/-- `D.E` is a `New.CMFieldWithRoot5040`. Its embedding in `Ω` factors through the cyclotomic field
of conductor `D.cyclotomicConductor`. -/
noncomputable instance : CMFieldWithRoot5040 D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

lemma _root_.New.Data.algebraMap_mem_cycloField (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cyclotomicConductor :=
  Subtype.prop (P.toCycloField x)

/-! ### The Galois group and the bad places -/

/-- The absolute Galois group of the field E of the data D: automorphisms of an algebraic
closure of E fixing E. -/
abbrev AbsGal : Type := Gal(Ω/D.E)

/-- The set of finite places of E above one of the two primes p₀, p₁ of the data. -/
def placesAboveM : Set (FinPlace D.E) :=
  {v : FinPlace D.E | ∃ i : Fin 2, ↑(D.levelPrime i) ∈ v.asIdeal}

/-- The finite set of places of E dividing `ℓ p₀ p₁ N`, with `N` the level of the data; these are
the bad places. -/
noncomputable def badPlaces : Finset (FinPlace D.E) :=
  (finite_natCast_mem (K := D.E) (ℓ * (D.M * D.N))).toFinset

/-- The places dividing `ℓ` and the places above `p₀` or `p₁` are bad places. -/
lemma placesDividing_union_subset_badPlaces :
    placesDividing D.E ℓ ∪ placesAboveM D ⊆ badPlaces D ℓ := by
  intro w hw
  -- A prime ideal contains `ℓ p₀ p₁ N` as soon as it contains one of the factors.
  suffices h_mem : ↑(ℓ * (D.M * D.N)) ∈ w.asIdeal by simpa [badPlaces] using h_mem
  obtain hℓ | ⟨i, hi⟩ := hw
  · simpa using w.asIdeal.mul_mem_right _ hℓ
  · have h_dvd : D.levelPrime i ∣ D.M := by fin_cases i <;> simp [Data.M]
    exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((h_dvd.mul_right D.N).mul_left ℓ)) hi

variable {D ℓ}

/-- A chosen place (`New.Data.IsChosen`) lies above `p₀` or `p₁`. -/
lemma _root_.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D :=
  let ⟨i, _, h_above⟩ := D.isChosen_iff.1 hv
  ⟨i, h_above⟩

@[simp, grind =]
lemma star_mem_placesAboveM {v : FinPlace D.E} : star v ∈ placesAboveM D ↔ v ∈ placesAboveM D := by
  simp [placesAboveM]

/-- Two distinct `N`-th roots of unity in `ℚ̄_ℓ` have distance at least `‖N‖`. -/
lemma norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl ℓ} {N : ℕ} :
    x ^ N = 1 → y ^ N = 1 → x ≠ y → ‖(N : PadicAlgCl ℓ)‖ ≤ ‖x - y‖ := by
  intro hx hy hxy
  by_contra! h_lt
  -- Roots of unity closer than `N` in the valuation are equal.
  have h_val : intQpBar ℓ (x - y) < intQpBar ℓ N :=
    lt_of_not_ge fun h_le ↦ h_lt.not_ge ((valuation_intQpBar_le_iff _ _).1 h_le)
  exact hxy (eq_of_pow_eq_one_of_val_sub_lt hx hy h_val)

@[fun_prop]
lemma continuous_cyclotomicInv : Continuous (cyclotomicInv ℓ D.E (PadicAlgCl ℓ)) :=
  continuous_coe_inv.comp continuous_cyclotomicCharIn

/-- For a Frobenius datum `x` whose place `x.place` does not divide `ℓ`, the inverse cyclotomic
character `cyclotomicInv ℓ D.E (PadicAlgCl ℓ)` takes the value `x.place.q`, the norm of `x.place`,
at `x.frob`, a geometric Frobenius at `x.place`. -/
lemma cyclotomicInv_frob (x : FrobeniusDatum D.E) (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x.frob = x.place.q := by
  have h_unit : x.valuationSubring.valuation (ℓ : Ω) = 1 :=
    x.isPlaceOver.valuation_natCast_eq_one_iff.2 hℓ
  simp [cyclotomicInv, ← map_inv, x.isFrob_inv.cyclotomicChar_eq ℓ h_unit]

variable [PadicIso ℓ]

/-! ### Avatars and the cyclotomic character -/

/-- The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
Galois group of E with values in ℚ̄_ℓ. Here ι is the isomorphism of ℂ with ℚ̄_ℓ that the instance
`New.PadicIso ℓ` fixes. -/
noncomputable def _root_.New.Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom (PadicAlgCl ℓ)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

/-- Let `x` be a Frobenius datum whose place does not divide `ℓ`, with the tame part `ψ` of `a`
trivial at the place and at its conjugate, and let `μ` be the avatar of the algebraic Hecke
character `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the fixed splitting character. At the
element `g` of the datum, `μ(g^c) μ(g) = cyc(g)^{2j - k}`. -/
lemma avatar_conjGal_mul_frob {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (x : FrobeniusDatum D.E) (hψ : ψ x.place = 1) (hψ_star : ψ (star x.place) = 1)
    (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
  -- `conjGal x.frob` is a Frobenius at `star x.place`. The avatar at a Frobenius is `ιℓ` of the
  -- value of the Hecke character at the uniformiser.
  let coeff : FinPlace D.E → ℂ := heckeCoeff (ha.toAlgebraic k j).val.1 ∅
  -- In the product of the values at `star x.place` and `x.place` the factors from `a.baseChange`
  -- and `υ` cancel.
  have value_mul : coeff (star x.place) * coeff x.place = (x.place.q : ℂ) ^ (k - 2 * j) := by
    have bc_star : a.baseChange.atUniformizer (star x.place) =
      (a.baseChange.atUniformizer x.place)⁻¹ := atUniformizer_star hψ hψ_star
    have value (v : FinPlace D.E) :
        coeff v = a.baseChange.atUniformizer v * (υ.atUniformizer v ^ k)⁻¹ *
          (√v.q : ℂ) ^ (k - 2 * j) := by
      simp [coeff, HeckeChar.atUniformizer, heckeCoeff, toAlgebraic]
    have bc_ne : a.baseChange.atUniformizer x.place ≠ 0 := Units.ne_zero _
    have υ_cancel : υ.atUniformizer (star x.place) * υ.atUniformizer x.place = 1 := by
      rw [mul_comm, upsilon_atUniformizer_mul_star]
    simp [value, bc_star, υ_cancel, field, sq, ← mul_zpow, ← Complex.ofReal_mul]
  have cyc_eq : (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob).val =
      (x.place.q : PadicAlgCl ℓ)⁻¹ := by
    simp [← cyclotomicInv_frob x hℓ, cyclotomicInv]
  have avatar_at : ((ha.toAlgebraic k j).avatar x.frob).val = ιℓ (coeff x.place) :=
    avatar_frob _ x.isPlaceOver hℓ (charUnramifiedAt_toAlgebraic hψ hψ_star k j) x.isFrob_inv
  have avatar_at_star :
      ((ha.toAlgebraic k j).avatar (conjGal x.frob)).val = ιℓ (coeff (star x.place)) :=
    avatar_frob _ x.isPlaceOver.conjPlace_star (by simpa)
      (charUnramifiedAt_toAlgebraic hψ_star (by rwa [star_star]) k j)
      (by simpa using x.isFrob_inv.conjPlace_conjGal)
  ext
  rw [val_mul, avatar_at, avatar_at_star, ← map_mul, value_mul, val_zpow_eq_zpow_val, cyc_eq]
  simp

/-- The ℓ-adic avatar μ of the algebraic Hecke character `a(x / x̄) υ(x)^{-k} |x|^{j - k/2}`
satisfies `μ(g^c) μ(g) = cyc(g)^{2j - k}` for all g. Here `a` is a character of `U(1)` of weight
`e` and tame part `ψ`, `υ` is the fixed splitting character, `cyc` is the cyclotomic character and
`g^c` is `New.conjGal g`. -/
lemma avatar_conjGal_mul_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (g : Gal(Ω/D.E)) :
    (ha.toAlgebraic k j).avatar (conjGal g) * (ha.toAlgebraic k j).avatar g =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ g ^ (2 * j - k) := by
  -- Both sides are continuous, so by density it suffices to check most Frobenius elements.
  have h_frob : ∀ᶠ x in mostFrobenii D.E,
      (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
        cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
    refine eventually_mostFrobenii
      (eventually_notMem_star_notMem ℓ ha.finite_ramification.toFinset) ?_
    intro x ⟨hw, hw_star, hℓ⟩
    have hψ : ψ x.place = 1 := by simpa using hw
    have hψ_star : ψ (star x.place) = 1 := by simpa using hw_star
    exact avatar_conjGal_mul_frob ha k j x hψ hψ_star hℓ
  exact (dense_of_mostFrobenii h_frob).induction (fun _ hg ↦ hg)
    (isClosed_eq (by fun_prop) (by fun_prop)) g

/-- Let `w` be a split place, `A` a place of `Ω`, and `a` a character of `U(1)` whose tame part `ψ`
is trivial at `w̄`. Let `μ` be the avatar of `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the
fixed splitting character. Then inertia at `A` acts on `μ` through the label of `ψ w`, the element
of the residue field that names this character (`New.charName`) through
`T = faithfulChar (ResField w)`: an element with tame exponent `i` of level `f` at `A` over `w` is
killed by `X - ι (T^i label)`. -/
lemma isLabelledAt_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    {w : FinPlace D.E} {A : ClosurePlace} {f : ℕ} (hψ_star : ψ (star w) = 1) (hw : w.IsSplit) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    IsLabelledAt A T f (PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A)
      (X - C (charName T (ψ w)).val) := by
  -- Let `s` have tame exponent `y`; it lies in inertia. By
  -- `avatarCompatAt_of_hasPrimitiveRoot5040`, `s` is the Artin image of a local unit `x` and is
  -- killed by `X - C (ιℓ c)`, with `c` the value of the character at `x`. This value is `ψ w` at
  -- the residue of `x`, which `IsTameExponent.pow_apply_charName` expresses by the label.
  intro T s y hy
  have ⟨hA, _, hs, _⟩ := hy
  obtain ⟨-, -, weil⟩ := avatarCompatAt_of_hasPrimitiveRoot5040 (ha.toAlgebraic k j) hA
  obtain ⟨x, hx : Valued.v x.1 = 1, hxs,
      (kills : PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A s
        (X - C (ιℓ ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ))))⟩ :=
    weil s 0 bot_le (inv_mem hs)
  have value : ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ) =
      (T ^ y) (algebraMap _ (AlgebraicClosure (ResField w)) (charName T (ψ w)).val) := by
    rw [hy.pow_apply_charName _ hx hxs (ψ w)]
    simp [toAlgebraic, ha.baseChange_finPart_locIdele hw hψ_star hx,
      charUnramifiedAt_upsilon w x hx, hx]
  -- The only root of `X - C (charName T (ψ w))` is that name.
  simpa [T, value] using kills

end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

/-- The tame part of a tame character `ϑ` is trivial at every chosen place
(`New.Data.IsChosen`). -/
lemma New.Data.TameChar.tamePart_eq_one_of_isChosen {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    {v : FinPlace D.E} (hv : D.IsChosen v) : ϑ.tamePart v = 1 := by
  refine ϑ.tamePart_eq_one v fun hQ ↦ ?_
  -- The places of the modulus `ϑ.Q` are not chosen.
  obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hQ)
  exact h_not_chosen hv

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`. -/
lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by
  obtain ⟨k, w, hw, -⟩ := i
  exact hw

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`, the tame part of `ϑ` is trivial there, and it lies above `p₀` or `p₁`. -/
lemma New.Selmer.isChosen_chosenPlace {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) :
    D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) ∧
    ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace i) = 1 ∧
    (D.levelPlaces ϑ).chosenPlace i ∈ placesAboveM D :=
  have h_chosen : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) :=
    D.isChosen_levelPlaces_chosenPlace ϑ i
  ⟨h_chosen, ϑ.tamePart_eq_one_of_isChosen h_chosen, h_chosen.mem_placesAboveM⟩

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open Fintype GaloisRep Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

/-- `R` is continuous, has non-degenerate trace form, and is conjugate self-dual up to twist,
`R^c ≅ R^∨(1 − t)`. Self-duality is stated on traces: `tr R(g^c) = cyc(g)^{1−t} tr R(g⁻¹)` for all
`g`, where `t = 0` is read as `t = 1`. -/
structure IsConjSelfDual : Prop where
  /-- `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form on the span of the image of `R` is non-degenerate. -/
  nondeg : IsTraceNondeg R
  /-- Conjugate self-duality on traces: `tr R(g^c) = cyc(g)^{1 - t} tr R(g⁻¹)`, where
  `cyclotomicInv` is the inverse of the cyclotomic character `cyc`; `t = 0` is read as `t = 1`. -/
  trace_conj (g : Gal(Ω/D.E)) :
      (R (conjGal g)).1.trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (t - 1) * (R g⁻¹).1.trace

variable (ℓ D) in
/-- The negligible number `e'_ℓ = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)` that bounds the
Selmer groups, the ramification and the valuations of the `L`-values of a good twist. The integer
`New.Data.chosenGroupOrder` is the order of the product of `GL (D.r * D.t)` over the residue fields
at the chosen places. -/
noncomputable def twistError : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

/-- The Selmer group of a lattice `ρ` modulo `ℓ ^ m`: the continuous cocycles that are unramified
off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and vanish at the given element `γ`. The last
condition singles out one cocycle in each class when `ρ γ - 1` is invertible. -/
noncomputable def selmerCocycles {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O)
    (Q : Finset (FinPlace D.E)) (m : ℕ)
    (γ : AbsGal D) : Submodule O (AbsGal D → n → QuotSpan (ℓ ^ m : ↑O)) :=
  selmerModule ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q) (crysRelations ρ)
    (QuotSpan (ℓ ^ m : ↑O)) ⊓ (LinearMap.proj γ).ker

section SelmerLength

variable (γ : AbsGal D) (ζ : intQpBar ℓ)

/-- `u`, `ψ'` and `ζ'` are models over `O` of `R`, `ψ` and `ζ`, and on the twisted lattice `ψ' u`
the element `γ` is the scalar `ζ'`. -/
structure IsTwistedLattice {O : CoeffRing ℓ} (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O)
    (ζ' : ↑O) : Prop where
  /-- `ζ'` is `ζ`. -/
  scalar_eq : ζ'.1 = ζ
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : IsLatticeIn R u
  /-- `ψ'` is `ψ`. -/
  twist_eq (g : AbsGal D) : ψ' g = ψ g
  /-- `γ` acts on the twisted lattice by the scalar `ζ'`. -/
  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1
  /-- `ζ' - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ' - 1)
  /-- `γ` lies in an inertia group above a place that does not divide `ℓ`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ

variable {ψ R γ ζ} in
omit [PadicIso ℓ] in
/-- The cyclotomic character is `1` at `γ`, which lies in inertia at a place not above `ℓ`. -/
lemma IsTwistedLattice.cyclotomicChar_eq_one {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}
    {ψ' : AbsGal D →* O} {ζ' : ↑O} (h : IsTwistedLattice ψ R γ ζ u ψ' ζ') :
    cyclotomicChar Ω ℓ γ = 1 :=
  cyclotomicChar_eq_one_of_mem_inertiaAbove h.mem_inertiaAbove

/-- Over all large coefficient rings, `R`, `ψ` and `ζ` have models `u`, `ψ'`, `ζ'` on whose twisted
lattice `γ` acts by the scalar `ζ'` (`IsTwistedLattice`). -/
def HasTwistedLattice : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ'

end SelmerLength

/-- The length of the Selmer group of a lattice `ρ` with coefficients in `Frac(O) / O`: the
continuous cocycles that are unramified off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and
vanish at `γ`. -/
noncomputable def crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}
    (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (γ : AbsGal D) : ℕ∞ :=
  divisibleSelmerLength ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

/-- Over all large coefficient rings `O` there are models `u`, `ψ'` and `ζ'` of `R`, `ψ` and `ζ`
such that `γ` acts on the twisted lattice `ψ' u` by the scalar `ζ'` (see `IsTwistedLattice`) and the
Selmer group of `ψ' u` with coefficients in `Frac(O) / O` has length at most `sel`, normalised by
`len O / ℓ = 1`. -/
def HasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E n) (Q : Finset (FinPlace D.E)) (γ : AbsGal D)
    (ζ : intQpBar ℓ) (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q γ) ≤ sel

omit [PadicIso ℓ] in
/-- Let `ρ` be a matrix representation over `O` of the absolute Galois group of `E = D.E`, `Q` a
finite set of places of `E` and `γ` an element of the Galois group. Consider the locally constant
cocycles for `ρ` that are unramified at the places prime to `ℓ p₀ p₁` and outside `Q` and `Q̄`, obey
the relations of the crystalline cocycles above `ℓ` (`crysRelations ρ`) and vanish at `γ`. The
module of those with coefficients in `O / ℓ ^ M` (`selmerCocycles`) is at most as long as the module
of those with coefficients in `Frac(O) / O`, whose length is `crystallineSelmerLength`. -/
lemma length_selmerCocycles_le_crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (M : ℕ)
    (γ : AbsGal D) :
    Module.length O (selmerCocycles ρ Q M γ) ≤ crystallineSelmerLength ρ Q γ := by
  have h_sub : selmerCocycles ρ Q M γ ≤
      selmerModule ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
        (crysRelations ρ ∪ {Finsupp.single γ 1}) (QuotSpan (ℓ ^ M : ↑O)) := by
    rintro z ⟨⟨hz_obey, hz_const⟩, hzγ⟩
    refine ⟨mem_obeying.2 ?_, hz_const⟩
    rintro f (hf | hf | rfl)
    · exact mem_obeying.1 hz_obey f (.inl hf)
    · exact mem_obeying.1 hz_obey f (.inr hf)
    · simpa using hzγ
  exact (length_mono h_sub).trans (length_le_divisibleSelmerLength (NeZero.ne _))

omit [PadicIso ℓ] in
/-- A bound for the Selmer group with divisible coefficients comes with a twisted lattice. -/
lemma HasDivisibleSelmerLengthLe.hasTwistedLattice {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel) :
    HasTwistedLattice ψ R γ ζ :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, _⟩ ↦ ⟨u, ψ', ζ', h_lattice⟩

omit [PadicIso ℓ] in
/-- A bound for the Selmer group with divisible coefficients holds for every larger bound. -/
lemma HasDivisibleSelmerLengthLe.mono {n : Type} [Fintype n] [DecidableEq n]
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {ζ : intQpBar ℓ} {sel sel' : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel)
    (h_le : sel ≤ sel') : HasDivisibleSelmerLengthLe ψ R Q γ ζ sel' :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, h_len⟩ ↦
    ⟨u, ψ', ζ', h_lattice, h_len.trans h_le⟩

variable (D)

/-- A conjugate self-dual representation of level `S`: `R` satisfies `IsConjSelfDual`, and three
local conditions hold at every place `v` that is outside `S` or divides `ℓ p₀ p₁`. -/
structure IsConjSelfDualOfLevel : Prop extends IsConjSelfDual t R where
  /-- At every place `v` off `S` or above `ℓ p₀ p₁`, and every `A` over `v`: `R` is trivial on
  inertia near `1` (potentially crystalline above `ℓ`), has jumps `J` (`HasJumpsAt R A J`, read
  through the isomorphism fixed by the instance `New.PadicIso ℓ`), and is unramified (crystalline
  above `ℓ`) if `v` is prime to `p₀ p₁`. -/
  local_conditions : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v →
    IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveM D → GaloisRep.IsGoodAt R A)

/-- A main summand: a conjugate self-dual representation of empty level whose jumps satisfy
`IsMainSummandWeights`, with four more conditions. At the places above `p₀ p₁` prime to `ℓ`, a power
prime to the place kills the image of inertia and two determinants have bounded valuation. The image
of a lattice spans all matrices, and it contains a scalar with prescribed cyclotomic character. Some
inertia element acts by a scalar of large order modulo the maximal ideal. -/
structure IsMainSummandLike : Prop extends IsConjSelfDualOfLevel D t J ∅ R,
  IsMainSummandWeights D (card n) t J where
  /-- At every `A` over a place `v ∣ p₀ p₁` prime to `ℓ`, there are an inertia element `γ` and an
  integer `N` prime to `v` such that `R` is trivial on the `N`-th powers of inertia, and
  `det (R γ - 1)` and `det (R (γ^c)⁻¹ - 1)` have valuation at most `card n` times that of
  `D.chosenGroupOrder`. If `v` is a chosen place, `γ` is the tame generator `hA.tameGenerator`. -/
  inertia_above_M : ∀ v ∈ placesAboveM D \ placesDividing D.E ℓ,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v), ∃ (γ : inertiaGroup Gal(Ω/D.E) A) (N : ℕ),
    (D.IsChosen v → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/D.E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder
  /-- For all large coefficient rings `O`, the image of every lattice `u` in `R` spans all matrices
  over `O`. -/
  span_eq_top : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤
  /-- For all large coefficient rings `O` and every lattice `u` in `R` over `O`, some `g` with
  cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1
  /-- Some inertia element at a place above `p₀` or `p₁` and prime to `ℓ` acts by a scalar `y` such
  that `y ^ (ℓ ^ a * j) - 1` is a unit for all `a` and `1 ≤ j ≤ 4 * card n + 2`. -/
  exists_scalar_inertia :
      ∃ᵉ (γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ)) (y : PadicAlgCl ℓ),
        (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Icc 1 (4 * card n + 2)), ‖y ^ (ℓ ^ a * j) - 1‖ = 1

variable {D t J R}

/-- Let `R` be a main summand (`IsMainSummandLike`) of rank `card n`. For all large coefficient
rings `O`, the image of every lattice `u` in `R` spans all matrices over `O`, and some `g` with
cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
theorem IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one
    (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      Submodule.span O (Set.range u) = ⊤ ∧
      ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1 := by
  filter_upwards [hR.span_eq_top, hR.exists_scalar_cyclotomicChar] with O h_span h_scalar u hu
  exact ⟨h_span u hu, h_scalar u hu⟩

/-- A main summand `R` (`IsMainSummandLike`) is residually absolutely irreducible: for all large
coefficient rings `O`, every lattice `u` in `R` and every ring map `f` from `O` to a field `k`, the
only subspaces of `kⁿ` stable under all `f (u g)` are `0` and `kⁿ`. -/
theorem IsMainSummandLike.eventually_eq_bot_or_eq_top (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      ∀ (k : Type) [Field k] (f : O →+* k) (U : Submodule k (n → k)),
        (∀ g : Gal(Ω/D.E), ∀ v ∈ U, ((u g).map f).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  filter_upwards [hR.span_eq_top] with O h_span u hu k _ f U h_stable
  exact eq_bot_or_eq_top_of_span_eq_top f (h_span u hu) U h_stable

/-- Let `R` be a main summand: an `ℓ`-adic representation of the Galois group of `D.E` with
`R^c ≅ R^∨(1 - t)` on traces and Hodge–Tate jumps `J`, such that, among other conditions, the image
of each lattice over a large coefficient ring `O` spans all matrices. Then the stable lattice is
unique up to scalars, for all large `O`: if `R` has matrices `u g` over `O` in the basis `Q` and
`u' g` over `O` in the basis `Q'`, then `Q' = α Q k` with a scalar `α` and `k` in `GL_n(O)`. -/
theorem IsMainSummandLike.eventually_lattice_unique {ℓ : ℕ} [ThePrime ℓ] {P : Parameters}
    {D : Data P} [PadicIso ℓ] {n : Type} [Fintype n] [DecidableEq n] {t : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E n} (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ (u u' : Gal(Ω/D.E) →* Matrix n n O) (Q Q' : GL n (PadicAlgCl ℓ)),
        (∀ g : Gal(Ω/D.E), (Q⁻¹ * R g * Q).val = (u g).map O.val.val) →
        (∀ g : Gal(Ω/D.E), (Q'⁻¹ * R g * Q').val = (u' g).map O.val.val) →
        ∃ (α : (PadicAlgCl ℓ)ˣ) (k : GL n O), Q'.val = α.val • (Q.val * k.val.map O.val.val) := by
  -- The change of basis `Q⁻¹ * Q'` conjugates `u` to `u'`, and `u` spans all matrices over `O`.
  filter_upwards [hR.span_eq_top] with O h_span u u' Q Q' hQ hQ'
  have h_conj (g : Gal(Ω/D.E)) :
      (Q⁻¹ * Q')⁻¹.val * (u g).map O.val.val * (Q⁻¹ * Q').val = (u' g).map O.val.val := by
    have h_group : (Q⁻¹ * Q')⁻¹ * (Q⁻¹ * R g * Q) * (Q⁻¹ * Q') = Q'⁻¹ * R g * Q' := by group
    rw [← hQ g, ← hQ' g, ← h_group, ← Units.val_mul, ← Units.val_mul]
  obtain ⟨α, k, h_eq⟩ := exists_eq_smul_of_conj_eq (h_span u ⟨Q, hQ⟩) (Q⁻¹ * Q') h_conj
  exact ⟨α, k, by rw [← Matrix.mul_smul, ← h_eq, Units.val_mul, Units.mul_inv_cancel_left]⟩

end RowColumnDefs

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

section AptTupleDefs

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

/-- The ℓ-adic avatar of the algebraic Hecke character built from the inverse of the character
`O.charW`, with weight `-card r`. Here `card r` is the dimension of the space `W` of `O`. It
normalises the representations attached to forms on `V`, which has dimension `card n`. -/
abbrev normalizingAvatar (O : DescentPair D.E r n) : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

omit [DecidableEq n] in
/-- The value of the normalising character `New.Selmer.normalizingAvatar O` at `s` when `s⁻¹` fixes
a place `A` over `w ∤ ℓ` and acts there as the `d`-th power of Frobenius: it is the `d`-th power of
the image under the fixed isomorphism `ιℓ` of the inverse of `O.charW.frobValue r w`, the value at a
uniformiser at `w` of the Hecke character of `W` made from `O.charW`, times `q_w ^ (card r / 2)`. -/
lemma normalizingAvatar_eq_of_isFrob_inv {O : DescentPair D.E r n} {w : FinPlace D.E}
    {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal) (d : ℕ) {s : AbsGal D}
    (hs : IsFrob A (w.q ^ d) s⁻¹) :
    normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d := by
  -- `s` is the local Artin symbol of some `z` of valuation `exp (-d)`. Off `ℓ` the avatar at `s` is
  -- `ιℓ` of the character at `z`. The character is unramified, so this is the `d`-th power of its
  -- value at the uniformiser `uniformizer w`, and that value unfolds to `frobValue⁻¹`.
  obtain ⟨z, hz : Valued.v z.val = WithZero.exp (-(d : ℤ)), h_art⟩ :=
    hA.exists_localArtin_eq_of_isFrob_pow hs
  let θ := (HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0
  have h_unif : ((θ.val.1 (locIdele w (uniformizer w)) : ℂˣ) : ℂ) = (O.charW.frobValue r w)⁻¹ := by
    -- Both sides are the same product of values of `O.charW`, `υ` and `√q_w`.
    simp [θ, frobValue, AutChar.spaceChar, HasWeight.toAlgebraic, HeckeChar.atUniformizer]
    ring
  have h_unr : CharUnramifiedAt θ.val.1 w :=
    HasWeight.charUnramifiedAt_toAlgebraic (by simp) (by simp) _ _
  rw [avatar_localArtin _ hA (.inl hℓ) h_art, h_unr.apply_locIdele_eq_zpow z, hz]
  simp [θ, ← h_unif]

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E m)

/-- The normalised representation: R twisted by the character `New.Selmer.normalizingAvatar`. -/
abbrev normalisedRep (R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)) : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ) :=
  twistByChar (m := n) (normalizingAvatar O) R

/-! ### Scaled type polynomials -/

/-- The label c_i with its roots multiplied by the element of the residue field that names
(`New.charName`) the character `(O.tamePart w)⁻¹`, where `w = O.chosenPlace i`. -/
def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).1

/-- The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. Conditions on the
pair: its places are `D.levelPlaces ϑ`. Its character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart`
with `1 ≤ j ≤ D.m`. The numbers `card r` and `O.rankDiff` are odd, with `card r ≤ D.r` and
`O.rankDiff ≤ D.t`. Conditions on the labels: each `c i` is a label of degree `card r`. Its scaled
type polynomial (`New.Selmer.scaledTypePoly`) does not have `1` as a root. Over each prime
`D.levelPrime k`, one of the labels is primitive with `card r = D.r`, or is `X - 1` with
`card r = 1`. -/
structure IsLiftSetting (ϑ : D.Twist) where
  /-- The places of `O` are those of `D.levelPlaces ϑ`. -/
  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ
  /-- The character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart` for some `1 ≤ j ≤ D.m`. -/
  exists_tamePart_eq_chiMLocal_zpow_mul : ∃ j ∈ Icc 1 D.m,
    O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart
  /-- The rank `card r` and the number `O.rankDiff` are odd. -/
  odd : Odd (card r) ∧ Odd O.rankDiff
  /-- `card r ≤ D.r` and `O.rankDiff ≤ D.t`. -/
  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t
  /-- Each `c i` is a label of degree `card r`. -/
  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)
  /-- Over each prime `D.levelPrime k` there is a place `O.chosenPlace i` where either
  `card r = D.r` and `c i` is a primitive polynomial (`IsPrimitivePolynomial`), or `card r = 1` and
  `c i = X - 1`. -/
  exists_primitive_or_one (k : Fin 2) : ∃ i : O.ChosenIndex,
    ↑(D.levelPrime k) ∈ (O.chosenPlace i).1 ∧
    (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)
  /-- The scaled type polynomial `New.Selmer.scaledTypePoly O c i` does not have `1` as a root. -/
  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

open scoped Classical in
/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

/-- The trace of `u` is `ψ · tr R + ∑_{e < t} cyc⁻¹ ^ e`: on traces, `u` is the sum of the twist
`ψ R` and the first `t` powers of the inverse cyclotomic character. -/
def HasLiftTrace (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E m) (t : ℕ)
    (u : GalRep ℓ D.E n) : Prop :=
  ∀ g : AbsGal D, (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e

/-- `R` is a main summand (`IsMainSummandLike`), and it serves all twists of `O`: if the character
of a descent pair `V` is `O.u1Char` twisted by `ϑ` and the eigenform `y` for `V` lifts the system of
Hecke eigenvalues `z`, then on traces the normalised representation attached to `y` is the sum of
`ψ R` and the first `V.rankDiff` powers of the inverse cyclotomic character (`HasLiftTrace`), with
`ψ` the avatar of `ϑ⁻¹`. -/
def IsMainSummand (z : FinPlace D.E → ℕ → ℂ) (R : GalRep ℓ D.E r) : Prop :=
  -- (a) `R` is a main summand for some jumps `τ`
  (∃ τ : (D.E →+* ℂ) → Multiset ℤ, IsMainSummandLike D O.rankDiff τ R) ∧
  -- (b) the trace identity, for all data `V` whose character is `O.u1Char` twisted by `ϑ`
  ∀ {ϑ : D.TameChar} {V : DescentPair D.E r n} {y : V.FormV} {H : FinPlace D.E → ℂ[X]}
    {S : GalRep ℓ D.E n},
    V.u1Char = O.u1Char * ϑ.toAutChar → V.HasLiftHeckePolynomial y z → IsEigenform y H →
      Attached H S → HasLiftTrace ϑ.invAvatar R V.rankDiff (normalisedRep V S)

/-- A representation of a type: `R` is conjugate self-dual of twist `1 - k`, jumps `J` and level `S`
(`New.Selmer.IsConjSelfDualOfLevel`), and inertia at the place `O.chosenPlace i` acts through the
roots of the label `c i`, a polynomial over the residue field. -/
structure IsRepOfType extends IsConjSelfDualOfLevel (n := m) D k J S R where
  /-- At each place `A`, an element of inertia over `O.chosenPlace i` is killed by the polynomial
  that `IsLabelledAt` makes from the label `c i` and the tame exponent at level `(card r)!`. -/
  labelled ⦃i : O.ChosenIndex⦄ ⦃A : ClosurePlace⦄ :
      IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
        (PolyKillsAt R A) (c i)

end AptTupleDefs

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

section AptTuples

open Fintype GaloisRep Gf Module.End LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), the
dimension `card n` of the space `V` of the descent pair is at most twice the rank
`D.n D.m = D.k + D.m * (D.t + 1)`. -/
lemma IsLiftSetting.card_le (hc : IsLiftSetting O c ϑ) : card n ≤ 2 * D.n D.m := by
  -- `card n ≤ D.r + D.t` with `D.t = 5 * D.r`, while `D.n D.m ≥ D.m * D.t ≥ 10000 * D.t`.
  have h_card : card n ≤ D.r + D.t := by grind [hc.rank_le]
  grind [Data.n, mul_le_mul_left D.ten_thousand_le_m D.t]

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), every
place `O.chosenPlace i` of the descent pair is chosen in the sense of `New.Data.IsChosen`. -/
lemma IsLiftSetting.isChosen_chosenPlace (hc : IsLiftSetting O c ϑ) (i : O.ChosenIndex) :
    D.IsChosen (O.chosenPlace i) := by
  obtain ⟨j, hj⟩ : O.chosenPlace i ∈ Set.range (D.levelPlaces ϑ).chosenPlace := by
    rw [← hc.toLevelPlaces_eq]
    exact Set.mem_range_self i
  exact hj.subst (D.isChosen_levelPlaces_chosenPlace ϑ j)

open scoped Classical in
/-- The idempotent `typeProjection O c`, by which the tuple of labels `c` acts on the forms on the
space `V` of the descent pair `O`, is self-adjoint. -/
lemma IsLiftSetting.isSymmetric_typeProjection [DecidableEq n] : (typeProjection O c).IsSymmetric :=
  O.innerAt_groupAlgAction (isCentralProj_tupleIdem c) _

open scoped Classical in
/-- The idempotent `typeProjection O c` fixes every form `y` in its range. -/
lemma IsLiftSetting.typeProjection_eq_self_of_mem_range [DecidableEq n] {y : O.FormV}
    (hy : y ∈ (typeProjection O c).range) : typeProjection O c y = y :=
  (LinearMap.IsIdempotentElem.mem_range_iff ((isCentralProj_tupleIdem c).1.map _)).1 hy

end Labels

/-- Let `c` be a tuple of polynomials over the residue fields at the chosen places of the descent
pair `O`, and `typeProjection O c` the idempotent by which the tensor product of their label
idempotents (`New.tupleIdem`) acts on the forms on `V`. Let `w` be a split place such that neither
`w` nor its conjugate is among the places of `O`. For every complex number `x`, the range of
`typeProjection O c` is stable under the Hecke polynomial at `w` evaluated at `x`, the operator
`∑_{i ≤ card n} (-x) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, with `q` the norm of `w` and `T_{w,i}` the
Hecke operators at `w`. -/
lemma IsLiftSetting.range_typeProjection_mem_invtSubmodule {O : DescentPair D.E r n}
    {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} [DecidableEq n]
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_places : w ∉ O.places.conjClosure) (x : ℂ) :
    (typeProjection O c).range ∈ (O.heckePolyOnForms hw hw_places x).invtSubmodule := by
  -- It suffices that the action of each group element `g` on forms commutes with the Hecke
  -- polynomial. Up to a scalar it is translation by an element that is trivial at `w` and `star w`;
  -- this commutes with the translations by elements `u` supported there, which is enough by
  -- `map_heckePolyOp`.
  refine O.range_groupAlgAction_mem_invtSubmodule fun g ↦ LinearMap.ext fun y ↦ Subtype.ext ?_
  have h_off : ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) ∈ trivialOn n {w} := by
    grind [liftResidue, mem_trivialOn, mem_supportedOn]
  have h_comm (u : Gf D.E n) (hu : u ∈ supportedOn n {w}) :
      Commute u ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) :=
    commute_supportedOn_trivialOn hu h_off
  -- The action of `g` is a scalar multiple of this translation, so both pass through the operator.
  refine (map_smul ..).trans (congrArg _ (map_heckePolyOp (algFormRep _ _ _) x fun u hu ↦ ?_).symm)
  exact LinearMap.congr_fun (Commute.map (h_comm u hu) (algFormRep O.columnCount O.detExp)).symm _

/-- Infinitely many places of `E` are split and are, with their conjugates, outside the places of
the descent pair `O`. -/
lemma frequently_isSplit_notMem_places (O : DescentPair D.E r n) :
    ∃ᶠ w : FinPlace D.E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by
  classical
  -- Places of prime norm are split and infinite in number; finitely many lie in
  -- `O.places.conjClosure`.
  exact frequently_prime_q.mp ((eventually_notMem_star_notMem 1 O.places.toFinset).mono
    fun w h_off h_prime ↦ ⟨isSplit_of_q_prime h_prime, by grind⟩)

end AptTuples

end New.Selmer

end

end GrhPort5

-- New.Congruences.FirstOrder.HeckeStrings
section GrhPort6

/-!
# Chains of roots for weak lifts, and Hecke-stable subspaces of forms

Let `O` be a descent pair, with spaces W and V of ranks r < n, put t = n − r, and let `f` be a
nonzero eigenform on V with Galois representation R. Its normalised representation is u = R ⊗ χ. The
case of interest is that det (1 − u(g)) = 0 for all g, the condition that defines weak lifts.

Notions from other files:
* `New.Parameters`, `New.Data`: the fixed parameters P and admissible data D over them (numerical
  scales, ranks, levels); D determines the CM field E = `D.E`.
* `New.DescentPair`: places, weights and a hermitian space W of rank r, beside the definite space
  V = `New.stdSpace` of rank n > r; `New.DescentPair.rankDiff` is t = n − r. The forms on V have
  the weight (`columnCount`, `detExp`): column numbers and a power of the determinant at each
  infinite place.
* `New.Patching.Isotypic`: spaces of forms with given Hecke eigenvalues at almost all places; such a
  space `x` has Hecke polynomials `x.heckePolyAt w` and a Galois representation `x.galRep`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the ℓ-adic character
  χ = `New.Selmer.normalizingAvatar`, the avatar of an algebraic Hecke character made from W.
* `Ω`: a fixed algebraic closure of ℚ, so that Gal(Ω/E) is the absolute Galois group of E.
* `New.mostFrobenii`: a filter on the triples of a place, a place of `Ω` over it and a geometric
  Frobenius element there.
* `ιℓ`: the fixed isomorphism ι from `ℂ` to `ℚ̄_ℓ`.

## Main definitions and results

* `New.Selmer.exists_diagonal_mem_norm_ge`: diagonal operators, one for each vector of a basis, are
  combined into one operator with an eigenvalue at each vector at least as large in norm.
* `New.Selmer.isRoot_hecke_chain`: if det (1 − u(g)) = 0 for all g, the Hecke polynomial at a split
  place w ∤ ℓ has the chain of roots X₀, X₀q, …, X₀q^(t−1), where q is the norm of w and
  ι(X₀) = χ(Frob_w)⁻¹.
* `New.Selmer.eventually_exists_hasRootChain`: for most Frobenius elements φ, if u has integral
  characteristic polynomials with root 1 and that of u(φ) is congruent to a product of S and ∏_{j<t}
  (X − c(φ)^j), with c the inverse cyclotomic character, for a polynomial S with ‖S(1)‖ ≥ 1, the
  rescaled Hecke polynomial is ∏ (X − q^i) times a divisor of an integral polynomial with value 1 at
  1.
* `New.Selmer.orthogonal_mem_invtSubmodule_heckePolyOnForms`, `New.Selmer.le_of_isotypic_mem`: the
  orthogonal complement of a Hecke-stable subspace Z is Hecke stable, and Z lies in a subspace N
  once every nonzero form of Z in an isotypic space lies in N.
-/

/-!
## A single operator from several diagonal operators

Take operators that are diagonal in one basis, one for each basis vector. Some integral combination
has at every basis vector an eigenvalue of norm at least that of the operator chosen for it, since
finitely many hyperplanes do not cover a space over the infinite residue field of `ℚ̄_ℓ`.
-/

section DeterminantBound

open Module Matrix Finset Real NormedField Submodule MvPolynomial

/-- For a square array `l p k` of elements of `ℚ̄_ℓ` there are coefficients `d p` of norm at most
one such that, for every `k`, the combination `∑ p, l p k * d p` has norm at least `‖l k k‖`. -/
lemma New.Selmer.exists_integral_combination_norm_ge {ℓ : ℕ} [ThePrime ℓ] {m : ℕ}
    (l : Fin m → Fin m → PadicAlgCl ℓ) :
    ∃ d : Fin m → PadicAlgCl ℓ, (∀ p : Fin m, ‖d p‖ ≤ 1) ∧
      ∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖ := by
  -- Take an integral point at which each linear form `F k` has norm at least that of each of its
  -- coefficients; the coefficient of `X k` in `F k` is `l k k`.
  let F (k : Fin m) : MvPolynomial (Fin m) (PadicAlgCl ℓ) := ∑ p : Fin m, l p k • X p
  obtain ⟨d, hd⟩ : ∃ d : Fin m → (valuation (K := PadicAlgCl ℓ)).valuationSubring,
      ∀ (k : Fin m) (s : Fin m →₀ ℕ),
        valuation ((F k).coeff s) ≤ valuation (eval (fun p ↦ (d p : PadicAlgCl ℓ)) (F k)) :=
    exists_val_coeff_le_val_eval valuation F
  refine ⟨fun p ↦ d p, fun p ↦ (d p).property, fun k ↦ ?_⟩
  have h_coeff : (F k).coeff (.single k 1) = l k k := by simp [F]
  rw [← h_coeff]
  simpa [F] using NNReal.coe_mono (hd k (.single k 1))

/-- Let `Good` be a set of operators on `Z` that contains every combination of `m` of its members
with `ℓ`-adically integral coefficients. If for each `k` the operator that is diagonal in the basis
`b` with eigenvalues `l k` lies in `Good`, then some operator in `Good`, diagonal in `b`, has
eigenvalues `μ k` with `‖μ k‖ ≥ ‖l k k‖` for every `k`. Norms are `ℓ`-adic, through the fixed
isomorphism `ιℓ` from `ℂ` to `ℚ̄_ℓ`. -/
lemma New.Selmer.exists_diagonal_mem_norm_ge {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Basis (Fin m) ℂ Z) {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ιℓ.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (diagonal (l k)) ∈ Good) :
    ∃ μ : Fin m → ℂ, Matrix.toLin b b (diagonal μ) ∈ Good ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by
  -- Take integral `d p` for which every `∑ p, l p k * d p` is as large as `l k k`. The operator
  -- with these eigenvalues is the combination of the given ones with coefficients `d p`.
  obtain ⟨d, hd_int, hd⟩ := exists_integral_combination_norm_ge fun p k ↦ ιℓ (l p k)
  let μ (k : Fin m) : ℂ := ∑ p : Fin m, ιℓ.symm (d p) * l p k
  have h_apply (e : Fin m → ℂ) (k : Fin m) : Matrix.toLin b b (diagonal e) (b k) = e k • b k :=
    (hasEigenvector_toLin_diagonal e k b).apply_eq_smul
  have h_sum : Matrix.toLin b b (diagonal μ) =
      ∑ p : Fin m, ιℓ.symm (d p) • Matrix.toLin b b (diagonal (l p)) := by
    refine b.ext fun k ↦ ?_
    simp only [h_apply, μ, LinearMap.sum_apply, LinearMap.smul_apply, smul_smul, Finset.sum_smul]
  have hμ (k : Fin m) : ιℓ (μ k) = ∑ p : Fin m, ιℓ (l p k) * d p := by simp [μ, mul_comm]
  exact ⟨μ, by simpa only [h_sum] using h_comb _ d h_good hd_int,
    fun k ↦ by simpa only [hμ] using hd k⟩

/-- Let `Λ` be an operator on a complex space `Z` of finite dimension `N`, and `ιℓ` the fixed
isomorphism from `ℂ` to `ℚ̄_ℓ`. If `c * ιℓ μ` has norm at least `ε` for every eigenvalue `μ` of
`Λ`, then `c ^ N * ιℓ (det Λ)` has norm at least `ε ^ N`. -/
lemma New.Selmer.pow_finrank_le_nnnorm_det {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (Λ : Module.End ℂ Z) (c : PadicAlgCl ℓ)
    {ε : NNReal} (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ε ≤ ‖c * ιℓ μ‖₊) :
    ε ^ finrank ℂ Z ≤ ‖c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ)‖₊ := by
  -- Over `ℂ` the determinant is the product of the roots of the characteristic polynomial, with
  -- multiplicity; these roots are the eigenvalues, and there are `finrank ℂ Z` of them.
  have h_card : Multiset.card Λ.charpoly.roots = finrank ℂ Z := by
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have h_det : c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ) =
      (Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod := by
    rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod,
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, h_card]
  have h_norm : ‖(Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod‖₊ =
      (Λ.charpoly.roots.map fun μ ↦ ‖c * ιℓ μ‖₊).prod := by
    simp
  rw [h_det, h_norm, ← h_card, ← Multiset.card_map fun μ ↦ ‖c * ιℓ μ‖₊]
  refine Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 fun μ hμ ↦ h_eig μ ?_)
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Λ μ).2 (Polynomial.isRoot_of_mem_roots hμ)

end DeterminantBound

namespace New.Selmer

/-!
## The Hecke polynomial as a chain times an integral factor

Congruences are coefficientwise modulo the maximal ideal of the integers of ℚ̄_ℓ (norm < 1).
-/

section HeckeString

open Matrix Polynomial Fintype GaloisRep ComplexOrder IsUltrametricDist NormedField Patching

variable {ℓ : ℕ} [ThePrime ℓ]

/-- If `R` is monic and all coefficients of `Q * R` have norm less than one, then so do all
coefficients of `Q`. -/
lemma norm_coeff_lt_one_of_mul_monic {Q R : (PadicAlgCl ℓ)[X]} (hR : R.Monic)
    (h_lt : ∀ i : ℕ, ‖(Q * R).coeff i‖ < 1) (i : ℕ) :
    ‖Q.coeff i‖ < 1 := by
  obtain ⟨j, hj⟩ := exists_eq_supNorm (Q * R)
  calc ‖Q.coeff i‖ ≤ (Q * R).supNorm := norm_coeff_le_of_mul_monic hR (le_supNorm _) i
    _ = ‖(Q * R).coeff j‖ := hj
    _ < 1 := h_lt j

lemma norm_eval_one_lt_one {Q : (PadicAlgCl ℓ)[X]} (h_lt : ∀ i : ℕ, ‖Q.coeff i‖ < 1) :
    ‖Q.eval 1‖ < 1 := by
  obtain ⟨j, -, hj⟩ := exists_norm_finsetSum_le (Finset.range (Q.natDegree + 1)) Q.coeff
  simpa [eval_eq_sum_range] using hj.trans_lt (h_lt j)

/-- Let B be monic, C integral, AB ≡ C ≡ A'B coefficientwise modulo the maximal ideal of the
integers `intQpBar ℓ` of ℚ̄_ℓ, and ‖A'(1)‖ ≥ 1. Then A divides an integral polynomial e with
e(1) = 1. -/
lemma exists_integral_multiple_eval_one {A A' B C : (PadicAlgCl ℓ)[X]} (hB : B.Monic)
    (hC : ∀ i : ℕ, ‖C.coeff i‖ ≤ 1) (hAB : ∀ i : ℕ, ‖(A * B - C).coeff i‖ < 1)
    (hA'B : ∀ i : ℕ, ‖C.coeff i - (A' * B).coeff i‖ < 1) (hA'_one : 1 ≤ ‖eval 1 A'‖) :
    ∃ e : (intQpBar ℓ)[X], A ∣ e.map (intQpBar ℓ).subtype ∧ e.eval 1 = 1 := by
  -- Monic factors cancel in bounds on coefficients: `A` is integral and `A ≡ A'`, so `A(1)` has
  -- norm at least one, and `e = A / A(1)` is integral.
  have hAB_int (i : ℕ) : ‖(A * B).coeff i‖ ≤ 1 :=
    calc ‖(A * B).coeff i‖ = ‖(A * B - C).coeff i + C.coeff i‖ := by simp
      _ ≤ max ‖(A * B - C).coeff i‖ ‖C.coeff i‖ := norm_add_le_max _ _
      _ ≤ 1 := max_le (hAB i).le (hC i)
  have hA_int (i : ℕ) : ‖A.coeff i‖ ≤ 1 := norm_coeff_le_of_mul_monic hB hAB_int i
  have h_prod (i : ℕ) : ‖((A - A') * B).coeff i‖ < 1 :=
    calc ‖((A - A') * B).coeff i‖
        = ‖(A * B - C).coeff i + (C.coeff i - (A' * B).coeff i)‖ := by simp [sub_mul]
      _ ≤ max ‖(A * B - C).coeff i‖ ‖C.coeff i - (A' * B).coeff i‖ := norm_add_le_max _ _
      _ < 1 := max_lt (hAB i) (hA'B i)
  have h_diff_one : ‖(A' - A).eval 1‖ < 1 := by
    simpa [norm_sub_rev] using norm_eval_one_lt_one (norm_coeff_lt_one_of_mul_monic hB h_prod)
  have hA_one : 1 ≤ ‖A.eval 1‖ := by
    contrapose! hA'_one
    calc ‖A'.eval 1‖ = ‖(A' - A).eval 1 + A.eval 1‖ := by simp
      _ ≤ max ‖(A' - A).eval 1‖ ‖A.eval 1‖ := norm_add_le_max _ _
      _ < 1 := max_lt h_diff_one hA'_one
  have hA_ne : A.eval 1 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hA_one)
  obtain ⟨e, he⟩ : ∃ e : (intQpBar ℓ)[X],
      e.map (intQpBar ℓ).subtype = A * Polynomial.C (A.eval 1)⁻¹ := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro i
    have h_int : ‖A.coeff i * (A.eval 1)⁻¹‖ ≤ 1 := by
      simpa [mul_inv_le_iff₀ (norm_pos_iff.2 hA_ne)] using (hA_int i).trans hA_one
    exact ⟨⟨_, h_int⟩, (coeff_mul_C ..).symm⟩
  have he_one : (intQpBar ℓ).subtype (e.eval 1) = 1 := by
    rw [← eval_one_map, he, eval_mul, eval_C, mul_inv_cancel₀ hA_ne]
  exact ⟨e, ⟨_, he⟩, Subtype.ext he_one⟩

/-- Let p be a nonzero polynomial over ℚ̄_ℓ, and let y^j − 1 have norm one for 1 ≤ j ≤ deg p. Then
for some i every root μ of p has ‖1 − y^i μ‖ ≥ 1, that is, y^i μ is not congruent to one modulo the
maximal ideal. -/
lemma exists_one_le_nnnorm_one_sub_pow_mul_root {p : (PadicAlgCl ℓ)[X]} (hp : p ≠ 0)
    {y : PadicAlgCl ℓ} (hy : ∀ j ∈ Set.Icc 1 p.natDegree, ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ μ ∈ p.roots, 1 ≤ ‖1 - y ^ i * μ‖₊ := by
  -- Each root μ has y^i μ ≡ 1 for at most one i ≤ deg p, and there are at most deg p roots.
  by_contra! h_all
  choose μ h_root h_lt using h_all
  replace h_lt (i : ℕ) : valuation (1 - y ^ i * μ i) < 1 := h_lt i
  have h_ne (i j : Fin (p.natDegree + 1)) (hij : i < j) : μ i ≠ μ j := by
    intro h_eq
    -- `y^i μ` is a unit, so `y^j μ − y^i μ = y^i μ (y^(j−i) − 1)` is one too; but it is the
    -- difference of two numbers of norm < 1.
    have h_unit : valuation (y ^ (i : ℕ) * μ i) = 1 := by
      simpa using valuation.map_one_sub_of_lt (h_lt i)
    have h_step : valuation (y ^ (j - i : ℕ) - 1) = 1 := NNReal.eq (hy _ (by grind))
    have h_factor : 1 - y ^ (i : ℕ) * μ i - (1 - y ^ (j : ℕ) * μ j) =
        y ^ (i : ℕ) * μ i * (y ^ (j - i : ℕ) - 1) := by
      rw [← h_eq, ← pow_sub_mul_pow y (show (i : ℕ) ≤ j from hij.le)]
      ring
    exact (valuation.map_sub_lt (h_lt i) (h_lt j)).ne
      (by rw [h_factor, map_mul, h_unit, h_step, mul_one])
  exact hp <| eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (Function.Injective.of_lt_imp_ne h_ne)
    (fun i ↦ isRoot_of_mem_roots (h_root i)) (by simp)

/-- Let `P` be fixed parameters and `D` data for them, which determine a CM field E = `D.E`. Let
`AbsGal D` = Gal(Ω/E) be its absolute Galois group, with Ω an algebraic closure of E. Let T be a
continuous function from this group to n × n matrices over ℚ̄_ℓ. Let δ_i be a sequence of elements
of the group with T(δ_i) = y^i A, and let y^j − 1 have norm one for 1 ≤ j ≤ 4n + 2. Then for some i,
‖det(1 − T(φ))‖ ≥ 1 for all φ near δ_i. -/
lemma exists_eventually_one_le_norm_eval_charpoly {P : Parameters} {D : Data P} {n : Type*}
    [Fintype n] [DecidableEq n] {T : AbsGal D → Matrix n n (PadicAlgCl ℓ)} (hT : Continuous T)
    (δ : ℕ → AbsGal D) {y : PadicAlgCl ℓ} {A : Matrix n n (PadicAlgCl ℓ)}
    (hTδ : ∀ i : ℕ, T (δ i) = y ^ i • A) (hy : ∀ j ∈ Set.Icc 1 (4 * card n + 2), ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ᶠ φ : AbsGal D in nhds (δ i), 1 ≤ ‖(T φ).charpoly.eval 1‖ := by
  -- Choose i with 1 ≢ y^i μ for the eigenvalues μ of A. The bound on det(1 − T(φ)) is open.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ μ ∈ A.charpoly.roots, 1 ≤ ‖1 - y ^ i * μ‖₊ :=
    exists_one_le_nnnorm_one_sub_pow_mul_root (charpoly_monic A).ne_zero fun j hj ↦
      hy j (by grind [charpoly_natDegree_eq_dim])
  have h_det : (1 - T (δ i)).det = (A.charpoly.roots.map fun μ ↦ 1 - y ^ i * μ).prod := by
    have h_aeval := det_aeval_neg_eq_prod_roots A (1 + y ^ i • X : (PadicAlgCl ℓ)[X])
    simpa [hTδ, sub_eq_add_neg] using h_aeval
  have h_one_le : 1 ≤ valuation (1 - T (δ i)).det := by
    rw [h_det, map_multiset_prod, Multiset.map_map]
    exact Multiset.one_le_prod_map hi
  -- The open unit ball is closed, so its complement pulls back to a neighbourhood of δ i.
  have h_closed : IsClosed ((fun φ : AbsGal D ↦ (1 - T φ).det) ⁻¹' Metric.ball 0 1) :=
    (isClosed_ball 0 1).preimage (by fun_prop)
  use i
  filter_upwards [h_closed.compl_mem_nhds (by simpa using NNReal.coe_mono h_one_le)] with φ hφ
  simpa [eval_charpoly] using hφ

/-- Let M be an n × n matrix over ℚ̄_ℓ and u a number of norm one. Call two numbers congruent if
their difference has norm less than one, that is, lies in the maximal ideal. If the i-th
coefficients of H and of char M are congruent, then so are those of u^n·H(u⁻¹X) and char (uM). -/
lemma norm_coeff_comp_sub_charpoly_smul_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (PadicAlgCl ℓ)} {H : (PadicAlgCl ℓ)[X]} {u : PadicAlgCl ℓ} (hu : ‖u‖ = 1)
    {i : ℕ} (h_lt : ‖(M.charpoly - H).coeff i‖ < 1) :
    ‖(C (u ^ card n) * H.comp (C u⁻¹ * X) - (u • M).charpoly).coeff i‖ < 1 := by
  have hu_ne : u ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq hu.symm)
  have h_smul : (u • M).charpoly.coeff i = u ^ card n * u⁻¹ ^ i * M.charpoly.coeff i := by
    rw [charpoly_smul_coeff]
    rcases le_or_gt i (card n) with hi | hi
    · rw [pow_sub₀ u hu_ne hi, inv_pow]
    · simp [coeff_eq_zero_of_natDegree_lt ((charpoly_natDegree_eq_dim M).trans_lt hi)]
  have h_coeff : (C (u ^ card n) * H.comp (C u⁻¹ * X) - (u • M).charpoly).coeff i =
      -(u ^ card n * u⁻¹ ^ i) * (M.charpoly - H).coeff i := by
    rw [coeff_sub, coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, h_smul]
    ring
  simpa only [h_coeff, norm_mul, norm_neg, norm_pow, norm_inv, hu, inv_one, one_pow, one_mul]

/-- If s⁻¹ is an arithmetic Frobenius at a place `A` of `Ω` over w ∤ ℓ, that is, s is a geometric
one, then χ(s) = ι(X₀⁻¹), where X₀ = `O.charW.frobValue r w` and ι = `ιℓ` is the fixed isomorphism
from ℂ to ℚ̄_ℓ. -/
lemma normalizingAvatar_eq_of_isFrob [PadicIso ℓ] {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    {s : AbsGal D} (hs_inv : IsFrob A w.q s⁻¹) :
    (normalizingAvatar O s).val = ιℓ (O.charW.frobValue r w)⁻¹ := by
  simpa using normalizingAvatar_eq_of_isFrob_inv (O := O) hA hℓ 1 (s := s) (by rwa [pow_one])

variable {P : Parameters} {D : Data P} {r n : Type} [Fintype n] [DecidableEq n] [PadicIso ℓ]
  [Fintype r] [DecidableEq r] [Nonempty n]

/-- Let `f` be a nonzero form on the definite space V of highest weight `(O.columnCount, O.detExp)`:
column numbers and a power of the determinant at each infinite place. Let `f` lie in the isotypic
space `x`, a space of forms with given Hecke eigenvalues at almost all places. Let
χ = `normalizingAvatar O` be the ℓ-adic character attached, via ιℓ, to the Hecke character of W.
Assume every g in Gal(Ω/E) has eigenvalue 1 on `normalisedRep O x.galRep`, the twist of `x.galRep`
by χ. Let w ∤ ℓ be a split place of norm q where `f` has Hecke polynomial S. Then each X₀q^i with
i < n − r is a root of S. Here X₀ = `O.charW.frobValue r w` is the inverse of χ at a geometric
Frobenius, read in ℂ. -/
lemma isRoot_hecke_chain {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    {w : FinPlace D.E} {hw : star w ≠ w} {S : ℂ[X]} {i : ℕ} (hℓ : ↑ℓ ∉ w.asIdeal)
    (hS : HasHeckePolyAt f.val w hw S) (hi : i < O.rankDiff) :
    S.IsRoot (O.charW.frobValue r w * w.q ^ i) := by
  -- A geometric Frobenius `s⁻¹` at `w` has eigenvalue one on the normalised representation, which
  -- makes `frobValue` a root of `S`; as `‖frobValue‖ ^ 2 = w.q ^ card r`, unitarity gives the whole
  -- chain (`Patching.isRoot_chain_of_norm`).
  have hA : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  obtain ⟨s, hs⟩ : ∃ s : AbsGal D, IsFrob (placeOver w) w.q s := hA.exists_isFrob (AbsGal D)
  have hs_inv : IsFrob (placeOver w) w.q s⁻¹⁻¹ := by rwa [inv_inv]
  -- Local-global compatibility: the Hecke polynomial kills geometric Frobenius.
  have h_compat : IsCompatibleAt f.val (card n) w x.galRep (placeOver w) :=
    (sphericalCompat_std w).isCompatibleAt f.property (x.isEigenform hf hf_ne)
      (x.attached_galRep hf hf_ne) hS.1 hA
  have h_kill : aeval (x.galRep s⁻¹).val (S.map ιℓ.toRingHom) = 0 :=
    (h_compat.polyKillsAt hS (s := s⁻¹) hs_inv).1 (hA.valuation_natCast_eq_one_iff.2 hℓ)
  have h_kill_twist : aeval (normalisedRep O x.galRep s⁻¹).val
      ((S.map ιℓ.toRingHom).comp ((normalizingAvatar O s⁻¹).val⁻¹ • X)) = 0 := by
    simpa [aeval_comp, Units.smul_def] using h_kill
  have h_root : S.IsRoot (O.charW.frobValue r w) := by
    have h_root_twist : ((S.map ιℓ.toRingHom).comp ((normalizingAvatar O s⁻¹).val⁻¹ • X)).IsRoot
      1 :=
      isRoot_of_isRoot_charpoly h_kill_twist (h_one s⁻¹)
    rw [normalizingAvatar_eq_of_isFrob O hA hℓ hs_inv] at h_root_twist
    exact .of_map (by simpa using h_root_twist) ιℓ.toRingHom.injective
  have h_norm : ‖O.charW.frobValue r w‖ ^ 2 * w.q ^ O.rankDiff = w.q ^ card n := by
    simp [AutChar.frobValue, sq, ← mul_pow, ← pow_add, O.rank_lt.le]
  obtain ⟨h_sph, t, h_poly, h_eig⟩ := hasHeckePolyAt_iff_localFormRep.1 hS
  exact Patching.isRoot_chain_of_norm isUnitary_localFormRep h_sph hf_ne h_poly h_eig h_root h_norm
    hi

/-- Let `O` be a descent pair, `f` a nonzero form on V in the space `x` of forms of weight
`(O.columnCount, O.detExp)` with given Hecke eigenvalues, and let every g in Gal(Ω/E), Ω an
algebraic closure of ℚ, have the eigenvalue 1 on the twist of `x.galRep` by the ℓ-adic character
χ = `normalizingAvatar O`. Let σ = `y.frob` be a geometric Frobenius at a split place w = `y.place`,
w ∤ ℓ, of norm q, where `f` has Hecke polynomial H, and ι = `ιℓ` the fixed isomorphism from ℂ to
ℚ̄_ℓ. Then ∏_{i<n−r}(X − q^i) divides H(ι⁻¹(χ(σ))⁻¹·X). -/
lemma prod_X_sub_C_dvd_comp_of_hasHeckePolyAt {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    (y : FrobeniusDatum D.E) {hw : star y.place ≠ y.place} {H : ℂ[X]} (hℓ : ↑ℓ ∉ y.place.asIdeal)
    (hH : HasHeckePolyAt f.val y.place hw H) :
    ∏ i ∈ Finset.range O.rankDiff, (X - C (y.place.q ^ i : ℂ)) ∣
      H.comp (C (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ * X) := by
  have h_chi : (normalizingAvatar O y.frob).val = ιℓ (O.charW.frobValue r y.place)⁻¹ :=
    normalizingAvatar_eq_of_isFrob O y.isPlaceOver hℓ y.isFrob_inv
  have h_inj : Function.Injective fun i : ℕ ↦ (y.place.q ^ i : ℂ) :=
    (pow_right_strictMono₀ (by simp)).injective
  rw [h_chi, RingEquiv.symm_apply_apply, inv_inv]
  refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C h_inj).set_pairwise _) fun i hi ↦ ?_
  have h_root : H.IsRoot (O.charW.frobValue r y.place * y.place.q ^ i) :=
    isRoot_hecke_chain hf hf_ne h_one hℓ hH (Finset.mem_range.1 hi)
  rw [dvd_iff_isRoot]
  simpa using h_root

/-- Let `O` be a descent pair, `f` a nonzero form on V in the space `x` of forms with given Hecke
eigenvalues, and u the twist of `x.galRep` by the ℓ-adic character χ = `normalizingAvatar O`. Assume
that all characteristic polynomials of u are integral and have the root 1. Write t = `O.rankDiff` (=
n − r), ι = `ιℓ` for the isomorphism from ℂ to ℚ̄_ℓ and c = `cyclotomicInv` for the inverse
cyclotomic character. The following holds for most geometric Frobenius elements φ = `y.frob`, at
places w = `y.place`: every nonempty open subset of Gal(Ω/E) has a nonempty open part in which it
holds for almost all w. If det (X − u(φ)) is congruent, coefficientwise modulo the maximal ideal, to
S · ∏_{i<t} (X − c(φ)^i) with ‖S(1)‖ ≥ 1, then the rescaled Hecke polynomial H_w(X₀X) of `x`,
X₀ = ι⁻¹(χ(φ))⁻¹, is the chain ∏_{i<t} (X − q_w^i) times a divisor of an ℓ-adically integral
polynomial e with e(1) = 1 (`HasRootChain`). -/
lemma eventually_exists_hasRootChain {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    (h_charpoly_int : ∀ (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.galRep g).val.charpoly.coeff i‖ ≤ 1) :
    ∀ᶠ y : FrobeniusDatum D.E in mostFrobenii D.E, ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖eval 1 S‖ →
      -- the characteristic polynomial at Frobenius is congruent to `S` times the chain
      (∀ i : ℕ,
        ‖(normalisedRep O x.galRep y.frob).val.charpoly.coeff i -
          (S * ∏ j ∈ Finset.range O.rankDiff,
            (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ j))).coeff i‖ < 1) →
      ∃ e : EllAdicIntegers[X],
        HasRootChain (x.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
          (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
        e.eval 1 = 1 := by
  -- The product of the X − q^i, with image B under ι, divides the rescaled Hecke polynomial, with
  -- a quotient T. As `x.galRep` is attached to the Hecke polynomials,
  -- χ^n · ιT · B ≡ char (χ · `x.galRep`) ≡ S · B, where χ is the value of `normalizingAvatar`, and
  -- `exists_integral_multiple_eval_one` applies.
  filter_upwards [(x.attached_galRep hf hf_ne).eventually_norm_coeff_le one_half_pos,
    tendsto_place_mostFrobenii.eventually (x.isEigenform hf hf_ne).2,
    tendsto_place_mostFrobenii.eventually (eventually_notMem_star_notMem ℓ ∅)]
    with y h_att h_eig ⟨_hw_star, _hw_not_mem, hℓ⟩ S hS h_cong
  obtain ⟨hw, h_hecke⟩ := h_eig y.prime_q
  obtain ⟨T, hT⟩ : ∏ i ∈ Finset.range O.rankDiff, (X - C (y.place.q ^ i : ℂ)) ∣
      (x.heckePolyAt y.place).comp (C (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ * X) :=
    prod_X_sub_C_dvd_comp_of_hasHeckePolyAt hf hf_ne h_one y hℓ h_hecke
  set B : (PadicAlgCl ℓ)[X] :=
    ∏ j ∈ Finset.range O.rankDiff, (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ j))
  let χ : PadicAlgCl ℓ := (normalizingAvatar O y.frob).val
  let H : (PadicAlgCl ℓ)[X] := (x.heckePolyAt y.place).map ιℓ.toRingHom
  -- The same factorisation after applying ι.
  have hB : (∏ i ∈ Finset.range O.rankDiff, (X - C (y.place.q ^ i : ℂ))).map ιℓ.toRingHom = B := by
    simp [B, cyclotomicInv_frob y hℓ, Polynomial.map_prod]
  have hT_map : T.map ιℓ.toRingHom * B = H.comp (C χ⁻¹ * X) := by
    rw [mul_comm, ← hB, ← Polynomial.map_mul, ← hT, Polynomial.map_comp]
    simp [H, χ]
  have hχ : ‖χ‖ = 1 := norm_eq_one_of_continuous (AlgHeckeChar.continuous_avatar _) _
  have h_twist : (normalisedRep O x.galRep y.frob).val = χ • (x.galRep y.frob).val := by
    simp [χ, Units.smul_def]
  have h_near (i : ℕ) : ‖(C (χ ^ card n) * T.map ιℓ.toRingHom * B -
      (normalisedRep O x.galRep y.frob).val.charpoly).coeff i‖ < 1 := by
    have h_half : ‖((x.galRep y.frob).val.charpoly - H).coeff i‖ ≤ 1 / 2 := h_att y.frob rfl i
    rw [mul_assoc, hT_map, h_twist]
    exact norm_coeff_comp_sub_charpoly_smul_lt_one hχ (h_half.trans_lt one_half_lt_one)
  obtain ⟨e, h_dvd, he_one⟩ : ∃ e : (intQpBar ℓ)[X],
      C (χ ^ card n) * T.map ιℓ.toRingHom ∣ e.map (intQpBar ℓ).subtype ∧ e.eval 1 = 1 :=
    exists_integral_multiple_eval_one (monic_prod_X_sub_C _ _) (h_charpoly_int y.frob) h_near
      h_cong hS
  -- Carry the divisibility back to ℂ along the inverse of ι.
  have h_back : T ∣ (e.map (intQpBar ℓ).subtype).map ιℓ.symm.toRingHom := by
    simpa [Polynomial.map_map] using
      Polynomial.map_dvd ιℓ.symm.toRingHom (dvd_of_mul_left_dvd h_dvd)
  rw [Polynomial.map_map] at h_back
  -- `EllAdicIntegers` is `intQpBar ℓ`, mapped to ℂ through the inverse of ι, by definition.
  exact ⟨e, ⟨T, hT, h_back⟩, he_one⟩

end HeckeString

/-!
## Hecke-stable subspaces of forms: orthogonal complements, eigenforms

Hecke-stable subspaces Z of the space `New.DescentPair.FormV` of forms on the definite space V of a
descent pair (`New.DescentPair`); `New.DescentPair.heckePolyOnForms` is the Hecke polynomial at a
split place as an operator.
-/

section HeckeStableSubspaces

open Patching LevelPlaces.LevelForm Submodule

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z` a subspace
of `O.FormV`, the forms of the level and weight of `O` on its definite space, with their inner
product. For a split place w the operator `O.heckePolyOnForms` is the Hecke polynomial
∑ᵢ (−X)^i q^(i(i−1)/2) T_{w,i}, evaluated at the complex number `X`. If `Z` is stable under these
operators for all X at all split w off the places of `O` and their conjugates, then so is its
orthogonal complement. -/
lemma orthogonal_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Zᗮ ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule := by
  -- The adjoint of a Hecke operator at `w` is a Hecke operator at `star w`, and it preserves `Z`.
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine fun y hy ↦ (mem_orthogonal Z _).2 fun z hz ↦ ?_
  have hS' : star w ∉ O.places.conjClosure := by simpa [Set.conjClosure, and_comm] using hS
  have h_adj : inner ℂ (O.heckePolyOnForms hw hS X y) z =
      inner ℂ y (O.heckePolyOnForms (star_injective.ne hw) hS' (star X) z) :=
    innerAt_heckePolyOnForms (.refl ℂ) y z hw hS hS' X
  rw [inner_eq_zero_symm, h_adj, inner_eq_zero_symm]
  exact (mem_orthogonal Z y).1 hy _ (hZ_stable (star w) (star_injective.ne hw) hS' (star X) hz)

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z`, `N`
subspaces of `O.FormV`, the forms of the level and weight of `O` on its definite space
V = `stdSpace D.E n`. Let `Z` be stable under the Hecke polynomial operators `O.heckePolyOnForms`,
evaluated at any complex X, at all split places off the places of `O` and their conjugates. If every
form of `Z` that, viewed as a smooth form on V, is nonzero and lies in an isotypic space lies in
`N`, then `Z ≤ N`. -/
lemma le_of_isotypic_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z N : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (h_iso : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), ∀ v : O.FormV, v ∈ Z →
      v.toSmoothForm ∈ x.val ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := by
  classical
  -- View the forms as smooth forms. The image `Z'` of `Z` is spherical off the chosen places `S`
  -- and stable under the Hecke operators off `S` and its conjugate, so it is spanned by eigenforms;
  -- these lie in `N`.
  let S : Finset (FinPlace D.E) := Finset.univ.image O.placeAt
  have hS : (S : Set (FinPlace D.E)) = O.places := by simp [S]
  let Z' : Submodule ℂ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) := Z.map toSmoothForm
  let τ : Representation ℂ _ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
    (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
  have h_sph : Z' ≤ levelSpace τ (stdLevel D.E n ⊓ Gf.trivialOn n S) := by
    -- An integral point `g` that is trivial at `S` lies in the level, so it fixes every form.
    rintro _ ⟨y, -, rfl⟩
    refine mem_levelSpace.2 fun ⟨g, hg⟩ ↦ ?_
    have h_level : g ∈ levelOf O.placeAt ⊥ := inf_trivialOn_le_levelOf (by rwa [hS] at hg)
    have h_fix : τ g (toSmoothForm y) = toSmoothForm y :=
      Subtype.ext (congrArg Subtype.val (y.algFormRep_eq_self_of_mem h_level))
    simpa using h_fix
  have h_stable (w : FinPlace D.E) (hw : star w ≠ w) (h_out : w ∉ S) (h_out' : star w ∉ S)
      (i : ℕ) : ∀ f ∈ Z', heckeSplit τ (w := w) hw i f ∈ Z' := by
    rintro _ ⟨y, hy, rfl⟩
    have h_off : w ∉ O.places.conjClosure := by simp [← hS, h_out, h_out']
    have h_poly (X : ℂ) : heckePolyOp τ hw X (toSmoothForm y) ∈ Z' :=
      ⟨O.heckePolyOnForms hw h_off X y, hZ_stable w hw h_off X hy, rfl⟩
    -- The operators sending `toSmoothForm y` into `Z'` form a subspace with all the Hecke
    -- polynomial operators in it, hence with every `heckeSplit` in it.
    exact heckeSplit_mem_of_heckePolyOp (Z'.comap (.applyₗ (toSmoothForm y))) h_poly i
  rw [← map_le_map_iff_of_injective (f := toSmoothForm) Subtype.val_injective]
  refine (le_span_isSphericalOff Z' h_sph h_stable).trans (span_le.2 ?_)
  rintro _ ⟨⟨v, hv, rfl⟩, Q, h_eig⟩
  obtain ⟨x, hx⟩ := exists_isotypic_of_isSphericalOff h_eig
  exact ⟨v, h_iso x v hv hx, rfl⟩

end HeckeStableSubspaces

end New.Selmer

end GrhPort6
