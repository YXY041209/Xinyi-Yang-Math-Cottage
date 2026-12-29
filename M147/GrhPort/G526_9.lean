module

public import GrhPort.G469_8
public import GrhPort.G523_3
public import GrhPort.G498_9
public import GrhPort.G010_9
public import GrhPort.G395_9
public import Lib.Base
public import Lib.General.Groups.BesselGroups
public import Lib.Adelic.Adeles.LocalFactors
public import GrhPort.G332_7
public import Lib.Weil.Unramified.HeckeGL
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.Unramified.SplitHecke

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.Unfolding.Climbing
section GrhPort0

/-!
# Residue lifts, lattice charts and common flag vectors: which filling terms contribute

This file sorts the terms of the second moment of the filling theorem and shows which of them
contribute. Common vectors of two flags are moved up the flags by elementary linear algebra.

## Main definitions and results

* `New.Filling.mem_congruenceGL_iff_isIntMatrix_scaleAt`: for an integral idele `p` that is a unit
  at one of each pair of conjugate places, a unitary `k` is integral with row `o` congruent to that
  of `1` modulo `p` iff `k - 1` stays integral after dividing row `o` by `p` and column `o` by `p̄`.
* `New.Filling.inclHFin_mem_latticeStabilizer_iff`: `S.inclHFin k` is integral iff `k` is integral
  and its row `k₀` is congruent to that of `1` modulo `S.piN`.
* `New.Filling.MeetsAt`, `New.Filling.fixer`, `New.Filling.IsOpenElement`,
  `New.Filling.InScalarCoset`: the meeting places, and the subsets of the finite group.
* `New.Filling.amplitudeSum_eq_zero_of_not_charsAgree`: a stable set of terms none of which agrees
  contributes `0`.
* `New.Filling.mul_star_eq_and_pairOccursAt_of_le`,
  `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt`: when the characters agree, the leading
  coefficients of a common vector of two flags have equal norms and recur at all higher indices over
  `E`; modulo a place above `M` where the flags meet, some pair not both zero occurs at the top
  index.
* `New.Filling.CharsAgree.exists_hasCellRank`: a term with agreeing characters and discriminant `0`
  has a cell rank.

Notions from other files:
* `S : New.Filling E 𝔰`: the filling data over the CM field `E`; `S.chosenPlaces i` is a set of
  places of `E` of norm the prime `S.levelPrime i` (`i = 0, 1`). The places above `M` are these and
  their conjugates, indexed by pairs `(w, false)` and `(w, true)`.
* `S.latticeStabilizer`, `S.reduction`, `S.ResidueGL`: the integral elements of the finite adelic
  unitary group, and their reduction to the product of the general linear groups over the residue
  fields `ResField w` at the chosen places.
* `New.frameImage γ`: the columns of `γ` at the indices of the frame `f = (e₁, …, e_ϱ, z)`; so
  `frameImage 1` is the frame itself.
* `S.CharsAgree γ`, for rational `γ`: the character `S.unipotentChar` takes equal values on rational
  `u`, `u'` in `besselU` with `u γ = γ u'`. `S.Agrees s` is the analogue for `s` in `S.ResidueGL`.
* `besselH`, `besselU`, `besselS`: the unitary group of `X₀`, the unipotent group of the frame, and
  the Bessel subgroup that they generate.
* `Ô E`, `𝔸f E`: the integral finite adeles and the finite adeles of `E`.

## Relation to the literature

Take a rational element under which the unipotent character of the Poincaré series agrees with its
conjugate. For such an element, a vector shared by the standard frame and its image forces a
norm-one pair to occur. Take an integral adelic element k whose reduction modulo M agrees, and two
integral vectors orthogonal, in the standard form, to all vectors of f and kf but the last of each
(f is the frame). If the determinant δ of their products with these two last vectors is a finite
idele, the norm of the product of the primes over M where the span of f meets that of kf is at most
the index of δÔ in Ô (`New.Filling.meetNorm_le_genIndex_det`). This sorts the terms of the unfolded
second moment. Related work: Friedberg, Poincaré series for GL(n), 1987; Y. Liu, Relative trace
formulae toward Bessel and Fourier–Jacobi periods, 2014; Furusawa–Shalika, Central critical values
of degree four L-functions for GSp(4), Mem. AMS 782, 2003.
-/

noncomputable section

/-! ## Residues, meeting places, fixed vectors and open elements -/

namespace New.Filling

open Function Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- An entry of the reduction of an integral element modulo a chosen place `w` depends only on the
same entry of its matrix. -/
lemma reduction_apply_congr {k : S.latticeStabilizer} (l : S.latticeStabilizer) (i : Fin 2)
    (w : S.chosenPlaces i) {a b : 𝔰.BesselIndex}
    (h_entry : (k : S.GFin).val a b = (l : S.GFin).val a b) :
    S.reduction k i w a b = S.reduction l i w a b :=
  congrArg (New.reduceAt (w : FinPlace E)) (Subtype.ext h_entry)

/-- The chosen places `p` are the places of `E` in `S.chosenPlaces i`, of norm the prime
`S.levelPrime i` (`i = 0, 1`); `New.reduceAt p` is reduction of integral finite adeles modulo `p`.
Given residues `t p` and `t' p` at each chosen place `p`, some integral finite adele `y` reduces to
`t p` at every `p`, while its conjugate `star y` reduces to `t' p` there. -/
lemma exists_reduceAt_eq_and_reduceAt_star_eq
    (t t' : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField (p.snd : FinPlace E)) :
    ∃ y : Ô E, ∀ p : Σ i : Fin 2, S.chosenPlaces i,
      New.reduceAt (p.snd : FinPlace E) y = t p ∧
      New.reduceAt (p.snd : FinPlace E) (star y) = t' p := by
  classical
  -- Take `a` with residues `t` and `b` with residues `t'`, both with conjugates that vanish at all
  -- chosen places. Then `y = a + star b`.
  suffices h_star_zero :
      ∀ u : ∀ p : Σ i : Fin 2, S.chosenPlaces i, ResField (p.snd : FinPlace E),
      ∃ a : Ô E, ∀ p : Σ i : Fin 2, S.chosenPlaces i,
        New.reduceAt (p.snd : FinPlace E) a = u p ∧
        New.reduceAt (p.snd : FinPlace E) (star a) = 0 by
    obtain ⟨a, ha⟩ := h_star_zero t
    obtain ⟨b, hb⟩ := h_star_zero t'
    exact ⟨a + star b, fun p ↦ by simp [ha p, hb p]⟩
  intro u
  -- Lift each `u p` to an integer of `E`, cut it off by the idempotent of `p`, and add up.
  let lift (p : Σ i : Fin 2, S.chosenPlaces i) : NumberField.RingOfIntegers E :=
    surjInv (algebraMap_ResField_surjective _) (u p)
  let e (p : Σ i : Fin 2, S.chosenPlaces i) : Ô E := ⟨idem {(p.snd : FinPlace E)}, idem_mem_Ô _⟩
  -- The chosen places are distinct, and no conjugate of one is chosen: one term survives.
  have h_idem (p q : Σ i : Fin 2, S.chosenPlaces i) :
      New.reduceAt (p.snd : FinPlace E) (e q) = if p = q then 1 else 0 := by
    simp [e, S.chosenPlaces_injective.eq_iff]
  have h_star_idem (p q : Σ i : Fin 2, S.chosenPlaces i) :
      New.reduceAt (p.snd : FinPlace E) (star (e q)) = 0 := by
    have h_star : star (e q) = ⟨idem (star ⁻¹' {(q.snd : FinPlace E)}), idem_mem_Ô _⟩ :=
      Subtype.ext (star_idem _)
    have h_ne : star (p.snd : FinPlace E) ≠ q.snd :=
      (ne_of_mem_of_not_mem q.snd.property (S.star_notMem_chosenPlaces p.snd.property)).symm
    simp [h_star, h_ne]
  refine ⟨∑ q : Σ i : Fin 2, S.chosenPlaces i, lift q • e q, fun p ↦ ⟨?_, ?_⟩⟩
  · simp [lift, Algebra.smul_def, h_idem, surjInv_eq]
  · simp [Algebra.smul_def, h_star_idem]

/-- Residues may be prescribed at all the places above `M`, the product of the two level primes, at
once. Such a place is a pair `x` of a chosen place `w` and a Boolean; `S.reduceAboveM x y` is the
residue at `w` of `y` if the Boolean is false and of its conjugate `star y` if it is true. For any
family `t` of residues there is an integral finite adele `y` with these reductions. -/
lemma exists_reduceAboveM_eq
    (t : ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, ResField (x.1.snd : FinPlace E)) :
    ∃ y : Ô E, ∀ x : (Σ i : Fin 2, S.chosenPlaces i) × Bool, S.reduceAboveM x y = t x := by
  obtain ⟨y, hy⟩ :=
    exists_reduceAt_eq_and_reduceAt_star_eq (fun p ↦ t (p, false)) fun p ↦ t (p, true)
  refine ⟨y, ?_⟩
  rintro ⟨p, _ | _⟩
  · rw [reduceAboveM_false, (hy p).1]
  · rw [reduceAboveM_true, RingHom.comp_apply, starRingEnd_apply, (hy p).2]

/-- The action of `s` on the lattice modulo the place `p` of `E` above `M`: by its component at the
chosen place `w`, or by the inverse adjoint if `p` is the conjugate of `w`. -/
def actionAt (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (p.1.snd : FinPlace E)) :=
  (S.idOrInvAdjoint p.2 (s p.1.fst p.1.snd)).val

/-- A nonzero vector of the span of the frame modulo the chosen place `w` (first component `false`)
or modulo its conjugate (`true`), given by its coordinates in the frame. -/
abbrev FrameVector {i : Fin 2} (w : S.chosenPlaces i) : Type :=
  Bool × {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}

/-- For `d = (ε, v)`, the subgroup of the `s` that fix the vector of the span of the frame with
coordinates `v`; the columns of `inclMatrix _ 𝔰.besselFrame` are the frame vectors. If `ε` is false,
`s` acts modulo `w` by its component at `w`; if `ε` is true, it acts modulo the conjugate of `w` by
the inverse adjoint of that component (`S.idOrInvAdjoint ε` makes this choice). See
`mem_vectorFixer`, `mem_vectorFixer_false` and `mem_vectorFixer_true`. -/
def vectorFixer {i : Fin 2} (w : S.chosenPlaces i) (d : S.FrameVector w) : Subgroup S.ResidueGL :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField (w : FinPlace E)))
      (inclMatrix (ResField (w : FinPlace E)) 𝔰.besselFrame *ᵥ d.2.val)).comap
    (MonoidHom.mk' (fun s : S.ResidueGL ↦ S.idOrInvAdjoint d.1 (s i w)) (by simp))

/-- For `d = (ε, v)`, an element `s` lies in `vectorFixer w d` iff its action modulo the place
`(w, ε)` fixes the combination of the frame vectors with coordinates `v`. -/
lemma mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w d ↔
      S.actionAt s (⟨i, w⟩, d.1) *ᵥ frameImage 1 *ᵥ d.2.val = frameImage 1 *ᵥ d.2.val :=
  .rfl

/-- To fix a vector modulo the chosen place `w` is to fix it by the component at `w`. -/
lemma mem_vectorFixer_false {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (false, v) ↔
      (s i w).val *ᵥ frameImage 1 *ᵥ v.val = frameImage 1 *ᵥ v.val :=
  .rfl

/-- To fix a vector modulo the conjugate of `w` is to fix, by the inverse transpose of the component
at `w`, the linear form that the vector defines through the Gram matrix of the lattice basis. -/
lemma mem_vectorFixer_true {i : Fin 2} {w : S.chosenPlaces i}
    {v : {v : Fin (𝔰.ϱ + 1) → ResField (w : FinPlace E) // v ≠ 0}} {s : S.ResidueGL} :
    s ∈ S.vectorFixer w (true, v) ↔
      invTransposeGL (s i w) •
          (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val =
        (S.latticeMiddle (ResField (w : FinPlace E))).splitGram *ᵥ frameImage 1 *ᵥ v.val := by
  let : StarRing (ResField (w : FinPlace E)) := starRingOfComm
  let J : GL 𝔰.BesselIndex (ResField (w : FinPlace E)) :=
    (Floors.IsHermitianUnit.isUnit (J := (S.latticeMiddle
      (ResField (w : FinPlace E))).splitGram)).unit
  set x : 𝔰.BesselIndex → ResField (w : FinPlace E) := frameImage 1 *ᵥ v.val
  -- The inverse adjoint is the conjugate of the inverse transpose by `J⁻¹`.
  change (J⁻¹ * invTransposeGL (s i w) * J⁻¹⁻¹) • x = x ↔ invTransposeGL (s i w) • J • x = J • x
  rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff]

/-- The matrix `g` applied to the combination of the frame vectors with coordinates `x` is the
combination of their images with the same coordinates. -/
lemma mulVec_frameImage_one_mulVec {R : Type*} [CommRing R]
    (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (x : Fin (𝔰.ϱ + 1) → R) :
    g *ᵥ frameImage 1 *ᵥ x = frameImage g *ᵥ x := by
  rw [mulVec_mulVec]
  exact congrArg (fun N ↦ N *ᵥ x) (mul_inclMatrix g 𝔰.besselFrame)

/-- Let `besselH` be the fixer of all basis vectors outside `𝔰.κ`, a copy of the unitary group of
X₀. Its reduction to the residue fields, `S.reducedImage besselH`, fixes every nonzero vector `d` of
the span of the frame f = (e₁,…,e_ϱ,z), taken modulo a chosen place `w` or modulo its conjugate.
That is, `S.reducedImage besselH` lies in `S.vectorFixer w d`. -/
lemma reducedImage_besselH_le_vectorFixer {i : Fin 2} (w : S.chosenPlaces i)
    (d : S.FrameVector w) : S.reducedImage besselH ≤ S.vectorFixer w d := by
  rintro _ ⟨k, hk, rfl⟩
  -- The columns of `k` at the frame are those of `1`, and this passes to the residue field.
  have h_frame (a : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)) :
      (k : S.GFin).val a (𝔰.besselFrame b) = if a = 𝔰.besselFrame b then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun₂ (frameImage_mul_of_mem_agreeWithOneOn hk 1) a b
  have h_action : frameImage (S.actionAt (S.reduction k) (⟨i, w⟩, d.1)) = frameImage 1 := by
    rw [actionAt, ← intGL_map_reduceAboveM]
    ext a b
    by_cases h_eq : a = 𝔰.besselFrame b <;> simp [intGL.map_apply, h_frame, h_eq, Matrix.one_apply,
      ← Submonoid.one_def, ← ZeroMemClass.zero_def]
  rw [mem_vectorFixer, mulVec_frameImage_one_mulVec, h_action]

/-- The element `s` meets at the place `p` of `E` above `M`: modulo `p`, the span of the frame and
its image under `s` share a nonzero vector. -/
def MeetsAt (s : S.ResidueGL) (p : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → ResField (p.1.snd : FinPlace E),
    x ≠ 0 ∧ frameImage 1 *ᵥ x = frameImage (S.actionAt s p) *ᵥ y

open Classical in
/-- The absolute norm of the product of the places at which `s` meets; a place above
`S.levelPrime i` has norm `S.levelPrime i`. -/
def meetNorm (s : S.ResidueGL) : ℕ :=
  ∏ p : (Σ i : Fin 2, S.chosenPlaces i) × Bool with S.MeetsAt s p, S.levelPrime p.1.fst

/-- An element that fixes a nonzero vector of the span of the frame modulo a place meets there. -/
lemma meetsAt_of_mem_vectorFixer {i : Fin 2} {w : S.chosenPlaces i} {d : S.FrameVector w}
    {s : S.ResidueGL} (hs : s ∈ S.vectorFixer w d) : S.MeetsAt s (⟨i, w⟩, d.1) := by
  rw [mem_vectorFixer, mulVec_frameImage_one_mulVec] at hs
  exact ⟨d.2.val, d.2.val, d.2.property, hs.symm⟩

open scoped Classical in
/-- If `s` meets at every place of a set `A` of places above `M`, the product of their norms is at
most `meetNorm s`, the product of the norms of all the places at which `s` meets. -/
lemma prod_le_meetNorm {s : S.ResidueGL} {A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool)}
    (hA : ∀ p ∈ A, S.MeetsAt s p) : ∏ p ∈ A, S.levelPrime p.1.fst ≤ S.meetNorm s :=
  prod_le_prod_of_subset_of_one_le (fun p hp ↦ mem_filter.2 ⟨mem_univ p, hA p hp⟩)
    fun p _ _ ↦ (S.levelPrime_prime_and_ne p.1.fst).1.one_le

/-- The norm of the product of the places above `M` at which `s` meets is at least `1`. -/
lemma one_le_meetNorm (s : S.ResidueGL) : 1 ≤ S.meetNorm s := by
  simpa using prod_le_meetNorm (s := s) (A := ∅) (by simp)

/-- The subgroup of the elements that fix the given vector modulo `w` or its conjugate, for every
`w` in a set of chosen places above the first level prime. The vectors at other places are
ignored. -/
def fixer (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : Subgroup S.ResidueGL :=
  ⨅ w ∈ places, S.vectorFixer w (vectors w)

/-- An element lies in `fixer places vectors` iff it fixes `vectors w` for every `w` in
`places`. -/
lemma mem_fixer {places : Finset (S.chosenPlaces 0)}
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer places vectors ↔ ∀ w ∈ places, s ∈ S.vectorFixer w (vectors w) := by
  simp [fixer, Subgroup.mem_iInf]

/-- The group that fixes given vectors of the span of the frame modulo some places contains the
reduction of `besselH`, the unitary group of `X₀`. -/
theorem reducedImage_besselH_le_fixer (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    S.reducedImage besselH ≤ S.fixer places vectors :=
  fun _ hs ↦ mem_fixer.2 fun w _ ↦ reducedImage_besselH_le_vectorFixer w (vectors w) hs

open scoped Classical in
/-- For `w` not in `places`, `s` lies in `S.fixer` for `insert w places` and `update vectors w d`
iff `s` lies in `S.fixer places vectors` and in `S.vectorFixer w d`, the subgroup fixing the vector
`d` at `w`. -/
lemma mem_fixer_insert {places : Finset (S.chosenPlaces 0)} {w : S.chosenPlaces 0} (hw : w ∉ places)
    {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {d : S.FrameVector w} {s : S.ResidueGL} :
    s ∈ S.fixer (insert w places) (update vectors w d) ↔
      s ∈ S.fixer places vectors ∧ s ∈ S.vectorFixer w d := by
  rw [mem_fixer, mem_fixer, forall_mem_insert, update_self, and_comm]
  exact and_congr_left' (forall₂_congr fun v hv ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hv hw)])

/-- The element `s` is open: at some chosen place `w` above the first level prime, the leading
principal minors of order less than `𝔰.n = ϱ + 1` of the matrix `(h(f_j, s f_l))` are all nonzero.
Here `f` is the frame, which has `𝔰.n` vectors, `h` is the form in the lattice basis modulo `w`
(its middle block is `S.latticeMiddle`), and `frameGram` is this matrix of products. -/
def IsOpenElement (s : S.ResidueGL) : Prop :=
  ∃ w : S.chosenPlaces 0, ∀ l : Fin 𝔰.n,
    leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram (s 0 w).val) l.castSucc ≠
      0

/-- The element `s` is `ζ` times an element of the reduction of the Bessel subgroup, the integral
adele `ζ` acting through its residues at the chosen places. -/
def InScalarCoset (ζ : Ô E) (s : S.ResidueGL) : Prop :=
  ∃ t ∈ S.reducedImage besselS, ∀ (i : Fin 2) (w : S.chosenPlaces i),
    (s i w).val = New.reduceAt (w : FinPlace E) ζ • (t i w).val

end New.Filling

/-!
## The group U(X₀) in the lattice basis: integrality, reduction, class sums

The unitary group `New.Gf E 𝔰.κ` of the standard form on `X₀`, with basis indexed by `𝔰.κ`, over
the finite adeles embeds, by `New.Filling.inclHFin`, in the larger unitary group of the filling data
`S` (`New.Filling`). The larger group is written in the basis of a lattice that involves the idele
`S.piN` of norm `S.N` at the index `𝔰.k₀`.

`New.IsIntMatrix` says that a matrix has entries in a subring; `scaleAt p k₀` is the diagonal
matrix with `p` at `k₀` and `1` elsewhere; `congruenceGL M e` is the group of integral invertible
matrices whose rows `e i` are congruent to those of `1` modulo `M`.
-/

namespace New.Filling

open NumberField Matrix Valued
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The matrix `l` with row `o` multiplied by `a` is integral iff that row times `a` and the other
rows of `l` are integral. -/
lemma isIntMatrix_scaleAt_mul_iff {κ m R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {O : Subring R} {a : R} {o : κ} {l : Matrix κ m R} :
    IsIntMatrix O (scaleAt a o * l) ↔ (∀ j : m, a * l o j ∈ O) ∧ ∀ i ≠ o, ∀ j : m, l i j ∈ O := by
  simp only [IsIntMatrix, diagonal_mul]
  grind

/-- Let `S.piN` be the integral idele of the filling data `S`, and let `l` be a matrix over the
finite adeles with rows indexed by `𝔰.κ`; a matrix is integral (`IsIntMatrix (Ô E)`) if its entries
are integral finite adeles. The columns of `middleInclusionMatrix 𝔰 S.piN` are the orthonormal basis
vectors of `X₀` in the lattice basis of `X₀ ⊕ ⟨z⟩`. Its product with `l` is integral iff `l` is
integral and every entry of row `k₀` of `l` is `S.piN` times an integral adele. -/
lemma isIntMatrix_middleInclusionMatrix_mul_iff {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)} :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) l ∧ ∀ j : m, l 𝔰.k₀ j ∈ Ô E ∙ S.piN.val := by
  -- The product has the rows of `l` outside `k₀`, row `k₀` times `star piN`, and row `k₀` times
  -- `-piN⁻¹`. As `piN` and `star piN` are integral, the last row decides for row `k₀`.
  have h_rows : IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) ↔
      IsIntMatrix (Ô E) (scaleAt (star S.piN.val) 𝔰.k₀ * l) ∧
        ∀ j : m, S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := by
    simp [middleInclusionMatrix, IsIntMatrix, Matrix.mul_apply]
  rw [h_rows, isIntMatrix_scaleAt_mul_iff]
  constructor
  · rintro ⟨⟨-, h_other⟩, h_div⟩
    have h_row (j : m) : l 𝔰.k₀ j ∈ Ô E := by
      simpa using mul_mem S.piN_mem (h_div j)
    have h_int : IsIntMatrix (Ô E) l := by
      intro i j
      obtain rfl | hi := eq_or_ne i 𝔰.k₀
      · exact h_row j
      · exact h_other i hi j
    exact ⟨h_int, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  · rintro ⟨h_int, h_span⟩
    have h_star (j : m) : star S.piN.val * l 𝔰.k₀ j ∈ Ô E :=
      mul_mem (star_mem_Ô S.piN_mem) (h_int 𝔰.k₀ j)
    have h_div (j : m) : S.piN⁻¹.val * l 𝔰.k₀ j ∈ Ô E := mem_span_unit_iff.1 (h_span j)
    exact ⟨⟨h_star, fun i _ j ↦ h_int i j⟩, h_div⟩

/-- If `l` stays integral after dividing its row `k₀` by `S.piN`, then the product of
`middleInclusionMatrix 𝔰 S.piN` with `l` is integral. -/
lemma isIntMatrix_middleInclusionMatrix_mul_of_scaleAt {m : Type*} {l : Matrix 𝔰.κ m (𝔸f E)}
    (hl : IsIntMatrix (Ô E) (scaleAt S.piN⁻¹.val 𝔰.k₀ * l)) :
    IsIntMatrix (Ô E) (middleInclusionMatrix 𝔰 S.piN * l) := by
  obtain ⟨h_div, h_other⟩ := isIntMatrix_scaleAt_mul_iff.1 hl
  refine S.isIntMatrix_middleInclusionMatrix_mul_iff.2
    ⟨fun i j ↦ ?_, fun j ↦ mem_span_unit_iff.2 (h_div j)⟩
  obtain rfl | hi := eq_or_ne i 𝔰.k₀
  · simpa using mul_mem S.piN_mem (h_div j)
  · exact h_other i hi j

/-- The blocks follow `𝔰.BesselIndex = Fin ϱ ⊕ (𝔰.κ ⊕ Unit) ⊕ Fin ϱ`. The image of `k` in the large
unitary group, in the lattice basis, differs from `1` only in the block with rows `𝔰.κ ⊕ Unit` and
columns `𝔰.κ`. There the difference is `middleInclusionMatrix * ((k - 1) * D)` with `D` the diagonal
matrix `scaleAt (star piN⁻¹) k₀`. -/
lemma inclHFin_sub_one_eq {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    (S.inclHFin k).val.val - 1 = fromBlocks 0 0 0 (fromBlocks (fromCols
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) 0)
      0 0 0) := by
  -- `S.inclHFin k` is the conjugate, by the lattice basis `B`, of `k` acting on the block `𝔰.κ`.
  let B : GL 𝔰.BesselIndex (𝔸f E) := besselLatticeBasis 𝔰 S.piN
  have h_block : (toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1 =
      fromBlocks 0 0 0 (fromBlocks (fromBlocks (k.val.val - 1) 0 0 0) 0 0 0) := by
    simp [toBesselH, ← Matrix.ext_iff, Matrix.one_apply]
  have h_conj : (S.inclHFin k).val.val - 1 =
      B⁻¹.val * ((toBesselH 𝔰 (S.N : 𝔸f E) k).val.val - 1) * B.val := by
    simp [inclHFin, toLatticeBasis, B, mul_sub, sub_mul]
  rw [h_conj, h_block]
  simp [B, besselLatticeBasis, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.mul_assoc]

/-- A property that holds for `0` holds for all entries of `S.inclHFin k - 1` iff it holds for all
entries of `middleInclusionMatrix * ((k - 1) * D)`, with `D` the diagonal matrix
`scaleAt (star piN⁻¹) k₀`. -/
lemma forall_inclHFin_sub_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} (P : 𝔸f E → Prop) (hP : P 0) :
    (∀ a b : 𝔰.BesselIndex, P (((S.inclHFin k).val.val - 1) a b)) ↔
      ∀ (a : 𝔰.κ ⊕ Unit) (b : 𝔰.κ),
        P ((middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀) :
          Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E)) a b) := by
  rw [inclHFin_sub_one_eq]
  simp [hP]

/-- Let the idele `p` be a unit at `w` or at the conjugate of `w`, for each place `w` (`v` is the
valuation). If the finite adelic unitary matrix `k` is integral with row `o` congruent to that of
`1` modulo `p`, then `k - 1` stays integral after dividing row `o` by `p` and column `o` by
`p̄`. -/
lemma isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ)
    (hp : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ}
    (hk : k.val ∈ congruenceGL (Ô E ∙ p.val) fun () ↦ o) :
    IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  -- Row `o` of `M = k - 1` is divisible by `p`. The same holds for `k⁻¹ = kᴴ`, so column `o` of
  -- `M` is divisible by `star p`. All entries of `M` are integral.
  set M : Matrix κ κ (𝔸f E) := k.val.val - 1 with hM
  obtain ⟨-, hk_inv_row⟩ := inv_mem hk
  obtain ⟨hk_int, hk_row⟩ := hk
  have h_int : IsIntMatrix (Ô E) M := hk_int.isIntMatrix.sub .one
  have h_row (j : κ) : p⁻¹.val * M o j ∈ Ô E := mem_span_unit_iff.1 (hk_row () j)
  have h_col (i : κ) : M i o * star p⁻¹.val ∈ Ô E := by
    have h_inv : p⁻¹.val * Mᴴ o i ∈ Ô E := by
      rw [hM, conjTranspose_sub, conjTranspose_one, ← U.inv_val_eq_conjTranspose]
      exact mem_span_unit_iff.1 (hk_inv_row () i)
    simpa [star_mul] using star_mem_Ô h_inv
  -- The entry `(o, o)` is divided twice, but at each place one of the two divisors is a unit.
  have h_corner : p⁻¹.val * (M o o * star p⁻¹.val) ∈ Ô E := mem_Ô.2 fun w ↦ by
    obtain h_unit | h_unit := hp w
    · simpa [idele_inv_apply_and_ne_zero, h_unit] using mem_Ô.1 (h_col o) w
    · simpa [idele_inv_apply_and_ne_zero, h_unit] using mem_Ô.1 (h_row o) w
  refine isIntMatrix_scaleAt_mul_iff.2 ⟨fun j ↦ ?_, fun i _ j ↦ ?_⟩
  · by_cases hj : j = o <;> simp [hj, h_corner, h_row]
  · by_cases hj : j = o <;> simp [hj, h_col, h_int i j]

/-- The diagonal matrix with `a ∈ O` at `o` and `1` elsewhere has entries in the subring `O`. -/
lemma isIntMatrix_scaleAt {A κ : Type*} [CommRing A] [DecidableEq κ] {O : Subring A} {a : A}
    (ha : a ∈ O) (o : κ) : IsIntMatrix O (scaleAt a o) := by
  simp [ha, IsIntMatrix, diagonal, ite_mem]

/-- Let `p` be an integral idele such that at each place `p` or its conjugate is a unit. Let `L` be
the lattice of integral vectors whose coordinate `o` is divisible by `p`; its dual `L^∨` consists of
the vectors that are integral except for a denominator `p̄` in that coordinate. A finite adelic
unitary matrix `k` is integral with row `o` congruent to that of `1` modulo `p` if and only if
`k - 1` maps `L^∨` into `L`. -/
lemma mem_congruenceGL_iff_isIntMatrix_scaleAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : (𝔸f E)ˣ) (o : κ) (hp_int : p.val ∈ Ô E)
    (hp_unit : ∀ w : FinPlace E, v (p.val w) = 1 ∨ v (p.val (star w)) = 1) {k : Gf E κ} :
    k.val ∈ congruenceGL (Ô E ∙ p.val) (fun _ : Unit ↦ o) ↔
      IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * ((k.val.val - 1) * scaleAt (star p⁻¹.val) o)) := by
  refine ⟨isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt p o hp_unit, fun hM ↦ ?_⟩
  -- Undo the divisions by multiplying with integral diagonal matrices.
  have h_row : IsIntMatrix (Ô E) (scaleAt p⁻¹.val o * (k.val.val - 1)) := by
    simpa +contextual [Matrix.mul_assoc, ← star_mul] using
      hM.mul (isIntMatrix_scaleAt (star_mem_Ô hp_int) o)
  have h_sub : IsIntMatrix (Ô E) (k.val.val - 1) := by
    simpa +contextual [← Matrix.mul_assoc] using (isIntMatrix_scaleAt hp_int o).mul h_row
  refine ⟨mem_stdLevel.2 ?_, fun _ j ↦ mem_span_unit_iff.2 ?_⟩
  · simpa [IsIntMatrix] using h_sub.add .one
  · simpa using h_row o j

/-- An element `x` of the large unitary group lies in the stabilizer of the lattice iff `x - 1` is
integral: an isometry of a unimodular form with `x - 1` integral has an integral inverse. -/
lemma mem_latticeStabilizer_iff_isIntMatrix_sub_one {x : S.GFin} :
    x ∈ S.latticeStabilizer ↔ IsIntMatrix (Ô E) (x.val.val - 1) := by
  refine ⟨fun hx ↦ hx.isIntMatrix.sub .one, fun hx ↦ ?_⟩
  rw [latticeStabilizer, ← unitaryLevel_one]
  exact S.isUnimodular_latticeMiddle.splitGram.mem_unitaryLevel (one_mem _) (by simpa using hx)

/-- Let `k` be a unitary matrix for the identity form on `𝔰.κ` over the finite adeles `𝔸f E`. Its
image `S.inclHFin k` in the finite adelic unitary group of V, written in the lattice basis, lies in
`S.latticeStabilizer` exactly when `k` lies in `congruenceGL`. That means `k` is integral and its
row at `𝔰.k₀` is congruent to that of `1` modulo the integral idele `S.piN`. -/
lemma inclHFin_mem_latticeStabilizer_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))} :
    S.inclHFin k ∈ S.latticeStabilizer ↔
      k.val ∈ congruenceGL (Ô E ∙ S.piN.val) fun _ : Unit ↦ 𝔰.k₀ := by
  -- Both sides say that `(k - 1) * D⁻¹` stays integral after dividing its row `k₀` by `piN`, `D`
  -- being the diagonal matrix `scaleAt (star piN) k₀`.
  have h_mid : IsIntMatrix (Ô E) ((S.inclHFin k).val.val - 1) ↔ IsIntMatrix (Ô E)
      (middleInclusionMatrix 𝔰 S.piN * ((k.val.val - 1) * scaleAt (star S.piN⁻¹.val) 𝔰.k₀)) :=
    S.forall_inclHFin_sub_one_iff (fun x ↦ x ∈ Ô E) (zero_mem _)
  have h_unit (w : FinPlace E) : v (S.piN.val w) = 1 ∨ v (S.piN.val (star w)) = 1 :=
    (S.N_split w).imp_right And.right
  rw [mem_latticeStabilizer_iff_isIntMatrix_sub_one, h_mid,
    mem_congruenceGL_iff_isIntMatrix_scaleAt S.piN 𝔰.k₀ S.piN_mem h_unit]
  refine ⟨fun hM ↦ ?_, S.isIntMatrix_middleInclusionMatrix_mul_of_scaleAt⟩
  obtain ⟨h_int, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 hM
  exact isIntMatrix_scaleAt_mul_iff.2
    ⟨fun j ↦ mem_span_unit_iff.1 (h_row j), fun i _ j ↦ h_int i j⟩

/-- Let `k` be a unitary matrix for the standard form on `X₀`, with basis indexed by `𝔰.κ`, over the
finite adeles. The embedding `S.inclHFin` sends it to the finite adelic unitary group of the whole
space, written in the lattice basis of `S`; `S.latticeStabilizer` consists of the elements whose
matrix in this basis is invertible over `Ô E`. Let `S.inclHFin k` lie in it, so that `k` is
integral. For `i : Fin 2`, indexing the level primes p₀, p₁ of `S`, and a place `w` in
`S.chosenPlaces i`, of norm p_i, the reduction `S.reduction` of `S.inclHFin k` modulo `w` is `1`
exactly when that of `k` is; `stdLevel.reduceAt w` is the entrywise reduction modulo `w` of integral
unitary matrices. -/
lemma reduction_inclHFin_eq_one_iff {k : U (1 : Matrix 𝔰.κ 𝔰.κ (𝔸f E))}
    (h_mem : S.inclHFin k ∈ S.latticeStabilizer) (i : Fin 2) (w : S.chosenPlaces i) :
    S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 := by
  -- Each side says that all entries of the matrix minus `1` have valuation `< 1` at `w`.
  have h_left : S.reduction ⟨S.inclHFin k, h_mem⟩ i w = 1 ↔
      ∀ a b : 𝔰.BesselIndex, v (((S.inclHFin k).val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  have h_right : stdLevel.reduceAt w ⟨k, (S.inclHFin_mem_latticeStabilizer_iff.mp h_mem).1⟩ = 1 ↔
      ∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1 :=
    intGL.map_eq_one.trans (forall₂_congr fun _ _ ↦ reduceAt_eq_zero)
  rw [h_left, h_right, S.forall_inclHFin_sub_one_iff (fun x ↦ v (x w) < 1) (by simp)]
  -- As `w` has norm `levelPrime i ≠ N`, `piN` and its conjugate are units at `w` and do not
  -- change valuations; the extra row of `middleInclusionMatrix` repeats the condition on row `k₀`.
  have h_unit {u : FinPlace E} (hu : u.q = S.levelPrime i) : v (S.piN.val u) = 1 :=
    (S.N_split u).resolve_right fun h_N ↦ (S.levelPrime_prime_and_ne i).2 (hu.symm.trans h_N.1)
  have h_row : (∀ a b : 𝔰.κ, v ((k.val.val - 1) a b w) < 1) →
      ∀ b : 𝔰.κ, v ((k.val.val - 1) 𝔰.k₀ b w) < 1 := fun h_all ↦ h_all 𝔰.k₀
  simpa [S.chosenPlaces_q i, h_unit, idele_inv_apply_and_ne_zero, apply_ite, ite_apply,
    middleInclusionMatrix, diagonal, Matrix.mul_apply] using h_row

/-- The classes `S.Classes` are the double cosets, in the finite adelic points of `U(X₀)`, of the
rational points `stdRatPoints` and the level subgroup `S.sourceLevel` of the filling data. At this
level the stabilisers are trivial, so the class sum of `f` (the sum over the double cosets weighted
by the inverse orders of the stabilisers) is the plain sum over the classes. -/
lemma classSum_sourceLevel_eq_sum (f : Gf E 𝔰.κ → ℝ) :
    classSum stdRatPoints S.sourceLevel f = (∑ c : S.Classes, f c.out : ℝ) := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_congr fun c ↦ by simp [classAut_eq_bot]

/-- The residue field at a chosen place `w` of index `i` has `S.levelPrime i` elements. -/
lemma card_resField_eq_levelPrime (i : Fin 2) (w : S.chosenPlaces i) :
    Nat.card (ResField w.val) = S.levelPrime i := by
  rw [card_ResField, S.chosenPlaces_q i w w.property]

end New.Filling

/-! ## Terms that do not agree contribute `0` -/

namespace New.Filling
open MulAction Matrix Fin Set MeasureTheory
open scoped Classical
open NumberField (InfinitePlace)

/-- Let `a x • x` be a chosen representative of the orbit of `x` under the group `H`. A sum over
`u : H` that is restricted to those `u` for which `u • x` is the representative is a sum over the
stabilizer of the representative, shifted by `a x`. -/
lemma tsum_indicator_smul_eq_tsum_stabilizer {H X : Type*} [Group H] [MulAction H X] {a : X → H}
    (ha : ∀ x : X, a x • x = (Quotient.mk (orbitRel H X) x).out) (f : X → H → ENNReal) (x : X) :
    ∑' u : H, {z : X | z = a z • z}.indicator 1 (u • x) * f (u • x) u =
      ∑' u : stabilizer H (a x • x), f (a x • x) (u * a x) := by
  have h_mem (u : H) : u • a x • x = a (u • a x • x) • u • a x • x ↔ u • a x • x = a x • x := by
    rw [ha (u • a x • x), ← mul_smul, Quotient.sound (s := orbitRel H X) (mem_orbit x _), ← ha]
  calc _ = ∑' u : H, {z : X | z = a z • z}.indicator 1 ((u * a x) • x) *
        f ((u * a x) • x) (u * a x) := ((Equiv.mulRight (a x)).tsum_eq _).symm
    _ = ∑' u : H, (stabilizer H (a x • x) : Set H).indicator
        (fun u : H ↦ f (a x • x) (u * a x)) u :=
      tsum_congr fun u ↦ by simp +contextual [indicator_apply, mul_smul, h_mem]
    _ = _ := (tsum_subtype _ _).symm

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let the characters of the rational element `γ` not agree (`¬S.CharsAgree γ`): the character
`S.unipotentChar` takes different values on some rational `u`, `u'` in the Bessel unipotent group
`besselU` with `u γ = γ u'`. For `c` in `S.Classes`, the double cosets
`U(X₀)(E⁺) \ U(X₀)(𝔸_f) / sourceLevel`, `S.classUnipotent c` is a congruence subgroup of the
rational points of `besselU`. Let `Γ` be the stabilizer in it of the coset
`γ · S.classUnipotent c'`, mapped by `S.ratToInf` to the product over the infinite places of the
complex unitary group `𝔰.G₁`. Let `Γ` be discrete and `β` a cutoff for it. Then the kernel
`S.besselKernel side γ y = W(y) ⊗ W(γ⁻¹ y)^*` has integral `0` against `β`; here `W` is the Bessel
function or its cut, according to `side`. -/
lemma integral_besselKernel_eq_zero_of_not_charsAgree {γ : S.G E} (side : FullOrCut)
    (hγ : ¬S.CharsAgree γ) {c c' : S.Classes} {Γ : Subgroup (InfinitePlace E → 𝔰.G₁)}
    (hΓ : Γ = (stabilizer (S.classUnipotent c) (γ : S.G E ⧸ S.classUnipotent c')).map
      (S.ratToInf.domRestrict (S.classUnipotent c))) [DiscreteTopology Γ]
    {β : (InfinitePlace E → 𝔰.G₁) → ENNReal} (hβ : IsCutoff (H := Γ) Measure.count β) :
    ∫ y : InfinitePlace E → 𝔰.G₁, (β y).toReal • S.besselKernel side γ y = 0 := by
  -- The kernel is invariant under `Γ`, so this is its integral over the quotient by `Γ`; and some
  -- `u` twists the kernel by a scalar `≠ 1`.
  obtain ⟨u, hu, u', hu', h_comm, h_ne⟩ : ∃ u ∈ besselU, ∃ u' ∈ besselU, u * γ = γ * u' ∧
      S.unipotentChar (S.ratToFin u) ≠ S.unipotentChar (S.ratToFin u') := by
    simpa [CharsAgree] using hγ
  have h_inv (g : Γ) (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel side γ (g • y) = S.besselKernel side γ y := by
    subst hΓ
    obtain ⟨_, k, hk, rfl⟩ := g
    have h_conj : γ⁻¹ * (k * γ) ∈ S.classUnipotent c' := QuotientGroup.eq.1 hk.symm
    have h_shift : S.besselFn side ((S.ratToInf γ)⁻¹ * (S.ratToInf k * y)) =
        S.besselFn side ((S.ratToInf γ)⁻¹ * y) := by
      simpa [mul_assoc] using besselFn_mul_of_mem_classUnipotent ⟨_, h_conj⟩ ((S.ratToInf γ)⁻¹ * y)
    simp [besselKernel, besselFn_mul_of_mem_classUnipotent k, h_shift]
  have h_twist (y : InfinitePlace E → 𝔰.G₁) : S.besselKernel side γ (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
    rw [← besselKernel_besselU_mul hu hu', mul_inv_eq_of_eq_mul h_comm]
  rw [← hβ.integral_orbitMeasure h_inv]
  exact integral_quotMeasure_eq_zero_of_twist volume (fun g hg ↦ h_inv ⟨g, hg⟩)
    continuous_besselKernel (by simp [unipotentChar]) (mt eq_of_inv_mul_eq_one h_ne) h_twist

/-- Let `E` contain a primitive root of unity of order `5040`, let the filling data satisfy the
standing hypotheses `S.IsAdmissible`, and let `T` be a set of rational elements that is stable under
multiplication by the unipotent group `besselU` on both sides. Suppose that no `γ` in `T` has
agreeing characters: for each `γ` in `T` the character `S.unipotentChar` takes different values on
some rational `u`, `u'` in `besselU` with `u γ = γ u'`. Then `S.amplitudeSum side T c s c' = 0`.
This is the sum of the amplitudes of the `γ` in `T` such that `h_c⁻¹ γ h_c'` is integral with
reduction `s`, where `h_c`, `h_c'` represent the classes `c`, `c'`. -/
lemma amplitudeSum_eq_zero_of_not_charsAgree [HasPrimitiveRoot5040 E]
    [S.IsAdmissible] {side : FullOrCut} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_not_agree : ∀ γ ∈ T, ¬S.CharsAgree γ) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) : S.amplitudeSum side T c s c' = 0 := by
  -- The sum may be computed with any weight of sum `1` on the orbits of
  -- `S.classUnipotent c × S.classUnipotent c'`. Take one adapted to the stabilizers of the cosets
  -- `γ · S.classUnipotent c'`; then the term of each `γ` is a multiple of an integral that
  -- vanishes. `φ x` is a cutoff for the stabilizer of the coset `x` acting at the infinite places.
  let Γ (x : S.G E ⧸ S.classUnipotent c') : Subgroup (InfinitePlace E → 𝔰.G₁) :=
    (stabilizer (S.classUnipotent c) x).map (S.ratToInf.domRestrict (S.classUnipotent c))
  have h_cutoff (x : S.G E ⧸ S.classUnipotent c') : ∃ β : (InfinitePlace E → 𝔰.G₁) → ENNReal,
      Measurable β ∧ (∀ y, ∑' u : stabilizer (S.classUnipotent c) x, β (S.ratToInf u * y) = 1) ∧
        DiscreteTopology (Γ x) ∧ IsCutoff (H := Γ x) Measure.count β :=
    S.exists_cutoff_classUnipotent (stabilizer (S.classUnipotent c) x)
  choose φ hφ_meas hφ_sum h_discrete hφ_cutoff using h_cutoff
  -- `a x • x` is a chosen representative of the orbit of the coset `x` under `S.classUnipotent c`.
  have h_rep (x : S.G E ⧸ S.classUnipotent c') : ∃ u : S.classUnipotent c,
      u • x = (Quotient.mk (orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x).out :=
    Quotient.mk_out (s := orbitRel (S.classUnipotent c) (S.G E ⧸ S.classUnipotent c')) x
  choose a ha using h_rep
  let reps : Set (S.G E ⧸ S.classUnipotent c') := {x | x = a x • x}
  let wt (γ : S.G E) : (InfinitePlace E → 𝔰.G₁) → ENNReal :=
    (S.classCutoff c' (S.ratToInf γ)⁻¹ * reps.indicator 1 γ) • φ γ
  have h_wt (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c × S.classUnipotent c',
        wt (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    let x : S.G E ⧸ S.classUnipotent c' := γ
    -- Pin the type of the representative `a x • x`: with the result type of `HSMul` left to
    -- unification, the instance search for the action of `S.classUnipotent c` on the quotient
    -- times out at the default `synthInstance.maxHeartbeats`.
    let ax : S.G E ⧸ S.classUnipotent c' := a x • x
    have coe_mul (u : S.classUnipotent c) : (↑(u * γ) : S.G E ⧸ S.classUnipotent c') = u • x := rfl
    calc _ = ∑' u : S.classUnipotent c, reps.indicator 1 (u • x) * φ (u • x)
           (S.ratToInf u * y) := by
          simp [wt, tsum_classCutoff_eq_one, coe_mul, ENNReal.tsum_prod', ENNReal.tsum_mul_right]
      _ = ∑' u : stabilizer (S.classUnipotent c) ax,
            φ ax (S.ratToInf (u * a x : S.classUnipotent c) * y) :=
          tsum_indicator_smul_eq_tsum_stabilizer ha (fun z u ↦ φ z (S.ratToInf u * y)) x
      _ = 1 := by
          simpa only [Subgroup.coe_mul, map_mul, mul_assoc]
            using hφ_sum ax (S.ratToInf (a x) * y)
  have h_wt_meas (γ : S.G E) : Measurable (wt γ) := (hφ_meas γ).const_smul _
  obtain ⟨h_hasSum, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := side) hT c s c' wt (fun γ _ ↦ h_wt γ) h_wt_meas
  refine h_hasSum.unique (hasSum_zero.congr_fun ?_)
  rintro ⟨γ, hγ, -⟩
  have h_zero : ∫ y : InfinitePlace E → 𝔰.G₁, (φ γ y).toReal • S.besselKernel side γ y = 0 :=
    integral_besselKernel_eq_zero_of_not_charsAgree side (h_not_agree γ hγ) rfl (hφ_cutoff γ)
  simp [wt, mul_smul, integral_smul, h_zero]

end New.Filling

/-!
## Common vectors of two flags

Two matrices `P`, `P'` with columns indexed by `Fin (n + 1)` give two flags, spanned by the first
columns. A common vector is a relation `P *ᵥ x = P' *ᵥ y`. Indices start at `0`.
-/

namespace New
open Matrix Fin

variable {F ι : Type*} [Field F] {n : ℕ} {P P' : Matrix ι (Fin (n + 1)) F}
  {x y : Fin (n + 1) → F} {μ μ' : F} {j l : Fin (n + 1)}

/-- Some vector lies in the span of the columns of index at most `j` of both `P` and `P'`, and
its coefficients at `j` are `μ` and `μ'`. -/
def PairOccursInColumnsAt (P P' : Matrix ι (Fin (n + 1)) F) (μ μ' : F) (j : Fin (n + 1)) : Prop :=
  ∃ x y : Fin (n + 1) → F, P *ᵥ x = P' *ᵥ y ∧ x j = μ ∧ y j = μ' ∧ ∀ b > j, x b = 0 ∧ y b = 0

/-- The index `j` is the top index of the vector with coordinates `x` in one frame and `y` in the
other: the least index above which both vanish. -/
def IsTopIndex (x y : Fin (n + 1) → F) (j : Fin (n + 1)) : Prop :=
  IsLeast {a : Fin (n + 1) | ∀ b > a, x b = 0 ∧ y b = 0} j

/-- Every pair of coordinate vectors `x`, `y` has a top index. -/
lemma exists_isTopIndex (x y : Fin (n + 1) → F) : ∃ j : Fin (n + 1), IsTopIndex x y j :=
  ⟨_, isLeast_csInf ⟨last n, fun b hb ↦ absurd hb b.le_last.not_gt⟩⟩

/-- If `x ≠ 0` and `j` is the least index above which `x` and `y` vanish, then `x j` and `y j` are
not both `0`. -/
lemma IsTopIndex.ne_zero_or_ne_zero (h_top : IsTopIndex x y j) (hx : x ≠ 0) :
    x j ≠ 0 ∨ y j ≠ 0 := by
  by_contra! h_zero
  have h_from (b : Fin (n + 1)) (hb : j ≤ b) : x b = 0 ∧ y b = 0 := by
    obtain rfl | h_lt := hb.eq_or_lt
    exacts [h_zero, h_top.1 b h_lt]
  cases j using Fin.cases with
  | zero => exact hx (funext fun b ↦ (h_from b b.zero_le).1)
  | succ i =>
    exact i.castSucc_lt_succ.not_ge (h_top.2 fun b hb ↦ h_from b (castSucc_lt_iff_succ_le.1 hb))

/-- An index `j` above which the coordinates `x`, `y` vanish, and at which they are not both `0`, is
the top index. -/
lemma isTopIndex_of_ne_zero (h_above : ∀ b > j, x b = 0 ∧ y b = 0) (h_ne : x j ≠ 0 ∨ y j ≠ 0) :
    IsTopIndex x y j :=
  ⟨h_above, fun _ ha ↦ not_lt.1 fun h_lt ↦ not_and_or.2 h_ne (ha j h_lt)⟩

/-- Suppose that whenever `μ`, `μ'` are the coefficients at an index of a common vector of the flags
of `P` and `P'`, they are so at the next index. Then coefficients at `j` are coefficients at every
`l ≥ j`. -/
lemma PairOccursInColumnsAt.of_le
    (h_step : ∀ i : Fin n,
      PairOccursInColumnsAt P P' μ μ' i.castSucc → PairOccursInColumnsAt P P' μ μ' i.succ)
    (h_start : PairOccursInColumnsAt P P' μ μ' j) (hjl : j ≤ l) :
    PairOccursInColumnsAt P P' μ μ' l := by
  induction l using Fin.induction with
  | zero => rwa [Fin.le_zero_iff.1 hjl] at h_start
  | succ i ih =>
    obtain rfl | h_lt := hjl.eq_or_lt
    exacts [h_start, h_step i (ih (le_castSucc_iff.2 h_lt))]

/-- If every linear form `m` that kills the columns of index below `j` of `P` and `P'` takes the
same value on `μ` times column `j` of `P` and `μ'` times column `j` of `P'`, then some vector lies
in the span of the columns of index at most `j` of both `P` and `P'`, with coefficients `μ`, `μ'` at
`j`. -/
lemma pairOccursInColumnsAt_of_forall_mul_vecMul_eq [Fintype ι]
    (h_forms : ∀ m : ι → F, (∀ b < j, (m ᵥ* P) b = 0) → (∀ b < j, (m ᵥ* P') b = 0) →
      μ * (m ᵥ* P) j = μ' * (m ᵥ* P') j) : PairOccursInColumnsAt P P' μ μ' j := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_mulVec_eq_of_annihilator P P' (Set.Iio j) (Set.Iio j)
    (Pi.single j μ) (Pi.single j μ') fun m hm hm' ↦ by simpa [mul_comm] using h_forms m hm hm'
  exact ⟨x, y, hxy, by simp [hx], by simp [hy],
    fun b hb ↦ by simp [hx b hb.not_gt, hy b hb.not_gt, hb.ne']⟩

/-- Let `w` vanish up to the index `i` and `x` above it. The vector `cons 0 (init x)` is `x` shifted
up by one index, so only one term remains in the sum of the products `w (b + 1) * x b`. -/
lemma dotProduct_cons_zero_init {R : Type*} [CommRing R] {w x : Fin (n + 1) → R} {i : Fin n}
    (hw : ∀ b < i.succ, w b = 0) (hx : ∀ b > i.castSucc, x b = 0) :
    w ⬝ᵥ cons 0 (init x) = x i.castSucc * w i.succ := by
  rw [dotProduct, sum_univ_succ, cons_zero, mul_zero, zero_add,
    Fintype.sum_eq_single i fun b hb ↦ ?_, cons_succ, init, mul_comm]
  obtain h_lt | h_gt := hb.lt_or_gt
  · simp [hw b.succ (succ_lt_succ_iff.2 h_lt)]
  · simp [init, hx b.castSucc (castSucc_lt_castSucc_iff.2 h_gt)]

end New

/-!
## Moving common vectors up the flags over `E`

Here `f = frameImage 1` is the frame `(e₁, …, e_ϱ, z)` and `γ f = frameImage γ` its image under the
rational element `γ`. The predicate `PairOccursAt γ` is `PairOccursInColumnsAt` for these two
matrices.
-/

namespace New.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- One step up the flags of the frame `f = (e₁, …, e_ϱ, z)`, the basis vectors at the indices
`𝔰.besselFrame`, and of its image `γ f`. Let the characters of the rational element `γ` agree:
`S.unipotentChar` takes equal values on rational `u`, `u'` in the unipotent group `besselU` with
`u γ = γ u'`. Suppose that `f x = γ f y` for coordinates `x`, `y` that vanish above `j` and equal
`μ`, `μ'` at `j`. Then `f x' = γ f y'` for some `x'`, `y'` that vanish above `j + 1` and equal `μ`,
`μ'` at `j + 1`. -/
lemma pairOccursAt_succ (h_agree : S.CharsAgree γ) {μ μ' : E} (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursAt γ μ μ' j.castSucc) : PairOccursAt γ μ μ' j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  -- It suffices that every form `m` that kills `f b` and `γ f b` for `b ≤ j` takes the same value
  -- on `μ f (j + 1)` and `μ' γ f (j + 1)`. These values are sums over the shifted coordinates.
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  -- Two elements of `E` are equal once `ψf` agrees on all their multiples by `t : E`.
  refine (algebraMap E (𝔸f E)).injective (eq_of_forall_ψf_mul_eq
    (denseRange_algebraMap_finAdele.eq fun t ↦ ?_))
  -- `v` represents the form `m ᵥ* γ`, so `γ *ᵥ v` represents `m`.
  obtain ⟨v, hv⟩ := exists_star_vecMul_eq S.ratGram (m ᵥ* γ)
  have hγv : star (γ *ᵥ v) ᵥ* S.ratGram = m ᵥ* 1 := by
    rw [star_mulVec, vecMul_vecMul, ← U.form_mul_inv_eq, ← vecMul_vecMul, hv]
    simp
  -- The Eichler maps `u` along `r • x` and `w` along `r • y` lie in `besselU`; the factor `r`
  -- cancels the constants in the character. As `x`, `y` give the same vector, `u * γ = γ * w`.
  let r : E := S.M * S.deltaE * -t
  obtain ⟨u, hu, hu_sum, hu_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ x r hγv hx hm
  obtain ⟨w, hw, hw_sum, hw_eichler⟩ := exists_mem_besselU_eq_eichlerMap j.succ y r hv hy hm'
  have h_comm : u * γ = γ * w := by
    ext : 2
    simp [hu_eichler, hw_eichler, hxy, ext_iff_mulVec, U.form_mulVec_mulVec, ← mulVec_mulVec,
      frameImage_mulVec γ.val.val, eichlerMap_mulVec, mulVec_sub, mulVec_add, mulVec_smul]
  -- So the agreement of the characters at `u` and `w` is the claim.
  have coeHom_apply (c : Circle) : Circle.coeHom c = c := rfl
  have h_char (z : S.G E) (d : E) (hz : simpleRootSum z = r * d) :
      S.unipotentChar (S.ratToFin z) = ψf E (algebraMap E (𝔸f E) t * algebraMap E (𝔸f E) d) := by
    simp [hz, r, unipotentChar, ideleM, selfDualChar, ratToFin, simpleRootSum_adelicToFin,
      ← map_mul, mul_assoc, Nat.Prime.ne_zero, coeHom_apply]
  exact Circle.ext ((h_char u _ hu_sum).symm.trans
    ((h_agree u hu w hw h_comm).trans (h_char w _ hw_sum)))

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, they are the coefficients of a common vector at every index
`l ≥ j`. -/
lemma CharsAgree.pairOccursAt_mono (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j l : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) (hjl : j ≤ l) :
    PairOccursAt γ μ μ' l :=
  PairOccursInColumnsAt.of_le (pairOccursAt_succ h_agree) h_occurs hjl

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, then `μ μ̄ = μ' μ̄'`. -/
lemma CharsAgree.mul_star_eq_of_pairOccursAt (h_agree : S.CharsAgree γ) {μ μ' : E}
    {j : Fin (𝔰.ϱ + 1)} (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' := by
  -- The vector at the last index has norm `-N μ μ̄` in one frame and `-N μ' μ̄'` in the other.
  obtain ⟨x, y, hxy, rfl, rfl, -⟩ : PairOccursAt γ μ μ' 𝔰.top :=
    h_agree.pairOccursAt_mono h_occurs j.le_last
  rw [mul_comm, star_mul_last_eq_of_frameImage_eq hxy, mul_comm]

/-- Let the characters of `γ` agree. If `μ`, `μ'` are the coefficients at `j` of a common vector of
the flags of the frame `f` and of `γ f`, then `μ μ̄ = μ' μ̄'`, and `μ`, `μ'` are the coefficients of
a common vector at every index `l ≥ j`. -/
lemma mul_star_eq_and_pairOccursAt_of_le (h_agree : S.CharsAgree γ) (j : Fin (𝔰.ϱ + 1)) (μ μ' : E)
    (h_occurs : PairOccursAt γ μ μ' j) :
    μ * star μ = μ' * star μ' ∧ ∀ l ≥ j, PairOccursAt γ μ μ' l :=
  ⟨h_agree.mul_star_eq_of_pairOccursAt h_occurs,
    fun _ hl ↦ h_agree.pairOccursAt_mono h_occurs hl⟩

/-- Let the characters of `γ` agree, and let a common vector, with coordinates `x` in the frame `f`
and `y` in `γ f`, have the top index `j` (the least index above which `x` and `y` vanish). Then
`x j` and `y j` have the same norm. -/
lemma CharsAgree.mul_star_eq_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (h_top : IsTopIndex x y j) : x j * star (x j) = y j * star (y j) :=
  h_agree.mul_star_eq_of_pairOccursAt ⟨x, y, hxy, rfl, rfl, h_top.1⟩

/-- Let `γ` satisfy `S.CharsAgree γ`. Let `x ≠ 0` and `y` be the coordinates of one vector in the
frames `frameImage 1` and `frameImage γ`, with top index `j`. Then `x j * star (x j) ≠ 0`. -/
lemma CharsAgree.mul_star_ne_zero_of_isTopIndex (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) : x j * star (x j) ≠ 0 := by
  obtain hxj | hyj : x j ≠ 0 ∨ y j ≠ 0 := h_top.ne_zero_or_ne_zero hx
  · exact mul_ne_zero hxj (star_ne_zero.2 hxj)
  · rw [h_agree.mul_star_eq_of_isTopIndex hxy h_top]
    exact mul_ne_zero hyj (star_ne_zero.2 hyj)

/-- Suppose `S.CharsAgree γ`: the unipotent character takes equal values at `u` and `γ⁻¹ u γ` for
every rational `u` in `𝖴 ∩ γ 𝖴 γ⁻¹`. Let a nonzero vector have coordinates `x` in the frame
`f = (e₁,…,e_ϱ,z)` (`frameImage 1`) and `y` in `γ f` (`frameImage γ`), with top index `j`. Then for
every `l ≥ j` some such common vector has top index `l` and the coefficients `x j`, `y j` at `l`. -/
lemma CharsAgree.exists_isTopIndex_apply_eq (h_agree : S.CharsAgree γ) {x y : Fin (𝔰.ϱ + 1) → E}
    {j l : Fin (𝔰.ϱ + 1)} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0)
    (h_top : IsTopIndex x y j) (hjl : j ≤ l) :
    ∃ x' y' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x' = frameImage γ *ᵥ y' ∧
      IsTopIndex x' y' l ∧
      x' l = x j ∧
      y' l = y j := by
  obtain ⟨x', y', hxy', hx', hy', h_above⟩ : PairOccursAt γ (x j) (y j) l :=
    h_agree.pairOccursAt_mono ⟨x, y, hxy, rfl, rfl, h_top.1⟩ hjl
  have h_not_both : x' l ≠ 0 ∨ y' l ≠ 0 := by
    rw [hx', hy']
    exact h_top.ne_zero_or_ne_zero hx
  exact ⟨x', y', hxy', isTopIndex_of_ne_zero h_above h_not_both, hx', hy'⟩

/-- Let `γ` satisfy `S.CharsAgree γ`. Let `x ≠ 0` and `y` be the coordinates of one vector in the
frames `frameImage 1` and `frameImage γ`, with top index `j`. Then
`x j * star (x j) = y j * star (y j) ≠ 0`. For every `l ≥ j`, some such pair `x'`, `y'` has top
index `l` with `x' l = x j` and `y' l = y j`. -/
lemma mul_star_eq_and_ne_zero_and_exists_isTopIndex (h_agree : S.CharsAgree γ)
    {x y : Fin (𝔰.ϱ + 1) → E} {j : Fin (𝔰.ϱ + 1)}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) (h_top : IsTopIndex x y j) :
    x j * star (x j) = y j * star (y j) ∧
    x j * star (x j) ≠ 0 ∧
    ∀ l ≥ j, ∃ x' y' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x' = frameImage γ *ᵥ y' ∧
      IsTopIndex x' y' l ∧
      x' l = x j ∧
      y' l = y j :=
  ⟨h_agree.mul_star_eq_of_isTopIndex hxy h_top,
    h_agree.mul_star_ne_zero_of_isTopIndex hxy hx h_top,
    fun _ hl ↦ h_agree.exists_isTopIndex_apply_eq hxy hx h_top hl⟩

end New.Filling

/-!
## Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.
-/

namespace New.Filling

open Matrix Fin Nat Function intGL Units IsAdelic

section
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}

/-- For `w`, a chosen place of norm `S.levelPrime i` together with a Boolean that says whether to
conjugate first, `S.actionAt (S.reduction k) w` is the integral matrix of `k` reduced entrywise by
`S.reduceAboveM w`. -/
lemma actionAt_reduction (k : S.latticeStabilizer) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (S.reduction k) w =
      (intGL.map (S.reduceAboveM w) ⟨k.val.val, k.property⟩).val := by
  rw [actionAt, ← intGL_map_reduceAboveM]

/-- The action modulo a place `w` above `M` is multiplicative. -/
lemma actionAt_mul (s t : S.ResidueGL) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (s * t) w = S.actionAt s w * S.actionAt t w := by
  simp [actionAt]

/-- Two elements `s`, `t` of `S.ResidueGL` are equal if `S.actionAt s (q, b) = S.actionAt t (q, b)`
for every chosen place `q`. Here `b` is fixed: either `b = false` (modulo the chosen places) or
`b = true` (modulo their conjugates). -/
lemma eq_of_forall_actionAt_eq (b : Bool) {s t : S.ResidueGL}
    (h_action : ∀ q : Σ i : Fin 2, S.chosenPlaces i,
      S.actionAt s (q, b) = S.actionAt t (q, b)) : s = t :=
  funext₂ fun i v ↦ (S.idOrInvAdjoint b).injective (Units.ext (h_action ⟨i, v⟩))

/-- Conjugation exchanges the reductions at a chosen place and at its conjugate. -/
lemma reduceAboveM_star (q : Σ i : Fin 2, S.chosenPlaces i) (b : Bool) (z : Ô E) :
    S.reduceAboveM (q, b) (star z) = S.reduceAboveM (q, !b) z := by
  cases b <;> simp [reduceAboveM, starRingEnd_apply]

/-- Let `w` be a place above `M`, the product of the two level primes: a chosen place, or its
conjugate if the Boolean is true. Residues at `w` lift to integral adeles, `0` to `0`, that vanish
at all other places above `M`. -/
lemma exists_lift_reduceAboveM_eq (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    ∃ lift : ResField (w.1.snd : FinPlace E) → Ô E,
      lift 0 = 0 ∧
      (∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w (lift t) = t) ∧
      ∀ w' ≠ w, ∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w' (lift t) = 0 := by
  classical
  choose l hl using exists_reduceAboveM_eq (S := S)
  exact ⟨fun t ↦ l (Pi.single w t) - l 0, by simp, by simp [hl], fun w' hw' ↦ by simp [hl, hw']⟩

end

variable {E W : Type} {𝔰 : Shape} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {S : Filling E 𝔰}

/-- Let the coordinates `x` in the frame vanish from `a` on, and let the linear form `m` kill the
frame vectors below `a`; both are integral, and so is `r`. Then some `u` in the stabilizer of the
lattice, an Eichler map, lies in the Bessel unipotent group, and the sum of its superdiagonal
entries on the frame is `r` times the value of `m` on `x` shifted up by one index. Modulo a place
`w` above `M` that divides `star x`, it is `1 + r (f x) m`, where `f x = frameImage 1 *ᵥ x` is the
vector with coordinates `x`. -/
lemma exists_eichler_mem_latticeStabilizer (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧
      simpleRootSum u.val = r * (m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init x) : Ô E) ∧
      ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
        (∀ i : Fin (𝔰.ϱ + 1), S.reduceAboveM w (star (x i)) = 0) →
        (intGL.map (S.reduceAboveM w) ⟨u, u.property⟩).val =
          1 + S.reduceAboveM w r •
            vecMulVec (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) (S.reduceAboveM w ∘ m) := by
  -- Take the Eichler map over `Ô` for the vector `v` with `h(v, ·) = m` and an integral `τ` of
  -- trace `1`, and push it into the finite adeles.
  obtain ⟨v, hv⟩ := exists_star_vecMul_eq (S.latticeMiddle (Ô E)).splitGram m
  obtain ⟨-, -, τ, hτ_mem, -, -, hτ⟩ := exists_skew_unit (A := 𝔸f E)
  have : Floors.TraceOne (Ô E) := ⟨⟨τ, hτ_mem⟩, Subtype.ext hτ⟩
  obtain ⟨u, hu, hu_sum, hu_eq⟩ := exists_mem_besselU_eq_eichlerMap a x r hv hx hm
  let u' : S.GFin := U.map (Ô E).subtype (by simp) (map_splitGram_latticeMiddle _) u
  have hu'_sum : simpleRootSum u' = (simpleRootSum u : Ô E) := (map_sum (Ô E).subtype _ _).symm
  refine ⟨⟨u', _, rfl⟩, hu.map_mem_agreeWithOneOn _, by rw [hu'_sum, hu_sum, Subring.coe_mul],
    fun w hw ↦ ?_⟩
  change u.val.val.map (S.reduceAboveM w) = _
  -- The last term of `eichlerMap` carries the factor `star x`, so it vanishes modulo `w`.
  simp [hu_eq, eichlerMap, hv, hw, vecMulVec_apply, apply_ite, ← ext_iff, dotProduct, mulVec,
    vecMul, Matrix.one_apply]

/-- Work modulo a place `w` above `M`. Let `k` stabilize the lattice, let its reduction agree, and
write `γ` for `S.actionAt (S.reduction k) w`, the matrix of `k` modulo `w`. Suppose that
`f x = γ f y` for the frame `f`, where the coordinates `x` and `y` vanish from `a` on, and let the
linear form `m` kill `f_c` and `γ f_c` for `c < a`. Then `m` takes the same value on the two vectors
obtained by shifting the coordinates up by one index. -/
lemma vecMul_frameImage_dotProduct_cons_init_eq_of_agrees {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {a : Fin (𝔰.ϱ + 1)}
    {m : 𝔰.BesselIndex → ResField (w.1.snd : FinPlace E)}
    {x y : Fin (𝔰.ϱ + 1) → ResField (w.1.snd : FinPlace E)}
    (hxy : frameImage 1 *ᵥ x = frameImage (S.actionAt (S.reduction k) w) *ᵥ y)
    (hx : ∀ c ≥ a, x c = 0) (hy : ∀ c ≥ a, y c = 0)
    (hm_frame : ∀ c < a, (m ᵥ* frameImage 1) c = 0)
    (hm_image : ∀ c < a, (m ᵥ* frameImage (S.actionAt (S.reduction k) w)) c = 0) :
    m ᵥ* frameImage 1 ⬝ᵥ cons 0 (init x) =
      m ᵥ* frameImage (S.actionAt (S.reduction k) w) ⬝ᵥ cons 0 (init y) := by
  -- Lift the data to `Ô` and compare the unipotent character on two Eichler maps `u`, `u'` with
  -- `u k ≡ k u'` modulo `M`.
  obtain ⟨p, b⟩ := w
  obtain ⟨lift, lift_zero, h_lift, h_lift_ne⟩ : ∃ lift : ResField p.2.val → Ô E, lift 0 = 0 ∧
      (∀ t : ResField p.2.val, S.reduceAboveM (p, b) (lift t) = t) ∧
      ∀ w' ≠ (p, b), ∀ t : ResField p.2.val, S.reduceAboveM w' (lift t) = 0 :=
    exists_lift_reduceAboveM_eq (p, b)
  set γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val) :=
    S.actionAt (S.reduction k) (p, b) with hγ
  have h_star (q : Σ i : Fin 2, S.chosenPlaces i) (t : ResField p.2.val) :
      S.reduceAboveM (q, b) (star (lift t)) = 0 := by
    rw [reduceAboveM_star, h_lift_ne (q, !b) (by simp) t]
  -- `liftPairing 1 x` and `liftPairing γ y` lift the two sides to `Ô`; it suffices that `M` divides
  -- their difference.
  let liftPairing (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
      (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) : Ô E :=
    lift ∘ (m ᵥ* frameImage g) ⬝ᵥ cons 0 (init (lift ∘ z))
  suffices h_dvd : S.ideleM⁻¹ • (liftPairing 1 x - liftPairing γ y).val ∈ Ô E by
    simpa [liftPairing, dotProduct, sum_univ_succ, init, h_lift, sub_eq_zero] using
      (S.inv_ideleM_smul_mem_iff _).1 h_dvd (p, b)
  -- `Ô` is self-dual for `S.selfDualChar`, so we test against every `r ∈ Ô`.
  refine (S.forall_selfDualChar_mul_eq_one_iff _).1 fun r ↦ ?_
  -- The Eichler map along `r` times the lift of `z` for the lift of the form `m g`.
  have h_eichler (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
      (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) (hz : ∀ c ≥ a, z c = 0)
      (hm_g : ∀ c < a, (m ᵥ* frameImage g) c = 0) :
      ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧ simpleRootSum u.val = r * liftPairing g z ∧
        S.actionAt (S.reduction u) (p, b) =
          1 + S.reduceAboveM (p, b) r • vecMulVec (frameImage 1 *ᵥ z) (m ᵥ* g) ∧
        ∀ q ≠ p, S.actionAt (S.reduction u) (q, b) = 1 := by
    obtain ⟨u, hu, hu_sum, hu_red⟩ := exists_eichler_mem_latticeStabilizer a r (lift ∘ z)
      (lift ∘ (m ᵥ* g))
      (fun c hc ↦ (congrArg lift (hz c hc)).trans lift_zero)
      fun c hc ↦ (congrArg lift (hm_g c hc)).trans lift_zero
    refine ⟨u, hu, hu_sum, ?_, fun q hq ↦ ?_⟩
    · simp [actionAt_reduction, hu_red _ fun c ↦ h_star p (z c), comp_def, h_lift]
    · simp [actionAt_reduction, hu_red _ fun c ↦ h_star q (z c), comp_def,
        h_lift_ne (q, b) (by simpa using hq), ← Pi.zero_def]
  obtain ⟨u, hu, hu_sum, hu_at, hu_ne⟩ := h_eichler 1 x hx hm_frame
  obtain ⟨u', hu', hu'_sum, hu'_at, hu'_ne⟩ := h_eichler γ y hy hm_image
  have h_red : S.reduction u * S.reduction k = S.reduction k * S.reduction u' := by
    refine eq_of_forall_actionAt_eq b fun q ↦ ?_
    obtain rfl | hq := eq_or_ne q p
    · -- Both sides are `γ + r (f x) (m γ)`.
      have h_vec : γ *ᵥ frameImage 1 *ᵥ y = frameImage 1 *ᵥ x := by
        rw [hxy, mulVec_frameImage_one_mulVec]
      simp [actionAt_mul, hu_at, hu'_at, ← hγ, add_mul, mul_add, vecMulVec_mul, mul_vecMulVec,
        h_vec]
    · simp [actionAt_mul, hu_ne q hq, hu'_ne q hq]
  have h_char : S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing 1 x)) =
      S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing γ y)) := by
    simpa only [unipotentChar, hu_sum, hu'_sum] using hk u u' hu hu' h_red
  simpa [smul_def, mul_sub, mul_left_comm r.val, AddChar.map_sub_eq_div,
    (S.selfDualChar.val_isUnit _).div_eq_one_iff_eq] using h_char

/-- One step up modulo a place above `M = p₀ p₁`, the product of the two level primes. Here `w` is a
chosen place, of norm `p₀` or `p₁`, with a Boolean that picks this place or its conjugate. Let `k`
stabilize the lattice, and let its reduction `S.reduction k` agree: integral unipotent `u`, `u'`
with `u k ≡ k u'` modulo `M` have the same unipotent character. Let
`s = S.actionAt (S.reduction k) w` be the matrix of `k` modulo the picked place. Let `A_{≤j}` be the
span of the frame vectors `(e₁,…,e_ϱ,z)` of index at most `j`. If `μ`, `μ'` are the coefficients at
`j` of a vector of `A_{≤j} ∩ s A_{≤j}`, they are also the coefficients at `j + 1` of some vector of
`A_{≤j+1} ∩ s A_{≤j+1}`. -/
lemma pairOccursInColumnsAt_succ_of_agree {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {μ μ' : ResField (w.1.snd : FinPlace E)}
    (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w))
      μ μ' j.castSucc) :
    PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
      j.succ := by
  obtain ⟨x, y, hxy, rfl, rfl, h_above⟩ := h_occurs
  have hx : ∀ b ≥ j.succ, x b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).1
  have hy : ∀ b ≥ j.succ, y b = 0 := fun b hb ↦ (h_above b (castSucc_lt_iff_succ_le.2 hb)).2
  refine pairOccursInColumnsAt_of_forall_mul_vecMul_eq fun m hm hm' ↦ ?_
  rw [← dotProduct_cons_zero_init hm hx, ← dotProduct_cons_zero_init hm' hy]
  exact vecMul_frameImage_dotProduct_cons_init_eq_of_agrees hk w hxy hx hy hm hm'

/-- Let `s` be the reduction `S.reduction k` of an element `k` of the lattice stabilizer, and let
`s` agree: the unipotent character takes equal values on integral unipotent `u`, `u'` with
`u s = s u'` after reduction. Here `w` is a chosen place above `M = p₀ p₁`, the product of the two
level primes, with a Boolean that picks this place or its conjugate. Suppose the span of the frame
`f = (e₁,…,e_ϱ,z)` and that of `s f` share a nonzero vector modulo this place. Then `f x = s f y`
modulo it for some `x`, `y` whose entries `μ`, `μ'` at the last index `𝔰.top` are not both `0`. -/
lemma exists_pairOccursInColumnsAt_top_of_meetsAt {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w) :
    ∃ μ μ' : ResField (w.1.snd : FinPlace E),
      (μ ≠ 0 ∨ μ' ≠ 0) ∧
      PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
        𝔰.top := by
  -- Start at the top index of the shared vector and go up to the last index.
  obtain ⟨x, y, hx, hxy⟩ := h_meet
  obtain ⟨j, h_top⟩ := exists_isTopIndex x y
  exact ⟨x j, y j, h_top.ne_zero_or_ne_zero hx,
    PairOccursInColumnsAt.of_le (pairOccursInColumnsAt_succ_of_agree hk w)
    ⟨x, y, hxy, rfl, rfl, h_top.1⟩ j.le_last⟩

/-- Let `s : S.ResidueGL` be a tuple of invertible matrices over the residue fields at the places
`S.chosenPlaces i` (of norm p₀ or p₁). Let `δ : Ô E` have conjugate a unit of `𝔸f E`, and let
`S.reduceAboveM w δ = 0` (reduction modulo `w`, after conjugation if the Boolean of `w` is true) at
each chosen `w` where `s` meets: modulo `w`, the span of the frame (e₁,…,e_ϱ,z) and its image under
`s` share a nonzero vector. Then `S.meetNorm s`, the norm of the product of these places, is at most
the generalised index of the conjugate of `δ`: the inverse of the factor by which it scales Haar
measure, here the order of `Ô / δ Ô`. -/
lemma meetNorm_le_genIndex_star {s : S.ResidueGL} {δ : Ô E} (h_unit : IsUnit (star (δ : 𝔸f E)))
    (h_vanish : ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
      S.MeetsAt s w → S.reduceAboveM w δ = 0) :
    (S.meetNorm s : ℝ) ≤ genIndex (star (δ : 𝔸f E)) := by
  classical
  -- The index is `|Ô / δ|`, and `Ô / δ` maps onto the product of the residue fields at the set `A`
  -- of places where `s` meets.
  have h_index : genIndex (star (δ : 𝔸f E)) = Nat.card (Ô E ⧸ Ideal.span {δ}) := by
    simpa using genIndex_eq_card isOpen_Ô isCompact_Ô δ.property (by simpa using h_unit)
  have h_finite : Finite (Ô E ⧸ Ideal.span {δ}) := finite_of_card_ne_zero
    (Nat.cast_ne_zero.1 (h_index.symm.trans_ne (genIndex_pos h_unit.unit).ne'))
  let A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool) := {w | S.MeetsAt s w}
  let π : Ô E →+* ∀ w : A, ResField w.val.1.snd.val := RingHom.pi fun w ↦ S.reduceAboveM w.val
  have h_onto : Surjective π := fun t ↦ by
    obtain ⟨y, hy⟩ := S.exists_reduceAboveM_eq fun w ↦ if h : w ∈ A then t ⟨w, h⟩ else 0
    exact ⟨y, funext fun w ↦ by simp [π, hy]⟩
  have h_ker : Ideal.span {δ} ≤ RingHom.ker π := by simpa [π, A, funext_iff] using h_vanish
  rw [h_index, Nat.cast_le]
  calc S.meetNorm s = ∏ w ∈ A, S.levelPrime w.1.fst := rfl
    _ = Nat.card (∀ w : A, ResField w.val.1.snd.val) := by
      simp [card_pi, card_resField_eq_levelPrime, ← A.prod_attach]
    _ ≤ Nat.card (Ô E ⧸ Ideal.span {δ}) :=
      card_le_card_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ h_ker h_onto)

variable (𝔰) in
/-- The two indices of the pair of frames `(f | k f)` that belong to the last vector of `f` and to
the last vector of `k f`, listed along the bijection `ρ` of `W` with a set of two elements. -/
def lastIndices (ρ : W ≃ Unit ⊕ Unit) : W → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
  Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ

/-- Let `w` be a chosen place of `E`, with a Boolean that says whether to conjugate first. Let the
reduction of `k` agree: integral unipotent `u`, `u'` with `u k ≡ k u'` have the same unipotent
character. Let `f = (e₁, …, e_ϱ, z)` be the frame, and let the spans of `f` and `k f` share a
nonzero vector modulo `w`. Let `K` be the matrix of `k` over `Ô`, and let `Q = T (f | K f)` for an
integral matrix `T` whose two rows are indexed by `W`. Suppose all columns of `Q` vanish except the
two at the last index of `f` and of `K f`, which `lastIndices 𝔰 ρ` lists. Then the determinant of
these two columns vanishes modulo `w`. -/
lemma reduceAboveM_det_eq_zero_of_meetsAt {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w)
    [Fintype W] [DecidableEq W] (ρ : W ≃ Unit ⊕ Unit) {T : Matrix W 𝔰.BesselIndex (Ô E)}
    {K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (hK : K.map (Ô E).subtype = (k : S.GFin).val.val)
    {Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E)}
    (hQ : Q = T * (frameImage 1).fromCols (frameImage K))
    (h_left : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0)
    (h_right : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0) :
    S.reduceAboveM w (Q.submatrix id (lastIndices 𝔰 ρ)).det = 0 := by
  by_contra h_ne
  obtain ⟨μ, μ', h_not_both, x, y, hxy, rfl, rfl, -⟩ :
      ∃ μ μ' : ResField (w.1.snd : FinPlace E), (μ ≠ 0 ∨ μ' ≠ 0) ∧
        PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
          𝔰.top :=
    exists_pairOccursInColumnsAt_top_of_meetsAt hk h_meet
  have h_red : S.actionAt (S.reduction k) w = K.map (S.reduceAboveM w) := by
    rw [actionAt_reduction]
    ext a b
    exact congrArg (S.reduceAboveM w) (Subtype.ext (congrFun₂ hK a b).symm)
  rw [h_red] at hxy
  -- Modulo `w`, `Q` kills `(x, -y)`, and only the two last columns of `Q` take part in the product.
  have h_ker : Q.map (S.reduceAboveM w) *ᵥ (x ⊕ᵥ -y) = 0 := by
    simp [hQ, ← mulVec_mulVec, ← submatrix_map, mulVec_neg, hxy, fromCols_map,
      -Bool.cond_eq_ite]
  have h_ker_last : (S.reduceAboveM w).mapMatrix (Q.submatrix id (lastIndices 𝔰 ρ)) *ᵥ
      ((x ⊕ᵥ -y) ∘ lastIndices 𝔰 ρ) = 0 := by
    simpa [funext_iff, mulVec_eq_sum, sum_univ_castSucc, reindex_equiv ρ.symm, lastIndices, h_left,
      h_right] using h_ker
  have h_last : x 𝔰.top = 0 ∧ y 𝔰.top = 0 := by
    simpa [lastIndices, funext_iff, reindex_equiv ρ.symm] using
      eq_zero_of_mulVec_eq_zero (by rwa [← RingHom.map_det]) h_ker_last
  exact not_and_or.2 h_not_both h_last

/-- Let `k` stabilize the lattice, and let its reduction agree: integral unipotent `u`, `u'` with
`u k ≡ k u'` modulo `M`, the product of the two level primes, have the same unipotent character. Let
`t` be an integral matrix whose two columns are indexed by `W`. Let `P = (f | k f)ᴴ t`, where
`framePair k` is the matrix `(f | k f)` of the frame `f = (e₁, …, e_ϱ, z)` and its image. Suppose
all rows of `P` vanish except the two at the last index of `f` and of `k f`, which `lastIndices 𝔰 ρ`
lists, and that their determinant is a unit of the finite adeles. Then `meetNorm`, the norm of the
product of the places above `M` modulo which the spans of `f` and `k f` share a nonzero vector, is
at most the generalised index `genIndex` of the determinant: the inverse of the factor by which it
scales Haar measure. -/
lemma meetNorm_le_genIndex_det {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det) :
    (S.meetNorm (S.reduction k) : ℝ) ≤
      genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det := by
  -- The determinant is the conjugate of an integral `δ` that vanishes at each place where the
  -- frames meet. `T`, `K` and `Q` are `tᴴ`, `k` and `Pᴴ = tᴴ (f | k f)` as matrices over `Ô`.
  let T : Matrix W 𝔰.BesselIndex (Ô E) := of fun i j ↦ ⟨tᴴ i j, ht.conjTranspose i j⟩
  let K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) :=
    (map (RingHom.id (Ô E)) ⟨k.val.val, k.property⟩).val
  let Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E) :=
    T * (frameImage 1).fromCols (frameImage K)
  have hT : T.map (Ô E).subtype = tᴴ := rfl
  have hK : K.map (Ô E).subtype = k.val.val.val := rfl
  have hP : (framePair k.val)ᴴ * t = (Q.map (Ô E).subtype)ᴴ := by
    rw [← conjTranspose_conjTranspose t, ← conjTranspose_mul, Matrix.map_mul, hT, fromCols_map,
      ← submatrix_map, ← submatrix_map, hK, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hP] at h_zero h_unit ⊢
  obtain ⟨h_left, h_right⟩ : (∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0) ∧
      ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0 := by
    simpa [← ext_iff] using h_zero
  let δ : Ô E := (Q.submatrix id (lastIndices 𝔰 ρ)).det
  have h_det : ((Q.map (Ô E).subtype)ᴴ.submatrix (lastIndices 𝔰 ρ) id).det = star (δ : 𝔸f E) := by
    rw [← conjTranspose_submatrix, det_conjTranspose, submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Subring.subtype_apply]
  rw [h_det] at h_unit ⊢
  exact meetNorm_le_genIndex_star h_unit fun w h_meet ↦
    reduceAboveM_det_eq_zero_of_meetsAt hk h_meet ρ hK rfl h_left h_right

/-- Let `k` stabilize the lattice, and let its reduction agree. Let `t` be an integral matrix with
two columns, and let `P = (f | k f)ᴴ t` for the frame `f`. Suppose all rows of `P` vanish except the
two at the last index of `f` and of `k f`, which `lastIndices 𝔰 ρ` lists, and that their determinant
is a unit of the finite adeles. Let `x` be at most `meetNorm`, the norm of the product of the places
above `M` modulo which the spans of `f` and `k f` share a nonzero vector. Then `x` is at most the
generalised index of the determinant. -/
lemma le_genIndex_det_of_le_meetNorm {k : S.latticeStabilizer} {x : ℕ}
    (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det)
    (h_le : x ≤ S.meetNorm (S.reduction k)) :
    (x : ℝ) ≤ genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det :=
  (Nat.cast_le.2 h_le).trans (meetNorm_le_genIndex_det hk ht h_zero ρ h_unit)

end New.Filling

/-! ## The cell rank of a term whose characters agree -/

namespace New.Filling
open Matrix Fin Set
open scoped Classical

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}

/-- Let the characters of `γ` agree, and let `j` be the least index from which on one pair `(ζ, 1)`
with `ζ ζ̄ = 1` occurs as the coefficients of a common vector at all indices. Then a nonzero common
vector, with coordinates `x` in the frame `f` and `y` in `γ f`, has nonzero coordinates in both
frames at some index `l ≥ j`. -/
lemma CharsAgree.exists_coords_ne_zero_of_common_vector (h_agree : S.CharsAgree γ) {j : ℕ}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j) {x y : Fin (𝔰.ϱ + 1) → E}
    (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y) (hx : x ≠ 0) :
    ∃ l : Fin (𝔰.ϱ + 1), j ≤ l.val ∧ x l ≠ 0 ∧ y l ≠ 0 := by
  -- Let `l` be the top index of the vector. Scale the pair at `l` to `(ζ, 1)`; it occurs at all
  -- higher indices.
  obtain ⟨l, h_top⟩ := exists_isTopIndex x y
  have h_norm : x l * star (x l) = y l * star (y l) := h_agree.mul_star_eq_of_isTopIndex hxy h_top
  have h_ne : x l * star (x l) ≠ 0 := h_agree.mul_star_ne_zero_of_isTopIndex hxy hx h_top
  have hyl : y l ≠ 0 := left_ne_zero_of_mul (h_norm.symm.trans_ne h_ne)
  let ζ : E := (y l)⁻¹ * x l
  have h_pair : PairOccursAt γ ζ 1 l :=
    ⟨(y l)⁻¹ • x, (y l)⁻¹ • y, by rw [mulVec_smul, mulVec_smul, hxy], rfl,
      inv_mul_cancel₀ hyl, fun b hb ↦ by simp [h_top.1 b hb]⟩
  have hζ : ζ * star ζ = 1 := by simpa using h_agree.mul_star_eq_of_pairOccursAt h_pair
  have h_from : NormOnePairOccursFrom l.val γ :=
    ⟨ζ, hζ, fun _ ha ↦ h_agree.pairOccursAt_mono h_pair ha⟩
  exact ⟨l, h_least.2 h_from, left_ne_zero_of_mul h_ne, hyl⟩

/-- Let the characters of `γ` agree: `S.unipotentChar` takes equal values on rational unipotent `u`,
`u'` with `u γ = γ u'`. Let `f = (e₁, …, e_ϱ, z)` be the frame. Let `j` be the least index such that
one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs as the coefficients of a vector common to the flags of `f`
and of `γ f` at all indices from `j` on. The matrix `S.frameProducts γ` has the entries
`h(f_a, γ f_b)`, where `h` is the hermitian form of the space, with Gram matrix `S.ratGram`. If
`j ≤ 𝔰.ϱ`, the leading minor of order `j` of this matrix is nonzero. -/
lemma CharsAgree.leadingMinor_ne_zero (h_agree : S.CharsAgree γ) {j : Fin (𝔰.ϱ + 2)}
    (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) (hj : j.val ≤ 𝔰.ϱ) :
    leadingMinor (S.frameProducts γ) j ≠ 0 := by
  -- Otherwise some `y ≠ 0` vanishes from `j` on and is killed by the first `j` rows.
  intro h_det
  obtain ⟨y, hy_ne, hy⟩ : ∃ y ≠ 0, paddedLeading j (S.frameProducts γ) *ᵥ y = 0 :=
    exists_mulVec_eq_zero_iff.2 (det_paddedLeading.trans h_det)
  have h_rows (a : Fin (𝔰.ϱ + 1)) (ha : a.val < j.val) : (S.frameProducts γ *ᵥ y) a = 0 := by
    simpa [paddedLeading, ha, mulVec, dotProduct] using congrFun hy a
  have h_above (a : Fin (𝔰.ϱ + 1)) (ha : j.val ≤ a.val) : y a = 0 := by
    simpa [paddedLeading, ha.not_gt, mulVec, dotProduct] using congrFun hy a
  -- The remaining rows kill `y` too. For any `w`, some vector shared by `f` and `γ⁻¹ f` has the
  -- coordinates `star w` from `j` on; its pairing with `y` is a multiple of `y 𝔰.top = 0`.
  have h_products : S.frameProducts γ *ᵥ y = 0 := by
    refine dotProduct_eq_zero _ fun w ↦ ?_
    obtain ⟨Y, X, hX, hYX⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_least.1.inv (star w)
    have h_pair : star X ⬝ᵥ S.frameProducts γ *ᵥ y = -(S.N * star (Y 𝔰.top) * y 𝔰.top) := by
      simpa [star_mulVec_dotProduct] using
        congrArg (star · ⬝ᵥ y) (frameProducts_mulVec_of_frameImage_eq hYX)
    rw [h_above 𝔰.top hj, mul_zero, neg_zero] at h_pair
    rw [← h_pair, dotProduct_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ha | ha := lt_or_ge a.val j.val
    · simp [h_rows a ha]
    · simp [hX a ha]
  -- So `γ f y` lies in the span of the frame `f`, although `y` vanishes from `j` on.
  obtain ⟨x, hxy⟩ := exists_frameImage_eq_of_frameProducts_mulVec_eq_zero h_products
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy_ne (frameImage_mulVec_eq_zero_iff.1 (by simpa using hxy.symm))
  obtain ⟨l, hl, -, hyl⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  exact hyl (h_above l hl)

/-- Let the characters of `γ` agree, and let `S.termDisc γ = 0`, which says that the spans of the
frame `f` and of `γ f` share a nonzero vector. Then `γ` has a cell rank `j`. That is, for one `ζ`
with `ζ ζ̄ = 1` the flags of `f` and of `γ f` share a vector with coefficients `ζ`, `1` at each
index from `j` on; the leading minor of order `j` of the matrix `S.frameProducts γ` of hermitian
products `h(f_a, γ f_b)` is nonzero; and `j ≤ ϱ`. -/
lemma CharsAgree.exists_hasCellRank (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) :
    ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j γ := by
  -- Take the least index `j` from which a norm-one pair occurs; the condition from `ϱ + 1` on is
  -- empty, as no index reaches it.
  have h_empty : NormOnePairOccursFrom (𝔰.ϱ + 1) γ :=
    ⟨1, by simp, fun a ha ↦ absurd a.isLt ha.not_gt⟩
  obtain ⟨j, h_least⟩ : ∃ j : ℕ, IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j :=
    ⟨_, Nat.isLeast_find ⟨_, h_empty⟩⟩
  -- The two frames share a nonzero vector, so `j ≤ ϱ`.
  obtain ⟨x, y, hy, hxy⟩ := termDisc_eq_zero_iff_exists.1 h_disc
  have hx : x ≠ 0 := fun h ↦ hy (frameImage_mulVec_eq_zero_iff.1 (by rw [← hxy, h, mulVec_zero]))
  obtain ⟨l, hl, -⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hxy hx
  have hj : j ≤ 𝔰.ϱ := hl.trans l.is_le
  exact ⟨⟨j, by lia⟩, h_least.1, h_agree.leadingMinor_ne_zero h_least hj, by simp [hj, h_disc]⟩

end New.Filling

end

end GrhPort0

-- New.Spanning.Unfolding.TermStructure
section GrhPort1

/-!
# The structure of a term

An element `γ` gives two frames, with the spans `A⁺` and `γ A⁺`, and two isotropic spaces `A` and
`γ A` with the intersection `I_γ`. This file describes `A⁺_γ = A⁺ + γ A⁺`, its radical and its
orthogonal complement, which modulo `I_γ` is isometric to `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` by the map
`framePerpToX₀`. For an element that agrees and has `gr(γ) = 0` it proves that `A = A_{≤j} ⊕ I_γ`
and `γ A = γ A_{≤j} ⊕ I_γ` for `j = n - 1 - rk I_γ`, and that `j` is the cell rank of `γ`. It also
shows that `I_{u γ u'} = u I_γ` for `u`, `u'` in the unipotent group `U₀`, and that agreement
depends only on the double coset `U₀ γ U₀`. Finally it defines the set `Γ*` (`remainingTerms`) of
the terms that are left for the estimate of the second moment.

Here `n = ϱ + 1`, the frame is `e_1, …, e_{n-1}, z_N` (indexed from `0` in the code), `A` is spanned
by `e_1, …, e_{n-1}`, `A⁺ = A + E z_N`, and `A_{≤j}` is spanned by the first `j` vectors of the
frame. The space has rank `r` and `A^⊥ / A = X₀ ⊥ E z_N` with `X₀` of rank `k`. For `y` orthogonal
to `A` and `γ A` the classes of `y` and `γ⁻¹ y` are `y₀ + λ' z_N` and `y₀' + λ z_N`. A pair
`(μ, μ')` occurs at an index `a` if the two frames share a vector with coefficients `μ`, `μ'` at `a`
and `0` above `a`. In names, `_one` and `_coe` after a word for a span, as in `isotropicSpan_one`
and `flagSpan_coe`, refer to the frames `e_•` and `γ e_•`. The hypothesis `HasPrimitiveRoot5040 E`
says that `E` contains a primitive root of unity of order `5040`.

Notions from other files:
* `linkIsometry γ` is the link isometry `Υ_γ` of `X₀ ⊥ E z⁺` with `y₀ + λ z⁺ ↦ y₀' + λ' z⁺`.
* `termDisc γ` is `gr(γ) = |δ_n|² - N² |δ_{n-1}|²` for the leading minors `δ_j` of the matrix
  `frameProducts γ` of products of the two frames.
* `CharsAgree γ` (`γ` agrees) says that the character `unipotentChar` takes the same value at
  rational `u`, `u'` in `U₀` whenever `u γ = γ u'`.
* `HasCellRank j γ` says that one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs at all indices `a ≥ j`
  (`NormOnePairOccursFrom j γ`), that `δ_j ≠ 0`, and that `j = n` exactly when `gr(γ) ≠ 0`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for related work.
-/

noncomputable section

open Matrix Module Fin Sum Function

namespace New

/-- For an injection `e`, a vector `v` is a combination of the columns of `P` with indices in the
range of `e` if and only if it is a combination of all columns of `P` whose coefficients vanish
outside that range. -/
lemma mem_colSpan_submatrix {F m n n' : Type} [Field F] [Fintype n] [Fintype n']
    {P : Matrix m n F} {e : n' → n} (he : Injective e) {v : m → F} :
    v ∈ colSpan (P.submatrix id e) ↔
      ∃ x : n → F, (∀ a : n, a ∉ Set.range e → x a = 0) ∧ P *ᵥ x = v := by
  have h_sum (x : n → F) (hx : ∀ a ∉ Set.range e, x a = 0) :
      P.submatrix id e *ᵥ (x ∘ e) = P *ᵥ x :=
    funext fun i ↦ Fintype.sum_of_injective e he _ _ (fun a ha ↦ by simp [hx a ha]) fun _ ↦ rfl
  refine ⟨?_, fun ⟨x, hx, hv⟩ ↦ ⟨x ∘ e, (h_sum x hx).trans hv⟩⟩
  rintro ⟨c, rfl⟩
  have h_zero (a : n) (ha : a ∉ Set.range e) : extend e c 0 a = 0 := extend_apply' c _ a ha
  exact ⟨extend e c 0, h_zero, by rw [← h_sum _ h_zero, extend_comp he, mulVecLin_apply]⟩

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

/-! ### The sum of the two frames and its orthogonal complement -/

/-- The space `A⁺_γ = A⁺ + γ A⁺`, where `A⁺` is the span of the frame `e_1, …, e_ϱ, z_N`. -/
def frameSum (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  colSpan (frameImage 1) ⊔ colSpan (frameImage γ.val.val)

/-- The space `(A⁺_γ)^⊥` of the vectors orthogonal to both frames for the form `S.ratGram`. -/
def framePerp (γ : S.G E) : Submodule E (𝔰.BesselIndex → E) :=
  ((framePair γ)ᴴ * S.ratGram).mulVecLin.ker

variable (E 𝔰) in
/-- The inclusion of `X₀` in `X₀ ⊥ E z⁺`. -/
def inclPositive : (𝔰.κ → E) →ₗ[E] (𝔰.MiddleIndex → E) where
  toFun v := v ⊕ᵥ 0
  map_add' v w := by rw [← elim_add_add, add_zero]
  map_smul' c v := by ext (i | i) <;> simp

/-- The space `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` of the vectors of `X₀` that the link maps into `X₀`. -/
def linkedX₀ (γ : S.G E) : Submodule E (𝔰.κ → E) :=
  (inclPositive E 𝔰).range.comap (linkIsometry γ ∘ₗ inclPositive E 𝔰)

/-- The map `y ↦ y₀` from `(A⁺_γ)^⊥` to `X₀`. -/
def framePerpToX₀ (γ : S.G E) : framePerp γ →ₗ[E] (𝔰.κ → E) :=
  (LinearMap.funLeft E E 𝔰.indexX₀).domRestrict (framePerp γ)

lemma framePerpToX₀_apply (y : framePerp γ) : framePerpToX₀ γ y = y.val ∘ 𝔰.indexX₀ := rfl

lemma mem_commonIsotropic_iff :
    y ∈ commonIsotropic γ ↔ y ∈ isotropicSpan 1 ∧ y ∈ isotropicSpan γ.val.val :=
  Submodule.mem_inf

lemma commonIsotropic_le_isotropicSpan_one (γ : S.G E) : commonIsotropic γ ≤ isotropicSpan 1 :=
  inf_le_left

lemma commonIsotropic_le_isotropicSpan_coe (γ : S.G E) :
    commonIsotropic γ ≤ isotropicSpan γ.val.val :=
  inf_le_right

omit [CMType E] in
/-- A vector of `X₀ ⊥ E z⁺` lies in `X₀` if and only if its coefficient at `z⁺` vanishes. -/
lemma mem_range_inclPositive {a : 𝔰.MiddleIndex → E} :
    a ∈ (inclPositive E 𝔰).range ↔ a (inr ()) = 0 := by
  refine ⟨?_, fun ha ↦ ⟨a ∘ inl, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    rfl
  · ext (i | i)
    exacts [rfl, ha.symm]

/-- A vector `v` of `X₀` lies in `X₀^γ` if and only if its image `Υ_γ v` under the link isometry has
the coefficient `0` at `z⁺`. -/
lemma mem_linkedX₀ : v ∈ linkedX₀ γ ↔ linkIsometry γ (v ⊕ᵥ 0) (inr ()) = 0 := by
  rw [linkedX₀, Submodule.mem_comap, mem_range_inclPositive]
  rfl

/-- The columns of `framePair γ`, namely the frame `e_1, …, e_ϱ, z_N` and its image under `γ`, span
`A⁺_γ = A⁺ + γ A⁺` (`frameSum γ`). -/
lemma colSpan_framePair (γ : S.G E) : colSpan (framePair γ) = frameSum γ := by
  rw [frameSum, framePair, colSpan_fromCols]

/-- A vector `y` lies in `framePerp γ` if and only if its product, for the form `S.ratGram`, with
each vector of `frameSum γ = A⁺ + γ A⁺` vanishes. Here `A⁺ = ⟨e_1, …, e_ϱ, z_N⟩`. -/
lemma mem_framePerp_iff_orthogonal :
    y ∈ framePerp γ ↔ ∀ w ∈ frameSum γ, star w ⬝ᵥ S.ratGram *ᵥ y = 0 := by
  have h_form (c : Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) → E) :
      star (framePair γ *ᵥ c) ⬝ᵥ S.ratGram *ᵥ y =
        star c ⬝ᵥ ((framePair γ)ᴴ * S.ratGram) *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← colSpan_framePair, framePerp, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hy ↦ dotProduct_eq_zero _ fun c ↦ ?_⟩
  · rintro hy _ ⟨c, rfl⟩
    rw [mulVecLin_apply, h_form, hy, dotProduct_zero]
  · rw [dotProduct_comm, ← star_star c, ← h_form]
    exact hy _ ⟨star c, rfl⟩

/-- For the coefficients `x` of a combination of the frame `e_1, …, e_ϱ, z_N`, the product, for the
form `S.ratGram`, of this combination with `y` is the sum of `x̄_a y(e*_a)` over `a ≤ ϱ` minus
`N x̄_z y(z)`, where `x_z` is the last coefficient and `y(·)` are coordinates of `y`. -/
lemma form_frameImage_one (x : Fin (𝔰.ϱ + 1) → E) (y : 𝔰.BesselIndex → E) :
    star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      ∑ a : Fin 𝔰.ϱ, star (x a.castSucc) * y (eStar a) - S.N * (star (x 𝔰.top) * y 𝔰.z) := by
  rw [frameImage_one_mulVec, splitGram_mulVec]
  simp [dotProduct, mulVec, Shape.middleGram, init, sub_eq_add_neg, mul_left_comm]

/-- For the form `S.ratGram`, the product of a combination with coefficients `x` of the frame
`frameImage γ` with `y` equals the product of the same combination of the frame `frameImage 1` with
`γ⁻¹ y`. -/
lemma form_frameImage_coe (x : Fin (𝔰.ϱ + 1) → E) (y : 𝔰.BesselIndex → E) :
    star (frameImage γ.val.val *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ γ⁻¹.val.val *ᵥ y := by
  rw [← U.form_mulVec_mulVec γ (frameImage 1 *ᵥ x), frameImage_mulVec γ.val.val]
  simp

/-- A vector `y` is orthogonal, for the form `S.ratGram`, to the span `A⁺` of the frame
`e_1, …, e_ϱ, z_N` (the columns of `frameImage 1`) if and only if its coordinates at the dual
vectors `e*_a` and at `z_N` vanish. -/
lemma orthogonal_frame_iff :
    (∀ x : Fin (𝔰.ϱ + 1) → E, star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y = 0) ↔
      (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧ y 𝔰.z = 0 := by
  simp only [form_frameImage_one]
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, ?_⟩, fun ⟨h_dual, h_z⟩ x ↦ by simp [h_dual, h_z]⟩
  · -- The vector `e_a` reads off the coordinate at `e*_a`.
    simpa [Pi.single_apply, castSucc_inj, (castSucc_ne_last a).symm, apply_ite star]
      using h (Pi.single a.castSucc 1)
  · -- The vector `z_N` has the norm `-N ≠ 0`.
    simpa [Pi.single_apply, castSucc_ne_last, S.N_prime.ne_zero] using h (Pi.single 𝔰.top 1)

/-- Let `A⁺_γ = A⁺ + γ A⁺`, where `A⁺ = ⟨e_1, …, e_ϱ, z_N⟩`, and take orthogonal complements for the
hermitian form `S.ratGram`. A vector `y` lies in `(A⁺_γ)^⊥` if and only if it is orthogonal to
`A = ⟨e_1, …, e_ϱ⟩` and to `γ A` and both `λ' = 0` and `λ = 0`. -/
lemma mem_framePerp :
    y ∈ framePerp γ ↔ y ∈ isotropicPerp γ ∧ y 𝔰.z = 0 ∧ (γ⁻¹.val.val *ᵥ y) 𝔰.z = 0 := by
  have h_split : y ∈ framePerp γ ↔
      (∀ x : Fin (𝔰.ϱ + 1) → E, star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y = 0) ∧
      ∀ x : Fin (𝔰.ϱ + 1) → E, star (frameImage γ.val.val *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y = 0 := by
    rw [mem_framePerp_iff_orthogonal, frameSum]
    refine ⟨fun h ↦ ⟨fun x ↦ h _ (Submodule.mem_sup_left ⟨x, rfl⟩),
      fun x ↦ h _ (Submodule.mem_sup_right ⟨x, rfl⟩)⟩, fun ⟨h_one, h_coe⟩ w hw ↦ ?_⟩
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    simp [add_dotProduct, h_one, h_coe]
  simp only [h_split, form_frameImage_coe, orthogonal_frame_iff, mem_isotropicPerp]
  exact and_and_and_comm

/-- For `y` in `(A⁺_γ)^⊥` the link isometry `Υ_γ` sends the `X₀`-part of `y` to the `X₀`-part of
`γ⁻¹ y`. -/
lemma linkIsometry_comp_indexX₀ (hy : y ∈ framePerp γ) :
    linkIsometry γ ((y ∘ 𝔰.indexX₀) ⊕ᵥ 0) = ((γ⁻¹.val.val *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ 0 := by
  obtain ⟨hy_perp, hy_z, hγy_z⟩ := mem_framePerp.1 hy
  have h_image : linkIsometry γ (linkSource E 𝔰 (linkMatrix γ *ᵥ y)) =
      linkTarget E 𝔰 (linkMatrix γ *ᵥ y) :=
    linkIsometry_linkSource (linkMatrix_mulVec_mem_link hy_perp)
  rwa [linkSource_linkMatrix_mulVec, linkTarget_linkMatrix_mulVec, hy_z, hγy_z] at h_image

/-- Let `Υ_γ` be the link isometry of `X₀ ⊥ E z⁺`, where `z⁺` is a vector of norm `N`: for `y`
orthogonal to `A` and `γ A` it sends `y₀ + λ z⁺` to `y₀' + λ' z⁺`, where `y₀`, `y₀'` are the
`X₀`-parts of `y`, `γ⁻¹ y` and `λ'`, `λ` their coordinates at `z_N`. Then every `v` in `X₀` is the
`X₀`-part of some such `y` with `λ = 0`, and the coefficient of `Υ_γ v` at `z⁺` is `λ'`. -/
lemma exists_mem_isotropicPerp_comp_eq (γ : S.G E) (v : 𝔰.κ → E) :
    ∃ y ∈ isotropicPerp γ, y ∘ 𝔰.indexX₀ = v ∧ (γ⁻¹.val.val *ᵥ y) 𝔰.z = 0 ∧
      linkIsometry γ (v ⊕ᵥ 0) (inr ()) = y 𝔰.z := by
  obtain ⟨⟨y, hy⟩, h_source⟩ : ∃ y : isotropicPerp γ, perpToPositive γ y = v ⊕ᵥ 0 :=
    (ker_perpToPositive_and_surjective γ).2.2 _
  rw [perpToPositive_apply] at h_source
  have h_link : linkIsometry γ (v ⊕ᵥ 0) = linkTarget E 𝔰 (linkMatrix γ *ᵥ y) := by
    rw [← h_source, linkIsometry_linkSource (linkMatrix_mulVec_mem_link hy)]
  rw [linkSource_linkMatrix_mulVec] at h_source
  refine ⟨y, hy, funext fun i ↦ congrFun h_source (inl i), congrFun h_source (inr ()), ?_⟩
  rw [h_link, linkTarget_linkMatrix_mulVec, elim_inr]

/-- The image of the map `framePerpToX₀ γ` (`y ↦ y₀`, taking the coordinates in `X₀`) is
`linkedX₀ γ`. The map is defined on `(A⁺_γ)^⊥`, the vectors orthogonal for `S.ratGram` to the frame
`e_1, …, e_ϱ, z_N` and to its image under `γ`. The space `linkedX₀ γ` = `X₀^γ` consists of the
vectors of `X₀` that the link isometry maps into `X₀`. -/
theorem range_framePerpToX₀ (γ : S.G E) : (framePerpToX₀ γ).range = linkedX₀ γ := by
  ext v
  rw [mem_linkedX₀]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    rw [framePerpToX₀_apply, linkIsometry_comp_indexX₀ hy, elim_inr, Pi.zero_apply]
  · obtain ⟨y, hy_perp, hy_X₀, hγy_z, h_link⟩ := exists_mem_isotropicPerp_comp_eq γ v
    exact ⟨⟨y, mem_framePerp.2 ⟨hy_perp, h_link.symm.trans hv, hγy_z⟩⟩, hy_X₀⟩

/-- The map `y ↦ y₀` from `(A⁺_γ)^⊥` to `X₀` sends the form `S.ratGram` of the whole space to the
standard hermitian product of `X₀`. -/
theorem form_framePerpToX₀ (y y' : framePerp γ) :
    star (framePerpToX₀ γ y) ⬝ᵥ framePerpToX₀ γ y' = star y.val ⬝ᵥ S.ratGram *ᵥ y'.val := by
  obtain ⟨hy_perp, hy_z, -⟩ := mem_framePerp.1 y.2
  obtain ⟨hy_dual, -⟩ := mem_isotropicPerp.1 hy_perp
  obtain ⟨hy'_dual, -⟩ := mem_isotropicPerp.1 (mem_framePerp.1 y'.2).1
  -- The product of `y` and `y'` is that of their middle blocks, and the `z_N`-part of `y` vanishes.
  rw [ratGram_form_of_eStar_eq_zero hy_dual hy'_dual, dotProduct_ratMiddle_mulVec_eq_sum_sub, hy_z]
  simp [framePerpToX₀_apply, dotProduct]

/-- The space `I_γ = A ∩ γ A` is orthogonal to both frames. -/
lemma commonIsotropic_le_framePerp (γ : S.G E) : commonIsotropic γ ≤ framePerp γ := by
  intro y hy
  obtain ⟨hy_perp, h_zero⟩ := mem_commonIsotropic.1 hy
  simp only [linkMatrix_mulVec, funext_iff] at h_zero
  exact mem_framePerp.2 ⟨hy_perp, h_zero (inl (inr ())), h_zero (inr (inr ()))⟩

/-- For `γ` in the group `S.G E`, the kernel of `framePerpToX₀ γ` is `commonIsotropic γ = A ∩ γ A`,
seen inside `framePerp γ`. -/
theorem ker_framePerpToX₀ (γ : S.G E) :
    (framePerpToX₀ γ).ker = (commonIsotropic γ).submoduleOf (framePerp γ) := by
  ext ⟨y, hy⟩
  obtain ⟨hy_perp, -, hγy_z⟩ := mem_framePerp.1 hy
  obtain ⟨-, h_ker, -⟩ := ker_perpToPositive_and_surjective γ
  -- As `λ = 0`, the image `y₀ + λ z⁺` of `y` vanishes if and only if `y₀` does.
  calc (⟨y, hy⟩ : framePerp γ) ∈ (framePerpToX₀ γ).ker
    _ ↔ (⟨y, hy_perp⟩ : isotropicPerp γ) ∈ (perpToPositive γ).ker := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, framePerpToX₀_apply, perpToPositive_apply,
        linkSource_linkMatrix_mulVec, hγy_z]
      simp [funext_iff]
    _ ↔ (⟨y, hy⟩ : framePerp γ) ∈ (commonIsotropic γ).submoduleOf (framePerp γ) := by
      simp [h_ker, Submodule.submoduleOf]

/-- A vector `y` of `framePerp γ = (A⁺_γ)^⊥` is isotropic for the form `S.ratGram` if and only if it
lies in `commonIsotropic γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. -/
lemma form_self_eq_zero_iff_mem_commonIsotropic (hy : y ∈ framePerp γ) :
    star y ⬝ᵥ S.ratGram *ᵥ y = 0 ↔ y ∈ commonIsotropic γ := by
  have h_ker : framePerpToX₀ γ ⟨y, hy⟩ = 0 ↔ y ∈ commonIsotropic γ := by
    simp [← LinearMap.mem_ker, ker_framePerpToX₀, Submodule.submoduleOf]
  rw [← h_ker, ← form_framePerpToX₀ ⟨y, hy⟩ ⟨y, hy⟩]
  refine ⟨fun h_norm ↦ ?_, fun h ↦ by rw [h, dotProduct_zero]⟩
  -- The form of `X₀ ⊥ E z⁺` has no nonzero isotropic vector, hence neither has that of `X₀`.
  have h_zero : (framePerpToX₀ γ ⟨y, hy⟩ ⊕ᵥ 0 : 𝔰.MiddleIndex → E) = 0 :=
    eq_zero_of_positiveGram_form_eq_zero (S := S)
      (by rw [dotProduct_positiveGram_mulVec_eq_sum_add]; simpa [dotProduct] using h_norm)
  exact funext fun i ↦ congrFun h_zero (inl i)

omit [CMType E] in
/-- The space `M A`, spanned by `M e_1, …, M e_ϱ`, lies in `M A⁺`, the span of the columns of
`frameImage M`, which are the images under `M` of the frame `e_1, …, e_ϱ, z`. -/
lemma isotropicSpan_le_colSpan_frameImage (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :
    isotropicSpan M ≤ colSpan (frameImage M) := by
  intro w hw
  exact ((mem_colSpan_submatrix (castSucc_injective 𝔰.ϱ)).1 hw).imp fun x hx ↦ hx.2

lemma commonIsotropic_le_colSpan_frameImage_one (γ : S.G E) :
    commonIsotropic γ ≤ colSpan (frameImage 1) :=
  (commonIsotropic_le_isotropicSpan_one γ).trans (isotropicSpan_le_colSpan_frameImage 1)

lemma commonIsotropic_le_colSpan_frameImage_coe (γ : S.G E) :
    commonIsotropic γ ≤ colSpan (frameImage γ.val.val) :=
  (commonIsotropic_le_isotropicSpan_coe γ).trans (isotropicSpan_le_colSpan_frameImage γ.val.val)

/-- The space `I_γ = A ∩ γ A` is the radical of `A⁺_γ = A⁺ + γ A⁺`, that is, the intersection of
`A⁺_γ` with its orthogonal complement. -/
theorem frameSum_inf_framePerp (γ : S.G E) : frameSum γ ⊓ framePerp γ = commonIsotropic γ := by
  refine le_antisymm ?_ (le_inf ?_ (commonIsotropic_le_framePerp γ))
  · rintro y ⟨h_sum, h_perp⟩
    exact (form_self_eq_zero_iff_mem_commonIsotropic h_perp).1
      (mem_framePerp_iff_orthogonal.1 h_perp y h_sum)
  · exact le_sup_of_le_left (commonIsotropic_le_colSpan_frameImage_one γ)

/-- A vector `p` on two copies of the middle coordinates lies in the kernel of
`zRowBlockDiagonal (S.ratMiddle E)` (two copies of the `z`-row of the Gram matrix) if and only if
both `z`-coordinates of `p` are `0`. -/
lemma mem_ker_zRowBlockDiagonal {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} :
    p ∈ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker ↔
      p (inl (inr ())) = 0 ∧ p (inr (inr ())) = 0 := by
  simp [funext_iff, Shape.middleGram, mulVec, dotProduct, S.N_prime.ne_zero]

/-- For `γ`, `γ'` in the rational unitary group `S.G E` and a vector `v` of the definite space `X₀`,
`v` lies in `commonLink γ γ'` if and only if two conditions hold. The first condition is that `v`
lies in `linkedX₀ γ`, the vectors of `X₀` that `linkIsometry γ` maps into `X₀`. The second is that
the isometries `linkIsometry γ` and `linkIsometry γ'` of `X₀ ⊥ E z⁺` agree at `v ⊕ᵥ 0`, the vector
with `X₀`-part `v` and zero `z⁺`-coordinate. -/
theorem mem_commonLink : v ∈ commonLink γ γ' ↔
    v ∈ linkedX₀ γ ∧ linkIsometry γ (v ⊕ᵥ 0) = linkIsometry γ' (v ⊕ᵥ 0) := by
  -- A pair orthogonal to `z_N` in both links is determined by its image `v` under `linkSource`.
  rw [mem_linkedX₀]
  constructor
  · rintro ⟨p, ⟨⟨hp, hp'⟩, hp_ker⟩, rfl⟩
    obtain ⟨h_left, h_right⟩ := mem_ker_zRowBlockDiagonal.1 hp_ker
    have h_source : LinearMap.funLeft E E (inl ∘ inl) p ⊕ᵥ 0 = linkSource E 𝔰 p := by
      ext (i | i)
      exacts [rfl, h_right.symm]
    rw [h_source, linkIsometry_linkSource hp, linkIsometry_linkSource hp']
    exact ⟨h_left, rfl⟩
  · rintro ⟨hv, h_eq⟩
    obtain ⟨p, hp, h_source⟩ := exists_mem_link_linkSource_eq γ (v ⊕ᵥ 0)
    have h_target : linkIsometry γ (v ⊕ᵥ 0) = linkTarget E 𝔰 p := by
      rw [← h_source, linkIsometry_linkSource hp]
    have hp' : p ∈ link γ' := by rw [mem_link_iff_linkIsometry, h_source, ← h_eq, h_target]
    exact ⟨p, ⟨⟨hp, hp'⟩, mem_ker_zRowBlockDiagonal.2
      ⟨(congrFun h_target (inr ())).symm.trans hv, congrFun h_source (inr ())⟩⟩,
      funext fun i ↦ congrFun h_source (inl i)⟩

/-- For `γ' = γ` the condition `Υ_γ v = Υ_γ' v` always holds, so `commonLink γ γ` is `X₀^γ`. -/
theorem commonLink_self (γ : S.G E) : commonLink γ γ = linkedX₀ γ :=
  Submodule.ext fun _ ↦ mem_commonLink.trans (and_iff_left rfl)

/-- The space `commonLink γ γ'` lies in `X₀^γ ∩ X₀^γ'`. It consists of the `x` in `X₀` that are the
`X₀`-coordinates of the first vector of a pair of middle vectors that are orthogonal to `z` and lie
in the links of both `γ` and `γ'`. -/
lemma commonLink_le_linkedX₀_inf (γ γ' : S.G E) : commonLink γ γ' ≤ linkedX₀ γ ⊓ linkedX₀ γ' := by
  intro v hv
  obtain ⟨hv_mem, h_eq⟩ := mem_commonLink.1 hv
  exact ⟨hv_mem, mem_linkedX₀.2 (by rwa [← h_eq, ← mem_linkedX₀])⟩

/-- The rank of `commonLink γ γ'` equals the rank of the space of pairs that lie in both `link γ`
and `link γ'` and are killed by `zRowBlockDiagonal (S.ratMiddle E)`, that is, whose two vectors are
orthogonal to z. -/
lemma finrank_commonLink (γ γ' : S.G E) :
    finrank E (commonLink γ γ') =
      finrank E ↥(link γ ⊓ link γ' ⊓ (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker) := by
  rw [commonLink, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  refine (injective_iff_map_eq_zero _).2 fun ⟨p, ⟨hp, _⟩, hp_ker⟩ h_zero ↦ Subtype.ext ?_
  refine eq_zero_of_linkSource_or_linkTarget_eq_zero hp (.inl <| funext ?_)
  rintro (i | -)
  exacts [congrFun h_zero i, (mem_ker_zRowBlockDiagonal.1 hp_ker).2]

/-- The space `link γ` consists of the pairs of classes of `y` and `γ⁻¹ y` in `A^⊥ / A = X₀ ⊥ E z_N`
for `y` orthogonal to `A = ⟨e_1, …, e_ϱ⟩` and `γ A`. The space `X₀^γ = linkedX₀ γ` consists of the
vectors of `X₀` that `Υ_γ` maps into `X₀`, and `commonLink γ γ'` of the vectors of `X₀^γ` on which
`Υ_γ` and `Υ_γ'` coincide. Then `rk X₀^γ + rk (link γ ∩ link γ') ≤ rk (commonLink γ γ') + (k + 1)`:
the corank of `commonLink γ γ'` in `X₀^γ` is at most the corank of `link γ ∩ link γ'` in
`link γ`. -/
lemma finrank_linkedX₀_add_finrank_inf_le (γ γ' : S.G E) :
    finrank E (linkedX₀ γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLink γ γ') + (𝔰.k + 1) := by
  rw [← commonLink_self, finrank_commonLink, finrank_commonLink, inf_idem]
  set K : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) :=
    (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker
  have h_sup : finrank E ↥(link γ ⊓ K ⊔ link γ ⊓ link γ') ≤ 𝔰.k + 1 :=
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)).trans (finrank_link γ).le
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,
    show link γ ⊓ K ⊓ (link γ ⊓ link γ') = link γ ⊓ link γ' ⊓ K by order]
  omega

/-- Let the pair `(ζ, 1)` occur at the last index `𝔰.top`: a combination of the frame
`e_1, …, e_ϱ, z_N` with coefficient `ζ` at `z_N` equals a combination of its image under `γ` with
coefficient `1` at `γ z_N`. Then `λ = ζ̄ λ'` for every `y` orthogonal to `A = ⟨e_1, …, e_ϱ⟩` and to
`γ A`. -/
lemma inv_mulVec_z_eq_of_pairOccursAt {ζ : E} (h_pair : PairOccursAt γ ζ 1 𝔰.top)
    (hy : y ∈ isotropicPerp γ) : (γ⁻¹.val.val *ᵥ y) 𝔰.z = star ζ * y 𝔰.z := by
  obtain ⟨x, x', hxx', hx, hx', -⟩ := h_pair
  obtain ⟨h_dual, hγ_dual⟩ := mem_isotropicPerp.1 hy
  -- Pair `y` with the common vector, written in the two frames: this gives `-N ζ̄ λ' = -N λ`.
  have h_form : star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      star (frameImage 1 *ᵥ x') ⬝ᵥ S.ratGram *ᵥ γ⁻¹.val.val *ᵥ y := by
    rw [hxx', form_frameImage_coe]
  simp only [form_frameImage_one, h_dual, hγ_dual, hx, hx'] at h_form
  simpa [S.N_prime.ne_zero] using h_form.symm

/-- If `γ` has cell rank `j` (`S.HasCellRank j γ`), which includes that `j = ϱ + 1` exactly when
`gr(γ) = S.termDisc γ ≠ 0`, and `S.termDisc γ = 0`, then `j ≤ ϱ`. -/
lemma HasCellRank.le_of_termDisc_eq_zero {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : j.val ≤ 𝔰.ϱ :=
  not_lt.1 fun h_lt ↦ h_rank.lt_iff_termDisc_ne_zero.1 h_lt h_disc

/-- If `γ` has cell rank `j` and `S.termDisc γ = 0`, then the link isometry `Υ_γ` maps `X₀` into
itself: `linkedX₀ γ` is all of `X₀`. -/
lemma HasCellRank.linkedX₀_eq_top {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : linkedX₀ γ = ⊤ := by
  have hj_le : j.val ≤ 𝔰.ϱ := h_rank.le_of_termDisc_eq_zero h_disc
  obtain ⟨⟨ζ, hζ, h_pairs⟩, -, -⟩ := h_rank
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  obtain ⟨y, hy, -, hγy_z, h_link⟩ := exists_mem_isotropicPerp_comp_eq γ v
  -- Here `0 = λ = ζ̄ λ'` with `ζ̄ ≠ 0`, so `λ' = 0`.
  rw [inv_mulVec_z_eq_of_pairOccursAt (h_pairs 𝔰.top hj_le) hy] at hγy_z
  rw [mem_linkedX₀, h_link]
  exact (mul_eq_zero_iff_left (right_ne_zero_of_mul_eq_one hζ)).1 hγy_z

/-- Let `E` contain a primitive root of unity of order `5040`. If `γ` agrees and
`gr(γ) = S.termDisc γ` vanishes, then the link of `γ` maps all of `X₀` into `X₀`, that is,
`X₀^γ = X₀`. -/
theorem CharsAgree.linkedX₀_eq_top [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ)
    (h_disc : S.termDisc γ = 0) : linkedX₀ γ = ⊤ :=
  h_agree.exists_hasCellRank h_disc |>.elim fun _ h_rank ↦ h_rank.linkedX₀_eq_top h_disc

/-- If `gr(γ) = S.termDisc γ` is not zero, then the span `A⁺` of the frame `e_1, …, e_ϱ, z_N` and
the span `γ A⁺` of its image have the intersection `0`. -/
theorem disjoint_colSpan_frameImage (h_disc : S.termDisc γ ≠ 0) :
    Disjoint (colSpan (frameImage 1))
      (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) :=
  disjoint_iff.2 <| by_contra fun h_ne ↦ h_disc (termDisc_eq_zero_iff.2 h_ne)

/-- If `gr(γ) = S.termDisc γ` is not zero, then `I_γ = A ∩ γ A` is zero, where
`A = ⟨e_1, …, e_ϱ⟩`. -/
lemma commonIsotropic_eq_bot (h_disc : S.termDisc γ ≠ 0) : commonIsotropic γ = ⊥ :=
  disjoint_self.1 ((disjoint_colSpan_frameImage h_disc).mono
    (commonIsotropic_le_colSpan_frameImage_one γ) (commonIsotropic_le_colSpan_frameImage_coe γ))

/-- The span `γ A⁺` of the image under `γ` of the frame `e_1, …, e_ϱ, z_N` has the rank
`n = ϱ + 1`. -/
lemma finrank_colSpan_frameImage (γ : S.G E) :
    finrank E (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) = 𝔰.n := by
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun _ ↦
    frameImage_mulVec_eq_zero_iff.1), finrank_fin_fun]

/-- The ranks of `frameSum γ` = `A⁺_γ = A⁺ + γ A⁺` (the span of the frame and of its image under
`γ`) and of its orthogonal complement `framePerp γ` add up to `𝔰.r`, the rank of the whole space. -/
lemma finrank_frameSum_add_finrank_framePerp (γ : S.G E) :
    finrank E (frameSum γ) + finrank E (framePerp γ) = 𝔰.r := by
  have h_unit : IsUnit S.ratGram.det := (isUnit_iff_isUnit_det _).1 Floors.IsHermitianUnit.isUnit
  have h_rank : ((framePair γ)ᴴ * S.ratGram).rank = finrank E (frameSum γ) := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ h_unit, rank_conjTranspose_eq, ← colSpan_framePair]
    rfl
  rw [← h_rank, Shape.r, ← finrank_fintype_fun_eq_card E, framePerp]
  exact ((framePair γ)ᴴ * S.ratGram).mulVecLin.finrank_range_add_finrank_ker

/-- The space `X₀^γ` of the vectors of `X₀` that the link of `γ` maps into `X₀` has the rank of
`(A⁺_γ)^⊥ / I_γ`, where `A⁺_γ = A⁺ + γ A⁺` and `I_γ = A ∩ γ A`. -/
lemma finrank_linkedX₀_add_finrank_commonIsotropic (γ : S.G E) :
    finrank E (linkedX₀ γ) + finrank E (commonIsotropic γ) = finrank E (framePerp γ) := by
  rw [← (framePerpToX₀ γ).finrank_range_add_finrank_ker, range_framePerpToX₀, ker_framePerpToX₀,
    (Submodule.submoduleOfEquivOfLe (commonIsotropic_le_framePerp γ)).finrank_eq]

/-- If `gr(γ) = S.termDisc γ` is not zero, then `A⁺_γ = A⁺ + γ A⁺`, the span of the frame and of its
image under `γ`, has the rank `𝔰.n + 𝔰.n`. -/
lemma finrank_frameSum_of_termDisc_ne_zero (h_disc : S.termDisc γ ≠ 0) :
    finrank E (frameSum γ) = 𝔰.n + 𝔰.n := by
  have h_one : finrank E (colSpan (frameImage (𝔰 := 𝔰) (R := E) 1)) = 𝔰.n :=
    finrank_colSpan_frameImage (1 : S.G E)
  rw [frameSum, ← add_zero (finrank E _), ← finrank_bot E (𝔰.BesselIndex → E),
    ← (disjoint_colSpan_frameImage h_disc).eq_bot, Submodule.finrank_sup_add_finrank_inf_eq, h_one,
    finrank_colSpan_frameImage]

/-- If `gr(γ) = S.termDisc γ` is not zero, then the space `X₀^γ` of the vectors of
`X₀ = 𝔰.κ → E` that the link `linkIsometry γ` (an isometry of `X₀ ⊥ E z⁺`) maps into `X₀` is a
hyperplane of `X₀`: its rank is `r - 2 n = k - 1`. -/
theorem finrank_linkedX₀_add_one (h_disc : S.termDisc γ ≠ 0) :
    finrank E (linkedX₀ γ) + 1 = 𝔰.k := by
  have h_quot : finrank E (linkedX₀ γ) = finrank E (framePerp γ) := by
    rw [← finrank_linkedX₀_add_finrank_commonIsotropic, commonIsotropic_eq_bot h_disc, finrank_bot,
      add_zero]
  have h_perp : 𝔰.n + 𝔰.n + finrank E (framePerp γ) = 𝔰.r := by
    rw [← finrank_frameSum_of_termDisc_ne_zero h_disc, finrank_frameSum_add_finrank_framePerp]
  have h_r : 𝔰.r = 𝔰.ϱ + (𝔰.k + 1 + 𝔰.ϱ) := by simp [Shape.r]
  have h_n : 𝔰.n = 𝔰.ϱ + 1 := rfl
  lia

/-- If `γ` has the cell rank `j`, then `finrank E (linkedX₀ γ) + (j - ϱ) = 𝔰.k`, the dimension of
`X₀`. So `X₀^γ` has corank `1` in `X₀` for `j = ϱ + 1` and corank `0` otherwise. -/
lemma HasCellRank.finrank_linkedX₀_add_sub {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ) :
    finrank E (linkedX₀ γ) + (j.val - 𝔰.ϱ) = 𝔰.k := by
  by_cases h_disc : S.termDisc γ = 0
  · rw [h_rank.linkedX₀_eq_top h_disc, Nat.sub_eq_zero_of_le
      (h_rank.le_of_termDisc_eq_zero h_disc), finrank_top, finrank_fintype_fun_eq_card, add_zero]
  · have h_top : 𝔰.ϱ < j.val := h_rank.lt_iff_termDisc_ne_zero.2 h_disc
    have h_one : j.val - 𝔰.ϱ = 1 := by omega
    rw [h_one, finrank_linkedX₀_add_one h_disc]

/-! ### The flags of the two frames and the cell rank -/

/-- The space `M A_{≤j}` spanned by the images under `M` of the first `j` vectors of the frame
`e_1, …, e_ϱ, z_N`. -/
def flagSpan (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (j : Fin (𝔰.ϱ + 2)) :
    Submodule E (𝔰.BesselIndex → E) :=
  colSpan ((frameImage M).submatrix id (castLE j.is_le))

omit [CMType E] in
/-- The vectors of `M A_{≤j}`, the span of the first `j` vectors of the frame `M e_•`, are the
combinations of that frame whose coefficients vanish from the index `j` on. -/
lemma mem_flagSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} {j : Fin (𝔰.ϱ + 2)} :
    y ∈ flagSpan M j ↔ ∃ x : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x a = 0) ∧ frameImage M *ᵥ x = y := by
  simp only [flagSpan, mem_colSpan_submatrix (castLE_injective j.is_le), range_castLE,
    Set.mem_ofPred_eq, not_lt]

omit [CMType E] in
/-- The vectors of `M A = ⟨M e_1, …, M e_ϱ⟩` are the combinations of the frame
`M e_1, …, M e_ϱ, M z_N` whose last coefficient vanishes. -/
lemma mem_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E} :
    y ∈ isotropicSpan M ↔ ∃ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ frameImage M *ᵥ x = y := by
  have h_range (a : Fin (𝔰.ϱ + 1)) : a ∉ Set.range castSucc ↔ a = 𝔰.top := by
    rw [Set.mem_range, exists_castSucc_eq, not_ne_iff]
  simp only [isotropicSpan, mem_colSpan_submatrix (castSucc_injective 𝔰.ϱ), h_range, forall_eq]

/-- The span `flagSpan γ j` of the images under `γ` of the first `j` vectors of the frame
`e_1, …, e_ϱ, z_N` has rank `j`. -/
lemma finrank_flagSpan_coe (γ : S.G E) (j : Fin (𝔰.ϱ + 2)) :
    finrank E (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) = j := by
  let g : GL 𝔰.BesselIndex E := γ
  let e : Fin j → 𝔰.BesselIndex := 𝔰.besselFrame ∘ castLE j.is_le
  have he : Injective e := besselFrame_injective.comp (castLE_injective j.is_le)
  -- The rows of `γ⁻¹` at the indices `e` form a left inverse of the columns of `γ` at `e`.
  have h_left : g⁻¹.val.submatrix e id * g.val.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ e id e bijective_id, g.inv_mul, submatrix_one e he]
  rw [flagSpan, submatrix_submatrix, id_comp,
    LinearMap.finrank_range_of_inj (HasLeftInv.injective_mulVec ⟨g⁻¹.val.submatrix e id, h_left⟩),
    finrank_fin_fun]

/-- A vector with the coefficients `x` in the frame `e_1, …, e_ϱ, z_N` and `x'` in its image under
`γ` lies in `I_γ = A ∩ γ A` if one of its coefficients at `z_N` and `γ z_N` vanishes, because the
two coefficients have the same norm. -/
lemma frameImage_mulVec_mem_commonIsotropic {x x' : Fin (𝔰.ϱ + 1) → E}
    (hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x') (h_top : x 𝔰.top = 0 ∨ x' 𝔰.top = 0) :
    frameImage 1 *ᵥ x ∈ commonIsotropic γ := by
  have h_norm : star (x 𝔰.top) * x 𝔰.top = star (x' 𝔰.top) * x' 𝔰.top :=
    star_mul_last_eq_of_frameImage_eq hxx'
  obtain ⟨hx, hx'⟩ : x 𝔰.top = 0 ∧ x' 𝔰.top = 0 := by
    obtain h | h := h_top <;> simp_all
  exact mem_commonIsotropic_iff.2
    ⟨mem_isotropicSpan.2 ⟨x, hx, rfl⟩, mem_isotropicSpan.2 ⟨x', hx', hxx'.symm⟩⟩

omit [CMType E] in
/-- Let `I` be a subspace of `M A = ⟨M e_1, …, M e_ϱ⟩` and let `j ≤ ϱ`. Suppose that `I` contains
vectors with any given coefficients in the frame `M e_1, …, M e_ϱ, M z_N` at the indices from `j`
on, the last coefficient being `0`. Then `M A = M A_{≤j} + I`, where `M A_{≤j}` is spanned by the
first `j` vectors of that frame. -/
lemma flagSpan_sup_eq_isotropicSpan {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    {j : Fin (𝔰.ϱ + 2)} {I : Submodule E (𝔰.BesselIndex → E)} (hj : j.val ≤ 𝔰.ϱ)
    (hI : I ≤ isotropicSpan M)
    (h_coeff : ∀ x : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 → ∃ x' : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → x' a = x a) ∧ frameImage M *ᵥ x' ∈ I) :
    flagSpan M j ⊔ I = isotropicSpan M := by
  refine le_antisymm (sup_le (fun w hw ↦ ?_) hI) fun w hw ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hw
    exact mem_isotropicSpan.2 ⟨x, hx 𝔰.top hj, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_isotropicSpan.1 hw
    obtain ⟨x', hx', h_mem⟩ := h_coeff x hx
    rw [← sub_add_cancel x x', mulVec_add]
    exact Submodule.add_mem_sup
      (mem_flagSpan.2 ⟨x - x', fun a ha ↦ sub_eq_zero.2 (hx' a ha).symm, rfl⟩) h_mem

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `γ A = γ A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.New.NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_coe γ) fun x hx ↦ ?_
  obtain ⟨w, x', hx', h_shared : frameImage 1 *ᵥ w = frameImage γ *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs x
  refine ⟨x', hx', ?_⟩
  rw [← h_shared]
  exact frameImage_mulVec_mem_commonIsotropic h_shared (.inr ((hx' 𝔰.top hj).trans hx))

/-- Let a norm-one pair occur for `γ` from the index `j ≤ ϱ`: for one `ζ` with `ζ ζ̄ = 1`, the frame
`e_1, …, e_ϱ, z_N` and its image under `γ` share a vector with the leading coefficients `ζ` and `1`
at each index from `j` on. Then `A = A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`,
`A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
lemma _root_.New.NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_occurs : NormOnePairOccursFrom j.val γ) (hj : j.val ≤ 𝔰.ϱ) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 := by
  refine flagSpan_sup_eq_isotropicSpan hj (commonIsotropic_le_isotropicSpan_one γ) fun x hx ↦ ?_
  -- Apply the norm-one pair that occurs for `γ⁻¹`, then move the shared vector by `γ`.
  obtain ⟨w, x', hx', h_inv : frameImage 1 *ᵥ w = frameImage (γ⁻¹ : S.G E) *ᵥ x'⟩ :=
    exists_frameImage_eq_of_normOnePairOccursFrom h_occurs.inv x
  have h_shared : frameImage 1 *ᵥ x' = frameImage γ *ᵥ w := by
    rw [frameImage_mulVec _ w, h_inv, frameImage_mulVec (γ⁻¹ : S.G E) x']
    simp [mulVec_mulVec]
  exact ⟨x', hx', frameImage_mulVec_mem_commonIsotropic h_shared (.inl ((hx' 𝔰.top hj).trans hx))⟩

omit [CMType E] in
/-- If a square matrix `Z` kills a nonzero vector `x` whose coefficients vanish from the index `j`
on, then the leading minor of order `j` of `Z` vanishes. -/
lemma leadingMinor_eq_zero_of_mulVec_eq_zero {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {x : Fin (𝔰.ϱ + 1) → E} (hx_ne : x ≠ 0)
    (hZx : Z *ᵥ x = 0) (h_above : ∀ b : Fin (𝔰.ϱ + 1), j.val ≤ b.val → x b = 0) :
    leadingMinor Z j = 0 := by
  have h_padded : paddedLeading j Z *ᵥ x = 0 := by
    funext b
    have hb_row : (Z *ᵥ x) b = 0 := congrFun hZx b
    by_cases hb : b.val < j.val <;> simp_all [paddedLeading, mulVec, dotProduct]
  rw [← det_paddedLeading]
  exact exists_mulVec_eq_zero_iff.1 ⟨x, hx_ne, h_padded⟩

/-- Let `δ_i` be the leading minor of order `i` of the matrix `S.frameProducts γ` of the hermitian
products of the frame `e_1, …, e_ϱ, z_N` with its image under `γ`, and let
`gr(γ) = S.termDisc γ = |δ_n|² - N² |δ_{n-1}|²` vanish. Let `γ` have the cell rank `j`: a norm-one
pair occurs from the index `j` on, `δ_j ≠ 0`, and `j = n` exactly when `gr(γ) ≠ 0`. Then `j` is the
least index from which a norm-one pair occurs for `γ`, since a smaller index would give
`δ_j = 0`. -/
lemma HasCellRank.isLeast_normOnePairOccursFrom {j : Fin (𝔰.ϱ + 2)} (h_rank : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val := by
  have hj_le : j.val ≤ 𝔰.ϱ := h_rank.le_of_termDisc_eq_zero h_disc
  obtain ⟨h_occurs, h_minor, -⟩ := h_rank
  refine ⟨h_occurs, ?_⟩
  rintro i ⟨ζ, -, h_pairs⟩
  by_contra! hij : i < j.val
  -- The vector shared at the index `i < j` gives a nonzero `x'` in the kernel of the products.
  let a : Fin (𝔰.ϱ + 1) := ⟨i, by lia⟩
  obtain ⟨x, x', hxx', -, hx', h_above⟩ : ∃ x x' : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ x = frameImage γ *ᵥ x' ∧ x a = ζ ∧ x' a = 1 ∧
        ∀ b > a, x b = 0 ∧ x' b = 0 :=
      h_pairs a le_rfl
  have hx_top : x 𝔰.top = 0 := (h_above 𝔰.top (Fin.lt_def.2 (hij.trans_le hj_le))).1
  have h_products : S.frameProducts γ *ᵥ x' = 0 := by
    rw [frameProducts_mulVec_of_frameImage_eq hxx', hx_top, mul_zero, Pi.single_zero]
  have hx'_ne : x' ≠ 0 := fun h ↦ by simp [h] at hx'
  have hx'_above (b : Fin (𝔰.ϱ + 1)) (hb : j.val ≤ b.val) : x' b = 0 :=
    (h_above b (Fin.lt_def.2 (hij.trans_le hb))).right
  exact h_minor (leadingMinor_eq_zero_of_mulVec_eq_zero hx'_ne h_products hx'_above)

/-- Let `E` contain a primitive root of unity of order `5040`. Let `S.CharsAgree γ` hold: the
character `unipotentChar` takes the same value at `u` and at `γ⁻¹ u γ` for every rational `u` in
`U₀ ∩ γ U₀ γ⁻¹`. Let `j` be least with `NormOnePairOccursFrom j γ`: for one `ζ` with `ζ ζ̄ = 1`, at
every index from `j` on, the flags of the frame `e_1, …, e_ϱ, z_N` and of its image under `γ` share
a vector with leading coefficients `ζ` and `1`. Then `flagSpan 1 j`, the span of the first `j` frame
vectors, meets `colSpan (frameImage γ)`, the span of the image of the frame under `γ`, only in
`0`. -/
lemma CharsAgree.disjoint_flagSpan_one {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) :
    Disjoint (flagSpan 1 j)
      (colSpan (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))) := by
  refine Submodule.disjoint_def.2 fun w hw hw' ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hw
  obtain ⟨x', hx' : frameImage γ *ᵥ x' = frameImage 1 *ᵥ x⟩ := hw'
  by_contra h_ne
  have hx_ne : x ≠ 0 := fun h ↦ h_ne (by rw [h, mulVec_zero])
  obtain ⟨l, hl, hxl : x l ≠ 0, -⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least
    hx'.symm hx_ne
  exact hxl (hx l hl)

/-- Let `E` contain a primitive root of unity of order `5040`. Let `γ` satisfy `S.CharsAgree γ`: the
character `unipotentChar` takes the same value at `u` and at `γ⁻¹uγ` for every rational `u` in
`U₀ ∩ γU₀γ⁻¹`. Let `j` be least with `NormOnePairOccursFrom j γ`: for one `ζ` with `ζ ζ̄ = 1`, at
every index from `j` on, the flags of the frame `e_1, …, e_ϱ, z_N` and of its image under `γ` share
a vector with leading coefficients `ζ` and `1`. Then `flagSpan γ j`, the span of the images under
`γ` of the first `j` frame vectors, meets the span `colSpan (frameImage 1)` of the frame only in
`0`. -/
lemma CharsAgree.disjoint_flagSpan_coe {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_least : IsLeast {i : ℕ | NormOnePairOccursFrom i γ} j.val) :
    Disjoint (flagSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j) (colSpan (frameImage 1)) := by
  refine Submodule.disjoint_def.2 fun w hw hw' ↦ ?_
  obtain ⟨x', hx', rfl⟩ := mem_flagSpan.1 hw
  obtain ⟨x, hx : frameImage 1 *ᵥ x = frameImage γ *ᵥ x'⟩ := hw'
  by_contra h_ne
  have hx_ne : x ≠ 0 := fun h ↦ h_ne (by rw [← hx, h, mulVec_zero])
  obtain ⟨l, hl, -, hx'l : x' l ≠ 0⟩ := h_agree.exists_coords_ne_zero_of_common_vector h_least hx
    hx_ne
  exact hx'l (hx' l hl)

/-- Let `gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then `A = A_{≤j} + I_γ`,
where `A = ⟨e_1, …, e_ϱ⟩`, `A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
theorem HasCellRank.flagSpan_one_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_rank : S.HasCellRank j γ) (h_disc : S.termDisc γ = 0) :
    flagSpan 1 j ⊔ commonIsotropic γ = isotropicSpan 1 :=
  h_rank.normOnePairOccursFrom.flagSpan_one_sup_commonIsotropic
    (h_rank.le_of_termDisc_eq_zero h_disc)

/-- Let `gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then
`γ A = γ A_{≤j} + I_γ`, where `A = ⟨e_1, …, e_ϱ⟩`, `A_{≤j} = ⟨e_1, …, e_j⟩` and `I_γ = A ∩ γ A`. -/
theorem HasCellRank.flagSpan_coe_sup_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    (h_rank : S.HasCellRank j γ) (h_disc : S.termDisc γ = 0) :
    flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ :=
  h_rank.normOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic
    (h_rank.le_of_termDisc_eq_zero h_disc)

/-- Let `E` contain a primitive root of unity of order `5040`, let `γ` agree, let
`gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then `A_{≤j} = ⟨e_1, …, e_j⟩`
meets `I_γ = A ∩ γ A` only in `0`. -/
theorem CharsAgree.disjoint_flagSpan_one_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (h_rank : S.HasCellRank j γ) : Disjoint (flagSpan 1 j) (commonIsotropic γ) :=
  (h_agree.disjoint_flagSpan_one (h_rank.isLeast_normOnePairOccursFrom h_disc)).mono_right
    (commonIsotropic_le_colSpan_frameImage_coe γ)

/-- Let `E` contain a primitive root of unity of order `5040`, let `γ` agree, let
`gr(γ) = S.termDisc γ` vanish and let `γ` have the cell rank `j`. Then
`γ A_{≤j} = ⟨γ e_1, …, γ e_j⟩` meets `I_γ = A ∩ γ A` only in `0`. -/
theorem CharsAgree.disjoint_flagSpan_coe_commonIsotropic {j : Fin (𝔰.ϱ + 2)}
    [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (h_rank : S.HasCellRank j γ) : Disjoint (flagSpan γ j) (commonIsotropic γ) :=
  (h_agree.disjoint_flagSpan_coe (h_rank.isLeast_normOnePairOccursFrom h_disc)).mono_right
    (commonIsotropic_le_colSpan_frameImage_one γ)

/-- Let `E` contain a primitive root of unity of order `5040`. Let `S.CharsAgree γ` hold:
`unipotentChar` takes the same value at `u` and at `γ⁻¹uγ` for every rational `u` in `U₀ ∩ γU₀γ⁻¹`.
Let `S.termDisc γ = |δ_{ϱ+1}|² - N² |δ_ϱ|²` vanish. Let `γ` have the cell rank `j`:
`NormOnePairOccursFrom j γ` holds, `δ_j ≠ 0`, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then
`j + finrank E (commonIsotropic γ) = ϱ`. -/
theorem CharsAgree.add_finrank_commonIsotropic_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0) (h_rank : S.HasCellRank j γ) :
    j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ := by
  have h_sup : flagSpan γ j ⊔ commonIsotropic γ = isotropicSpan γ :=
    h_rank.flagSpan_coe_sup_commonIsotropic h_disc
  have h_inf : flagSpan γ j ⊓ commonIsotropic γ = ⊥ :=
    (h_agree.disjoint_flagSpan_coe_commonIsotropic h_disc h_rank).eq_bot
  rw [← finrank_flagSpan_coe γ j, ← Submodule.finrank_sup_add_finrank_inf_eq, h_sup, h_inf,
    finrank_bot, add_zero, finrank_isotropicSpan_coe]

/-- Let `E` contain a primitive root of unity of order `5040`, let `γ` agree, let
`gr(γ) = S.termDisc γ` vanish, and let `j + rk I_γ = ϱ` for `I_γ = A ∩ γ A` and `A = ⟨e_1, …, e_ϱ⟩`.
Then `γ` has the cell rank `j`: a norm-one pair occurs for it from the index `j` on, and the leading
minor `δ_j` of the products of the frame with its image is not zero. -/
theorem CharsAgree.hasCellRank_of_add_finrank_eq {j : Fin (𝔰.ϱ + 2)} [HasPrimitiveRoot5040 E]
    (h_agree : S.CharsAgree γ) (h_disc : S.termDisc γ = 0)
    (hj : j.val + finrank E (commonIsotropic γ) = 𝔰.ϱ) : S.HasCellRank j γ := by
  obtain ⟨i, h_rank⟩ := h_agree.exists_hasCellRank h_disc
  have hi : i.val + finrank E (commonIsotropic γ) = 𝔰.ϱ :=
    h_agree.add_finrank_commonIsotropic_eq h_disc h_rank
  rwa [show j = i by omega]

/-! ### The action of the unipotent group -/

/-- An element `u` of the unipotent group `U₀` maps `A = ⟨e_1, …, e_ϱ⟩` into itself. -/
lemma mulVec_mem_isotropicSpan_one {u : S.G E} (hu : u ∈ besselU) (hy : y ∈ isotropicSpan 1) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 := by
  rw [mem_isotropicSpan_one] at hy ⊢
  refine fun i ↦ Finset.sum_eq_zero ?_
  rintro (a | b) - <;> simp [apply_inr_of_mem_besselU hu, hy]

/-- An element `u` of the unipotent group `U₀` preserves `A = ⟨e_1, …, e_ϱ⟩`: the vector `u y` lies
in `A` if and only if `y` does. -/
lemma mulVec_mem_isotropicSpan_one_iff {u : S.G E} (hu : u ∈ besselU) :
    (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ y ∈ isotropicSpan 1 ↔ y ∈ isotropicSpan 1 :=
  ⟨fun h ↦ by simpa using mulVec_mem_isotropicSpan_one (inv_mem hu) h,
    mulVec_mem_isotropicSpan_one hu⟩

/-- For `u`, `u'` in the Bessel unipotent group `besselU` we have `I_{u γ u'} = u I_γ`, where
`I_γ = commonIsotropic γ = A ∩ γ A` and `A = ⟨e_1, …, e_ϱ⟩`. -/
theorem commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    commonIsotropic (u * γ * u') =
      (commonIsotropic γ).map (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).mulVecLin := by
  let mat (g : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := g
  ext y
  have h_inv : mat (u * γ * u')⁻¹ *ᵥ y = mat u'⁻¹ *ᵥ mat γ⁻¹ *ᵥ mat u⁻¹ *ᵥ y := by
    simp [mat]
  have h_mem : y ∈ commonIsotropic (u * γ * u') ↔ mat u⁻¹ *ᵥ y ∈ commonIsotropic γ := by
    rw [mem_commonIsotropic_iff, mem_commonIsotropic_iff, mem_isotropicSpan_coe,
      mem_isotropicSpan_coe, h_inv, mulVec_mem_isotropicSpan_one_iff (inv_mem hu),
      mulVec_mem_isotropicSpan_one_iff (inv_mem hu')]
  refine h_mem.trans ⟨fun h ↦ ⟨_, h, by simp [mat]⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩
  simpa [mat] using ht

/-- The rank of `I_γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`, does not change when `γ` is multiplied
on either side by elements of the unipotent group `U₀`. -/
theorem finrank_commonIsotropic_besselU_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    finrank E (commonIsotropic (u * γ * u')) = finrank E (commonIsotropic γ) := by
  rw [commonIsotropic_besselU_mul hu hu']
  exact (Submodule.equivMapOfInjective _
    (mulVec_injective_of_isUnit (u : GL 𝔰.BesselIndex E).isUnit) _).finrank_eq.symm

/-- The function `ψ_U = S.unipotentChar` on the finite adelic group is multiplicative on the images
under `S.ratToFin` of the rational points of the unipotent group `U₀ = besselU`. -/
lemma unipotentChar_ratToFin_mul {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u * u')) =
      S.unipotentChar (S.ratToFin u) * S.unipotentChar (S.ratToFin u') := by
  have h_sum : simpleRootSum (S.ratToFin u * S.ratToFin u') =
      simpleRootSum (S.ratToFin u) + simpleRootSum (S.ratToFin u') :=
    simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu))
      (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu'))
  rw [map_mul, unipotentChar, h_sum, mul_add, AddChar.map_add_eq_mul, unipotentChar,
    unipotentChar]

/-- The function `ψ_U = S.unipotentChar` is invariant under conjugation in the rational points of
the unipotent group `U₀`. -/
lemma unipotentChar_ratToFin_conj {u u' : S.G E} (hu : u ∈ besselU) (hu' : u' ∈ besselU) :
    S.unipotentChar (S.ratToFin (u⁻¹ * u' * u)) = S.unipotentChar (S.ratToFin u') := by
  have h_ne : S.unipotentChar (S.ratToFin u) ≠ 0 := (S.selfDualChar.val_isUnit _).ne_zero
  apply mul_left_cancel₀ h_ne
  rw [← unipotentChar_ratToFin_mul hu (mul_mem (mul_mem (inv_mem hu) hu') hu), mul_assoc,
    mul_inv_cancel_left, unipotentChar_ratToFin_mul hu' hu, mul_comm]

/-- For `u`, `u'` in `besselU`, the element `u γ u'` agrees if and only if `γ` does. -/
theorem charsAgree_mul_mul_iff_of_mem_besselU {u u' : S.G E} (hu : u ∈ besselU)
    (hu' : u' ∈ besselU) :
    S.CharsAgree (u * γ * u') ↔ S.CharsAgree γ := by
  have h_map {a a' δ : S.G E} (ha : a ∈ besselU) (ha' : a' ∈ besselU) (hδ : S.CharsAgree δ) :
      S.CharsAgree (a * δ * a'⁻¹) := by
    intro w hw w' hw' h_comm
    have h_conj : a⁻¹ * w * a * δ = δ * (a'⁻¹ * w' * a') :=
      calc a⁻¹ * w * a * δ = a⁻¹ * (w * (a * δ * a'⁻¹)) * a' := by group
        _ = a⁻¹ * (a * δ * a'⁻¹ * w') * a' := by rw [h_comm]
        _ = δ * (a'⁻¹ * w' * a') := by group
    rw [← unipotentChar_ratToFin_conj ha hw, ← unipotentChar_ratToFin_conj ha' hw']
    exact hδ _ (mul_mem (mul_mem (inv_mem ha) hw) ha) _ (mul_mem (mul_mem (inv_mem ha') hw') ha')
      h_conj
  exact ⟨fun h ↦ by simpa [mul_assoc] using h_map (inv_mem hu) hu' h,
    fun h ↦ by simpa using h_map hu (inv_mem hu') h⟩

/-! ### The terms that remain -/

/-- For `A = ⟨e_1, …, e_ϱ⟩` we have `A = γ A` if and only if `I_γ = A ∩ γ A` has the rank `ϱ`. -/
lemma isotropicSpan_eq_iff_finrank :
    isotropicSpan 1 = isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) ↔
      finrank E (commonIsotropic γ) = 𝔰.ϱ := by
  have h_one : finrank E (isotropicSpan (𝔰 := 𝔰) (E := E) 1) = 𝔰.ϱ :=
    finrank_isotropicSpan_coe (1 : S.G E)
  refine ⟨fun h ↦ by rw [commonIsotropic, ← h, inf_idem, h_one], fun h ↦ ?_⟩
  have h_eq_one : commonIsotropic γ = isotropicSpan 1 :=
    Submodule.eq_of_le_of_finrank_eq (commonIsotropic_le_isotropicSpan_one γ) (h.trans h_one.symm)
  have h_eq_coe : commonIsotropic γ = isotropicSpan γ :=
    Submodule.eq_of_le_of_finrank_eq (commonIsotropic_le_isotropicSpan_coe γ)
      (h.trans (finrank_isotropicSpan_coe γ).symm)
  exact h_eq_one.symm.trans h_eq_coe

variable (S) in
/-- The set `Γ*` of the rational elements `γ` that have `gr(γ) = S.termDisc γ ≠ 0`, or agree and
have `gr(γ) = 0` and `A ≠ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. -/
def remainingTerms : Set (S.G E) :=
  {γ : S.G E | S.termDisc γ ≠ 0 ∨
    S.CharsAgree γ ∧ S.termDisc γ = 0 ∧ isotropicSpan 1 ≠ isotropicSpan γ.val.val}

/-- `γ` lies in `Γ*` (`S.remainingTerms`) exactly when `S.termDisc γ ≠ 0`, or `S.CharsAgree γ`,
`S.termDisc γ = 0` and `isotropicSpan 1 ≠ isotropicSpan γ`. -/
lemma mem_remainingTerms_iff :
    γ ∈ S.remainingTerms ↔ S.termDisc γ ≠ 0 ∨ S.CharsAgree γ ∧ S.termDisc γ = 0 ∧
      isotropicSpan 1 ≠ isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :=
  Iff.rfl

/-- The set `Γ*` of the remaining terms is stable under the unipotent group on both sides: for `u`,
`u'` in `U₀`, the element `u⁻¹ γ u'` lies in `Γ*` if and only if `γ` does. -/
lemma isStable_remainingTerms : S.IsStable S.remainingTerms := by
  intro u hu u' hu' γ
  simp only [mem_remainingTerms_iff, Ne, isotropicSpan_eq_iff_finrank,
    frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      charsAgree_mul_mul_iff_of_mem_besselU (inv_mem hu) hu',
    finrank_commonIsotropic_besselU_mul (inv_mem hu) hu']

omit [CMType E] in
lemma flagSpan_zero (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) : flagSpan M 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_flagSpan.1 hy
  rw [show x = 0 from funext fun a ↦ hx a (Nat.zero_le a), mulVec_zero]

/-- Let `Γ*` = `S.remainingTerms` be the set of rational `γ` with `S.termDisc γ ≠ 0`, or with
`S.CharsAgree γ`, `S.termDisc γ = 0` and `A ≠ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. Here
`S.termDisc γ = |δ_{ϱ+1}|² - N²|δ_ϱ|²`, where the `δ_i` are the leading minors of the matrix of
hermitian products of the vectors `e_1, …, e_ϱ, z_N` with their images under `γ`; `z_N` is a vector
of norm `-N`. Suppose `NormOnePairOccursFrom 0 γ` holds: for one `ζ` with `ζ ζ̄ = 1`, the flags
spanned by these vectors and by their images share, at every index, a vector with leading
coefficients `ζ` and `1`. Then `γ ∉ Γ*`. A shared vector gives `S.termDisc γ = 0`, and `A = γ A`,
since both equal `I_γ = A ∩ γ A`. -/
lemma _root_.New.NormOnePairOccursFrom.notMem_remainingTerms
    (h_occurs : NormOnePairOccursFrom 0 γ) :
    γ ∉ S.remainingTerms := by
  rw [mem_remainingTerms_iff]
  rintro (h_disc | ⟨-, -, h_ne⟩)
  · obtain ⟨ζ, -, h_pairs⟩ := h_occurs
    obtain ⟨x, x', hxx' : frameImage 1 *ᵥ x = frameImage γ *ᵥ x', -, hx' : x' 0 = 1, -⟩ :=
      h_pairs 0 le_rfl
    have hx'_ne : x' ≠ 0 := fun h ↦ by simp [h] at hx'
    exact h_disc (termDisc_eq_zero_iff_exists.2 ⟨x, x', hx'_ne, hxx'⟩)
  · have h_one : flagSpan 1 0 ⊔ commonIsotropic γ = isotropicSpan 1 :=
      NormOnePairOccursFrom.flagSpan_one_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    have h_coe : flagSpan γ 0 ⊔ commonIsotropic γ = isotropicSpan γ :=
      NormOnePairOccursFrom.flagSpan_coe_sup_commonIsotropic (j := 0) h_occurs 𝔰.ϱ.zero_le
    rw [flagSpan_zero, bot_sup_eq] at h_one h_coe
    exact h_ne (h_one.symm.trans h_coe)

/-- Let `E` contain a primitive root of unity of order `5040`. If `γ` agrees and is not in the set
`Γ*` of the remaining terms, then a norm-one pair occurs for `γ` from the index `0` on: for one `ζ`
with `ζ ζ̄ = 1`, the frame and its image under `γ` share a vector with the leading coefficients `ζ`
and `1` at every index. -/
lemma CharsAgree.normOnePairOccursFrom_zero [HasPrimitiveRoot5040 E] (h_agree : S.CharsAgree γ)
    (hγ : γ ∉ S.remainingTerms) : NormOnePairOccursFrom 0 γ := by
  have h_disc : S.termDisc γ = 0 := by_contra fun h ↦ hγ (.inl h)
  have h_span : isotropicSpan 1 = isotropicSpan (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) :=
    by_contra fun h ↦ hγ (.inr ⟨h_agree, h_disc, h⟩)
  exact (h_agree.hasCellRank_of_add_finrank_eq (j := 0) h_disc
    (by simpa using isotropicSpan_eq_iff_finrank.1 h_span)).normOnePairOccursFrom

end Filling

end New

end

end GrhPort1

-- New.Spanning.RemainingTerms.Size
section GrhPort2

/-!
# The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms

Let `S : New.Filling E 𝔰` be filling data. The block `New.Filling.amplitudeSum S side T c s c'` is
the sum of the amplitudes of the rational elements of `T` that lie over the classes `c`, `c'` with
reduction `s` in `New.Filling.ResidueGL S`. The argument `side : New.FullOrCut` selects the full or
the cut Bessel functions. Write `ν` for `New.Filling.unipotentCovolume S`, the covolume of the
unipotent group of a class, `d₁` for `New.Filling.identitySecondMoment S` and `b` for the size
parameter `S.b ≥ 1`. The file defines the second moment of a family of blocks and proves that its
square root is subadditive. Its main result bounds the norm of a single block by ν times the sum of
the orbit bounds of the near orbits.

## Main definitions and results

* `New.Filling.secondMoment A Ω`: for a family of blocks `A c s c'`, the sum of the squared norms of
  the blocks with `s ∈ Ω`, divided by `ν²`.
* `New.Filling.secondMoment_sub_cut_le`: the second moment of the difference between the blocks of
  `U` and those for the cut functions is at most `b⁻⁴⁰` times `identitySecondMoment`.
* `New.Filling.enorm_integral_besselKernel_le`: the bound for one term on the open cell, from the
  bound `New.BesselSystem.enorm_integral_pairKernel_cut_le` for a family of real points.
* `New.Filling.enorm_amplitudeSum_le_orbitBound_top`: the bound for a block when
  `New.Filling.termDisc` vanishes nowhere on `T`; it rests on a change of weight
  (`New.Filling.hasSum_amplitudeSum_of_cutoff`) and the bound for one term.
* `New.Filling.enorm_amplitudeSum_le_orbitBound`: one bound for a stable set of terms of one cell
  rank `j` (`New.Filling.HasCellRank`), none of cell rank `0` over the block. Terms with large
  `New.Filling.termDiscNorm` use the open cell, the others are summed by
  `New.Filling.tsum_amplitudeMajorant_orbit_le`.
* `New.Filling.enorm_amplitudeSum_le_tsum_termSize`: a cut block of a stable subset of
  `New.Filling.remainingTerms` is at most `ν` times the sum of the sizes of its near
  representatives.

Notions from other files:
* `New.Filling.termsOver`: The rational γ such that h_c⁻¹ γ h_c' is integral and has reduction s,
  where h_c is the representative of the class c.
* `New.Filling.ResidueGL`: The finite group of reductions, a product of general linear groups over
  the residue fields at the chosen places.
* `New.Filling.termDisc`: The element 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|² of E, formed from the last two
  leading minors of the matrix of products between the frame and its image under γ; N = S.N.
* `New.Filling.IsNear`: Some archimedean point y has both y and γ⁻¹ y among the boxed points;
  `New.Filling.IsNearRepresentative` says also that γ is the chosen element of its orbit.
* `New.Filling.IsAdmissible`: The standing hypotheses on the filling data, mostly size inequalities
  between its parameters.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

/-!
## Second moment of a set of terms and transfer to cut Bessel functions

The second moment `New.Filling.secondMoment` sums the squared norms of the blocks, divided by `ν²`.
-/

section SecondMoment

open MeasureTheory ENNReal Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

open scoped Classical in
/-- The second moment 𝖤(A, Ω) of a family of blocks `A c s c'` in a normed group: ν⁻² times the sum
over classes c, c' and s ∈ Ω of the squared norm of `A c s c'`, with ν = `S.unipotentCovolume`. -/
noncomputable def secondMoment (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) :
    ℝ :=
  ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL with s ∈ Ω,
    ‖A c s c'‖ ^ 2 / S.unipotentCovolume ^ 2

/-- The sum, over classes `c`, `c'`, reductions `s ∈ Ω` and submodules `Λ`, of the squared norm of
the block over `(c, s, c')` of the terms `γ` of `T` with `New.link γ = Λ`, for the cut Bessel
function. It takes values in `ℝ≥0∞` and, unlike `New.Filling.secondMoment`, is not divided by
`ν²`. -/
noncomputable def linkSecondMoment (T : Set (S.G E)) (Ω : Set S.ResidueGL) : ℝ≥0∞ :=
  ∑' (c : S.Classes) (c' : S.Classes) (s : Ω)
    (Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)),
    ‖S.amplitudeSum .cut (T ∩ link ⁻¹' {Λ}) c s.val c'‖ₑ ^ 2

/-- The blocks (sums of amplitudes over two classes and a reduction) of a set `T` of rational
elements are the sums of the blocks of `T ∩ Uᶜ` and of `T ∩ U`. -/
lemma amplitudeSum_eq_inter_compl_add_inter [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T U : Set (S.G E)) {side : FullOrCut} :
    S.amplitudeSum side T = S.amplitudeSum side (T ∩ Uᶜ) + S.amplitudeSum side (T ∩ U) := by
  funext c s c'
  have h_union : T ∩ S.termsOver c s c' =
      (T ∩ Uᶜ ∩ S.termsOver c s c') ∪ (T ∩ U ∩ S.termsOver c s c') := by grind
  simp only [Pi.add_apply, amplitudeSum, tsum_congr_set_coe _ h_union]
  exact (summable_amplitude ..).tsum_union_disjoint (by grind) (summable_amplitude ..)

lemma secondMoment_nonneg {A : S.Classes → S.ResidueGL → S.Classes → V} {Ω : Set S.ResidueGL} :
    0 ≤ secondMoment A Ω := by
  unfold secondMoment
  positivity

/-- Minkowski's inequality for the second moment: for families `A`, `B` of vectors `A c s c'` in
`V`, indexed by `S.Classes × S.ResidueGL × S.Classes`, `√(secondMoment (A + B) Ω) ≤ √(secondMoment A
Ω) + √(secondMoment B Ω)`. -/
lemma sqrt_secondMoment_add_le {A B : S.Classes → S.ResidueGL → S.Classes → V}
    {Ω : Set S.ResidueGL} :
    √(secondMoment (A + B) Ω) ≤ √(secondMoment A Ω) + √(secondMoment B Ω) := by
  classical
  -- The square root of the second moment is a multiple of the norm in an `ℓ²` space of blocks.
  let vec (A : S.Classes → S.ResidueGL → S.Classes → V) :
      PiLp 2 fun _ : S.Classes × S.Classes × Ω ↦ V :=
    WithLp.toLp 2 fun ⟨c, c', s⟩ ↦ A c s c'
  have h_norm (A : S.Classes → S.ResidueGL → S.Classes → V) :
      √(secondMoment A Ω) = ‖vec A‖ / S.unipotentCovolume := by
    rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq S.unipotentCovolume_pos.le,
      ← Real.sqrt_div' _ (sq_nonneg _)]
    simp [secondMoment, vec, Fintype.sum_prod_type, Finset.sum_div,
      sum_subtype (p := (· ∈ Ω)) (Finset.univ.filter (· ∈ Ω)) (by simp)]
  simp only [h_norm, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (vec A) (vec B)) S.unipotentCovolume_pos.le

/-- For a set `U` of rational elements and fixed `c`, `s`, consider the amplitude sums
`S.amplitudeSum .full U c s c'` and `S.amplitudeSum .cut U c s c'`. The norms of their differences
have sum over `c'` at most `ν b ^ (-k³ f) / 2`. Here `ν` is `S.unipotentCovolume`, `b = S.b` is the
size parameter, `k = 𝔰.k` and `f` is the number of infinite places of `E`. -/
lemma sum_norm_amplitudeSum_sub_cut_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑ c' : S.Classes, ‖S.amplitudeSum .full U c s c' - S.amplitudeSum .cut U c s c'‖ ≤
      S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * Core.numInfPlaces E))⁻¹ / 2 := by
  -- The amplitudes converge absolutely, and the integrals of the norm of the difference of the
  -- kernels, summed over `c'` and the terms, are small.
  have h_integrable (side : FullOrCut) (c' : S.Classes) (γ : ↥(U ∩ S.termsOver c s c')) :
      Integrable fun y ↦
        (S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y)).toReal •
          S.besselKernel side γ y :=
    integrable_toReal_smul (by fun_prop) (by fun_prop)
      ((ENNReal.le_tsum γ).trans_lt
        ((ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top U c s)))
  have h_block (c' : S.Classes) :
      ‖S.amplitudeSum .full U c s c' - S.amplitudeSum .cut U c s c'‖ₑ ≤
        ∑' γ : ↥(U ∩ S.termsOver c s c'),
          ∫⁻ y, S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) *
            ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ := by
    simp only [amplitudeSum, ← Summable.tsum_sub, summable_amplitude]
    simp only [amplitude, ← integral_sub, h_integrable, ← smul_sub]
    grw [enorm_tsum_le_tsum_enorm, enorm_integral_le_lintegral_enorm, enorm_toReal_smul_le]
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 1 ≤ S.b := S.one_le_b
  rw [← ofReal_le_ofReal_iff (by positivity), ofReal_sum_of_nonneg (by simp)]
  simp only [ofReal_norm]
  exact (Finset.sum_le_sum fun c' _ ↦ h_block c').trans
    (by simpa using tsum_lintegral_enorm_besselKernel_sub_cut_le (side := .full) U c s)

/-- The cardinality of `S.ResidueGL` times `S.b ^ 40` is at most `(S.b ^ (𝔰.k ^ 3 * f) * 2) ^ 2`,
where `f` is the number of infinite places of `E`. -/
lemma card_residueGL_mul_b_pow_le :
    (Fintype.card S.ResidueGL : ℝ) * S.b ^ 40 ≤
      (S.b ^ (𝔰.k ^ 3 * Core.numInfPlaces E) * 2) ^ 2 := by
  -- `ResidueGL` is a product over the chosen places of general linear groups of degree
  -- `r = 2 ϱ + k + 1` over fields with `levelPrime i` elements, so `|ResidueGL| ≤ M ^ (r² f)` with
  -- `M = levelPrime 0 * levelPrime 1 ≤ b ^ 23`; and `23 r² f + 40 ≤ 2 k³ f` as `k` is large.
  have hb : 1 ≤ S.b := S.one_le_b
  set k : ℕ := 𝔰.k
  set f : ℕ := numInfPlaces E
  have h_group : (Fintype.card S.ResidueGL : ℝ) ≤
      (((S.levelPrime 0 * S.levelPrime 1 : ℕ) : ℝ) ^ (2 * 𝔰.ϱ + k + 1) ^ 2) ^ f := by
    grw [Fintype.card_eq_nat_card, Nat.card_pi, Nat.card_pi.le, card_GL_le _]
    simp [card_resField_eq_levelPrime, S.card_chosenPlaces, ← mul_pow, -Nat.cast_mul, k, f, two_mul,
      add_assoc, add_comm, add_left_comm]
  have h_exp : 23 * (2 * 𝔰.ϱ + k + 1) ^ 2 * f + 40 ≤ k ^ 3 * f * 2 := by
    have hkf : k ≤ f := S.k_le_f
    obtain ⟨r, hr : 1000 * (2 * 𝔰.ϱ + 2) + r = k⟩ := S.thousand_mul_le_k.dest
    rw [← hr] at hkf ⊢
    lia
  calc
    _ ≤ ((S.b ^ 23) ^ (2 * 𝔰.ϱ + k + 1) ^ 2) ^ f * S.b ^ 40 := by grw [h_group, M_le_b_pow]
    _ = S.b ^ (23 * (2 * 𝔰.ϱ + k + 1) ^ 2 * f + 40) := by ring
    _ ≤ S.b ^ (k ^ 3 * f * 2) := by gcongr
    _ ≤ _ := by grw [pow_mul, ← le_mul_of_one_le_right (by positivity) one_le_two]

/-- For a set `U` of rational elements, passing from the Bessel function to its cut changes the
blocks over the reductions in `Ω` little: the sum over classes `c`, `c'` and `s ∈ Ω` of the squared
norms of the differences of the blocks, divided by the square of the covolume
`ν = S.unipotentCovolume`, is at most `b⁻⁴⁰` times `identitySecondMoment`. -/
lemma secondMoment_sub_cut_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) {Ω : Set S.ResidueGL} :
    secondMoment (S.amplitudeSum .full U - S.amplitudeSum .cut U) Ω ≤
      (S.b ^ 40)⁻¹ * S.identitySecondMoment := by
  -- Each row `(c, s)` of the difference has square norm at most `η²`; the number of reductions `s`
  -- times `η²` is at most `b⁻⁴⁰ unipotentCovolume²`, and the number of classes `c` is at most
  -- `identitySecondMoment`.
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 1 ≤ S.b := S.one_le_b
  set f : ℕ := numInfPlaces E
  set η : ℝ := S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * f))⁻¹ / 2 with hη
  have h_classes : (Fintype.card S.Classes : ℝ) ≤ S.identitySecondMoment := by
    -- The reduced image is nonempty, and `sourceDim` is a positive multiple of the class number.
    grw [identitySecondMoment, sourceDim, ← Nat.card_pos.succ_le,
      ← le_mul_of_one_le_right' NeZero.one_le]
    simp
  calc
    _ ≤ (∑ c, ∑ s, ∑ c', ‖S.amplitudeSum .full U c s c' - S.amplitudeSum .cut U c s c'‖ ^ 2) /
        S.unipotentCovolume ^ 2 := by
      grw [secondMoment, filter_subset]
      simp [Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset S.ResidueGL))]
    _ ≤ (∑ c : S.Classes, ∑ s : S.ResidueGL, η ^ 2) / S.unipotentCovolume ^ 2 := by
      gcongr with c _ s
      -- The sum of squares of a row is at most the square of its sum.
      grw [sum_sq_le_sq_sum_of_nonneg (by simp), sum_norm_amplitudeSum_sub_cut_le U c s]
    _ = Fintype.card S.Classes * (Fintype.card S.ResidueGL * η ^ 2) / S.unipotentCovolume ^ 2 := by
      simp
    _ ≤ S.identitySecondMoment * ((S.b ^ (𝔰.k ^ 3 * f) * 2) ^ 2 / S.b ^ 40 * η ^ 2) /
        S.unipotentCovolume ^ 2 := by
      grw [← h_classes, (le_div_iff₀ (by positivity)).2 card_residueGL_mul_b_pow_le]
    _ = (S.b ^ 40)⁻¹ * S.identitySecondMoment := by simp [hη, field]

end New.Filling

end SecondMoment

/-!
## Bound for a block of amplitudes of a stable set

The norm of a block is bounded under `New.Filling.IsAdmissible`, for the cut Bessel functions
(`New.FullOrCut.cut`) and a set `T` stable under the unipotent group on both sides
(`New.Filling.IsStable`).
-/

section SizeOfBlocks

open DoubleCoset MeasureTheory Matrix Finset Set ENNReal

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {T : Set (S.G E)}

/-- Let `p γ = γ w` with `p` in `U⁰_c` (the elements of the unipotent group `U_c` of the class `c`
that fix the frame) and `w` in `U_c'`. If `𝗀(γ) = S.termDisc γ`, formed from the last two leading
minors of the frame products of `γ`, is nonzero, then `w = 1`. Hence `p = 1`: the stabilizer in
`U⁰_c` of the coset `γ U_c'` is trivial. -/
lemma eq_one_of_mul_eq_mul_of_termDisc_ne_zero {c c' : S.Classes} {γ w p : S.G E}
    (hγ : S.termDisc γ ≠ 0) (hp : p ∈ S.classUnipotent₀ c) (hw : w ∈ S.classUnipotent c')
    (h_eq : p * γ = γ * w) : w = 1 := by
  -- As `p` fixes the frame, `w` fixes the frame of `δ = γ⁻¹`, whose matrix of products with the
  -- standard frame is invertible. So `w` fixes vectors `B` whose dual coordinates form the
  -- identity matrix.
  obtain ⟨hw_unip, -⟩ := hw
  have h_conj : w * γ⁻¹ = γ⁻¹ * p := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h_eq, mul_inv_cancel_right]
  have h_det : (S.frameProducts γ⁻¹).det ≠ 0 := by
    rw [frameProducts, frameGram_inv, det_conjTranspose, star_ne_zero]
    exact ((termDisc_pos_or_eq_zero γ).resolve_right hγ).2
  generalize γ⁻¹ = δ at h_conj h_det
  let toMatrix (g : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := g.1.1
  have h_fix : toMatrix w * frameImage (toMatrix δ) = frameImage (toMatrix δ) := by
    refine frameImage_mul.symm.trans ?_
    rw [h_conj]
    exact frameImage_mul_of_mem_besselU0 hp.2
  have h_inv : (S.frameProducts δ * (S.frameProducts δ)⁻¹).submatrix
      (Fin.castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) Fin.castSucc = 1 := by
    rw [mul_nonsing_inv _ h_det.isUnit, submatrix_one _ (Fin.castSucc_injective _)]
  apply eq_one_of_mem_besselU_of_fix
    (B := frameImage (toMatrix δ) * (S.frameProducts δ)⁻¹.submatrix id .castSucc) hw_unip
  · rw [← Matrix.mul_assoc, h_fix]
  · simpa [toMatrix, frameGram, splitGram, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
      using h_inv

open scoped Classical in
/-- Let `ρ` choose a representative in each double coset of `U⁰_c = S.classUnipotent₀ c` and
`U_c' = S.classUnipotent c'`, and let `γ` have `S.termDisc γ ≠ 0`. Then exactly one pair `(a, b)` in
these groups carries `γ` to the representative `a γ b⁻¹` of its double coset; this is written as a
sum of indicators equal to 1. -/
lemma tsum_ite_representative_eq_one {c c' : S.Classes}
    {ρ : DoubleCoset.Quotient (S.classUnipotent₀ c) (S.classUnipotent c') → S.G E}
    (hρ : ∀ q : DoubleCoset.Quotient (S.classUnipotent₀ c : Set (S.G E))
      (S.classUnipotent c' : Set (S.G E)),
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') (ρ q) = q) {γ : S.G E}
    (hγ : S.termDisc γ ≠ 0) :
    ∑' (a : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c)) (b : S.classUnipotent c'),
      (if ρ ⟦(a : S.classUnipotent c) * γ * (b : S.G E)⁻¹⟧ =
          (a : S.classUnipotent c) * γ * (b : S.G E)⁻¹ then (1 : ℝ≥0∞) else 0) = 1 := by
  obtain ⟨u, hu, u', hu', h_rep⟩ : ∃ u ∈ S.classUnipotent₀ c, ∃ u' ∈ S.classUnipotent c',
      ρ (DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ) = u * γ * u' :=
    (DoubleCoset.eq ..).mp (hρ _).symm
  have rep_eq (a : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c))
      (b : S.classUnipotent c') :
      ρ ⟦(a : S.classUnipotent c) * γ * (b : S.G E)⁻¹⟧ = u * γ * u' := by
    have h_same : DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ =
        DoubleCoset.mk _ _ ((a : S.classUnipotent c) * γ * (b : S.G E)⁻¹) :=
      (DoubleCoset.eq ..).mpr ⟨_, a.prop, _, b⁻¹.prop, rfl⟩
    exact (congrArg ρ h_same.symm).trans h_rep
  simp_rw [rep_eq, ← ENNReal.tsum_prod]
  let a₀ : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c) := ⟨⟨u, hu.1⟩, hu⟩
  rw [tsum_eq_single (a₀, (⟨u', hu'⟩ : S.classUnipotent c')⁻¹) ?_]
  · simp [a₀]
  rintro ⟨a, b⟩ h_ne
  refine ite_eq_right fun h_eq ↦ h_ne ?_
  have h_conj : u⁻¹ * (a : S.classUnipotent c) * γ = γ * (u' * b) := by
    -- Multiply the equation of the representatives by `u⁻¹` on the left and by `b` on the right.
    simpa [mul_assoc] using congrArg (fun g : S.G E ↦ u⁻¹ * g * (b : S.G E)) h_eq.symm
  have hw : u' * b = 1 :=
    eq_one_of_mul_eq_mul_of_termDisc_ne_zero hγ (mul_mem (inv_mem hu) a.prop)
      (mul_mem hu' b.prop) h_conj
  rw [hw, mul_one, mul_eq_right, inv_mul_eq_one] at h_conj
  exact Prod.ext (Subtype.ext (Subtype.ext h_conj.symm))
    (Subtype.ext (eq_inv_of_mul_eq_one_right hw))

variable [S.IsAdmissible]

/-- **Open cell.** Let `W` be the cut Bessel vector on the archimedean points, so that the kernel
`S.besselKernel .cut γ y` is the tensor `W(y) ⊗ W(γ⁻¹ y)^*`; with `.full` the uncut vector is meant.
A point `y` lies in the cut at the place `v` (`InCut`) if its size `besselLength` is at most
`b ^ (6 n + 2)`, where `b = S.b` is the size parameter and `n = ϱ + 1`. It lies in the box
(`frameBox`) if it moves the frame to vectors `y⁻¹ f_a` of norm at most `ρ = S.frameBoxRadius`. Let
`γ` be near, that is, some `y` has `y` and `γ⁻¹ y` both reduced (`reducedPoints`) and in the cut at
every place, and let `𝗀(γ) = S.termDisc γ ≠ 0`. Let the weight `ω ≤ 1` be measurable, left invariant
under the fixer of the frame, and zero at the points that at some place lie in the cut but not in
the box. Let `ε²` bound the product over `v` of the numbers `pairingBoundSq`: explicit bounds for
the squared local pairing, in terms of the local value of `𝗀`, the radius `ρ`, and the degree and
the dimension of the Bessel system `S.besselSystem v`. Then the integral of `ω` times the cut kernel
has norm at most `ε` plus the integral of `ω` times the norm of the difference of the full and the
cut kernel. -/
theorem enorm_integral_besselKernel_le [HasPrimitiveRoot5040 E] {γ : S.G E} (h_near : S.IsNear γ)
    (h_disc : S.termDisc γ ≠ 0) {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (ω_meas : Measurable ω) (ω_le : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁, ω y ≤ 1)
    (ω_inv : ∀ t y : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, t v ∈ besselFixer) → ω (t * y) = ω y)
    (ω_box : ∀ (y : NumberField.InfinitePlace E → 𝔰.G₁) (v : NumberField.InfinitePlace E),
      ω y ≠ 0 → InCut (y v) S.b → y v ∈ frameBox S.frameBoxRadius)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_pairingBound : ∏ v : NumberField.InfinitePlace E,
      pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg
      S.frameBoxRadius (Fintype.card (S.besselSystem v).Index) ≤ ε ^ 2) :
    ‖∫ y : NumberField.InfinitePlace E → 𝔰.G₁, (ω y).toReal • S.besselKernel .cut γ y‖ₑ ≤
      .ofReal ε +
      ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
        ω y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ := by
  obtain ⟨y₀, y₀_boxed, γy₀_boxed⟩ :
      ∃ y₀ ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y₀ ∈ S.boxedPoints := h_near
  have h_kernel (σ : FullOrCut) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselKernel σ γ y = BesselSystem.pairKernel S.besselSystem σ (S.ratToInf γ) y := by
    ext
    simp [besselKernel, besselFn, BesselSystem.pairKernel, prod_mul_distrib]
  have h_pos (v : NumberField.InfinitePlace E) :
      0 < RealPlace.gramDiscReal (realFrameGram (S.ratToInf γ v)) := by
    simp [gramDiscReal_realFrameGram_ratToInf, prod_pos, h_disc]
  have h_radius (_ : NumberField.InfinitePlace E) : S.b ^ (6 * 𝔰.n + 2) ≤ S.frameBoxRadius :=
    pow_right_mono₀ S.one_le_b (by nlinarith [S.ten_pow_five_le_varrho])
  -- Apply the bound for one pairing to the weight `φ`, which is `ω` with complex values.
  let φ (z : NumberField.InfinitePlace E → 𝔰.G₁) : ℂ := (ω z).toReal
  have φ_meas : Measurable φ := by fun_prop
  have φ_le (z : NumberField.InfinitePlace E → 𝔰.G₁) : ‖φ z‖ ≤ 1 := by
    simp [φ, toReal_le_of_le_ofReal, ω_le]
  have φ_enorm_le (z : NumberField.InfinitePlace E → 𝔰.G₁) : ‖φ z‖ₑ ≤ ω z := by
    simpa [φ, ← ofReal_norm] using ofReal_toReal_le
  have φ_inv (t z : NumberField.InfinitePlace E → 𝔰.G₁)
      (ht : ∀ v : NumberField.InfinitePlace E, t v ∈ besselFixer) : φ (t * z) = φ z := by
    simp only [φ, ω_inv t z ht]
  have φ_box (z : NumberField.InfinitePlace E → 𝔰.G₁)
      (hz : φ z • BesselSystem.pairKernel S.besselSystem .cut (S.ratToInf γ) z ≠ 0)
      (v : NumberField.InfinitePlace E) : z v ∈ frameBox S.frameBoxRadius := by
    have hω_ne : ω z ≠ 0 := fun h_zero ↦ hz (by simp [φ, h_zero])
    have h_kernel_ne : S.besselKernel .cut γ z ≠ 0 := by
      rw [h_kernel]
      exact right_ne_zero_of_smul hz
    obtain ⟨h_cut, -⟩ := inCut_of_besselKernel_ne_zero h_kernel_ne v
    exact ω_box z v hω_ne h_cut
  obtain ⟨-, h_integral_le⟩ := BesselSystem.enorm_integral_pairKernel_cut_le S.besselSystem h_pos
    (mem_frameBox_of_mem_boxedPoints y₀_boxed) (mem_frameBox_of_mem_boxedPoints γy₀_boxed)
    h_radius φ_meas φ_le φ_inv φ_box
  have h_sqrt_le : √(∏ v : NumberField.InfinitePlace E,
      pairingBoundSq (S.ratToInf γ v) (S.besselSystem v).deg
        S.frameBoxRadius (Fintype.card (S.besselSystem v).Index)) ≤ ε :=
    Real.sqrt_le_iff.2 ⟨hε, h_pairingBound⟩
  simp only [h_kernel, ← Complex.coe_smul]
  refine h_integral_le.trans ?_
  gcongr with z
  exact φ_enorm_le z

/-- Let `U_c` be the unipotent group of the class `c` and `U⁰_c` its subgroup fixing the frame. An
archimedean point `y` is reduced if the entries above the diagonal of the matrix `S.ratTriangle y`
lie in a fixed set of representatives modulo `M 𝓞_E`, and boxed if moreover its size `besselLength`
is at most `b ^ (6 n + 2)` at every infinite place. If the cut Bessel kernel `W(y) ⊗ W(γ⁻¹ y)^*` of
`γ` is nonzero at a reduced point `y`, then the double coset `U⁰_c γ U_c'` contains an element `δ`
that is near and is the chosen element of its smaller double coset `U⁰_c δ U⁰_c'`. -/
lemma exists_isNearRepresentative_of_besselKernel_ne_zero [HasPrimitiveRoot5040 E]
    {c c' : S.Classes} {γ : S.G E}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.besselKernel .cut γ y ≠ 0)
    (h_reduced : S.reducedIndicator y ≠ 0) :
    ∃ δ : S.G E, S.IsNearRepresentative c c' δ ∧
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') δ =
        DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ := by
  -- Translate `γ⁻¹ y` into the boxed points by `u ∈ U_c'` and take the chosen element of the orbit
  -- of `γ u⁻¹`.
  have h_cut (v : NumberField.InfinitePlace E) :
      InCut (y v) S.b ∧ InCut (((S.ratToInf γ)⁻¹ * y) v) S.b :=
    inCut_of_besselKernel_ne_zero hy v
  obtain ⟨u, hu, u_box⟩ : ∃ u ∈ S.classUnipotent c',
      S.ratToInf u * ((S.ratToInf γ)⁻¹ * y) ∈ S.boxedPoints :=
    exists_classUnipotent_mul_mem_boxedPoints c' fun v ↦ (h_cut v).2
  have h_near : S.IsNear (γ * u⁻¹) :=
    ⟨y, mem_boxedPoints_of_reducedIndicator_ne_zero h_reduced fun v ↦ (h_cut v).1,
      by simpa [mul_assoc] using u_box⟩
  obtain ⟨a, ha, b, ⟨hb_unip, hb_fix⟩, out_eq⟩ : ∃ a ∈ S.classUnipotent₀ c,
      ∃ b ∈ S.classUnipotent₀ c', (DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ c')
        (γ * u⁻¹)).out = a * (γ * u⁻¹) * b :=
    (DoubleCoset.eq ..).1 (DoubleCoset.out_eq' ..).symm
  refine ⟨a * (γ * u⁻¹) * b,
    ⟨h_near.mul_of_mem_besselU0 ha.2 hb_fix, by simp [← out_eq]⟩, ?_⟩
  exact ((DoubleCoset.eq ..).2 ⟨a, ha, u⁻¹ * b, mul_mem (inv_mem hu) hb_unip, by group⟩).symm

/-- The element `𝗀(γ) = |D_{ϱ+1}|² - N² |D_ϱ|²` (`termDisc γ`), formed from the last two leading
minors of the matrix of frame products, is an algebraic integer for a rational `γ` in
`S.termsOver c s c'`. -/
lemma isIntegral_termDisc {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') : IsIntegral ℤ (S.termDisc γ) := by
  have h_entries : ∀ i k, IsIntegral ℤ (S.frameProducts γ i k) := isIntegral_frameProducts hγ
  have h_det : IsIntegral ℤ (S.frameProducts γ).det := IsIntegral.det h_entries
  have h_minor : IsIntegral ℤ (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc) :=
    IsIntegral.det fun i k ↦ h_entries _ _
  exact (h_det.mul (map_isIntegral_int (starRingEnd E) h_det)).sub
    (((isIntegral_natCast ..).pow 2).mul (h_minor.mul (map_isIntegral_int (starRingEnd E) h_minor)))

/-- If no element `δ` of the double coset `U⁰_c γ U_c'` is near and the chosen element of
`U⁰_c δ U⁰_c'` (`IsNearRepresentative`), then the cut Bessel kernel of `γ` is zero at every reduced
point `y`, that is, wherever `S.reducedIndicator y ≠ 0`. -/
lemma toReal_smul_besselKernel_eq_zero [HasPrimitiveRoot5040 E] {c c' : S.Classes} {γ : S.G E}
    (h_none : ∀ δ : S.G E, S.IsNearRepresentative c c' δ →
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') δ ≠
        DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    (S.reducedIndicator y).toReal • S.besselKernel .cut γ y = 0 := by
  by_contra hy
  have h_kernel : S.besselKernel .cut γ y ≠ 0 := right_ne_zero_of_smul hy
  obtain ⟨δ, hδ, h_same⟩ := exists_isNearRepresentative_of_besselKernel_ne_zero (c := c) (c' := c')
    h_kernel fun h_zero ↦ hy (by simp [h_zero])
  exact h_none δ hδ h_same

open scoped Classical in
omit [S.IsAdmissible] in
/-- Let `T` be a set of rational elements with `𝗀 = termDisc ≠ 0` that is stable under the rational
unipotent group on both sides, and let `ρ` choose a representative in each double coset
`U⁰_c γ U_c'`, where `U_c = S.classUnipotent c` and `U⁰_c` is its subgroup fixing the frame. Let
`ω` be a partition of unity in boxes for `U_c` modulo `U⁰_c`; the property used is that
`∑ x ∈ U_c, a x * ω (x y) = 1` for every weight `a` whose sum over each coset `U⁰_c x` is one. Then
for `γ ∈ T` the sum of `ω (u y)` over the pairs `(u, u')` in `U_c × U_c'` for which `u γ u'⁻¹` is
the representative of its double coset equals one. -/
lemma tsum_representative_weight_eq_one {c c' : S.Classes}
    {ρ : DoubleCoset.Quotient (S.classUnipotent₀ c) (S.classUnipotent c') → S.G E}
    (hρ : ∀ q : DoubleCoset.Quotient (G := S.G E) (S.classUnipotent₀ c) (S.classUnipotent c'),
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') (ρ q) = q)
    {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞} (hω : S.IsBoxPartitionOfUnity c ω)
    (hT : S.IsStable T) (h_disc : ∀ γ ∈ T, S.termDisc γ ≠ 0) {γ : S.G E} (hγ : γ ∈ T)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c × S.classUnipotent c',
      (if ρ ⟦u.1 * γ * u.2⁻¹⟧ = u.1 * γ * u.2⁻¹ then 1 else 0) *
        ω (S.ratToInf u.1 * y) = 1 := by
  let repIndicator (g : S.G E) : ℝ≥0∞ := if ρ ⟦g⟧ = g then 1 else 0
  let repCount (x : S.classUnipotent c) : ℝ≥0∞ :=
    ∑' u : S.classUnipotent c', repIndicator (x * γ * (u : S.G E)⁻¹)
  -- The sum of `repCount` over each coset of `U⁰_c` is one, so the partition property applies.
  have h_coset (x : S.classUnipotent c) :
      ∑' b : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c), repCount (b.1 * x) = 1 := by
    have h_mem : x * γ ∈ T := by simpa using (hT _ (inv_mem x.prop).1 1 (one_mem _) γ).2 hγ
    simpa [repCount, repIndicator, mul_assoc] using
      tsum_ite_representative_eq_one hρ (h_disc _ h_mem)
  have h_sum : ∑' x : S.classUnipotent c, repCount x * ω (S.ratToInf x * y) = 1 :=
    hω.tsum_mul_eq_one _ repCount h_coset
  rw [ENNReal.tsum_prod']
  simpa [repCount, repIndicator, ← ENNReal.tsum_mul_right] using h_sum

variable [HasPrimitiveRoot5040 E]

open scoped Classical in
/-- The bound for a block through the open cell. Let `T` be a set of rational elements, invariant
under the rational unipotent group on both sides, on which `𝗀 = termDisc` does not vanish. The terms
over `(c, s, c')` are the `γ` with `h_c⁻¹ γ h_c'` integral and of reduction `s`, and the cut block
`amplitudeSum` is the sum of their amplitudes, the integrals of the cut Bessel kernel against the
cutoffs of `c` and `c'`. Its norm is at most the covolume `ν = unipotentCovolume` times a sum over
the terms `γ` that are near and are the chosen element of their double coset `U⁰_c γ U⁰_c'`, with
`U⁰_c` the group of the unipotent elements of the class `c` fixing the frame. The summand is
`orbitBound j x`, an explicit constant times `x ^ (-k / 2)`, at the top rank `j = ⊤ = ϱ + 1` and at
`x = termDiscNorm γ`, the product of the `|𝗀(γ)|_v` over the infinite places. -/
lemma enorm_amplitudeSum_le_orbitBound_top (hT : S.IsStable T)
    (h_disc : ∀ γ ∈ T, S.termDisc γ ≠ 0) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'),
      if S.IsNearRepresentative c c' γ then
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ))
      else 0 := by
  -- Unfold so that one term `γ` of each double coset `U⁰_c γ U_c'` contributes, with the weight
  -- `ω y`, the indicator of the reduced points. The open cell bounds its integral.
  let ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞ := S.reducedIndicator
  have hω_partition : S.IsBoxPartitionOfUnity c ω := isBoxPartitionOfUnity_reducedIndicator c
  have ω_box (y : NumberField.InfinitePlace E → 𝔰.G₁) (v : NumberField.InfinitePlace E)
      (hy : ω y ≠ 0) (h_cut : InCut (y v) S.b) : y v ∈ frameBox S.frameBoxRadius := by
    simpa only [mul_one] using
      hω_partition.mem_frameBox hy zero_le_one (h_cut.trans_eq (mul_one _).symm)
  -- In each double coset choose a representative, one with `IsNearRepresentative` if there is one.
  choose ρ hρ using fun q : DoubleCoset.Quotient (G := S.G E) (S.classUnipotent₀ c)
    (S.classUnipotent c') ↦
    exists_maximalFor_of_wellFoundedGT (fun γ : S.G E ↦
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') γ = q)
        (S.IsNearRepresentative c c') q.exists_rep
  let repIndicator (γ : S.G E) : ℝ≥0∞ := if ρ ⟦γ⟧ = γ then 1 else 0
  let φ (γ : S.G E) (y : NumberField.InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ := repIndicator γ * ω y
  have φ_sum (γ : S.G E) (hγ : γ ∈ T ∩ S.termsOver c s c')
      (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c × S.classUnipotent c',
        φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 :=
    tsum_representative_weight_eq_one (fun q ↦ (hρ q).1) hω_partition hT h_disc hγ.1 y
  obtain ⟨ω_meas, -, -, ω_le, ω_inv⟩ := hω_partition
  have h_cut_sum : HasSum (fun γ : ↥(T ∩ S.termsOver c s c') ↦
      ∫ y, (φ γ y).toReal • S.besselKernel .cut γ y) (S.amplitudeSum .cut T c s c') :=
    (hasSum_amplitudeSum_of_cutoff hT c s c' φ φ_sum (by fun_prop)).1
  have h_tail : ∑' γ : ↥(T ∩ S.termsOver c s c'), ∫⁻ y,
        φ γ y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ ≤
      ENNReal.ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) :=
    (hasSum_amplitudeSum_of_cutoff (side := .full) hT c s c' φ φ_sum (by fun_prop)).2.2
  grw [← h_cut_sum.tsum_eq, enorm_tsum_le_tsum_enorm]
  gcongr with γ
  obtain ⟨hγT, hγ_over⟩ := γ.2
  by_cases! h_rep : ρ ⟦γ⟧ ≠ γ
  · simp [φ, repIndicator, h_rep]
  -- Replace the weight by `ω y`, as `γ` is the representative.
  have φ_eq (y : NumberField.InfinitePlace E → 𝔰.G₁) : φ γ y = ω y := by
    simp [φ, repIndicator, h_rep]
  simp only [φ_eq]
  split_ifs with h_nearRep
  · -- `𝗀(γ)` is a nonzero algebraic integer, so its norm is at least `1`. The pairing bound and the
    -- cost of removing the cut are each at most half of the covolume times the orbit bound.
    have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
    obtain ⟨h_near, -⟩ := h_nearRep
    set ε : ℝ := S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ) / 2 with h_eps
    have h_one_le : 1 ≤ S.termDiscNorm γ :=
      one_le_prod_norm_Φ (isIntegral_termDisc hγ_over) (h_disc γ hγT)
    have hε : 0 ≤ ε := by simp only [h_eps, orbitBound]; positivity
    calc
      _ ≤ .ofReal ε + ∫⁻ y, ω y * ‖S.besselKernel .full γ y - S.besselKernel .cut γ y‖ₑ :=
        enorm_integral_besselKernel_le h_near (h_disc γ hγT) ω_meas ω_le ω_inv ω_box hε
          (prod_pairingBoundSq_le h_one_le)
      _ ≤ .ofReal ε + .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
        gcongr
        simpa only [φ_eq] using (ENNReal.le_tsum γ).trans h_tail
      _ ≤ .ofReal ε + .ofReal ε := by grw [h_near.inv_pow_le_orbitBound h_one_le]
      _ = _ := by rw [← ofReal_add hε hε, add_halves]
  · -- The representative `γ` is maximal for `IsNearRepresentative` in its double coset and fails
    -- it, so no element of the double coset satisfies it, and the integrand vanishes.
    obtain ⟨-, h_maximal⟩ := hρ ⟦γ⟧
    have h_none (δ : S.G E) (hδ : S.IsNearRepresentative c c' δ) :
        DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent c') δ ≠ DoubleCoset.mk _ _ γ.1 :=
      fun h_same ↦ h_nearRep (by simpa [h_rep] using h_maximal h_same (fun _ ↦ hδ) hδ)
    simp [ω, toReal_smul_besselKernel_eq_zero h_none]

/-- If the majorant `S.amplitudeMajorant .cut c c' γ` of the amplitude of `γ` over the classes `c`,
`c'` is nonzero, then `γ` is near (`S.IsNear γ`): some archimedean point `y` has both `y` and
`γ⁻¹ y` in `S.boxedPoints`. -/
lemma isNear_of_amplitudeMajorant_ne_zero {c c' : S.Classes} {γ : S.G E}
    (hγ : S.amplitudeMajorant .cut c c' γ ≠ 0) : S.IsNear γ := by
  by_contra h_far
  -- If `γ` is not near, the boxed cutoffs at `y` and at `γ⁻¹ y` are never both nonzero, so the
  -- first factor in the bound of Schur's test vanishes.
  have h_cutoff (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.boxCutoff c y = 0 ∨ S.boxCutoff c' ((S.ratToInf γ)⁻¹ * y) = 0 := by
    by_contra! ⟨hy, hγy⟩
    exact h_far ⟨y, mem_of_indicator_ne_zero hy, mem_of_indicator_ne_zero hγy⟩
  have h_integral : S.schurIntegral c c' γ 0 = 0 := by
    rw [schurIntegral, ← lintegral_zero]
    refine lintegral_congr fun y ↦ ?_
    obtain hy | hγy := h_cutoff y
    · simp [hy]
    · simp [schurWeight, hγy]
  have h_schur : S.amplitudeMajorant .cut c c' γ ^ 2 ≤
      S.schurIntegral c c' γ 0 * S.schurIntegral c' c γ⁻¹ 0 := amplitudeMajorant_sq_le 0
  rw [h_integral, zero_mul] at h_schur
  exact pow_ne_zero 2 hγ (nonpos_iff_eq_zero.1 h_schur)

open scoped Classical in
/-- The bound for a block by Schur's test. Write `D_l(γ)` for the leading minors of the matrix of
products of the frame with its image under `γ`, and `f` for the number of infinite places. Let `T`
be stable under the rational unipotent group on both sides, with all elements of cell rank `j`: the
two flags share vectors from the index `j` on, `D_j ≠ 0`, and `𝗀 = termDisc` is nonzero exactly if
`j = ϱ + 1`. Suppose that on `T` the norm `termDiscNorm` of `𝗀` is at most `N ^ f * minorNorm j`,
where `minorNorm j` is the norm of `D_j`, divided by `N ^ (2 f)` at the top rank, and that no
element of `T` over `(c, s, c')` has cell rank `0`. Then the cut block is at most the covolume
`ν = unipotentCovolume` times a sum over the near terms `γ` that are the chosen element of their
double coset `U⁰_c γ U⁰_c'` under the frame-fixing unipotent groups. The summand is
`orbitBound j x`, an explicit constant depending on `j` times `x ^ (-k / 2)`, at
`x = maxGauge j c c' γ`. -/
lemma enorm_amplitudeSum_le_of_termDiscNorm_le (hT : S.IsStable T) {j : Fin (𝔰.ϱ + 2)}
    (h_cell : ∀ γ ∈ T, S.HasCellRank j γ)
    (h_disc_le : ∀ γ ∈ T, S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm j γ)
    {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    (h_not_rank_zero : ∀ γ ∈ T ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'),
      if S.IsNearRepresentative c c' γ then
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))
      else 0 := by
  -- Sum the absolute amplitudes orbit by orbit.
  set X : Set (S.G E) := T ∩ S.termsOver c s c'
  have h_out (g : S.G E) : ∃ u ∈ S.classUnipotent₀ c, ∃ v ∈ S.classUnipotent₀ c',
      (DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ c') g).out = u * g * v :=
    (DoubleCoset.eq ..).1 (DoubleCoset.out_eq' ..).symm
  choose u hu v hv out_eq using h_out
  have rep_mem (γ : X) : u γ * γ.1 * v γ ∈ X := by
    obtain ⟨hγT, hγ_over⟩ := γ.2
    -- An element of `U⁰_c` lies in the unipotent group and over the block `(c, 1, c)`.
    obtain ⟨⟨hu_mem, hu_over⟩, -⟩ := hu γ
    obtain ⟨⟨hv_mem, hv_over⟩, -⟩ := hv γ
    exact ⟨(hT (u γ)⁻¹ (inv_mem hu_mem) _ hv_mem _).2 hγT,
      by simpa using New.Filling.termsOver.mul
          (New.Filling.termsOver.mul (hu_over : u γ ∈ S.termsOver c 1 c) hγ_over)
          (hv_over : v γ ∈ S.termsOver c' 1 c')⟩
  -- `rep γ` is the chosen element of the orbit of `γ`.
  let rep (γ : X) : X := ⟨u γ * γ.1 * v γ, rep_mem γ⟩
  have fibre_le (δ : X) : ∑' γ : rep ⁻¹' {δ}, S.amplitudeMajorant .cut c c' γ ≤
      if S.IsNearRepresentative c c' δ then
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' δ))
      else 0 := by
    by_cases h_zero : ∑' γ : rep ⁻¹' {δ}, S.amplitudeMajorant .cut c c' γ = 0
    · simp [h_zero]
    -- If the sum is nonzero, some `γ` in the orbit has a nonzero amplitude majorant, so it is near.
    obtain ⟨⟨γ, rfl⟩, hγ⟩ := ENNReal.summable.tsum_ne_zero_iff.1 h_zero
    have h_nearRep : S.IsNearRepresentative c c' (rep γ) :=
      ⟨(isNear_of_amplitudeMajorant_ne_zero hγ).mul_of_mem_besselU0 (hu γ).2 (hv γ).2,
        by simp [rep, ← out_eq]⟩
    obtain ⟨hδT, hδ_over⟩ := rep_mem γ
    have hj : j ≠ 0 := fun hj ↦ h_not_rank_zero γ γ.2 (by simpa [hj] using h_cell γ γ.2.1)
    have fibre_sub : Subtype.val '' (rep ⁻¹' {rep γ}) ⊆
        doubleCoset (rep γ : S.G E) (S.classUnipotent₀ c) (S.classUnipotent₀ c') := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : rep γ = u x * x.1 * v x := congrArg Subtype.val hx.symm
      rw [hx', doubleCoset_eq_of_mem (mem_doubleCoset.2 ⟨u x, hu x, v x, hv x, rfl⟩)]
      exact mem_doubleCoset_self ..
    rw [ite_eq_left h_nearRep]
    calc
      _ ≤ ∑' x : doubleCoset (rep γ : S.G E) (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
          S.amplitudeMajorant .cut c c' x :=
        (tsum_image _ Subtype.val_injective.injOn).symm.trans_le (tsum_mono_subtype _ fibre_sub)
      _ ≤ _ := tsum_amplitudeMajorant_orbit_le hδ_over (h_cell _ hδT) hj (h_disc_le _ hδT)
  calc
    _ ≤ ∑' γ : X, S.amplitudeMajorant .cut c c' γ :=
      enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ ↦ enorm_amplitude_le ..)
    _ = ∑' δ : X, ∑' γ : rep ⁻¹' {δ}, S.amplitudeMajorant .cut c c' γ := (tsum_fiberwise _ rep).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fibre_le

/-- Write `D_l(γ)` for the leading minors of the matrix of products of the frame with its image
under `γ`, `𝗀 = |D_{ϱ+1}|² - N² |D_ϱ|²`, and `f` for the number of infinite places. Let `T` be
stable under the rational unipotent group on both sides, with all elements of cell rank `j`, and
with no element of cell rank `0` over `(c, s, c')`. Then the cut block is at most the covolume
`ν = unipotentCovolume` times a sum over the near terms `γ` that are the chosen element of their
double coset `U⁰_c γ U⁰_c'` under the frame-fixing unipotent groups. The summand is
`orbitBound j x`, an explicit constant depending on `j` times `x ^ (-k / 2)`, at
`x = maxGauge j c c' γ`. This is the larger of the norm `termDiscNorm` of `𝗀` and
`N ^ f * minorNorm j`, divided by the lattice indices `isotropicRowsIndex j` at `h_c⁻¹ γ h_c'` and
at its inverse. The sum is empty, and the block is `0`, unless `s` agrees: integral unipotent `u`,
`u'` whose reductions satisfy `u s = s u'` have the same value of the character `unipotentChar`. -/
lemma enorm_amplitudeSum_le_orbitBound (hT : S.IsStable T) {j : Fin (𝔰.ϱ + 2)}
    (h_cell : ∀ γ ∈ T, S.HasCellRank j γ) {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    (h_not_rank_zero : ∀ γ ∈ T ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : {γ ∈ T ∩ S.termsOver c s c' | S.Agrees s ∧ S.IsNearRepresentative c c' γ},
        ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ)) := by
  classical
  -- On the set `K` of terms where the norm of `𝗀` exceeds `N ^ f * minorNorm j` use the open cell;
  -- off `K` use Schur's test.
  by_cases! hs : ¬S.Agrees s
  · simp [amplitudeSum_eq_zero_of_not_agrees, hT, hs]
  let bound (γ : S.G E) : ℝ≥0∞ :=
    if S.IsNearRepresentative c c' γ then .ofReal
      (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))
    else 0
  let K : Set (S.G E) := {γ | S.N ^ numInfPlaces E * S.minorNorm j γ < S.termDiscNorm γ}
  have K_stable : S.IsStable K := by
    simp +contextual [IsStable, K, minorNorm, termDiscNorm,
      frameDisc_frameGram_inv_mul_mul_of_mem_besselU,
      leadingMinor_frameGram_besselU_mul]
  have on_stable : S.IsStable (T ∩ K) := fun u hu u' hu' γ ↦
    and_congr (hT u hu u' hu' γ) (K_stable u hu u' hu' γ)
  have off_stable : S.IsStable (T ∩ Kᶜ) := fun u hu u' hu' γ ↦
    and_congr (hT u hu u' hu' γ) (K_stable u hu u' hu' γ).not
  have disc_ne (γ : S.G E) (hγ : γ ∈ K) : S.termDisc γ ≠ 0 := fun h_zero ↦ hγ.out.not_ge <| by
    rw [show S.termDiscNorm γ = 0 by simp [termDiscNorm, h_zero], minorNorm]
    positivity
  have on_K : ‖S.amplitudeSum .cut (T ∩ K) c s c'‖ₑ ≤
      ∑' γ : ↥(T ∩ K ∩ S.termsOver c s c'), bound γ := by
    refine (enorm_amplitudeSum_le_orbitBound_top on_stable (fun γ hγ ↦ disc_ne γ hγ.2) c s c').trans
      (ENNReal.tsum_le_tsum fun ⟨γ, ⟨hγT, hγK⟩, _⟩ ↦ ?_)
    -- A term with `𝗀 ≠ 0` has the top cell rank, where the indices are `1`.
    have h_ne : S.termDisc γ ≠ 0 := disc_ne γ hγK
    obtain rfl : j = ⊤ := by grind [HasCellRank]
    simp [bound, (h_cell γ hγT).maxGauge_eq, isotropicRowsIndex_top, hγK.out.le]
  have off_K : ‖S.amplitudeSum .cut (T ∩ Kᶜ) c s c'‖ₑ ≤
      ∑' γ : ↥(T ∩ Kᶜ ∩ S.termsOver c s c'), bound γ :=
    enorm_amplitudeSum_le_of_termDiscNorm_le off_stable (fun γ hγ ↦ h_cell γ hγ.1)
      (fun γ hγ ↦ not_lt.1 hγ.2) fun γ ⟨⟨hγT, _⟩, hγ_over⟩ ↦ h_not_rank_zero γ ⟨hγT, hγ_over⟩
  calc
    _ ≤ ∑' γ : ↥(T ∩ Kᶜ ∩ S.termsOver c s c' ∪ T ∩ K ∩ S.termsOver c s c'), bound γ := by
      rw [amplitudeSum_eq_inter_compl_add_inter T K,
        ENNReal.summable.tsum_union_disjoint (by grind) ENNReal.summable]
      exact (enorm_add_le ..).trans (add_le_add off_K on_K)
    _ ≤ ∑' γ : ↥(T ∩ S.termsOver c s c'), bound γ := tsum_mono_subtype bound (by grind)
    _ = _ := by
      rw [_root_.tsum_subtype _ bound,
        _root_.tsum_subtype _ fun γ ↦
          ENNReal.ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ))]
      -- Both sums agree, as `s` agrees and `bound` vanishes unless `IsNearRepresentative` holds.
      exact tsum_congr fun γ ↦ by grind [indicator]

/-- For a function `f` on the rational elements, the amplitude sum `S.amplitudeSum side T c s c'` is
the sum over `i` of the amplitude sums `S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c'` of the
fibres. -/
lemma hasSum_amplitudeSum_fibre {side : FullOrCut} {ι : Type} (f : S.G E → ι) (c : S.Classes)
    (s : S.ResidueGL) (c' : S.Classes) :
    HasSum (fun i : ι ↦ S.amplitudeSum side (T ∩ f ⁻¹' {i}) c s c')
      (S.amplitudeSum side T c s c') := by
  refine ((summable_amplitude ..).hasSum.tsum_fiberwise
    fun γ : ↥(T ∩ S.termsOver c s c') ↦ f γ).congr_fun fun i ↦ ?_
  -- Both sides sum the amplitudes over the same set of terms, written in two ways.
  have h_set : {γ | f γ = i ∧ γ ∈ T ∧ γ ∈ S.termsOver c s c'} =
      T ∩ f ⁻¹' {i} ∩ S.termsOver c s c' := by grind
  simp [amplitudeSum, ← tsum_image, _root_.tsum_subtype, Set.image, h_set]

/-- For a function `f` on the rational elements, the norm of the cut amplitude sum
`S.amplitudeSum .cut T c s c'` is at most the sum over `i` of the norms of the cut amplitude sums of
the fibres `T ∩ f ⁻¹' {i}` at the same `c`, `s`, `c'`. -/
lemma enorm_amplitudeSum_le_tsum_fibre {ι : Type} (f : S.G E → ι) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤ ∑' i : ι, ‖S.amplitudeSum .cut (T ∩ f ⁻¹' {i}) c s c'‖ₑ := by
  grw [← (hasSum_amplitudeSum_fibre f c s c').tsum_eq, enorm_tsum_le_tsum_enorm]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- Every element of `Γ* = S.remainingTerms` has a cell rank, namely `S.cellRank γ`. -/
lemma hasCellRank_cellRank_of_mem {γ : S.G E} (hγ : γ ∈ S.remainingTerms) :
    S.HasCellRank (S.cellRank γ) γ := by
  obtain h_disc | ⟨h_agree, h_disc, -⟩ := mem_remainingTerms_iff.1 hγ
  · exact (hasCellRank_last h_disc).hasCellRank_cellRank
  · obtain ⟨j, hj⟩ := h_agree.exists_hasCellRank h_disc
    exact hj.hasCellRank_cellRank

/-- **Size.** Let `S` be admissible filling data of shape `𝔰` over a CM field `E` with a primitive
root of unity of order 5040. The set `Γ* = S.remainingTerms` consists of the rational `γ` with
`𝗀(γ) = S.termDisc γ ≠ 0`, and of those with `𝗀(γ) = 0` that move the isotropic space `⟨e₁, …, e_ϱ⟩`
and for which the unipotent character takes the same value at unipotent `u`, `u'` with `u γ = γ u'`.
Let `T ⊆ Γ*` be stable under the rational unipotent group on both sides, and fix classes `c`, `c'`
and a reduction `s`. The norm of the cut block is at most the covolume `unipotentCovolume` times the
sum of the sizes of the near representatives. These are the terms of `T` over the block that are
near, are the chosen element of their orbit `U⁰_c γ U⁰_c'` and have a cell rank `j ≤ ϱ + 1`,
provided `s` agrees; otherwise there are none. -/
theorem enorm_amplitudeSum_le_tsum_termSize (hT : S.IsStable T) (h_sub : T ⊆ S.remainingTerms)
    (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ≤
      ∑' γ : S.nearRepresentativesOver T c s c',
        .ofReal (S.unipotentCovolume * S.termSize c c' γ) := by
  -- Sort the terms by their cell rank and bound each part.
  let size (γ : S.G E) : ℝ≥0∞ := .ofReal (S.unipotentCovolume * S.termSize c c' γ)
  grw [enorm_amplitudeSum_le_tsum_fibre S.cellRank c s c', ← ENNReal.tsum_fiberwise _
    fun γ : S.nearRepresentativesOver T c s c' ↦ S.cellRank γ]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  let part : Set (S.G E) := T ∩ S.cellRank ⁻¹' {j}
  have h_stable : S.IsStable part := by
    intro u hu u' hu' γ
    have h_iff (i : Fin (𝔰.ϱ + 2)) : S.HasCellRank i (u⁻¹ * γ * u') ↔ S.HasCellRank i γ :=
      S.isStable_hasCellRank i u hu u' hu' γ
    have cellRank_eq : S.cellRank (u⁻¹ * γ * u') = S.cellRank γ := by
      simp only [cellRank, h_iff]
    simp [part, cellRank_eq, hT u hu u' hu' γ]
  have h_cell : ∀ γ ∈ part, S.HasCellRank j γ := by
    rintro γ ⟨hγT, rfl : S.cellRank γ = j⟩
    exact hasCellRank_cellRank_of_mem (h_sub hγT)
  have h_not_rank_zero : ∀ γ ∈ part ∩ S.termsOver c s c', ¬S.HasCellRank 0 γ := by
    rintro γ ⟨⟨hγT, -⟩, -⟩ h_zero
    exact h_zero.normOnePairOccursFrom.notMem_remainingTerms (h_sub hγT)
  grw [enorm_amplitudeSum_le_orbitBound h_stable h_cell h_not_rank_zero]
  -- The terms in this bound are near representatives of `T` with cell rank `j`.
  let near : Set (S.G E) :=
    {γ ∈ part ∩ S.termsOver c s c' | S.Agrees s ∧ S.IsNearRepresentative c c' γ}
  have near_mem (γ : near) : (γ : S.G E) ∈ S.nearRepresentativesOver T c s c' := by
    obtain ⟨γ, ⟨⟨hγT, -⟩, hγ_over⟩, hs, h_nearRep⟩ := γ
    exact ⟨⟨hγT, hγ_over⟩, hs, h_nearRep, hasCellRank_cellRank_of_mem (h_sub hγT)⟩
  have near_rank (γ : near) : S.cellRank γ = j := by
    obtain ⟨γ, ⟨⟨-, h_rank⟩, -⟩, -⟩ := γ
    exact h_rank
  let incl (γ : near) : (fun γ : S.nearRepresentativesOver T c s c' ↦ S.cellRank γ) ⁻¹' {j} :=
    ⟨⟨γ, near_mem γ⟩, near_rank γ⟩
  have incl_injective : incl.Injective := fun γ γ' h ↦ by grind
  calc
    _ = ∑' γ : near, size γ := tsum_congr fun γ ↦ by simp only [size, termSize, near_rank γ]
    _ ≤ _ := tsum_comp_le_tsum_of_injective incl_injective fun γ ↦ size γ.1

end New.Filling

end SizeOfBlocks

end GrhPort2

-- New.Spanning.MainTerm.BadTypes
section GrhPort3

/-!
# The share of non-allowed polynomials and the bad share

This file bounds the share of the bad types for tuples of polynomials over fields with q elements.
A label is a monic squarefree polynomial of degree `r` that does not vanish at `0`. The file
counts the monic polynomials that are not allowed and the primitive polynomials. It then bounds
the coefficient at the identity of one minus the sum of the idempotents of the good tuples.

## Main definitions and results

* `New.card_not_primitive_mul_le`: for `1 < r < q`, with every polynomial weighted by
  `(1 - r / q) / q ^ r`, the monic polynomials of degree `r` that are not primitive polynomials
  weigh at most `exp (-1 / (2 r (2 r log q + 1)))` in total.
* `New.re_coeff_one_sub_sum_tupleIdem_le`: the bound on the coefficient at the identity of one minus
  the sum of the idempotents of the good tuples.

Notions from other files:
* `New.tupleIdem`: For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the
  polynomial idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w).

## Relation to the literature

In the regular representation of a product of groups GL_r(F_q), types that are not good have share
at most a multiple of 1/q per factor plus a term decaying exponentially in the number of factors. So
the projection to good types discards little when translates of the Poincaré series fill the rows.
It computes the Plancherel shares for GL_r(F_q) from Green's degree formula and counts of squarefree
and primitive polynomials over F_q, followed by a union bound over the factors. Related work: Green,
The characters of the finite general linear groups, 1955; Dudko, Plancherel measures for GL(n,q),
arXiv 0806.1345, 2008; Lidl–Niederreiter, Finite Fields, ch. 3, 1983.
-/

section BadShare

open Finset Fintype Real Polynomial minpoly Nat ComplexOrder AlgebraicClosure

attribute [local instance low] Fintype.ofFinite

open scoped Classical in
/-- Over a field `k` with `q` elements, at most `(1 + M + r) q ^ (r - 1)` monic polynomials of
degree `r` are not allowed polynomials (`IsAllowedPolynomial M r`). Such a polynomial either fails
to be a label, or has a root `x` in `k` with `x ^ M = 1`. -/
lemma New.card_not_isAllowedPolynomial_le (k : Type*) [Field k] [Finite k] (M : ℕ) [NeZero M]
    (r : ℕ) :
    #{c ∈ monicsOfDegree k r | ¬IsAllowedPolynomial M r c} ≤
      (1 + M + r) * Nat.card k ^ (r - 1) := by
  -- Such a polynomial has a root `a` with `a = 0` or `a ^ M = 1`,
  -- or is `P ^ 2 * B` with `P`, `B` monic and `d = B.natDegree < r`.
  let R : Finset k := insert 0 (nthRoots M (1 : k)).toFinset
  let withRoot : Finset k[X] := R.image₂ (fun a B ↦ (X - C a) * B) (monicsOfDegree k (r - 1))
  let withSquare (d : ℕ) : Finset k[X] :=
    (monicsOfDegree k ((r - d) / 2)).image₂ (fun P B ↦ P ^ 2 * B) (monicsOfDegree k d)
  have mem_monics (d : ℕ) (c : k[X]) : c ∈ monicsOfDegree k d ↔ c.Monic ∧ c.natDegree = d := by
    simp [monicsOfDegree]
  have card_monics (d : ℕ) : #(monicsOfDegree k d) = Nat.card k ^ d := by
    simp [monicsOfDegree, ofEquiv_card]
  have cover : {c ∈ monicsOfDegree k r | ¬IsAllowedPolynomial M r c} ⊆
      withRoot ∪ (range r).biUnion withSquare := by
    intro c hc
    obtain ⟨hc_mem, not_allowed⟩ := mem_filter.mp hc
    obtain ⟨monic, rfl⟩ := (mem_monics r c).mp hc_mem
    by_contra not_covered
    obtain ⟨not_withRoot, not_withSquare⟩ := notMem_union.mp not_covered
    have no_root (a : k) (ha : a ∈ R) (root : c.IsRoot a) : False := by
      obtain ⟨B, rfl⟩ : X - C a ∣ c := dvd_iff_isRoot.mpr root
      have hB : B.Monic := (monic_X_sub_C a).of_mul_monic_left monic
      exact not_withRoot (mem_image₂_of_mem ha
        ((mem_monics _ B).mpr ⟨hB, by simp [(monic_X_sub_C a).natDegree_mul hB]⟩))
    have sqfree : Squarefree c := by
      intro Q hQ
      by_contra not_unit
      obtain ⟨P, hP, irred, hPQ⟩ := Q.exists_monic_irreducible_factor not_unit
      obtain ⟨B, rfl⟩ : P ^ 2 ∣ c := by simpa [sq] using (mul_dvd_mul hPQ hPQ).trans hQ
      have hB : B.Monic := (hP.pow 2).of_mul_monic_left monic
      have deg : (P ^ 2 * B).natDegree = 2 * P.natDegree + B.natDegree := by
        simp [(hP.pow 2).natDegree_mul hB]
      have hP_pos : 0 < P.natDegree := irred.natDegree_pos
      have h_image : P ^ 2 * B ∈ withSquare B.natDegree :=
        mem_image₂_of_mem ((mem_monics _ P).mpr ⟨hP, by lia⟩) ((mem_monics _ B).mpr ⟨hB, rfl⟩)
      exact not_withSquare (mem_biUnion.mpr ⟨B.natDegree, mem_range.mpr (by lia), h_image⟩)
    have label : IsLabel c.natDegree c :=
      ⟨monic, sqfree, rfl, zero_isRoot_iff_coeff_zero_eq_zero.not.mp (no_root 0 (by simp [R]))⟩
    exact not_allowed ⟨label, fun a ha ↦ no_root a (by simp [R, NeZero.pos, ha])⟩
  have card_withRoot : #withRoot ≤ (1 + M) * Nat.card k ^ (r - 1) := by
    grw [card_image₂_le, card_insert_le, Multiset.toFinset_card_le, card_nthRoots, card_monics,
      add_comm M 1]
  have card_withSquare (d : ℕ) (hd : d ∈ range r) : #(withSquare d) ≤ Nat.card k ^ (r - 1) := by
    have deg_le : (r - d) / 2 + d ≤ r - 1 := by grind
    grw [card_image₂_le, card_monics, card_monics, ← pow_add]
    exact Nat.pow_le_pow_right Nat.card_pos deg_le
  grw [card_le_card cover, card_union_le, card_withRoot,
    card_biUnion_le_card_mul (range r) withSquare _ card_withSquare, Finset.card_range, ← add_mul]

open scoped Classical in
/-- Over a field `k` with `q` elements and for `r ≠ 0`, there are at least `φ (q ^ r - 1) / r`
primitive polynomials of degree `r`. These are the irreducible monic polynomials of degree `r`, not
vanishing at `0`, with a root of order `q ^ r - 1`. -/
lemma New.totient_le_mul_card_isPrimitivePolynomial (k : Type*) [Field k] [Finite k] {r : ℕ}
    (hr : r ≠ 0) :
    φ (Nat.card k ^ r - 1) ≤ r * #{c ∈ monicsOfDegree k r | IsPrimitivePolynomial r c} := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqr : 1 < Nat.card k ^ r := one_lt_pow₀ hq hr
  have : NeZero ((Nat.card k ^ r - 1 : ℕ) : k) := ⟨by simp [Ne.pos, hr]⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AlgebraicClosure k, IsPrimitiveRoot ζ (Nat.card k ^ r - 1) :=
    (hasEnoughRootsOfUnity k _).prim
  rw [← hζ.card_primitiveRoots]
  refine card_le_mul_card_image_of_maps_to (f := minpoly k) (fun ξ hξ ↦ ?_) r fun c hc ↦ ?_
  · rw [mem_primitiveRoots (by lia)] at hξ
    obtain ⟨ξ_ne, ξ_fixed⟩ := (pow_pred_eq_one_iff hqr).mp hξ.pow_eq_one
    have int : IsIntegral k ξ := Algebra.IsIntegral.isIntegral ξ
    have coeff_ne : (minpoly k ξ).coeff 0 ≠ 0 := coeff_zero_ne_zero int ξ_ne
    set d : ℕ := (minpoly k ξ).natDegree
    -- `q ^ r - 1` and `q ^ d - 1` divide each other, so `d = r`.
    obtain ⟨pow_eq_one, two_le⟩ : ξ ^ (Nat.card k ^ d - 1) = 1 ∧ 2 ≤ Nat.card k ^ d :=
      root_pow_card_pow_pred_eq_one (irreducible int) coeff_ne (aeval k ξ)
    have deg_dvd : d ∣ r := (root_pow_card_pow_eq_self_iff (irreducible int) (aeval k ξ)).mp ξ_fixed
    have pow_eq : Nat.card k ^ r - 1 = Nat.card k ^ d - 1 :=
      (hξ.dvd_of_pow_eq_one _ pow_eq_one).antisymm (pow_sub_one_dvd_pow_sub_one _ deg_dvd)
    have deg : d = r := Nat.pow_right_injective hq (by lia)
    exact mem_filter.mpr ⟨by simp [monicsOfDegree, monic int, d, ← deg],
      ⟨monic int, (irreducible int).squarefree, deg, coeff_ne⟩, irreducible int, ξ, aeval k ξ, hξ⟩
  · -- The `ξ` with minimal polynomial `c` are roots of `c`, which has degree `r`.
    obtain ⟨⟨monic, -, rfl, -⟩, -⟩ : IsPrimitivePolynomial r c := (mem_filter.mp hc).2
    grw [← natDegree_map_le (f := algebraMap k (AlgebraicClosure k))]
    refine card_le_degree_of_subset_roots fun ξ hξ ↦ ?_
    obtain rfl : minpoly k ξ = c := (mem_filter.mp hξ).2
    simp [monic.ne_zero]

open scoped Classical in
/-- Over a field with `q` elements and for `1 < r < q`, weight every polynomial by
`(1 - r / q) / q ^ r`. Then the allowed polynomials of degree `r` (monic, squarefree, no root at `0`
or at an `M`-th root of unity in the field) weigh at least `1 - ε` in total if
`(1 + M + 2 r) / q ≤ ε`. -/
lemma New.one_sub_le_card_allowed_mul (k : Type*) [Field k] [Finite k] {q M r : ℕ} [NeZero M]
    {ε : ℝ} (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q)
    (hε_ge : (1 + M + 2 * r) / q ≤ ε) :
    1 - ε ≤ #{c ∈ monicsOfDegree k r | IsAllowedPolynomial M r c} * ((1 - r / q) / q ^ r) := by
  have hq_pos : 0 < (q : ℝ) := mod_cast (by lia : 0 < q)
  have weight_nonneg : 0 ≤ (1 - r / q : ℝ) / q ^ r := by bound [(mod_cast hrq.le : (r : ℝ) ≤ q)]
  have card_split : (#{c ∈ monicsOfDegree k r | IsAllowedPolynomial M r c} : ℝ) +
      #{c ∈ monicsOfDegree k r | ¬IsAllowedPolynomial M r c} = q ^ r := by
    simp [← cast_add, card_filter_add_card_filter_not, monicsOfDegree, ofEquiv_card, ← hq]
  have card_bad : (#{c ∈ monicsOfDegree k r | ¬IsAllowedPolynomial M r c} : ℝ) ≤
      (1 + M + r) * q ^ (r - 1) := by
    rw [← hq]
    exact_mod_cast card_not_isAllowedPolynomial_le k M r
  calc 1 - ε ≤ 1 - (1 + M + 2 * r) / q := by linarith
    _ ≤ (1 - (1 + M + r) / q) * (1 - r / q : ℝ) := by
      linear_combination (by positivity : 0 ≤ (1 + M + r : ℝ) / q * (r / q))
    _ = (q ^ r - (1 + M + r) * q ^ (r - 1)) * ((1 - r / q) / q ^ r) := by
      rw [pow_sub₀ _ hq_pos.ne' hr_one_lt.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) weight_nonneg

open scoped Classical in
/-- Over a field `k` with `q` elements and for `1 < r < q`, weight every polynomial by
`(1 - r / q) / q ^ r`. The monic polynomials of degree `r` that are not primitive polynomials weigh
at most `exp (-1 / (2 r (2 r log q + 1)))` in total. -/
lemma New.card_not_primitive_mul_le (k : Type*) [Field k] [Finite k] {q r : ℕ}
    (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q) :
    #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} * ((1 - r / q) / q ^ r : ℝ) ≤
      exp (-(1 / (2 * r * (2 * (r * Real.log q) + 1)))) := by
  -- `φ (q ^ r - 1)` is at most `r` times the number of primitive polynomials, and
  -- `N ≤ φ N * (2 log N + 1)`.
  set A : ℝ := 2 * r * (2 * (r * Real.log q) + 1)
  have hqr : 1 < q ^ r := one_lt_pow hr_one_lt.ne_bot (hr_one_lt.trans hrq)
  have hqr_pos : 0 < (q : ℝ) ^ r := mod_cast (by lia : 0 < q ^ r)
  have hA_pos : 0 < A := by positivity
  set nPrim : ℕ := #{c ∈ monicsOfDegree k r | IsPrimitivePolynomial r c}
  have log_le : Real.log (q ^ r - 1 : ℕ) ≤ r * Real.log q := by
    grw [sub_le, cast_pow, Real.log_pow]
    exact_mod_cast (by lia : 0 < q ^ r - 1)
  have totient_le : (φ (q ^ r - 1) : ℝ) ≤ r * nPrim := by
    rw [← hq]
    exact_mod_cast totient_le_mul_card_isPrimitivePolynomial k hr_one_lt.ne_zero
  have prim_ge : (q : ℝ) ^ r ≤ A * nPrim := calc
    (q : ℝ) ^ r ≤ (q ^ r - 1 : ℕ) * 2 := mod_cast (by lia : q ^ r ≤ (q ^ r - 1) * 2)
    _ ≤ φ (q ^ r - 1) * (2 * Real.log (q ^ r - 1 : ℕ) + 1) * 2 := by
      gcongr
      exact le_totient_mul_log (by lia)
    _ ≤ r * nPrim * (2 * (r * Real.log q) + 1) * 2 := by gcongr
    _ = A * nPrim := by ring
  have card_split :
      (nPrim : ℝ) + #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} = q ^ r := by
    simp [nPrim, ← cast_add, card_filter_add_card_filter_not, monicsOfDegree, ofEquiv_card, ← hq]
  calc
    _ ≤ (q ^ r - nPrim : ℝ) * (1 / (q : ℝ) ^ r) := by
      rw [← card_split, add_sub_cancel_left]
      bound [(by positivity : 0 ≤ (r : ℝ) / q)]
    _ = 1 - nPrim / (q : ℝ) ^ r := by field_simp
    _ ≤ 1 - 1 / A := by
      rw [sub_le_sub_iff_left, div_le_div_iff₀ hA_pos hqr_pos]
      linarith
    _ ≤ exp (-(1 / A)) := one_sub_le_exp_neg _

/-- Let `k w` be finitely many fields with `q` elements, `r = card n < q`, and `c w` a label of
degree `r` over `k w`: a monic squarefree polynomial of degree `r` that does not vanish at `0`. The
idempotent `tupleIdem n c` is the tensor product over `w` of the `labelIdem n (c w)`; it lies in the
complex group algebra of ∏ GL_n(k w). The real part of its coefficient at the identity element of
that group is at least the product of `(1 - r / q) / q ^ r` over all `w`. -/
lemma New.prod_le_re_tupleIdem_coeff_one {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] {k : ι → Type*} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)] {q r : ℕ}
    (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r) (hrq : r < q)
    {c : ∀ w : ι, (k w)[X]} (hc : ∀ w : ι, IsLabel r (c w)) :
    ∏ _ : ι, ((1 - r / q) / q ^ r : ℝ) ≤ ((tupleIdem n c).coeff 1).re := by
  classical
  subst r
  have weight_nonneg : 0 ≤ (1 - card n / q : ℝ) / q ^ card n := by
    bound [(mod_cast hrq.le : (card n : ℝ) ≤ q)]
  -- each factor of the coefficient at 1 is at least the weight, by labelChar_degree_bounds
  have prod_ge : ∏ _ : ι, (((1 - card n / q) / q ^ card n : ℝ) : ℂ) ≤
      ∏ w, (labelIdem n (c w)).coeff 1 :=
    prod_le_prod₀ (fun _ _ ↦ Complex.zero_le_real.mpr weight_nonneg) fun w _ ↦ by
      simpa [labelIdem, ← hq w, hc w] using (labelChar_degree_bounds _ (hc w)).2
  -- the real parts; the coefficient of a tensor product at `1` is the product of the coefficients
  exact_mod_cast (Complex.le_def.mp prod_ge).1

/-- Let `k w` be `f` fields with `q` elements each and `r = card n`. A tuple `c` of labels is good
if no `c w` vanishes at an `M`-th root of unity of `k w` and some `c w` is primitive: irreducible
with a root of order `q ^ r - 1`. In the complex group algebra of ∏ GL_n(k w), take one minus the
sum over the good tuples of `tupleIdem n c`, the tensor product over `w` of the idempotents
`∑ g, (Ξ(1) / |G|) conj Ξ(g) • g` of ℂ[G], where G = GL_n(k w) and Ξ is the character `labelChar` of
the label `c w`. Its coefficient at the identity has real part at most `f * ε + exp (-L)` if
`1 < r < q`, `(1 + M + 2 r) / q ≤ ε ≤ 1` and `2 r (2 r log q + 1) L ≤ f`. -/
lemma New.re_coeff_one_sub_sum_tupleIdem_le {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι]
    {k : ι → Type*} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)] {q M r f : ℕ} [NeZero M]
    (ε L : ℝ) (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r) (hf : Fintype.card ι = f)
    (hr_one_lt : 1 < r) (hrq : r < q) (hε_le : ε ≤ 1) (hε_ge : (1 + M + 2 * r) / q ≤ ε)
    (hL : 2 * r * (2 * (r * Real.log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + exp (-L) := by
  classical
  -- Each good tuple contributes at least `m ^ f` to the coefficient of the sum at `1`. A tuple of
  -- allowed polynomials is good, or none of its polynomials is primitive. Weighted by `m ^ f`,
  -- allowed tuples count at least `(1 - ε) ^ f`, those without primitive polynomial at most
  -- `exp (-u) ^ f`.
  let u : ℝ := 1 / (2 * r * (2 * (r * Real.log q) + 1))
  let m : ℝ := (1 - r / q) / q ^ r
  let allowed (w : ι) : Finset (k w)[X] := {c ∈ monicsOfDegree (k w) r | IsAllowedPolynomial M r c}
  let nonPrim (w : ι) : Finset (k w)[X] := {c ∈ monicsOfDegree (k w) r | ¬IsPrimitivePolynomial r c}
  set good : Finset (∀ w : ι, (k w)[X]) := goodTuples M r
  have m_nonneg : 0 ≤ m := by bound [(mod_cast hrq.le : (r : ℝ) ≤ q)]
  have nonPrim_le (w : ι) : #(nonPrim w) * m ≤ exp (-u) :=
    card_not_primitive_mul_le (k w) (hq w) hr_one_lt hrq
  have tuple_ge (c : ∀ w : ι, (k w)[X]) (hc : c ∈ good) :
      ∏ _ : ι, m ≤ ((tupleIdem n c).coeff 1).re :=
    prod_le_re_tupleIdem_coeff_one hq hr hrq fun w ↦ ((mem_goodTuples.mp hc).1 w).isLabel
  have cover : piFinset allowed \ piFinset nonPrim ⊆ good := by
    intro c hc
    simp only [mem_sdiff, mem_piFinset, allowed, nonPrim, mem_filter] at hc
    grind [mem_goodTuples]
  have pow_le_sum : (1 - ε) ^ f ≤ ∑ c ∈ good, ((tupleIdem n c).coeff 1).re + exp (-(f * u)) := calc
    _ = ∏ _ : ι, (1 - ε) := by simp [hf]
    _ ≤ ∏ w, #(allowed w) * m := prod_le_prod₀ (by bound) fun w _ ↦
      one_sub_le_card_allowed_mul (k w) (hq w) hr_one_lt hrq hε_ge
    _ = #(piFinset allowed) * ∏ _ : ι, m := by simp [prod_mul_distrib]
    _ ≤ (#good + #(piFinset nonPrim)) * ∏ _ : ι, m := by
      grw [card_le_card_sdiff_add_card, card_le_card cover, cast_add]
    _ = #good • ∏ _ : ι, m + ∏ w, #(nonPrim w) * m := by simp [add_mul, prod_mul_distrib]
    _ ≤ ∑ c ∈ good, ((tupleIdem n c).coeff 1).re + exp (-(f * u)) := by
      grw [card_nsmul_le_sum good _ (∏ _ : ι, m) tuple_ge, nonPrim_le]
      simp [hf, ← exp_nsmul]
  have bernoulli : 1 - f * ε ≤ (1 - ε) ^ f := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -ε by linarith) f
  calc _ = 1 - ∑ c ∈ good, ((tupleIdem n c).coeff 1).re := by simp
    _ ≤ f * ε + exp (-(f * u)) := by linarith
    _ ≤ f * ε + exp (-L) := by
      gcongr
      rwa [mul_one_div, le_div_iff₀' (by positivity)]

end BadShare

end GrhPort3

-- Lib.Adelic.TraceFormula.LineDeterminant
section GrhPort4

/-!
# Traces on the range of an idempotent from traces of a raising operator

Let `T⁺`, `T⁻` be adjoint operators on a finite-dimensional inner product space with
`T⁺ * T⁻ = d • (1 + c • e)`, where `d, c > 0`, `e` is idempotent and `A` commutes with `T⁺` and
`T⁻`. The traces of the `A ^ l * T⁺ ^ i`, `l, i ≥ 1`, determine the trace of `A` on the range of `e`
(`LineRelation.trace_mul_mean_eq`): on the generalised eigenspace of `A` for each non-zero
eigenvalue they give the eigenvalues of `T⁺`, hence the dimension and
`|det T⁺| ^ 2 = d ^ dim * (1 + c) ^ rank e`.

The first section collects what traces determine on generalised eigenspaces; in particular the
traces of all powers of an operator determine its characteristic polynomial
(`charpoly_eq_of_trace_pow_eq`).
-/

open Module LinearMap Polynomial InnerProductSpace

noncomputable section

namespace New

section GenEigenspace

variable {B B' : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
  {A T : End ℂ B} {A' T' : End ℂ B'}

/-- For an operator `T` that commutes with `A`, the restriction of `T` to the generalised
eigenspace of `A` for `μ`. -/
abbrev restrictGenEigenspace (h : Commute A T) (μ : ℂ) : End ℂ (A.maxGenEigenspace μ) :=
  T.restrict fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm h μ hx

/-- Restriction to a generalised eigenspace of `A` commutes with taking powers. -/
lemma restrictGenEigenspace_pow (h : Commute A T) (μ : ℂ) (i : ℕ) :
    restrictGenEigenspace h μ ^ i = restrictGenEigenspace (h.pow_right i) μ :=
  End.pow_restrict i _

variable [Module.Finite ℂ B] [Module.Finite ℂ B']

/-- If `T` commutes with `A`, then on the generalised eigenspace of `A` for `μ` the trace of
`A * T` is `μ` times the trace of `T`, because `A - μ` is nilpotent there and commutes with `T`. -/
lemma trace_restrictGenEigenspace_mul (h : Commute A T) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ)
        (restrictGenEigenspace (T := A * T) ((Commute.refl A).mul_right h) μ) =
      μ * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by
  have h_comm : Commute (restrictGenEigenspace h μ) (restrictGenEigenspace (.refl A) μ) :=
    restrict_commute h.symm _ _
  rw [show restrictGenEigenspace ((Commute.refl A).mul_right h) μ =
      restrictGenEigenspace (.refl A) μ * restrictGenEigenspace h μ from rfl, ← h_comm.eq]
  exact trace_comp_eq_mul_of_commute_of_isNilpotent μ h_comm
    (A.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ)

/-- If `T` commutes with `A`, then on the generalised eigenspace of `A` for `μ` the trace of
`A ^ l * T` is `μ ^ l` times the trace of `T`. -/
lemma trace_restrictGenEigenspace_pow_mul (h : Commute A T) (μ : ℂ) (l : ℕ) :
    trace ℂ (A.maxGenEigenspace μ)
        (restrictGenEigenspace (T := A ^ l * T) ((Commute.self_pow A l).mul_right h) μ) =
      μ ^ l * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by
  induction l with
  | zero => simp only [restrictGenEigenspace, pow_zero, one_mul]
  | succ l ih =>
    have h_comm : Commute A (A ^ l * T) := (Commute.self_pow A l).mul_right h
    rw [pow_succ' μ, mul_assoc, ← ih, ← trace_restrictGenEigenspace_mul h_comm]
    simp only [restrictGenEigenspace, pow_succ', mul_assoc]

/-- Let `T` commute with `A` and let the finite set `S` contain all eigenvalues of `A`. Then the
trace of `A ^ l * T` is the sum over `μ ∈ S` of `μ ^ l` times the trace of `T` on the generalised
eigenspace of `A` for `μ`. -/
lemma trace_pow_mul_eq_sum (h : Commute A T) {S : Finset ℂ}
    (hS : ∀ μ : ℂ, μ ∉ S → A.maxGenEigenspace μ = ⊥) (l : ℕ) :
    trace ℂ B (A ^ l * T) =
      ∑ μ ∈ S, μ ^ l * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by
  have h_subset : {μ : ℂ | A.maxGenEigenspace μ ≠ ⊥} ⊆ (S : Set ℂ) :=
    fun μ hμ ↦ by_contra fun hμS ↦ hμ (hS μ hμS)
  have h_finite : {μ : ℂ | A.maxGenEigenspace μ ≠ ⊥}.Finite := S.finite_toSet.subset h_subset
  have h_internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top
  have h_comm : Commute A (A ^ l * T) := (Commute.self_pow A l).mul_right h
  calc _ = ∑ μ ∈ h_finite.toFinset,
          trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h_comm μ) :=
      trace_eq_sum_trace_restrict' h_internal h_finite (End.mapsTo_maxGenEigenspace_of_comm h_comm)
    _ = ∑ μ ∈ S, trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h_comm μ) := by
      refine Finset.sum_subset (h_finite.toFinset_subset.2 h_subset) fun μ _ hμ ↦ ?_
      have : Subsingleton (A.maxGenEigenspace μ) :=
        Submodule.subsingleton_iff_eq_bot.2 (by simpa using hμ)
      rw [Subsingleton.eq_zero (restrictGenEigenspace h_comm μ), map_zero]
    _ = ∑ μ ∈ S, μ ^ l * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) :=
      Finset.sum_congr rfl fun μ _ ↦ trace_restrictGenEigenspace_pow_mul h μ l

/-- The sequences `l ↦ μ ^ l`, `μ : ℂ`, are linearly independent: two combinations of them that
agree for all `l` have the same coefficients. -/
lemma eq_of_sum_pow_mul_eq {S : Finset ℂ} {a a' : ℂ → ℂ}
    (h_sum : ∀ l : ℕ, ∑ μ ∈ S, μ ^ l * a μ = ∑ μ ∈ S, μ ^ l * a' μ) {μ : ℂ} (hμ : μ ∈ S) :
    a μ = a' μ := by
  have h_indep : LinearIndependent ℂ fun μ : ℂ ↦ ⇑(powersHom ℂ μ) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have h_fun : ∑ ν ∈ S, a ν • ⇑(powersHom ℂ ν) = ∑ ν ∈ S, a' ν • ⇑(powersHom ℂ ν) := by
    funext l
    simpa [mul_comm] using h_sum l.toAdd
  exact linearIndependent_iff'ₛ.1 h_indep S a a' h_fun μ hμ

/-- Given operators `A` and `A'` and a number `μ`, there is a finite set that contains `μ` and all
eigenvalues of `A` and of `A'`. -/
lemma exists_finset_maxGenEigenspace_eq_bot (A : End ℂ B) (A' : End ℂ B') (μ : ℂ) :
    ∃ S : Finset ℂ, μ ∈ S ∧
      (∀ ν : ℂ, ν ∉ S → A.maxGenEigenspace ν = ⊥) ∧
      ∀ ν : ℂ, ν ∉ S → A'.maxGenEigenspace ν = ⊥ := by
  have h_finite : {ν : ℂ | A.maxGenEigenspace ν ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have h_finite' : {ν : ℂ | A'.maxGenEigenspace ν ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep A'.independent_maxGenEigenspace
  exact ⟨insert μ (h_finite.toFinset ∪ h_finite'.toFinset), Finset.mem_insert_self _ _,
    by simp +contextual, by simp +contextual⟩

/-- Let `T` commute with `A` and `T'` with `A'`. If the traces of `A ^ l * T` and `A' ^ l * T'`
agree for all `l`, then so do the traces of `T` and `T'` on the generalised eigenspaces of `A`
and `A'` for each `μ`. -/
lemma trace_restrictGenEigenspace_eq (h : Commute A T) (h' : Commute A' T')
    (h_trace : ∀ l : ℕ, trace ℂ B (A ^ l * T) = trace ℂ B' (A' ^ l * T')) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) =
      trace ℂ (A'.maxGenEigenspace μ) (restrictGenEigenspace h' μ) := by
  obtain ⟨S, hμ, hS, hS'⟩ := exists_finset_maxGenEigenspace_eq_bot A A' μ
  refine eq_of_sum_pow_mul_eq
    (a := fun ν ↦ trace ℂ (A.maxGenEigenspace ν) (restrictGenEigenspace h ν))
    (a' := fun ν ↦ trace ℂ (A'.maxGenEigenspace ν) (restrictGenEigenspace h' ν)) (fun l ↦ ?_) hμ
  rw [← trace_pow_mul_eq_sum h hS, ← trace_pow_mul_eq_sum h' hS', h_trace]

/-- Let `T` commute with `A` and `T'` with `A'`. If the traces of `A ^ (l + 1) * T` and
`A' ^ (l + 1) * T'` agree for all `l`, then so do the traces of `T` and `T'` on the generalised
eigenspaces of `A` and `A'` for each non-zero `μ`. -/
lemma trace_restrictGenEigenspace_eq_of_ne_zero (h : Commute A T) (h' : Commute A' T')
    (h_trace : ∀ l : ℕ, trace ℂ B (A ^ (l + 1) * T) = trace ℂ B' (A' ^ (l + 1) * T'))
    {μ : ℂ} (hμ : μ ≠ 0) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) =
      trace ℂ (A'.maxGenEigenspace μ) (restrictGenEigenspace h' μ) := by
  apply mul_left_cancel₀ hμ
  rw [← trace_restrictGenEigenspace_mul, ← trace_restrictGenEigenspace_mul]
  refine trace_restrictGenEigenspace_eq _ _ (fun l ↦ ?_) μ
  rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ, h_trace]

/-- The trace of the identity on a generalised eigenspace is the dimension of that space. -/
lemma trace_restrictGenEigenspace_one (A : End ℂ B) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace (Commute.one_right A) μ) =
      finrank ℂ (A.maxGenEigenspace μ) :=
  trace_one ℂ (A.maxGenEigenspace μ)

/-- Operators whose generalised eigenspaces have the same dimensions for every `μ` have the same
characteristic polynomial, as these dimensions are the multiplicities of its roots. -/
lemma charpoly_eq_of_finrank_maxGenEigenspace_eq
    (h_finrank : ∀ μ : ℂ, finrank ℂ (A.maxGenEigenspace μ) = finrank ℂ (A'.maxGenEigenspace μ)) :
    A.charpoly = A'.charpoly := by
  have h_roots : A.charpoly.roots = A'.charpoly.roots := by
    ext μ
    simp_rw [count_roots, ← finrank_maxGenEigenspace_eq, h_finrank]
  rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic,
    (IsAlgClosed.splits A'.charpoly).eq_prod_roots_of_monic A'.charpoly_monic, h_roots]

/-- Operators `A` and `A'` with the same traces of all powers have the same characteristic
polynomial. -/
lemma charpoly_eq_of_trace_pow_eq (h_trace : ∀ l : ℕ, trace ℂ B (A ^ l) = trace ℂ B' (A' ^ l)) :
    A.charpoly = A'.charpoly := by
  refine charpoly_eq_of_finrank_maxGenEigenspace_eq fun μ ↦ Nat.cast_injective (R := ℂ) ?_
  rw [← trace_restrictGenEigenspace_one, ← trace_restrictGenEigenspace_one]
  exact trace_restrictGenEigenspace_eq _ _ (fun l ↦ by simp only [mul_one, h_trace]) μ

lemma finrank_maxGenEigenspace_zero_of_det_ne_zero (h_det : T.det ≠ 0) :
    finrank ℂ (T.maxGenEigenspace 0) = 0 := by
  rw [finrank_maxGenEigenspace_eq]
  exact rootMultiplicity_eq_zero fun h_root ↦
    h_det (by simp [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, h_root.eq_zero])

/-- Two invertible operators with the same traces of all positive powers have the same
characteristic polynomial. -/
lemma charpoly_eq_of_trace_pow_succ_eq (h_det : T.det ≠ 0) (h_det' : T'.det ≠ 0)
    (h_trace : ∀ i : ℕ, trace ℂ B (T ^ (i + 1)) = trace ℂ B' (T' ^ (i + 1))) :
    T.charpoly = T'.charpoly := by
  refine charpoly_eq_of_finrank_maxGenEigenspace_eq fun μ ↦ Nat.cast_injective (R := ℂ) ?_
  obtain rfl | hμ := eq_or_ne μ 0
  · simp [finrank_maxGenEigenspace_zero_of_det_ne_zero, h_det, h_det']
  rw [← trace_restrictGenEigenspace_one, ← trace_restrictGenEigenspace_one]
  exact trace_restrictGenEigenspace_eq_of_ne_zero _ _ (fun l ↦ by simp only [mul_one, h_trace]) hμ

/-- For an idempotent `e`, the determinant of `1 + c e` is `(1 + c) ^ rank e`. -/
lemma det_one_add_smul_of_isIdempotentElem {e : End ℂ B} (he : IsIdempotentElem e) (c : ℂ) :
    (1 + c • e).det = (1 + c) ^ finrank ℂ (range e) := by
  -- The operator is `1 + c` on the range of `e` and induces the identity on the quotient.
  have h_range (x : B) (hx : x ∈ range e) : (1 + c • e) x = (1 + c) • x := by
    simp [he.mem_range_iff.1 hx, add_smul]
  have h_stable (x : B) (hx : x ∈ range e) : (1 + c • e) x ∈ range e := by
    simpa only [h_range x hx] using Submodule.smul_mem _ (1 + c) hx
  have h_restrict : (1 + c • e).restrict h_stable = (1 + c) • 1 := by
    ext x
    simpa using h_range x x.2
  have h_quotient : (range e).mapQ (range e) (1 + c • e) h_stable = 1 := by
    ext x
    simp
  simp [det_eq_det_mul_det (range e) _ h_stable, h_restrict, h_quotient, det_smul]

end GenEigenspace

variable {B B' : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
variable {d c : ℝ}

/-- The line relations among operators `T⁺ = Tp`, `T⁻ = Tm`, `e` and `A`: `T⁻` is the adjoint of
`T⁺`, `e` is idempotent, `T⁺ T⁻ = d (1 + c e)` with `c, d > 0`, and `A` commutes with `T⁺` and
`T⁻`. They are meant for the stabiliser of a line in `GL_n(𝒪)`, `𝒪` a local ring with residue
field of order `q`: there `e` is the mean over `GL_n(𝒪)` (whence `mean` in the names of the
lemmas), `d = q ^ (n - 2)` and `c = q ^ n - 1`. -/
structure LineRelation (d c : ℝ) (A Tp Tm e : End ℂ B) : Prop where
  /-- The constant `d` is positive. -/
  d_pos : 0 < d
  /-- The constant `c` is positive. -/
  c_pos : 0 < c
  /-- `e` is idempotent. -/
  idem : IsIdempotentElem e
  /-- `T⁻` is the adjoint of `T⁺`. -/
  adjoint : ∀ x y : B, ⟪Tp x, y⟫_ℂ = ⟪x, Tm y⟫_ℂ
  /-- `T⁺ T⁻ = d (1 + c e)`. -/
  mul_eq : Tp * Tm = (d : ℂ) • (1 + (c : ℂ) • e)
  /-- `A` commutes with `T⁺`. -/
  commute_plus : Commute A Tp
  /-- `A` commutes with `T⁻`. -/
  commute_minus : Commute A Tm

namespace LineRelation

variable {A Tp Tm e : End ℂ B} {A' Tp' Tm' e' : End ℂ B'}

lemma mean_eq (h : LineRelation d c A Tp Tm e) :
    e = (c : ℂ)⁻¹ • ((d : ℂ)⁻¹ • (Tp * Tm) - 1) := by
  rw [h.mul_eq, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h.d_pos.ne'), add_sub_cancel_left,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 h.c_pos.ne')]

/-- Under the line relations, `A` commutes with `e`, which is a polynomial in `T⁺ T⁻`. -/
lemma commute_mean (h : LineRelation d c A Tp Tm e) : Commute A e := by
  rw [h.mean_eq]
  exact (((h.commute_plus.mul_right h.commute_minus).smul_right _).sub_right
    (.one_right A)).smul_right _

/-- Under the line relations, a subspace that is stable under `T⁺` and `T⁻` is stable under `e`,
as `e` is a linear combination of `T⁺ T⁻` and the identity. -/
lemma mapsTo_mean (h : LineRelation d c A Tp Tm e) {H : Submodule ℂ B}
    (h_plus : ∀ x ∈ H, Tp x ∈ H) (h_minus : ∀ x ∈ H, Tm x ∈ H) : ∀ x ∈ H, e x ∈ H := by
  intro x hx
  simpa [h.mean_eq] using H.smul_mem _ (H.sub_mem (H.smul_mem _ (h_plus _ (h_minus x hx))) hx)

/-- The line relations (`T⁺`, `T⁻` adjoint, `T⁺ T⁻ = d (1 + c e)`, `A` commuting with both) pass
to a subspace that is stable under `A`, `T⁺` and `T⁻`. -/
lemma restrict (h : LineRelation d c A Tp Tm e) {H : Submodule ℂ B} (hA : ∀ x ∈ H, A x ∈ H)
    (h_plus : ∀ x ∈ H, Tp x ∈ H) (h_minus : ∀ x ∈ H, Tm x ∈ H) :
    LineRelation d c (A.restrict hA) (Tp.restrict h_plus) (Tm.restrict h_minus)
      (e.restrict (h.mapsTo_mean h_plus h_minus)) where
  d_pos := h.d_pos
  c_pos := h.c_pos
  idem := by
    ext x
    simpa using LinearMap.congr_fun h.idem.eq x
  adjoint x y := by simpa only [Submodule.coe_inner, restrict_apply] using h.adjoint x y
  mul_eq := by
    ext x
    simpa using LinearMap.congr_fun h.mul_eq x
  commute_plus := restrict_commute h.commute_plus hA h_plus
  commute_minus := restrict_commute h.commute_minus hA h_minus

/-- The line relations (`T⁺`, `T⁻` adjoint, `T⁺ T⁻ = d (1 + c e)`, `A` commuting with both) hold
for the restrictions of `A`, `T⁺`, `T⁻` and `e` to the generalised eigenspace of `A` for `α`. -/
lemma restrict_maxGenEigenspace (h : LineRelation d c A Tp Tm e) (α : ℂ) :
    LineRelation d c (restrictGenEigenspace (T := A) (.refl A) α)
      (restrictGenEigenspace (T := Tp) h.commute_plus α)
      (restrictGenEigenspace (T := Tm) h.commute_minus α)
      (restrictGenEigenspace (T := e) h.commute_mean α) :=
  h.restrict (fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm (.refl A) α hx)
    (fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm h.commute_plus α hx)
    (fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm h.commute_minus α hx)

variable [Module.Finite ℂ B] [Module.Finite ℂ B']

/-- For operators with `T⁻` adjoint to `T⁺` and `T⁺ T⁻ = d (1 + c e)`, `e` idempotent, one has
`|det T⁺| ^ 2 = det (T⁺ T⁻) = d ^ dim B * (1 + c) ^ rank e`. -/
lemma norm_det_sq (h : LineRelation d c A Tp Tm e) :
    ‖Tp.det‖ ^ 2 = d ^ finrank ℂ B * (1 + c) ^ finrank ℂ (range e) := by
  have h_adjoint : Tp.adjoint = Tm := by
    rw [(eq_adjoint_iff Tp Tm).2 h.adjoint, adjoint_adjoint]
  apply Complex.ofReal_injective
  calc _ = (Tm * Tp).det := by
        rw [← normDet_eq_norm_det, ← h_adjoint]
        exact normDet_sq Tp
    _ = (Tp * Tm).det := by rw [map_mul, map_mul, mul_comm]
    _ = (d : ℂ) ^ finrank ℂ B * (1 + c) ^ finrank ℂ (range e) := by
      rw [h.mul_eq, det_smul, det_one_add_smul_of_isIdempotentElem h.idem]
    _ = (d ^ finrank ℂ B * (1 + c) ^ finrank ℂ (range e) : ℝ) := by norm_cast

lemma det_ne_zero (h : LineRelation d c A Tp Tm e) : Tp.det ≠ 0 := by
  refine norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero ?_)
  rw [h.norm_det_sq]
  have := h.d_pos
  have := h.c_pos
  positivity

/-- Let `A, T⁺, T⁻, e` and `A', T⁺', T⁻', e'` satisfy the line relations (`T⁺`, `T⁻` adjoint,
`T⁺ T⁻ = d (1 + c e)`) for the same `c, d > 0`. If `T⁺` and `T⁺'` have the same characteristic
polynomial, then `e` and `e'` have the same rank: the polynomial gives the dimension and
`det T⁺`, hence the rank. -/
lemma finrank_range_eq_of_charpoly_eq (h : LineRelation d c A Tp Tm e)
    (h' : LineRelation d c A' Tp' Tm' e') (h_charpoly : Tp.charpoly = Tp'.charpoly) :
    finrank ℂ (range e) = finrank ℂ (range e') := by
  have h_dim : finrank ℂ B = finrank ℂ B' := by
    rw [← Tp.charpoly_natDegree, h_charpoly, Tp'.charpoly_natDegree]
  have h_det : Tp.det = Tp'.det := by
    rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h_dim, h_charpoly]
  have h_pow : (1 + c) ^ finrank ℂ (range e) = (1 + c) ^ finrank ℂ (range e') :=
    mul_left_cancel₀ (pow_pos h.d_pos (finrank ℂ B')).ne'
      (by rw [← h'.norm_det_sq, ← h_det, h.norm_det_sq, h_dim])
  exact pow_right_injective₀ (add_pos one_pos h.c_pos) (lt_add_of_pos_right 1 h.c_pos).ne' h_pow

/-- Let `A, T⁺, T⁻, e` and `A', T⁺', T⁻', e'` satisfy the line relations (`T⁺`, `T⁻` adjoint,
`T⁺ T⁻ = d (1 + c e)`, `A` commuting with both) for the same `c, d > 0`. If the traces of
`A ^ (l + 1) * T⁺ ^ (i + 1)` and `A' ^ (l + 1) * T⁺' ^ (i + 1)` agree for all `l, i`, then for
each non-zero `α` the idempotents `e` and `e'` have the same rank on the generalised eigenspaces
of `A` and `A'` for `α`. -/
lemma finrank_range_restrictGenEigenspace_eq (h : LineRelation d c A Tp Tm e)
    (h' : LineRelation d c A' Tp' Tm' e')
    (h_trace : ∀ l i : ℕ,
      trace ℂ B (A ^ (l + 1) * Tp ^ (i + 1)) = trace ℂ B' (A' ^ (l + 1) * Tp' ^ (i + 1)))
    {α : ℂ} (hα : α ≠ 0) :
    finrank ℂ (range (restrictGenEigenspace (T := e) h.commute_mean α)) =
      finrank ℂ (range (restrictGenEigenspace (T := e') h'.commute_mean α)) := by
  -- On the generalised eigenspaces for `α` the operators `T⁺` are invertible, so the traces of
  -- their positive powers determine their characteristic polynomials.
  have h_charpoly : (restrictGenEigenspace h.commute_plus α).charpoly =
      (restrictGenEigenspace h'.commute_plus α).charpoly := by
    refine charpoly_eq_of_trace_pow_succ_eq (h.restrict_maxGenEigenspace α).det_ne_zero
      (h'.restrict_maxGenEigenspace α).det_ne_zero fun i ↦ ?_
    rw [restrictGenEigenspace_pow, restrictGenEigenspace_pow]
    exact trace_restrictGenEigenspace_eq_of_ne_zero _ _ (fun l ↦ h_trace l i) hα
  exact (h.restrict_maxGenEigenspace α).finrank_range_eq_of_charpoly_eq
    (h'.restrict_maxGenEigenspace α) h_charpoly

/-- Let `A, T⁺, T⁻, e` and `A', T⁺', T⁻', e'` satisfy the line relations (`T⁺`, `T⁻` adjoint,
`T⁺ T⁻ = d (1 + c e)`, `A` commuting with both) for the same `c, d > 0`. If the traces of
`A ^ (l + 1) * T⁺ ^ (i + 1)` and `A' ^ (l + 1) * T⁺' ^ (i + 1)` agree for all `l, i`, then so do
the traces of `A * e` and `A' * e'`, which are those of `A` and `A'` on the ranges of `e` and
`e'`. -/
theorem trace_mul_mean_eq (h : LineRelation d c A Tp Tm e) (h' : LineRelation d c A' Tp' Tm' e')
    (h_trace : ∀ l i : ℕ,
      trace ℂ B (A ^ (l + 1) * Tp ^ (i + 1)) = trace ℂ B' (A' ^ (l + 1) * Tp' ^ (i + 1))) :
    trace ℂ B (A * e) = trace ℂ B' (A' * e') := by
  -- Both traces are sums over a finite set containing the eigenvalues of `A` and `A'`: the term of
  -- `α` is `α` times the rank of the idempotent on the generalised eigenspace for `α`.
  obtain ⟨S, -, hS, hS'⟩ := exists_finset_maxGenEigenspace_eq_bot A A' 0
  rw [← pow_one A, ← pow_one A', trace_pow_mul_eq_sum h.commute_mean hS,
    trace_pow_mul_eq_sum h'.commute_mean hS']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  obtain rfl | hα := eq_or_ne α 0
  · rw [pow_one, zero_mul, zero_mul]
  -- The trace of an idempotent is its rank.
  simp only [(h.restrict_maxGenEigenspace α).idem.isProj_range.trace,
    (h'.restrict_maxGenEigenspace α).idem.isProj_range.trace,
    h.finrank_range_restrictGenEigenspace_eq h' h_trace hα]

end LineRelation

end New

end

end GrhPort4

-- Lib.Adelic.TraceFormula.LineCount
section GrhPort5

/-!
# Lines and hyperplanes over a field

This file describes the stabilisers in `GL_n` of the line of a basis vector `e_i` and of the
complementary coordinate hyperplane. Over a finite field it counts the linear forms with value `1`
at `e_i`, and those with value `1` both at `e_i` and at a vector off its line. It shows that `0`
is a simple root of the characteristic polynomial of a matrix of block shape `(0 ∗; 0 g')`
with `g'` invertible.

Notions from other files:
* `parabolic lev`: the subgroup of `GL_n` of the matrices `g` with `g a b = 0` whenever
  `lev b < lev a`. The two stabilisers use level functions with values in `Prop`, ordered by
  implication.

## Relation to the literature

Standard linear algebra.
-/

namespace New

open Matrix Finset

/-! ### Stabilisers and counts -/

attribute [local instance] Prop.linearOrder

section Field

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {g h : GL n F}

/-- In the order of propositions by implication, `p < q` says that `q` holds and `p` does not. -/
lemma prop_lt_iff_not_and {p q : Prop} : p < q ↔ ¬p ∧ q := by
  simp only [lt_iff_le_not_ge, le_Prop_eq]
  tauto

/-- An element lies in `parabolic lev` exactly when its matrix is block triangular for `lev`. -/
lemma mem_parabolic_iff_blockTriangular {α : Type} [LinearOrder α] {lev : n → α} :
    g ∈ parabolic lev ↔ (g : Matrix n n F).BlockTriangular lev :=
  Iff.rfl

/-- An element `g` lies in `parabolic (· ≠ i)`, the block triangular matrices for the levels
`(· ≠ i)`, exactly when `g j i = 0` for all `j ≠ i`: the group is the stabiliser of the line of
`e_i`. -/
lemma mem_parabolic_ne : g ∈ parabolic (· ≠ i) ↔ ∀ j ≠ i, g j i = 0 := by
  rw [mem_parabolic_iff_blockTriangular]
  refine ⟨fun hg j hj ↦ hg (prop_lt_iff_not_and.2 ⟨not_not.2 rfl, hj⟩), fun hg a b h_lt ↦ ?_⟩
  obtain ⟨rfl, ha⟩ : b = i ∧ a ≠ i := by simpa [prop_lt_iff_not_and] using h_lt
  exact hg a ha

/-- An element `g` lies in `parabolic (· = i)`, the block triangular matrices for the levels
`(· = i)`, exactly when `g i j = 0` for all `j ≠ i`: the group is the stabiliser of the hyperplane
spanned by the `e_j`, `j ≠ i`. -/
lemma mem_parabolic_eq : g ∈ parabolic (· = i) ↔ ∀ j ≠ i, g i j = 0 := by
  rw [mem_parabolic_iff_blockTriangular]
  refine ⟨fun hg j hj ↦ hg (prop_lt_iff_not_and.2 ⟨hj, rfl⟩), fun hg a b h_lt ↦ ?_⟩
  obtain ⟨hb, rfl⟩ : b ≠ i ∧ a = i := prop_lt_iff_not_and.1 h_lt
  exact hg b hb

omit [Fintype n] in
/-- A vector is a multiple of `e_i` exactly when its other coordinates vanish. -/
lemma exists_eq_smul_single_iff {z : n → F} :
    (∃ c : F, z = c • Pi.single i 1) ↔ ∀ j ≠ i, z j = 0 := by
  refine ⟨?_, fun hz ↦ ⟨z i, by ext j; by_cases hj : j = i <;> simp [hj, hz]⟩⟩
  rintro ⟨c, rfl⟩ j hj
  simp [hj]

/-- The elements `g` and `h` have the same left coset of `parabolic (· ≠ i)`, the stabiliser of
the line of `e_i`, exactly when `h e_i` lies on the line of `g e_i`. -/
lemma inv_mul_mem_parabolic_ne :
    g⁻¹ * h ∈ parabolic (· ≠ i) ↔
      ∃ c : F, (h : Matrix n n F).col i = c • (g : Matrix n n F).col i := by
  have h_col (j : n) : (g⁻¹ * h) j i = ((g⁻¹ : GL n F) *ᵥ (h : Matrix n n F).col i) j := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  simp only [mem_parabolic_ne, h_col, ← exists_eq_smul_single_iff]
  refine exists_congr fun c ↦ ?_
  rw [← mulVec_single_one (g : Matrix n n F), ← mulVec_smul]
  exact ⟨fun h_eq ↦ by simp [← h_eq, mulVec_mulVec],
    fun h_eq ↦ by simp [h_eq, mulVec_mulVec]⟩

/-- The elements `g` and `h` have the same right coset of `parabolic (· = i)`, the stabiliser of
the hyperplane `z i = 0`, exactly when the `i`-th row of `h` is a multiple of that of `g`. -/
lemma mul_inv_mem_parabolic_eq :
    h * g⁻¹ ∈ parabolic (· = i) ↔
      ∃ c : F, (h : Matrix n n F).row i = c • (g : Matrix n n F).row i := by
  have h_row (j : n) : (h * g⁻¹) i j = ((h : Matrix n n F).row i ᵥ* (g⁻¹ : GL n F)) j := by
    simp [Matrix.mul_apply, vecMul, dotProduct]
  simp only [mem_parabolic_eq, h_row, ← exists_eq_smul_single_iff]
  refine exists_congr fun c ↦ ?_
  rw [← single_one_vecMul i (g : Matrix n n F), ← smul_vecMul]
  exact ⟨fun h_eq ↦ by simp [← h_eq, vecMul_vecMul],
    fun h_eq ↦ by simp [h_eq, vecMul_vecMul]⟩

/-- If the `i`-th column of an invertible `g` vanishes off the diagonal, then `g i i ≠ 0`. -/
lemma diag_ne_zero_of_col (hg : ∀ j ≠ i, g j i = 0) : g i i ≠ 0 :=
  fun h_zero ↦ g.det_ne_zero (det_eq_zero_of_column_eq_zero i fun j ↦ by grind)

/-- If the `i`-th row of an invertible `g` vanishes off the diagonal, then `g i i ≠ 0`. -/
lemma diag_ne_zero_of_row (hg : ∀ j ≠ i, g i j = 0) : g i i ≠ 0 :=
  fun h_zero ↦ g.det_ne_zero (det_eq_zero_of_row_eq_zero i fun j ↦ by grind)

/-- Replacing the `j`-th column of the identity matrix by `z` gives determinant `z j`. -/
lemma det_updateCol_one (j : n) (z : n → F) : (updateCol 1 j z).det = z j := by
  rw [← cramer_apply, cramer_one, Module.End.one_apply]

/-- Replacing the `j`-th row of the identity matrix by `z` gives determinant `z j`. -/
lemma det_updateRow_one (j : n) (z : n → F) : (updateRow 1 j z).det = z j := by
  rw [← det_transpose, ← updateCol_transpose, transpose_one, det_updateCol_one]

/-- Every non-zero vector is the `i`-th column of an invertible matrix. -/
lemma exists_col_eq (i : n) {z : n → F} (hz : z ≠ 0) :
    ∃ g : GL n F, (g : Matrix n n F).col i = z := by
  -- Put `z` into a column `j` with `z j ≠ 0` of the identity, and exchange the columns `i`, `j`.
  obtain ⟨j, hj⟩ : ∃ j : n, z j ≠ 0 := Function.ne_iff.1 hz
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (updateCol 1 j z) (by rwa [det_updateCol_one]) *
    GeneralLinearGroup.swap F j i, by ext; simp⟩

/-- Every fibre of a surjective homomorphism `A → B` of finite groups has `#A / #B` elements. -/
lemma card_fiber_mul_card {A B : Type} [AddGroup A] [Fintype A] [AddGroup B] [Fintype B]
    [DecidableEq B] (φ : A →+ B) (hφ : Function.Surjective φ) (b : B) :
    #{a : A | φ a = b} * Fintype.card B = Fintype.card A := by
  have h_const (b' : B) : #{a : A | φ a = b'} = #{a : A | φ a = b} :=
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ b') (hφ b)
  have h_fibers : Fintype.card A = ∑ b' : B, #{a : A | φ a = b'} :=
    card_eq_sum_card_fiberwise fun a _ ↦ mem_univ (φ a)
  simp [h_fibers, h_const, mul_comm]

variable [Fintype F] [DecidableEq F]

/-- Over a field of `q` elements and in dimension `n` there are `q ^ (n - 1)` hyperplanes that do
not contain `e_i`. Each of them is the kernel of one linear form `ξ` with `ξ e_i = 1`, and these
forms are counted. -/
lemma card_forms_missing_line (i : n) :
    #{ξ : n → F | ξ i = 1} * Fintype.card F = Fintype.card F ^ Fintype.card n := by
  rw [← Fintype.card_fun]
  exact card_fiber_mul_card (Pi.evalAddMonoidHom (fun _ : n ↦ F) i) (Function.surjective_eval i) 1

/-- Over a field of `q` elements and in dimension `n`, if `z j ≠ 0` for some `j ≠ i`, so that `z`
is off the line of `e_i`, then there are `q ^ (n - 2)` linear forms with value `1` at `e_i` and at
`z`. -/
lemma card_forms_taking_one_at_two_vectors_mul_sq {z : n → F} {j : n} (hj : j ≠ i) (hz : z j ≠ 0) :
    #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} * Fintype.card F ^ 2 = Fintype.card F ^ Fintype.card n := by
  -- The forms are the fibre over `(1, 1)` of the surjection `φ : ξ ↦ (ξ e_i, ξ z)`.
  let φ : (n → F) →+ F × F :=
    (Pi.evalAddMonoidHom (fun _ : n ↦ F) i).prod
      (AddMonoidHom.mk' (· ⬝ᵥ z) fun ξ η : n → F ↦ add_dotProduct ξ η z)
  have hφ_apply : ∀ ξ : n → F, φ ξ = (ξ i, ξ ⬝ᵥ z) := fun _ ↦ rfl
  have hφ : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨Pi.single i a + Pi.single j ((b - a * z i) / z j), ?_⟩
    simp [hφ_apply, hj.symm, hz]
  simpa only [hφ_apply, Prod.mk.injEq, Fintype.card_prod, Fintype.card_fun, ← sq] using
    card_fiber_mul_card φ hφ (1, 1)

/-- Over a field of `q` elements, the line of `e_i` has `q` elements. -/
lemma card_line (i : n) : #{z : n → F | ∀ j ≠ i, z j = 0} = Fintype.card F := by
  have h_line : ({z : n → F | ∀ j ≠ i, z j = 0} : Finset (n → F)) =
      univ.image fun c : F ↦ c • Pi.single i 1 := by
    ext z
    simpa [eq_comm] using (exists_eq_smul_single_iff (i := i) (z := z)).symm
  rw [h_line, card_image_of_injective _
    (smul_left_injective F (Pi.single_ne_zero_iff.2 one_ne_zero)), card_univ]

/-- For a vector `z` let `N z` be the number of forms `ξ` with `ξ e_i = 1` and `ξ z = 1`. The sum
of `f z` over the pairs `(ξ, z)` with `ξ e_i = 1` and `ξ z = 1` is the sum of `N z • f z` over all
vectors `z`. -/
lemma sum_forms_sum_eq_sum_card_smul {W : Type} [AddCommMonoid W] (i : n) (f : (n → F) → W) :
    ∑ ξ : n → F with ξ i = 1, ∑ z : n → F with ξ ⬝ᵥ z = 1, f z =
      ∑ z : n → F, #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} • f z := by
  simp [sum_comm' (t' := univ) (s' := fun z ↦ {ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1})]

/-- A multiple `z ≠ e_i` of `e_i` has value `1` under no form `ξ` with `ξ e_i = 1`. -/
lemma card_forms_eq_zero_of_ne_single {z : n → F} (hz : ∀ j ≠ i, z j = 0)
    (h_ne : z ≠ Pi.single i 1) : #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1} = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_single_iff.2 hz
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ξ _ ⟨h_one, h_dot⟩ ↦ ?_)
  exact h_ne (by simp_all)

/-- If `f` has the value `y` at the non-zero multiples of `e_i`, then its sum over the non-zero
vectors is `(q - 1) • y` plus its sum off the line of `e_i`, over a field of `q` elements. -/
lemma sum_ne_zero_eq_smul_add_sum_compl_line {W : Type} [AddCommGroup W] [Module ℂ W]
    {f : (n → F) → W} {y : W} (hf : ∀ z : n → F, z ≠ 0 → (∀ j ≠ i, z j = 0) → f z = y) :
    ∑ z : n → F with z ≠ 0, f z =
      ((Fintype.card F : ℂ) - 1) • y +
        ∑ z ∈ ({z : n → F | ∀ j ≠ i, z j = 0} : Finset (n → F))ᶜ, f z := by
  let L : Finset (n → F) := {z : n → F | ∀ j ≠ i, z j = 0}
  have h_zero : (0 : n → F) ∈ L := by simp [L]
  have h_line : ∑ z ∈ L.erase 0, f z = ((Fintype.card F : ℂ) - 1) • y := by
    rw [sum_eq_card_nsmul fun z hz ↦
        hf z (ne_of_mem_erase hz) (by simpa [L] using mem_of_mem_erase hz),
      card_erase_of_mem h_zero, card_line, ← Nat.cast_smul_eq_nsmul ℂ,
      Nat.cast_pred Fintype.card_pos]
  refine add_right_cancel (b := f 0) ?_
  calc ∑ z : n → F with z ≠ 0, f z + f 0
    _ = ∑ z ∈ L, f z + ∑ z ∈ Lᶜ, f z := by
      rw [filter_ne', sum_erase_add _ _ (mem_univ _), sum_add_sum_compl L]
    _ = ((Fintype.card F : ℂ) - 1) • y + ∑ z ∈ Lᶜ, f z + f 0 := by
      rw [← sum_erase_add L f h_zero, h_line, add_right_comm]

/-- Over a field of `q` elements and in dimension `n`, let `f` have the value `y` at the non-zero
multiples of `e_i`. Then the sum of `f z` over all forms `ξ` with `ξ e_i = 1` and all vectors `z`
with `ξ z = 1` is `q ^ (n - 2)` times the sum of `y` and all `f z` with `z ≠ 0`. Here `ξ` stands
for a hyperplane that does not contain `e_i`, and `z` for a line outside this hyperplane. -/
lemma sum_sum_dotProduct_eq_one_eq_smul {W : Type} [AddCommGroup W] [Module ℂ W] {f : (n → F) → W}
    {y : W} (hf : ∀ z : n → F, z ≠ 0 → (∀ j ≠ i, z j = 0) → f z = y) :
    ∑ ξ : n → F with ξ i = 1, ∑ z : n → F with ξ ⬝ᵥ z = 1, f z =
      (Fintype.card F : ℂ) ^ (Fintype.card n - 2 : ℤ) • (y + ∑ z : n → F with z ≠ 0, f z) := by
  -- Exchange the sums: a vector `z` occurs `N z` times. This is `q ^ (n - 1)` for `z = e_i`,
  -- zero for its other multiples and `q ^ (n - 2)` off the line `L` of `e_i`.
  set q : ℂ := ((Fintype.card F : ℕ) : ℂ) with hq_def
  have hq : q ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set d : ℂ := q ^ (Fintype.card n - 2 : ℤ)
  have hd : d * q ^ 2 = q ^ Fintype.card n := by simp [d, zpow_sub₀ hq, hq]
  let L : Finset (n → F) := {z : n → F | ∀ j ≠ i, z j = 0}
  let N (z : n → F) : ℕ := #{ξ : n → F | ξ i = 1 ∧ ξ ⬝ᵥ z = 1}
  let e : n → F := Pi.single i 1
  have h_on : ∑ z ∈ L, N z • f z = (d * q) • y := by
    have he : ∀ j ≠ i, e j = 0 := fun j hj ↦ Pi.single_eq_of_ne hj 1
    have h_count : (N e : ℂ) = d * q := by
      refine mul_right_cancel₀ hq ?_
      rw [mul_assoc, ← sq, hd, show N e = #{ξ : n → F | ξ i = 1} by simp [N, e], hq_def]
      exact_mod_cast card_forms_missing_line (F := F) i
    have h_others : ∀ z ∈ L, z ≠ e → N z • f z = 0 := fun z hz h_ne ↦ by
      simp [N, card_forms_eq_zero_of_ne_single (by simpa [L] using hz) h_ne]
    rw [sum_eq_single_of_mem e (by simpa [L] using he) h_others,
      hf e (Pi.single_ne_zero_iff.2 one_ne_zero) he, ← Nat.cast_smul_eq_nsmul ℂ, h_count]
  have h_off : ∑ z ∈ Lᶜ, N z • f z = d • ∑ z ∈ Lᶜ, f z := by
    rw [smul_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    obtain ⟨j, hj, hzj⟩ : ∃ j ≠ i, z j ≠ 0 := by simpa [L] using hz
    have h_count : (N z : ℂ) = d := by
      refine mul_right_cancel₀ (pow_ne_zero 2 hq) ?_
      rw [hd, hq_def]
      exact_mod_cast card_forms_taking_one_at_two_vectors_mul_sq hj hzj
    rw [← Nat.cast_smul_eq_nsmul ℂ, h_count]
  have h_all : ∑ z : n → F with z ≠ 0, f z = (q - 1) • y + ∑ z ∈ Lᶜ, f z :=
    sum_ne_zero_eq_smul_add_sum_compl_line hf
  calc ∑ ξ : n → F with ξ i = 1, ∑ z : n → F with ξ ⬝ᵥ z = 1, f z
    _ = ∑ z : n → F, N z • f z := sum_forms_sum_eq_sum_card_smul i f
    _ = (d * q) • y + d • ∑ z ∈ Lᶜ, f z := by rw [← sum_add_sum_compl L, h_on, h_off]
    _ = d • (y + ∑ z : n → F with z ≠ 0, f z) := by
      rw [h_all]
      module

end Field

/-! ### Matrices that keep a line -/

section Shape

open Polynomial

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] {i : n} {M N : Matrix n n F}

/-- The matrix `M` has the block shape `(∗ ∗; 0 g')` with `g'` invertible, where the first block is
the index `i`. -/
structure KeepsLine (i : n) (M : Matrix n n F) : Prop where
  /-- The `i`-th column vanishes off the diagonal. -/
  col_eq_zero : ∀ j ≠ i, M j i = 0
  /-- The block on the other indices is invertible. -/
  block_det_ne_zero : (M.toSquareBlockProp (· ≠ i)).det ≠ 0

/-- If `KeepsLine i N`, so that the column `i` of `N` vanishes off the diagonal and its block on
the other indices is invertible, then the diagonal entry at `i` of `M * N` is the product of those
of `M` and `N`. -/
lemma KeepsLine.mul_apply_self (hN : KeepsLine i N) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_single i fun j hj ↦ mul_eq_zero_of_right _ (hN.col_eq_zero j hj)

/-- If `M` and `N` satisfy `KeepsLine i` (their column `i` vanishes off the diagonal and their
block on the other indices is invertible), then so does `M * N`. -/
lemma KeepsLine.mul (hM : KeepsLine i M) (hN : KeepsLine i N) : KeepsLine i (M * N) where
  col_eq_zero j hj := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single i fun l hl ↦ mul_eq_zero_of_right _ (hN.col_eq_zero l hl),
      hM.col_eq_zero j hj, zero_mul]
  block_det_ne_zero := by
    have h_block : (M * N).toSquareBlockProp (· ≠ i) =
        M.toSquareBlockProp (· ≠ i) * N.toSquareBlockProp (· ≠ i) := by
      ext a b
      have h_corner : M a i * N i b = 0 := mul_eq_zero_of_left (hM.col_eq_zero a a.2) _
      simp only [toSquareBlockProp_def, Matrix.mul_apply, of_apply]
      rw [← sum_subtype (univ.erase i) (by simp) fun l : n ↦ M a l * N l b,
        sum_erase univ (f := fun l : n ↦ M a l * N l b) h_corner]
    rw [h_block, det_mul]
    exact mul_ne_zero hM.block_det_ne_zero hN.block_det_ne_zero

/-- If the column `i` of `M` vanishes off the diagonal, then `det M` is the product of `M i i` and
the determinant of the block on the other indices. -/
lemma det_eq_mul_det_block {R : Type} [CommRing R] {M : Matrix n n R} (hM : ∀ j ≠ i, M j i = 0) :
    M.det = M i i * (M.toSquareBlockProp (· ≠ i)).det := by
  have h_corner : (M.toSquareBlockProp (· = i)).det = M i i := by
    rw [det_eq_elem_of_subsingleton _ ⟨i, rfl⟩, toSquareBlockProp_def, of_apply]
  rw [← h_corner]
  -- `convert` matches the two `Fintype` instances on the indices equal to `i`.
  convert twoBlockTriangular_det M (· = i) fun a ha b hb ↦ by simpa [hb] using hM a ha

/-- An element of `parabolic (· ≠ i)`, the stabiliser of the line of `e_i`, has the block shape
`KeepsLine i`: its column `i` vanishes off the diagonal and the block on the other indices is
invertible. -/
lemma keepsLine_of_mem_parabolic {g : GL n F} (hg : g ∈ parabolic (· ≠ i)) :
    KeepsLine i (g : Matrix n n F) where
  col_eq_zero := mem_parabolic_ne.1 hg
  block_det_ne_zero := right_ne_zero_of_mul
    ((det_eq_mul_det_block (mem_parabolic_ne.1 hg)).symm.trans_ne g.det_ne_zero)

/-- If the column `i` of `M` is zero, also at the diagonal, and the block on the other indices is
invertible, then `0` is a simple root of the characteristic polynomial of `M`. -/
lemma KeepsLine.rootMultiplicity_charpoly (hM : KeepsLine i M) (h_zero : M i i = 0) :
    M.charpoly.rootMultiplicity 0 = 1 := by
  set M' : Matrix {j : n // j ≠ i} {j : n // j ≠ i} F := M.toSquareBlockProp (· ≠ i)
  have h_factor : M.charpoly = X * M'.charpoly := by
    have h_block : M.charmatrix.toSquareBlockProp (· ≠ i) = M'.charmatrix := by
      ext1 a b
      simp [M', toSquareBlockProp_def, charmatrix_apply, diagonal_apply, Subtype.ext_iff]
    rw [Matrix.charpoly, det_eq_mul_det_block (i := i) fun j hj ↦ by simp [hj, hM.col_eq_zero j hj],
      h_block, charmatrix_apply_eq, h_zero, C_0, sub_zero, Matrix.charpoly]
  have h_root : ¬ M'.charpoly.IsRoot 0 := fun h_root ↦ hM.block_det_ne_zero <| by
    rw [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, h_root.eq_zero, mul_zero]
  rw [h_factor, rootMultiplicity_mul (mul_ne_zero X_ne_zero M'.charpoly_monic.ne_zero),
    rootMultiplicity_eq_zero h_root, add_zero]
  simpa only [C_0, sub_zero] using rootMultiplicity_X_sub_C_self (x := (0 : F))

end Shape

end New

end GrhPort5

-- Lib.Adelic.TraceFormula.TestFunction
section GrhPort6

/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open NumberField Polynomial Matrix Finset IsLocalRing Multiplicative

namespace New

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The space of test functions on `G`: the locally constant complex functions of compact
support. -/
abbrev TestFunction (G : Type) [TopologicalSpace G] : Submodule ℂ (G → ℂ) :=
  schwartzBruhat (Set.univ : Set G)

/-- The composite of a test function with `x ↦ a⁻¹ * x * b` is again a test function. -/
lemma TestFunction.comp_mul_mem {f : G → ℂ} (hf : f ∈ TestFunction G) (a b : G) :
    (f ∘ fun x : G ↦ a⁻¹ * x * b) ∈ TestFunction G :=
  schwartzBruhat.comp hf (fun x : G ↦ a * (x * b⁻¹)) (fun x ↦ by group) (Set.mapsTo_univ _ _)

/-- Left and right translation of test functions: `(a, b)` takes `f` to `x ↦ f (a⁻¹ * x * b)`. -/
def TestFunction.translate : Representation ℂ (G × G) (TestFunction G) where
  toFun g := (LinearMap.funLeft ℂ ℂ fun x : G ↦ g.1⁻¹ * x * g.2).restrict
    fun _ hf ↦ TestFunction.comp_mul_mem hf g.1 g.2
  map_one' := by
    ext f x
    simp
  map_mul' g h := by
    ext f x
    simp [mul_assoc]

/-- The translate of `f` by the pair `g = (a, b)` takes `x` to `f (a⁻¹ * x * b)`. -/
@[simp] lemma TestFunction.translate_apply (g : G × G) (f : TestFunction G) (x : G) :
    (translate g f : G → ℂ) x = (f : G → ℂ) (g.1⁻¹ * x * g.2) := rfl

/-- The characteristic function of a compact open subgroup. -/
noncomputable def TestFunction.indicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : TestFunction G :=
  ⟨Set.indicator K 1,
    (LocallyConstant.indicator 1 ⟨K.isClosed_of_isOpen hK_open, hK_open⟩).isLocallyConstant,
    HasCompactSupport.intro hK_compact fun _ hx ↦ Set.indicator_of_notMem hx _, Set.subset_univ _⟩

/-- The linear map `a ↦ a ⋆ 1_K` from the group algebra to the test functions, for a compact open
subgroup `K`: the group element `b` goes to the characteristic function of the coset `b K`. -/
noncomputable def convIndicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : MonoidAlgebra ℂ G →ₗ[ℂ] TestFunction G :=
  (Representation.asAlgebraHom (TestFunction.translate.comp (.inl G G))).toLinearMap.flip
    (TestFunction.indicator hK_open hK_compact)

open scoped Classical in
/-- For a compact open subgroup `K`, a group element `b` and a scalar `c`, the test function
`(c b) ⋆ 1_K` given by `convIndicator` is `c` on the coset `b K` and zero elsewhere. -/
lemma convIndicator_single {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) (b : G) (c : ℂ) (x : G) :
    (convIndicator hK_open hK_compact (.single b c) : G → ℂ) x =
      if b⁻¹ * x ∈ K then c else 0 := by
  simp [convIndicator, TestFunction.indicator, Set.indicator_apply]

/-- For a compact open subgroup `K` and an element `a` of the group algebra, write `a ⋆ 1_K` for
the test function given by `convIndicator`. Then `(c b * a) ⋆ 1_K` is `c` times the left translate
of `a ⋆ 1_K` by the group element `b`. -/
lemma convIndicator_single_mul {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) (b : G) (c : ℂ) (a : MonoidAlgebra ℂ G) (x : G) :
    (convIndicator hK_open hK_compact (.single b c * a) : G → ℂ) x =
      c * (convIndicator hK_open hK_compact a : G → ℂ) (b⁻¹ * x) := by
  simp [convIndicator]

/-- The representation of `G × G` on test functions by translation is smooth: each test function is
fixed by all translations near the identity. -/
instance [WeaklyLocallyCompactSpace G] : IsSmoothRep (TestFunction.translate (G := G)) := by
  refine ⟨fun f : TestFunction G ↦ ?_⟩
  have h_const : IsLocallyConstant fun (g : G × G) (x : G) ↦ f.1 (g.1⁻¹ * x * g.2) :=
    schwartzBruhat.isLocallyConstant_curry f.2 (fun (g : G × G) (x : G) ↦ g.1⁻¹ * x * g.2)
      (fun (g : G × G) (x : G) ↦ g.1 * (x * g.2⁻¹)) (fun g x ↦ by group)
  filter_upwards [h_const.eventually_eq 1] with g hg
  ext x
  simpa using congrFun hg x

end Group

section Radical

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] (T : Finset n)

/-- The diagonal projector on the coordinates in `T`. -/
noncomputable def coordProjector : Matrix n n k := diagonal fun i : n ↦ if i ∈ T then 1 else 0

lemma isIdempotentElem_coordProjector : IsIdempotentElem (coordProjector (k := k) T) := by
  simp [IsIdempotentElem, coordProjector, ← ite_and]

/-- A ring homomorphism `f`, applied entrywise, takes the element `1 + ε Z (1 - ε)` of the unipotent
radical (`radicalHom`), with `ε` the diagonal projector on the coordinates in `T`, to the element
attached in the same way to `T` and `f(Z)`. -/
lemma map_radicalHom_coordProjector {k' : Type} [CommRing k'] (f : k →+* k') (Z : Matrix n n k) :
    GeneralLinearGroup.map f (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z)) =
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd (Z.map f)) := by
  ext1
  simp [radicalHom, coordProjector, Matrix.map_add, Matrix.map_sub, apply_ite f]

end Radical

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

/-- The test function `φ` is cuspidal at the split place `w`. Let `U` be the unipotent radical of a
proper parabolic subgroup of `GL_n(F_w)`, with `F_w` the residue field at `w`, that is cut out by a
set `T` of coordinates. Then every left translate of `φ` has sum zero over each coset `U t`, lifted
to `GL_n(O_w)` and put into the adelic group at `w` by `ofSplitPlace`. In detail, the sum runs over
all matrices `Z` over `F_w`, each with a lift of the element `radicalHom Z * t` of the coset; every
element is met equally often, and every choice of these lifts is allowed. -/
def IsCuspidalAt (hw : w.IsSplit) (φ : TestFunction (Gf E n)) : Prop :=
  ∀ T : Finset n, T ≠ ∅ → T ≠ univ → ∀ (t : GL n (ResField w))
    (lift : Matrix n n (ResField w) → localIntGL n w),
    (∀ Z : Matrix n n (ResField w),
      reduceGL (lift Z) = radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * t) →
    ∀ g : Gf E n, ∑ᶠ Z : Matrix n n (ResField w), φ.1 (g * ofSplitPlace hw (lift Z)) = 0

omit [IsCMField E] in
/-- Let `T` be a set of coordinates. Every element `1 + ε Z (1 - ε)` (`radicalHom`, with `ε` the
projector on `T`) over the residue field at `w` is the reduction (`reduceGL`) of an element
`1 + ε Y (1 - ε)` over `E_w` that lies in `localIntGL n w`, the group `GL_n(O_w)`. -/
lemma exists_radicalHom_reduceGL_eq (T : Finset n) (Z : Matrix n n (ResField w)) :
    ∃ (Y : Matrix n n (LocField w)) (hY :
      radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y) ∈ localIntGL n w),
      reduceGL ⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y), hY⟩ =
        radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) := by
  obtain ⟨Y, rfl⟩ : ∃ Y : Matrix n n (LocInt w), Y.map (residue (LocInt w)) = Z :=
    residue_surjective.comp_left.comp_left Z
  refine ⟨Y.map (LocInt w).subtype, ?_⟩
  rw [← map_radicalHom_coordProjector T (LocInt w).subtype Y]
  refine ⟨⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y), rfl⟩, ?_⟩
  -- the reduction of the image of an integral matrix is computed entrywise
  change GeneralLinearGroup.map (residue (LocInt w))
    (radicalHom (isIdempotentElem_coordProjector T) (ofAdd Y)) = _
  exact map_radicalHom_coordProjector T (residue (LocInt w)) Y

/-- Let the test function `φ` on the finite adelic group `Gf E n` be cuspidal at the split place
`w` and let `T` be a set of coordinates, neither empty nor everything. Then there is a finite
nonempty family `κ` of matrices over `E_w`, written multiplicatively, with the following property:
for every `k` in `GL_n(O_w)`, the right translates of `φ` by the images in `Gf E n` of the products
`(1 + ε (κ i) (1 - ε)) * k` sum to zero over `i`. Here `1 + ε (κ i) (1 - ε)` is `radicalHom` of
`κ i` for the projector `ε` on `T`, and the images are taken under the embedding `ofSplitPlace` at
`w`. -/
lemma IsCuspidalAt.exists_sum_translate_eq_zero {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (hφ : IsCuspidalAt hw φ) {T : Finset n} (hT_empty : T ≠ ∅) (hT_univ : T ≠ univ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (κ : ι → Multiplicative (Matrix n n (LocField w))), ∀ k ∈ localIntGL n w,
      ∑ i : ι, TestFunction.translate
        (1, ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i) * k)) φ = 0 := by
  -- Take for `κ` one lift of each matrix over the residue field.
  choose Y hY_mem hY using exists_radicalHom_reduceGL_eq (w := w) T
  let _ : Fintype (Matrix n n (ResField w)) := .ofFinite _
  refine ⟨Matrix n n (ResField w), inferInstance, inferInstance, ofAdd ∘ Y,
    fun (k : GL n (LocField w)) (hk : k ∈ localIntGL n w) ↦ ?_⟩
  ext g
  let lift (Z : Matrix n n (ResField w)) : localIntGL n w :=
    ⟨radicalHom (isIdempotentElem_coordProjector T) (ofAdd (Y Z)), hY_mem Z⟩ * ⟨k, hk⟩
  have h_lift (Z : Matrix n n (ResField w)) :
      reduceGL (lift Z) = radicalHom (isIdempotentElem_coordProjector T) (ofAdd Z) * reduceGL
        ⟨k, hk⟩ := by
    rw [← hY Z]
    exact reduceGL.map_mul _ _
  have h_sum : ∑ᶠ Z : Matrix n n (ResField w), φ.1 (g * ofSplitPlace hw (lift Z)) = 0 :=
    hφ T hT_empty hT_univ _ lift h_lift g
  simpa [lift, finsum_eq_sum_of_fintype] using h_sum

/-- Let `K` be a compact open subgroup of the finite adelic group `Gf E n` and `a`, `b` elements of
its group algebra. If the test function `a ⋆ 1_K` (`convIndicator`) is cuspidal at the split place
`w` (`IsCuspidalAt`: zero sums over the cosets of unipotent radicals modulo `w`), then so is
`(b * a) ⋆ 1_K`. -/
lemma IsCuspidalAt.convIndicator_mul {hw : w.IsSplit} {K : Subgroup (Gf E n)}
    {hK_open : IsOpen (K : Set (Gf E n))} {hK_compact : IsCompact (K : Set (Gf E n))}
    {a : MonoidAlgebra ℂ (Gf E n)} (ha : IsCuspidalAt hw (convIndicator hK_open hK_compact a))
    (b : MonoidAlgebra ℂ (Gf E n)) :
    IsCuspidalAt hw (convIndicator hK_open hK_compact (b * a)) := by
  intro T hT_empty hT_univ t lift h_lift g
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b b' hb hb' =>
    simp [add_mul, finsum_add_distrib (Set.toFinite _) (Set.toFinite _), hb, hb']
  | single x c =>
    simp [convIndicator_single_mul, ← mul_assoc, ← mul_finsum,
      ha T hT_empty hT_univ t lift h_lift (x⁻¹ * g)]

/-- The matrix `g` has entries in `O_w`, and `0` is a simple root of its characteristic polynomial
modulo `w`. -/
def HasSimpleZero (g : GL n (LocField w)) : Prop :=
  (∀ i j : n, Valued.v (g i j) ≤ 1) ∧ (g.1.map residueOrZero).charpoly.rootMultiplicity 0 = 1

/-- If a monic polynomial over an integrally closed domain is a `j`-th power over the fraction
field, with `j ≠ 0`, then it is the `j`-th power of a polynomial over the domain. -/
lemma exists_eq_pow_of_monic_of_map_eq_pow {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {p : R[X]}
    (hp : p.Monic) {Q : K[X]} {j : ℕ} (hj : j ≠ 0) (h_map : p.map (algebraMap R K) = Q ^ j) :
    ∃ P : R[X], p = P ^ j := by
  -- Up to its leading coefficient `Q` is integral, as it divides a monic integral polynomial.
  obtain ⟨P, hP⟩ : ∃ P : R[X], P.map (algebraMap R K) * C Q.leadingCoeff = Q :=
    IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp (by simp [h_map, dvd_pow_self Q hj])
  have h_lead : Q.leadingCoeff ^ j = 1 := by
    rw [← leadingCoeff_pow, ← h_map, (hp.map _).leadingCoeff]
  refine ⟨P, Polynomial.map_injective _ (IsFractionRing.injective R K) ?_⟩
  rw [h_map, ← hP, mul_pow, ← C_pow, h_lead, C_1, mul_one, Polynomial.map_pow]

omit [IsCMField E] in
/-- If the matrix `g` has entries in `O_w` and `0` is a simple root of its characteristic polynomial
modulo `w` (`HasSimpleZero g`), then the characteristic polynomial of `g` over `E_w` itself is no
`j`-th power for `j > 1`. -/
lemma HasSimpleZero.charpoly_ne_pow {g : GL n (LocField w)} (hg : HasSimpleZero g)
    (Q : (LocField w)[X]) {j : ℕ} (hj : 1 < j) : g.1.charpoly ≠ Q ^ j := by
  classical
  intro h_pow
  obtain ⟨h_int, h_simple⟩ : (∀ a b : n, Valued.v (g a b) ≤ 1) ∧
      (g.1.map residueOrZero).charpoly.rootMultiplicity 0 = 1 := hg
  let M : Matrix n n (LocInt w) := of fun a b : n ↦ ⟨g a b, h_int a b⟩
  have h_red : g.1.map residueOrZero = M.map (residue (LocInt w)) :=
    Matrix.ext fun a b : n ↦ residueOrZero_coe (M a b)
  have h_map : M.charpoly.map (algebraMap (LocInt w) (LocField w)) = Q ^ j := by
    rw [← charpoly_map, show M.map (algebraMap (LocInt w) (LocField w)) = g.1 from rfl, h_pow]
  obtain ⟨P, h_pow_int⟩ : ∃ P : (LocInt w)[X], M.charpoly = P ^ j :=
    exists_eq_pow_of_monic_of_map_eq_pow M.charpoly_monic (by omega) h_map
  -- Modulo `w` every root of `P ^ j` has multiplicity divisible by `j`.
  have h_count : j * (P.map (residue (LocInt w))).roots.count 0 = 1 := by
    rw [← Multiset.count_nsmul, ← roots_pow, ← Polynomial.map_pow, ← h_pow_int, count_roots,
      ← charpoly_map, ← h_red, h_simple]
  exact hj.ne' (Nat.eq_one_of_mul_eq_one_right h_count)

end New

end GrhPort6

-- Lib.Adelic.TraceFormula.LineStabiliser
section GrhPort7

/-!
# The stabiliser of a line at a finite place

Let `w` be a finite place of the number field `E`, with local field `LocField w` (the `E_w` of
`GL_n(E_w)`), valuation `v`, ring of integers `𝒪`, uniformiser `ϖ` and residue field of `q`
elements. In the formulas, `n` also stands for the cardinality of the index type `n`, and the
exponent `n - 2` is an integer. Let `J_line ⊂ GL_n(𝒪)` be the stabiliser of the line of a basis
vector `e_i` modulo `w`. We write `diag (ϖ, 1, …, 1)` for the diagonal matrix with `ϖ` at the index
`i` and `1` elsewhere. Let `T⁺`, `T⁻` be the operators of the double cosets of this matrix and of
its inverse, and let `e_sph` be the mean over chosen lifts to `GL_n(𝒪)` of the elements of `GL_n` of
the residue field, which on vectors fixed by the kernel of the reduction modulo `w` is the mean over
`GL_n(𝒪)`. On the vectors fixed by `J_line`, `T⁻` is the adjoint of `T⁺` in a unitary representation
(`inner_lineRaise`), and `T⁺ T⁻ = q ^ (n - 2) (1 + (q ^ n - 1) e_sph)` (`lineRaise_lineLower`). The
positive powers of `lineHecke`, the element of the group algebra that acts as `T⁺`, are supported on
integral matrices whose characteristic polynomial has the simple root `0` modulo `w`
(`lineHecke_pow_mem_spanOn`).

Notions from other files:
* `localIntGL n w` is `GL_n(𝒪)`, and `reduceGL` is its reduction to `GL_n` of the residue field
  `ResField w`.
* `parabolic lev` is the subgroup of invertible matrices that are block upper triangular for the
  level function `lev`.
* `levelSpace ρ J` is the space of vectors fixed by `J` in the representation `ρ`.
* `heckeCoset ρ J t` is the sum of `ρ g` over chosen representatives `g` of the cosets in
  `J t J / J`.

## Relation to the literature

A relation in the Hecke algebra of a parahoric subgroup of `GL_n`, proved by a direct count of
cosets.
-/

noncomputable section

namespace New

open NumberField Matrix Finset Valued MonoidAlgebra Variety InnerProductSpace DoubleCoset

/-! ### Double cosets -/

section DoubleCoset

variable {G W ι : Type} [Group G] {J : Subgroup G} {t : G}

/-- The sum in the group algebra of the chosen representatives of the cosets in `J t J / J`. It is
zero if there are infinitely many of them. -/
def doubleCosetSum (J : Subgroup G) (t : G) : ℂ[G] :=
  ∑ᶠ q : G ⧸ J, .single q.out ((doubleCoset t J J).indicator 1 q.out)

/-- If finitely many cosets of `J` meet `J t J`, the sum of their representatives is a finite
sum. -/
lemma doubleCosetSum_eq_sum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    doubleCosetSum J t =
      ∑ q ∈ h_fin.toFinset, .single q.out ((doubleCoset t J J).indicator 1 q.out) := by
  refine finsum_eq_sum_of_support_subset _ fun q hq ↦ h_fin.mem_toFinset.2 fun h_zero ↦ hq ?_
  simp only [h_zero, MonoidAlgebra.single_zero]

/-- If finitely many cosets of `J` meet `J t J`, the sum of their representatives in the group
algebra is supported on `J t J`. -/
lemma doubleCosetSum_mem_spanOn
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    doubleCosetSum J t ∈ spanOn ℂ (doubleCoset t J J) := by
  rw [doubleCosetSum_eq_sum h_fin]
  refine sum_mem fun q hq ↦ ?_
  have h_mem : q.out ∈ doubleCoset t J J := Set.mem_of_indicator_ne_zero (h_fin.mem_toFinset.1 hq)
  rw [Set.indicator_of_mem h_mem]
  exact Submodule.subset_span ⟨q.out, h_mem, rfl⟩

section Module

variable [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W} {y : W}

/-- If finitely many cosets of `J` meet `J t J`, the sum of their representatives acts in a
representation `ρ` as the operator `heckeCoset ρ J t` of the double coset. -/
lemma asAlgebraHom_doubleCosetSum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    ρ.asAlgebraHom (doubleCosetSum J t) = heckeCoset ρ J t := by
  ext y
  simp [doubleCosetSum_eq_sum h_fin, heckeCoset, heckeFun_eq_sum_toFinset h_fin]

lemma apply_of_mem_levelSpace (hy : y ∈ levelSpace ρ J) {g : G} (hg : g ∈ J) : ρ g y = y := by
  simpa using mem_levelSpace.1 hy ⟨g, hg⟩

/-- The translate `ρ g y` of a vector fixed by `J` depends only on the coset `g J`. -/
lemma apply_eq_of_inv_mul_mem (hy : y ∈ levelSpace ρ J) {g h : G} (h_mem : g⁻¹ * h ∈ J) :
    ρ h y = ρ g y := by
  rw [← mul_inv_cancel_left g h, map_mul, Module.End.mul_apply, apply_of_mem_levelSpace hy h_mem]

/-- Membership in `J t J` is unchanged by right multiplication with an element of `J`. -/
lemma mul_mem_doubleCoset_iff_of_mem {g k : G} (hk : k ∈ J) :
    g * k ∈ doubleCoset t J J ↔ g ∈ doubleCoset t J J := by
  simp only [mem_doubleCoset]
  constructor
  · rintro ⟨j, hj, l, hl, h_eq⟩
    exact ⟨j, hj, l * k⁻¹, mul_mem hl (inv_mem hk), by simp [← mul_assoc, ← h_eq]⟩
  · rintro ⟨j, hj, l, hl, rfl⟩
    exact ⟨j, hj, l * k, mul_mem hl hk, mul_assoc (j * t) l k⟩

/-- On a vector fixed by `J`, the operator of `J t J` is the sum over any family `r` in `J t J` that
meets each coset `j t J` exactly once. -/
lemma heckeCoset_eq_sum (hy : y ∈ levelSpace ρ J) {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J)
    (h_inj : ∀ a ∈ s, ∀ b ∈ s, (r a)⁻¹ * r b ∈ J → a = b)
    (h_cover : ∀ j ∈ J, ∃ a ∈ s, (r a)⁻¹ * (j * t) ∈ J) :
    heckeCoset ρ J t y = ∑ a ∈ s, ρ (r a) y := by
  -- The indicator of `J t J` is right `J`-invariant, and the cosets `r a J` cover its support.
  have h_right (g : G) (k : J) : (doubleCoset t J J).indicator (1 : G → ℂ) (g * k) =
      (doubleCoset t J J).indicator 1 g := by
    classical simp [Set.indicator_apply, mul_mem_doubleCoset_iff_of_mem k.2]
  have h_all (g : G) (hg : (doubleCoset t J J).indicator (1 : G → ℂ) g ≠ 0) :
      ∃ a ∈ s, (r a : G ⧸ J) = g := by
    obtain ⟨j, hj, l, hl, rfl⟩ := mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨a, ha, h_coset⟩ := h_cover j hj
    exact ⟨a, ha, QuotientGroup.eq.2 (by simpa only [mul_assoc] using mul_mem h_coset hl)⟩
  rw [heckeCoset, (heckeFun_eq_sum h_right hy
    (fun a ha b hb h_eq ↦ h_inj a ha b hb (QuotientGroup.eq.1 h_eq)) h_all).2]
  exact sum_congr rfl fun a ha ↦ by simp [Set.indicator_of_mem (h_mem a ha)]

end Module

/-- In a unitary representation `ρ` of a group `G`, let `x` and `y` be fixed by the subgroup `J` and
let the `r a` lie in `J t J`. Then each `⟪ρ (r a) x, y⟫` equals `⟪ρ t x, y⟫`, so the sum over
`a ∈ s` is this times `#s`. -/
lemma inner_sum_of_mem_doubleCoset [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Representation ℂ G W} (hρ : ∀ (g : G) (x y : W), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {x y : W}
    (hx : x ∈ levelSpace ρ J) (hy : y ∈ levelSpace ρ J) {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J) :
    ⟪∑ a ∈ s, ρ (r a) x, y⟫_ℂ = #s • ⟪ρ t x, y⟫_ℂ := by
  rw [sum_inner, ← sum_const]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨j, hj, l, hl, h_eq⟩ := mem_doubleCoset.1 (h_mem a ha)
  calc ⟪ρ (r a) x, y⟫_ℂ
    _ = ⟪ρ j (ρ t (ρ l x)), ρ j y⟫_ℂ := by simp [h_eq, apply_of_mem_levelSpace hy hj]
    _ = ⟪ρ t x, y⟫_ℂ := by rw [hρ, apply_of_mem_levelSpace hx hl]

end DoubleCoset

section LineStabilizer

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

attribute [local instance] Prop.linearOrder

/-- The stabiliser `J_line` in `GL_n(𝒪)` of the line of the basis vector `e_i` modulo `w`. -/
def lineStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· ≠ i)).comap reduceGL).map (localIntGL n w).subtype

/-- The stabiliser in `GL_n(𝒪)` of the hyperplane spanned by the `e_j`, `j ≠ i`, modulo `w`. -/
def hyperplaneStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· = i)).comap reduceGL).map (localIntGL n w).subtype

/-- The matrix `diag (ϖ, 1, …, 1)`, with the uniformiser `ϖ` of `w` at the index `i` and `1`
elsewhere. -/
def lineElement : GL n (LocField w) := diagGL fun j : n ↦ if j = i then uniformizer w else 1

lemma lineStabilizer_le_localIntGL : lineStabilizer w i ≤ localIntGL n w :=
  Subgroup.map_subtype_le _

/-- The stabiliser of a line modulo `w` is open, as it contains the kernel of the reduction. -/
lemma isOpen_lineStabilizer : (lineStabilizer w i).IsOpen := by
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) (isOpen_localCongruence (m := 0))
  obtain ⟨h_int, h_one⟩ := mem_localCongruence_zero.1 hg
  have h_mem : reduceGL ⟨g, h_int⟩ ∈ parabolic (· ≠ i) := by simp only [h_one, one_mem]
  exact ⟨⟨g, h_int⟩, Subgroup.mem_comap.2 h_mem, rfl⟩

instance : CompactSpace (lineStabilizer w i) :=
  isCompact_iff_compactSpace.1 <| (isCompact_localIntGL w).of_isClosed_subset
    ((lineStabilizer w i).isClosed_of_isOpen (isOpen_lineStabilizer w i))
      (lineStabilizer_le_localIntGL w i)

/-- For every `t`, the indicator function of `J t J`, where `J` is the stabiliser of a line modulo
`w`, is invariant under `J` on both sides and lives on finitely many cosets of `J`. -/
lemma isHeckeFunction_indicator_doubleCoset (t : GL n (LocField w)) :
    IsHeckeFunction (lineStabilizer w i) ((doubleCoset t (lineStabilizer w i)
      (lineStabilizer w i)).indicator (1 : GL n (LocField w) → ℂ)) :=
  isHeckeFunction_doubleCoset (isOpen_lineStabilizer w i) t

lemma coe_lineElement :
    (lineElement w i).val = diagonal fun j : n ↦ if j = i then (uniformizer w).val else 1 := by
  simp [lineElement, apply_ite Units.val]

lemma coe_lineElement_inv :
    (lineElement w i)⁻¹.val = diagonal fun j : n ↦ if j = i then (uniformizer w).val⁻¹ else 1 := by
  simp [lineElement, ← map_inv, apply_ite Units.val, apply_ite Inv.inv]

variable {w : FinPlace E} {i : n} {g h : GL n (LocField w)} {k l : localIntGL n w}

lemma v_le_one_of_mem_localIntGL (hg : g ∈ localIntGL n w) (a b : n) : v (g a b) ≤ 1 :=
  (mem_intGL.1 hg).1 a b

lemma reduceGL_mul (k l : localIntGL n w) :
    reduceGL (k * l : localIntGL n w) = reduceGL k * reduceGL l := reduceGL.map_mul k l

lemma reduceGL_inv (k : localIntGL n w) : reduceGL (k⁻¹ : localIntGL n w) = (reduceGL k)⁻¹ :=
  reduceGL.map_inv k

/-- For `k` in `GL_n(𝒪)`, the entries of `reduceGL k` are the residues of those of `k`, computed by
`residueOrZero`, which reduces integral elements and is `0` elsewhere. -/
lemma coe_reduceGL (k : localIntGL n w) :
    (reduceGL k).1 = (k : GL n (LocField w)).1.map residueOrZero := by
  ext a b
  -- The entries of `reduceGL k` are by definition the residues of the integral entries of `k`.
  exact (residueOrZero_coe ⟨k.1 a b, v_le_one_of_mem_localIntGL k.2 a b⟩).symm

/-- An entry of the reduction of `k ∈ GL_n(𝒪)` vanishes exactly when that of `k` has valuation
less than `1`. -/
lemma reduceGL_apply_eq_zero_iff {a b : n} : (reduceGL k).1 a b = 0 ↔ v (k.1 a b) < 1 := by
  rw [coe_reduceGL, Matrix.map_apply, residueOrZero_eq_zero,
    (v_le_one_of_mem_localIntGL k.2 a b).lt_iff_ne]

/-- An element of `GL_n(𝒪)` stabilises the line of `e_i` modulo `w` exactly when its reduction is
block upper triangular for `(· ≠ i)`. -/
lemma coe_mem_lineStabilizer : k.1 ∈ lineStabilizer w i ↔ reduceGL k ∈ parabolic (· ≠ i) :=
  Subgroup.mem_map_iff_mem (localIntGL n w).subtype_injective

/-- An element of `GL_n(𝒪)` stabilises the hyperplane of the `e_j`, `j ≠ i`, modulo `w` exactly
when its reduction is block upper triangular for `(· = i)`. -/
lemma coe_mem_hyperplaneStabilizer :
    k.1 ∈ hyperplaneStabilizer w i ↔ reduceGL k ∈ parabolic (· = i) :=
  Subgroup.mem_map_iff_mem (localIntGL n w).subtype_injective

/-- The stabiliser of the line of `e_i` modulo `w` consists of the elements of
`localIntGL n w = GL_n(𝒪)` whose column `i` has valuation `v` less than `1` off the diagonal. -/
lemma mem_lineStabilizer :
    g ∈ lineStabilizer w i ↔ g ∈ localIntGL n w ∧ ∀ j ≠ i, v (g j i) < 1 := by
  have h_iff (hg : g ∈ localIntGL n w) : g ∈ lineStabilizer w i ↔ ∀ j ≠ i, v (g j i) < 1 := by
    simp [coe_mem_lineStabilizer (k := ⟨g, hg⟩), mem_parabolic_ne, reduceGL_apply_eq_zero_iff]
  have h_le : lineStabilizer w i ≤ localIntGL n w := lineStabilizer_le_localIntGL w i
  exact ⟨fun hg ↦ ⟨h_le hg, (h_iff (h_le hg)).1 hg⟩, fun ⟨hg, h_lt⟩ ↦ (h_iff hg).2 h_lt⟩

/-- The stabiliser of the hyperplane of the `e_j`, `j ≠ i`, modulo `w` consists of the elements of
`localIntGL n w = GL_n(𝒪)` whose row `i` has valuation `v` less than `1` off the diagonal. -/
lemma mem_hyperplaneStabilizer :
    g ∈ hyperplaneStabilizer w i ↔ g ∈ localIntGL n w ∧ ∀ j ≠ i, v (g i j) < 1 := by
  have h_iff (hg : g ∈ localIntGL n w) : g ∈ hyperplaneStabilizer w i ↔ ∀ j ≠ i, v (g i j) < 1 := by
    simp [coe_mem_hyperplaneStabilizer (k := ⟨g, hg⟩), mem_parabolic_eq, reduceGL_apply_eq_zero_iff]
  have h_le : hyperplaneStabilizer w i ≤ localIntGL n w := Subgroup.map_subtype_le _
  exact ⟨fun hg ↦ ⟨h_le hg, (h_iff (h_le hg)).1 hg⟩, fun ⟨hg, h_lt⟩ ↦ (h_iff hg).2 h_lt⟩

/-- The cosets `k J_line` and `l J_line` agree exactly when `l e_i` lies on the line of `k e_i`
modulo `w`. -/
lemma inv_mul_mem_lineStabilizer : k.1⁻¹ * l.1 ∈ lineStabilizer w i ↔
    ∃ c : ResField w, (reduceGL l).1.col i = c • (reduceGL k).1.col i := by
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, coe_mem_lineStabilizer, reduceGL_mul, reduceGL_inv,
    inv_mul_mem_parabolic_ne]

/-- The cosets `J k` and `J l` of the stabiliser `J` of the hyperplane agree exactly when the
`i`-th row of `l` is a multiple of that of `k` modulo `w`. -/
lemma mul_inv_mem_hyperplaneStabilizer : l.1 * k.1⁻¹ ∈ hyperplaneStabilizer w i ↔
    ∃ c : ResField w, (reduceGL l).1.row i = c • (reduceGL k).1.row i := by
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, coe_mem_hyperplaneStabilizer, reduceGL_mul,
    reduceGL_inv, mul_inv_mem_parabolic_eq]

/-- A product `x ϖ` with the uniformiser lies in the maximal ideal exactly when `x` is integral. -/
lemma v_mul_uniformizer_lt_one_iff {x : LocField w} : v (x * (uniformizer w).1) < 1 ↔ v x ≤ 1 := by
  rw [← v_uniformizer_inv_mul_le_one_iff, mul_comm x, inv_mul_cancel_left₀ (uniformizer w).ne_zero]

lemma v_uniformizer_lt_one : v (uniformizer w).1 < 1 := by
  rw [← one_mul (uniformizer w).1, v_mul_uniformizer_lt_one_iff, map_one]

omit [Fintype n] in
/-- A property `p` of index pairs holds everywhere if it holds at `(i, i)`, on the rest of row `i`
and of column `i`, and off both. -/
lemma forall_entries (i : n) {p : n → n → Prop} (h_diag : p i i) (h_row : ∀ j ≠ i, p i j)
    (h_col : ∀ j ≠ i, p j i) (h_rest : ∀ a ≠ i, ∀ b ≠ i, p a b) (a b : n) : p a b := by
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all

/-- Conjugation `g ↦ t⁻¹ g t` by `t = diag (ϖ, 1, …, 1)`, where the uniformiser `ϖ` is at the index
`i`, takes the stabiliser in `GL_n(𝒪)` of the hyperplane spanned by the `e_j`, `j ≠ i`, modulo `w`
onto the stabiliser of the line of `e_i`. -/
lemma conj_lineElement_mem_lineStabilizer_iff :
    (lineElement w i)⁻¹ * g * lineElement w i ∈ lineStabilizer w i ↔
      g ∈ hyperplaneStabilizer w i := by
  -- Conjugation divides the `i`-th row by `ϖ`, multiplies the `i`-th column by `ϖ`, and keeps the
  -- determinant.
  set g' : GL n (LocField w) := (lineElement w i)⁻¹ * g * lineElement w i with hg'
  have h_entry (a b : n) : g' a b = (if a = i then (uniformizer w).1⁻¹ else 1) * g a b *
      if b = i then (uniformizer w).1 else 1 := by
    simp only [hg', Units.val_mul, coe_lineElement_inv, coe_lineElement, mul_diagonal, diagonal_mul]
  have h_diag : v (g' i i) ≤ 1 ↔ v (g i i) ≤ 1 := by simp [h_entry, mul_right_comm _ (g i i)]
  have h_row (j : n) (hj : j ≠ i) : v (g' i j) ≤ 1 ↔ v (g i j) < 1 := by
    rw [h_entry, ite_eq_left rfl, ite_eq_right hj, mul_one, v_uniformizer_inv_mul_le_one_iff]
  have h_col (j : n) (hj : j ≠ i) : v (g' j i) < 1 ↔ v (g j i) ≤ 1 := by
    rw [h_entry, ite_eq_left rfl, ite_eq_right hj, one_mul, v_mul_uniformizer_lt_one_iff]
  have h_rest (a b : n) (ha : a ≠ i) (hb : b ≠ i) : v (g' a b) ≤ 1 ↔ v (g a b) ≤ 1 := by
    simp [h_entry, ha, hb]
  have h_det : g'.1.det = g.1.det := by rw [hg', Units.val_mul, Units.val_mul, det_units_conj']
  have h_Kw (x : GL n (LocField w)) :
      x ∈ localIntGL n w ↔ (∀ a b : n, v (x a b) ≤ 1) ∧ v x.1.det = 1 := mem_intGL_iff_det
  rw [mem_lineStabilizer, mem_hyperplaneStabilizer, h_Kw, h_Kw, h_det]
  constructor
  · rintro ⟨⟨h_int, h_unit⟩, h_small⟩
    have h_small' (j : n) (hj : j ≠ i) : v (g i j) < 1 := (h_row j hj).1 (h_int i j)
    exact ⟨⟨forall_entries i (h_diag.1 (h_int i i)) (fun j hj ↦ (h_small' j hj).le)
      (fun j hj ↦ (h_col j hj).1 (h_small j hj))
      fun a ha b hb ↦ (h_rest a b ha hb).1 (h_int a b), h_unit⟩, h_small'⟩
  · rintro ⟨⟨h_int, h_unit⟩, h_small⟩
    have h_small' (j : n) (hj : j ≠ i) : v (g' j i) < 1 := (h_col j hj).2 (h_int j i)
    exact ⟨⟨forall_entries i (h_diag.2 (h_int i i)) (fun j hj ↦ (h_row j hj).2 (h_small j hj))
      (fun j hj ↦ (h_small' j hj).le)
      fun a ha b hb ↦ (h_rest a b ha hb).2 (h_int a b), h_unit⟩, h_small'⟩

/-- A chosen element of `GL_n(𝒪)` with reduction `M`, for an invertible matrix `M` over the residue
field. -/
def liftMatrix (M : Matrix n n (ResField w)) : localIntGL n w :=
  Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1) M

/-- For an invertible matrix `M` over the residue field, the chosen lift `liftMatrix M` reduces to
`M`. -/
lemma reduceGL_liftMatrix {M : Matrix n n (ResField w)} (hM_det : M.det ≠ 0) :
    (reduceGL (liftMatrix M)).1 = M := by
  obtain ⟨k, hk⟩ := reduceGL_surjective (GeneralLinearGroup.mkOfDetNeZero M hM_det)
  exact Function.invFun_eq (f := fun k : localIntGL n w ↦ (reduceGL k).1) ⟨k, congrArg Units.val hk⟩

lemma reduceGL_liftMatrix_val (g : GL n (ResField w)) : reduceGL (liftMatrix g.1) = g :=
  Units.ext (reduceGL_liftMatrix g.det_ne_zero)

/-- The representative of the coset in `J_line diag (ϖ, 1, …, 1) J_line / J_line` that corresponds
to the hyperplane on which the linear form `ξ` with `ξ e_i = 1` vanishes. -/
def raiseCosetRep (i : n) (ξ : n → ResField w) : GL n (LocField w) :=
  (liftMatrix (updateRow 1 i ξ)).1⁻¹ * lineElement w i

/-- The representative of the coset in `J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line` that corresponds
to the line of a vector `z` with `z i = 1`. -/
def lowerCosetRep (i : n) (z : n → ResField w) : GL n (LocField w) :=
  (lineElement w i)⁻¹ * (liftMatrix (updateCol 1 i z)).1

variable {ξ z : n → ResField w}

/-- For `ξ i = 1`, the chosen lift of the identity with row `i` replaced by `ξ` has this matrix as
its reduction. -/
lemma reduceGL_liftMatrix_updateRow (hξ : ξ i = 1) :
    (reduceGL (liftMatrix (updateRow 1 i ξ))).1 = updateRow 1 i ξ :=
  reduceGL_liftMatrix (by simp [det_updateRow_one, hξ])

/-- For `z i = 1`, the chosen lift of the identity with column `i` replaced by `z` has this matrix
as its reduction. -/
lemma reduceGL_liftMatrix_updateCol (hz : z i = 1) :
    (reduceGL (liftMatrix (updateCol 1 i z))).1 = updateCol 1 i z :=
  reduceGL_liftMatrix (by simp [det_updateCol_one, hz])

lemma col_reduceGL_liftMatrix_updateCol (hz : z i = 1) :
    (reduceGL (liftMatrix (updateCol 1 i z))).1.col i = z :=
  funext fun _ ↦ by simp [reduceGL_liftMatrix_updateCol hz]

/-- For `ξ i = 1`, `raiseCosetRep i ξ` lies in the double coset of `diag (ϖ, 1, …, 1)` for the
stabiliser of the line of `e_i` modulo `w`. -/
lemma raiseCosetRep_mem_doubleCoset (hξ : ξ i = 1) :
    raiseCosetRep i ξ ∈
      doubleCoset (lineElement w i) (lineStabilizer w i) (lineStabilizer w i) := by
  have h_mem : (liftMatrix (updateRow 1 i ξ)).1 ∈ lineStabilizer w i :=
    coe_mem_lineStabilizer.2 <| mem_parabolic_ne.2 fun j hj ↦ by
      simp [reduceGL_liftMatrix_updateRow hξ, hj]
  exact mem_doubleCoset.2 ⟨_, inv_mem h_mem, 1, one_mem _, by rw [mul_one, raiseCosetRep]⟩

/-- For `z i = 1`, `lowerCosetRep i z` lies in the double coset of `diag (ϖ, 1, …, 1)⁻¹` for the
stabiliser of the line of `e_i` modulo `w`. -/
lemma lowerCosetRep_mem_doubleCoset (hz : z i = 1) :
    lowerCosetRep i z ∈
      doubleCoset (lineElement w i)⁻¹ (lineStabilizer w i) (lineStabilizer w i) := by
  have h_mem : (liftMatrix (updateCol 1 i z)).1 ∈ hyperplaneStabilizer w i :=
    coe_mem_hyperplaneStabilizer.2 <| mem_parabolic_eq.2 fun j hj ↦ by
      simp [reduceGL_liftMatrix_updateCol hz, hj, hj.symm]
  -- Conjugation by `diag (ϖ, 1, …, 1)` takes the lift into the stabiliser of the line.
  exact mem_doubleCoset.2
    ⟨_, conj_lineElement_mem_lineStabilizer_iff.2 h_mem, 1, one_mem _, by simp [lowerCosetRep]⟩

omit [Fintype n] [DecidableEq n] in
/-- If two vectors with `i`-th coordinate `1` are proportional, they are equal. -/
lemma eq_of_eq_smul_of_apply_eq_one {z z' : n → ResField w} {c : ResField w} (hz : z i = 1)
    (hz' : z' i = 1) (h_eq : z' = c • z) : z = z' := by
  subst h_eq
  simp_all [show c = 1 by simpa [hz] using hz']

/-- For `ξ i = 1` and `k` in `GL_n(𝒪)`, the coset `k⁻¹ diag (ϖ, 1, …, 1) J_line` is that of the
representative `raiseCosetRep i ξ` exactly when `ξ` is a multiple of the `i`-th row of `k` modulo
`w`. Here `J_line` is the stabiliser of the line of `e_i` modulo `w`. -/
lemma raiseCosetRep_inv_mul_mem_lineStabilizer_iff (hξ : ξ i = 1) :
    (raiseCosetRep i ξ)⁻¹ * (k.1⁻¹ * lineElement w i) ∈ lineStabilizer w i ↔
      ∃ c : ResField w, ξ = c • (reduceGL k).1.row i := by
  have h_conj : (raiseCosetRep i ξ)⁻¹ * (k.1⁻¹ * lineElement w i) = (lineElement w i)⁻¹ *
      ((liftMatrix (updateRow 1 i ξ)).1 * k.1⁻¹) * lineElement w i := by
    simp [raiseCosetRep, mul_assoc]
  rw [h_conj, conj_lineElement_mem_lineStabilizer_iff, mul_inv_mem_hyperplaneStabilizer,
    reduceGL_liftMatrix_updateRow hξ, show (updateRow 1 i ξ).row i = ξ from updateRow_self]

/-- For `z i = 1` and `k` in `GL_n(𝒪)`, the coset `diag (ϖ, 1, …, 1)⁻¹ k J_line` is that of the
representative `lowerCosetRep i z` exactly when the `i`-th column of `k` modulo `w` is a multiple of
`z`. Here `J_line` is the stabiliser of the line of `e_i` modulo `w`. -/
lemma lowerCosetRep_inv_mul_mem_lineStabilizer_iff (hz : z i = 1) :
    (lowerCosetRep i z)⁻¹ * ((lineElement w i)⁻¹ * k.1) ∈ lineStabilizer w i ↔
      ∃ c : ResField w, (reduceGL k).1.col i = c • z := by
  have h_cancel : (lowerCosetRep i z)⁻¹ * ((lineElement w i)⁻¹ * k.1) =
      (liftMatrix (updateCol 1 i z)).1⁻¹ * k.1 := by simp [lowerCosetRep, mul_assoc]
  rw [h_cancel, inv_mul_mem_lineStabilizer, col_reduceGL_liftMatrix_updateCol hz]

end LineStabilizer

/-! ### The operators -/

section Operators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

/-- The sum in the group algebra of chosen representatives of the cosets in
`J_line diag (ϖ, 1, …, 1) J_line / J_line`. -/
def lineHecke : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)

/-- The sum in the group algebra of chosen representatives of the cosets in
`J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line`. It acts as `T⁻`. -/
def lineHeckeLower : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)⁻¹

variable (n) in
/-- The mean in the group algebra of chosen lifts to `GL_n(𝒪)` of all elements of `GL_n` of the
residue field. -/
def sphericalMeanElement : ℂ[GL n (LocField w)] :=
  (Nat.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ᶠ g : GL n (ResField w), .single (liftMatrix g.1).1 1

variable {w} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL n (LocField w)) W)

/-- The operator `T⁺`, the sum over the cosets in `J_line diag (ϖ, 1, …, 1) J_line / J_line`. -/
def lineRaise : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)

/-- The operator `T⁻`, the sum over the cosets in `J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line`. -/
def lineLower : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)⁻¹

/-- The operator `e_sph`, the action of the mean of chosen lifts to `GL_n(𝒪)` of the elements of
`GL_n` of the residue field. -/
def sphericalMean : Module.End ℂ W := ρ.asAlgebraHom (sphericalMeanElement n w)

/-- The translate `y[z]` of `y` by a chosen element of `GL_n(𝒪)` that takes `e_i` to `z` modulo
`w`. It is used for `z ≠ 0` and `y` fixed by `J_line`; then it depends only on the line of `z`
(`lineTranslate_eq_apply_of_col_eq_smul`). -/
def lineTranslate (y : W) (z : n → ResField w) : W :=
  ρ (Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1.col i) z).1 y

lemma asAlgebraHom_lineHecke : ρ.asAlgebraHom (lineHecke w i) = lineRaise i ρ :=
  asAlgebraHom_doubleCosetSum (isHeckeFunction_indicator_doubleCoset w i (lineElement w i)).1

lemma asAlgebraHom_lineHeckeLower : ρ.asAlgebraHom (lineHeckeLower w i) = lineLower i ρ :=
  asAlgebraHom_doubleCosetSum (isHeckeFunction_indicator_doubleCoset w i (lineElement w i)⁻¹).1

lemma asAlgebraHom_sphericalMeanElement :
  ρ.asAlgebraHom (sphericalMeanElement n w) = sphericalMean ρ := rfl

end Operators

section FixedVectors

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}
  {k : localIntGL n w} {z ξ : n → ResField w}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL n (LocField w)) W}
  {y : W}

lemma lineRaise_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ y ∈ levelSpace ρ (lineStabilizer w i) :=
  (isHeckeFunction_indicator_doubleCoset w i (lineElement w i)).heckeFun_mem hy

lemma lineLower_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineLower i ρ y ∈ levelSpace ρ (lineStabilizer w i) :=
  (isHeckeFunction_indicator_doubleCoset w i (lineElement w i)⁻¹).heckeFun_mem hy

/-- For a vector `y` fixed by the stabiliser `J_line` of the line of `e_i` modulo `w` and `z ≠ 0`,
the vector `y[z] = lineTranslate i ρ y z` is the translate of `y` by any `k` in `GL_n(𝒪)` whose
reduction modulo `w` takes `e_i` to a multiple of `z`. -/
lemma lineTranslate_eq_apply_of_col_eq_smul (hy : y ∈ levelSpace ρ (lineStabilizer w i))
    (hz : z ≠ 0) {c : ResField w} (hk : (reduceGL k).1.col i = c • z) :
    lineTranslate i ρ y z = ρ k.1 y := by
  obtain ⟨g, hg⟩ := exists_col_eq i hz
  obtain ⟨l, rfl⟩ : ∃ l : localIntGL n w, reduceGL l = g := reduceGL_surjective g
  set k₀ : localIntGL n w := Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1.col i) z with
    hk₀
  have h_col : (reduceGL k₀).1.col i = z :=
    Function.invFun_eq (f := fun k : localIntGL n w ↦ (reduceGL k).1.col i) ⟨l, hg⟩
  have h_mem : k₀.1⁻¹ * k.1 ∈ lineStabilizer w i :=
    inv_mul_mem_lineStabilizer.2 ⟨c, by rw [hk, h_col]⟩
  rw [lineTranslate, ← hk₀, apply_eq_of_inv_mul_mem hy h_mem]

/-- For a vector `y` fixed by `J_line` and `z ≠ 0` on the line of `e_i`, the translate
`y[z] = lineTranslate i ρ y z` is `y` itself. -/
lemma lineTranslate_eq_self (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hz : z ≠ 0)
    (h_line : ∀ j ≠ i, z j = 0) : lineTranslate i ρ y z = y := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_single_iff.2 h_line
  have h_col : (reduceGL (1 : localIntGL n w)).1.col i = c⁻¹ • c • Pi.single i 1 := by
    rw [inv_smul_smul₀ (left_ne_zero_of_smul hz), ← mulVec_single_one,
      show reduceGL (1 : localIntGL n w) = 1 from reduceGL.map_one, Units.val_one, one_mulVec]
  rw [lineTranslate_eq_apply_of_col_eq_smul hy hz h_col, Subgroup.coe_one, map_one,
    Module.End.one_apply]

/-- For a vector `y` fixed by the stabiliser `J_line` of the line of `e_i` modulo `w`, a vector
`z ≠ 0` and `k` in `GL_n(𝒪) = localIntGL n w`, the translate of `y[z] = lineTranslate i ρ y z` by
`k` is `y[k z]`, where `k z` is taken modulo `w` by the reduction `reduceGL`. -/
lemma apply_lineTranslate (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hz : z ≠ 0)
    (k : localIntGL n w) :
    ρ k.1 (lineTranslate i ρ y z) = lineTranslate i ρ y ((reduceGL k).1 *ᵥ z) := by
  obtain ⟨g, rfl⟩ := exists_col_eq i hz
  obtain ⟨l, rfl⟩ : ∃ l : localIntGL n w, reduceGL l = g := reduceGL_surjective g
  have h_ne : (reduceGL k).1 *ᵥ (reduceGL l).1.col i ≠ 0 := by
    simpa only [mulVec_zero] using (mulVec_injective_iff_isUnit.2 (reduceGL k).isUnit).ne hz
  have h_col : (reduceGL (k * l)).1.col i =
      (1 : ResField w) • (reduceGL k).1 *ᵥ (reduceGL l).1.col i := by
    rw [one_smul, reduceGL_mul, Units.val_mul, ← mulVec_single_one, ← mulVec_single_one,
      mulVec_mulVec]
  rw [lineTranslate_eq_apply_of_col_eq_smul hy hz (one_smul _ _).symm,
    lineTranslate_eq_apply_of_col_eq_smul hy h_ne h_col, Subgroup.coe_mul,
    map_mul, Module.End.mul_apply]

/-- Let `y` be fixed by `J_line`, let `k` be in `GL_n(𝒪)` and let `S`, `S'` be sets of vectors with
`0 ∉ S` such that `z ∈ S` exactly when `k z ∈ S'` modulo `w`. Then `k` takes the sum of the
translates `y[z] = lineTranslate i ρ y z` over `S` to the sum over `S'`. -/
lemma apply_sum_lineTranslate (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (k : localIntGL n w)
    {S S' : Finset (n → ResField w)} (hS : 0 ∉ S)
    (h_iff : ∀ z : n → ResField w, z ∈ S ↔ (reduceGL k).1 *ᵥ z ∈ S') :
    ρ k.1 (∑ z ∈ S, lineTranslate i ρ y z) = ∑ z ∈ S', lineTranslate i ρ y z := by
  rw [map_sum]
  exact sum_bijective _ (mulVec_injective_iff_isUnit.2 (reduceGL k).isUnit).bijective_of_finite
    h_iff fun z hz ↦ apply_lineTranslate hy (ne_of_mem_of_not_mem hz hS) k

/-- On a vector fixed by `J_line`, the chosen lift of `g` to `GL_n(𝒪)` acts as any other lift
`k`. -/
lemma apply_liftMatrix_eq (hy : y ∈ levelSpace ρ (lineStabilizer w i)) {g : GL n (ResField w)}
    (hk : reduceGL k = g) : ρ (liftMatrix g.1).1 y = ρ k.1 y :=
  apply_eq_of_inv_mul_mem hy <|
    inv_mul_mem_lineStabilizer.2 ⟨1, by rw [reduceGL_liftMatrix_val, hk, one_smul]⟩

/-- The operator `e_sph = sphericalMean ρ` is the mean of the actions of the chosen lifts to
`GL_n(𝒪)` of the elements of `GL_n` of the residue field. -/
lemma sphericalMean_apply [Fintype (GL n (ResField w))] (x : W) : sphericalMean ρ x =
    (Fintype.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ g : GL n (ResField w), ρ (liftMatrix g.1).1 x := by
  simp [sphericalMean, sphericalMeanElement, finsum_eq_sum_of_fintype]

lemma sphericalMean_eq_self (hy_Kw : y ∈ levelSpace ρ (localIntGL n w)) :
    sphericalMean ρ y = y := by
  have : Fintype (GL n (ResField w)) := Fintype.ofFinite _
  simp [sphericalMean_apply, apply_of_mem_levelSpace hy_Kw, ← Nat.cast_smul_eq_nsmul ℂ]

/-- The operator `e_sph = sphericalMean ρ` takes a vector fixed by `J_line` to one fixed by
`GL_n(𝒪) = localIntGL n w`. -/
lemma sphericalMean_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    sphericalMean ρ y ∈ levelSpace ρ (localIntGL n w) := by
  have : Fintype (GL n (ResField w)) := Fintype.ofFinite _
  refine mem_levelSpace.2 fun k ↦ ?_
  have h_term (g : GL n (ResField w)) :
      ρ k.1 (ρ (liftMatrix g.1).1 y) = ρ (liftMatrix (reduceGL k * g).1).1 y := by
    have h_reduce : reduceGL (k * liftMatrix g.1) = reduceGL k * g := by
      rw [reduceGL_mul, reduceGL_liftMatrix_val]
    rw [apply_liftMatrix_eq hy h_reduce, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  -- Left multiplication by the reduction of `k` permutes the terms of the mean.
  rw [sphericalMean_apply, map_smul, map_sum, MonoidHom.one_apply, one_smul,
    Fintype.sum_equiv (Equiv.mulLeft (reduceGL k)) _
      (fun g ↦ ρ (liftMatrix g.1).1 y) h_term]

/-- A vector fixed by `J_line` and its translates by `GL_n(𝒪)` have the same image under
`e_sph = sphericalMean ρ`. -/
lemma sphericalMean_apply_translate (hy : y ∈ levelSpace ρ (lineStabilizer w i))
    (k : localIntGL n w) : sphericalMean ρ (ρ k.1 y) = sphericalMean ρ y := by
  have : Fintype (GL n (ResField w)) := Fintype.ofFinite _
  have h_term (g : GL n (ResField w)) :
      ρ (liftMatrix g.1).1 (ρ k.1 y) = ρ (liftMatrix (g * reduceGL k).1).1 y := by
    have h_reduce : reduceGL (liftMatrix g.1 * k) = g * reduceGL k := by
      rw [reduceGL_mul, reduceGL_liftMatrix_val]
    rw [apply_liftMatrix_eq hy h_reduce, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  -- Right multiplication by the reduction of `k` permutes the terms of the mean.
  rw [sphericalMean_apply, sphericalMean_apply,
    Fintype.sum_equiv (Equiv.mulRight (reduceGL k)) _
      (fun g ↦ ρ (liftMatrix g.1).1 y) h_term]

/-- Let `y` be fixed by the stabiliser `J_line` of the line of `e_i` modulo `w`. Then
`T⁺ y = lineRaise i ρ y` is the sum of its translates by the coset representatives
`raiseCosetRep i ξ` of `J_line diag (ϖ, 1, …, 1) J_line`, over the forms `ξ` with `ξ e_i = 1`, that
is, over the hyperplanes modulo `w` that do not contain `e_i`. -/
lemma lineRaise_eq_sum [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ y = ∑ ξ : n → ResField w with ξ i = 1, ρ (raiseCosetRep i ξ) y := by
  -- The representatives give distinct cosets, and these cover the double coset.
  have h_inj (ξ η : n → ResField w) (hξ : ξ i = 1) (hη : η i = 1)
      (h_mem : (raiseCosetRep i ξ)⁻¹ * raiseCosetRep i η ∈ lineStabilizer w i) : ξ = η := by
    obtain ⟨c, hc⟩ := (raiseCosetRep_inv_mul_mem_lineStabilizer_iff
      (k := liftMatrix (updateRow 1 i η)) hξ).1 h_mem
    have h_row : (updateRow 1 i η).row i = η := updateRow_self
    rw [reduceGL_liftMatrix_updateRow hη, h_row] at hc
    exact (eq_of_eq_smul_of_apply_eq_one hη hξ hc).symm
  have h_cover (j : GL n (LocField w)) (hj : j ∈ lineStabilizer w i) : ∃ ξ : n → ResField w,
      ξ i = 1 ∧ (raiseCosetRep i ξ)⁻¹ * (j * lineElement w i) ∈ lineStabilizer w i := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : localIntGL n w, k.1 ∈ lineStabilizer w i ∧ j = k.1⁻¹ :=
      ⟨⟨j⁻¹, lineStabilizer_le_localIntGL w i (inv_mem hj)⟩, inv_mem hj, (inv_inv j).symm⟩
    have h_corner : (reduceGL k).1 i i ≠ 0 :=
      diag_ne_zero_of_col (mem_parabolic_ne.1 (coe_mem_lineStabilizer.1 hk))
    -- The hyperplane is given by the `i`-th row of `k`, scaled to take the value `1` at `e_i`.
    let ξ : n → ResField w := ((reduceGL k).1 i i)⁻¹ • (reduceGL k).1.row i
    have hξ : ξ i = 1 := by simp [ξ, h_corner]
    exact ⟨ξ, hξ, (raiseCosetRep_inv_mul_mem_lineStabilizer_iff hξ).2 ⟨_, rfl⟩⟩
  exact heckeCoset_eq_sum hy (fun ξ hξ ↦ raiseCosetRep_mem_doubleCoset (mem_filter.1 hξ).2)
    (by simpa using fun ξ hξ η ↦ h_inj ξ η hξ) (by simpa using h_cover)

/-- Let `y` be fixed by the stabiliser `J_line` of the line of `e_i` modulo `w`. Then
`T⁻ y = lineLower i ρ y` is the sum of its translates by the coset representatives
`lowerCosetRep i z` of `J_line diag (ϖ, 1, …, 1)⁻¹ J_line`, over the vectors `z` with `z i = 1`,
that is, over the lines modulo `w` outside the hyperplane `z i = 0`. -/
lemma lineLower_eq_sum [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineLower i ρ y = ∑ z : n → ResField w with z i = 1, ρ (lowerCosetRep i z) y := by
  -- The representatives give distinct cosets, and these cover the double coset.
  have h_inj (z z' : n → ResField w) (hz : z i = 1) (hz' : z' i = 1)
      (h_mem : (lowerCosetRep i z)⁻¹ * lowerCosetRep i z' ∈ lineStabilizer w i) : z = z' := by
    obtain ⟨c, hc⟩ := (lowerCosetRep_inv_mul_mem_lineStabilizer_iff
      (k := liftMatrix (updateCol 1 i z')) hz).1 h_mem
    rw [col_reduceGL_liftMatrix_updateCol hz'] at hc
    exact eq_of_eq_smul_of_apply_eq_one hz hz' hc
  have h_cover (j : GL n (LocField w)) (hj : j ∈ lineStabilizer w i) : ∃ z : n → ResField w,
      z i = 1 ∧ (lowerCosetRep i z)⁻¹ * (j * (lineElement w i)⁻¹) ∈ lineStabilizer w i := by
    have h_conj : lineElement w i * j * (lineElement w i)⁻¹ ∈ hyperplaneStabilizer w i := by
      simpa [← conj_lineElement_mem_lineStabilizer_iff, mul_assoc] using hj
    obtain ⟨k, hk, h_eq⟩ : ∃ k : localIntGL n w, k.1 ∈ hyperplaneStabilizer w i ∧
        j * (lineElement w i)⁻¹ = (lineElement w i)⁻¹ * k.1 :=
      ⟨⟨_, (mem_hyperplaneStabilizer.1 h_conj).1⟩, h_conj, by simp [mul_assoc]⟩
    have h_corner : (reduceGL k).1 i i ≠ 0 :=
      diag_ne_zero_of_row (mem_parabolic_eq.1 (coe_mem_hyperplaneStabilizer.1 hk))
    -- The line is spanned by the `i`-th column of `k`, scaled to have the entry `1` at `i`.
    let z : n → ResField w := ((reduceGL k).1 i i)⁻¹ • (reduceGL k).1.col i
    have hz : z i = 1 := by simp [z, h_corner]
    rw [h_eq]
    exact ⟨z, hz, (lowerCosetRep_inv_mul_mem_lineStabilizer_iff hz).2
      ⟨(reduceGL k).1 i i, (smul_inv_smul₀ h_corner _).symm⟩⟩
  exact heckeCoset_eq_sum hy (fun z hz ↦ lowerCosetRep_mem_doubleCoset (mem_filter.1 hz).2)
    (by simpa using fun z hz z' ↦ h_inj z z' hz) (by simpa using h_cover)

/-- For `y` fixed by `J_line` and a form `ξ` with `ξ e_i = 1`, the representative
`raiseCosetRep i ξ` of the coset of `T⁺` that corresponds to the hyperplane `ξ = 0` takes
`T⁻ y = lineLower i ρ y` to the sum of the translates `y[z] = lineTranslate i ρ y z` over the
vectors `z` with `ξ z = 1`, that is, over the lines outside the hyperplane `ξ = 0`. -/
lemma raiseCosetRep_apply_lineLower [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) (hξ : ξ i = 1) :
    ρ (raiseCosetRep i ξ) (lineLower i ρ y) =
      ∑ z : n → ResField w with ξ ⬝ᵥ z = 1, lineTranslate i ρ y z := by
  set b : localIntGL n w := liftMatrix (updateRow 1 i ξ) with hb
  have h_lower : ρ (lineElement w i) (lineLower i ρ y) =
      ∑ z : n → ResField w with z i = 1, lineTranslate i ρ y z := by
    rw [lineLower_eq_sum hy, map_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    have hz_one : z i = 1 := (mem_filter.1 hz).2
    have h_col : (reduceGL (liftMatrix (updateCol 1 i z))).1.col i = (1 : ResField w) • z := by
      rw [col_reduceGL_liftMatrix_updateCol hz_one, one_smul]
    have hz_ne : z ≠ 0 := Function.ne_iff.2 ⟨i, hz_one.trans_ne one_ne_zero⟩
    rw [lineTranslate_eq_apply_of_col_eq_smul hy hz_ne h_col, lowerCosetRep, ← Module.End.mul_apply,
      ← map_mul,
      mul_inv_cancel_left]
  have h_move : ρ b.1 (∑ z : n → ResField w with ξ ⬝ᵥ z = 1, lineTranslate i ρ y z) =
      ∑ z : n → ResField w with z i = 1, lineTranslate i ρ y z := by
    refine apply_sum_lineTranslate hy b (by simp) fun z ↦ ?_
    rw [mem_filter_univ, mem_filter_univ, hb, reduceGL_liftMatrix_updateRow hξ, updateRow_mulVec,
      Function.update_self]
  calc ρ (raiseCosetRep i ξ) (lineLower i ρ y)
    _ = ρ b.1⁻¹ (ρ (lineElement w i) (lineLower i ρ y)) := by
      rw [raiseCosetRep, ← hb, map_mul, Module.End.mul_apply]
    _ = ρ b.1⁻¹ (ρ b.1 (∑ z : n → ResField w with ξ ⬝ᵥ z = 1, lineTranslate i ρ y z)) := by
      rw [h_lower, h_move]
    _ = ∑ z : n → ResField w with ξ ⬝ᵥ z = 1, lineTranslate i ρ y z := ρ.inv_self_apply b.1 _

/-- For `y` fixed by `J_line`, the sum of the translates `y[z] = lineTranslate i ρ y z` over all
`z ≠ 0`, in which each line occurs `q - 1` times, is `(q ^ n - 1) e_sph y`. Here `q` is the order
of the residue field, the exponent `n` stands for the number of indices and `e_sph` is
`sphericalMean ρ`. -/
lemma sum_lineTranslate [Fintype (ResField w)] [DecidableEq (ResField w)]
    (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    ∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z =
      ((w.q : ℂ) ^ Fintype.card n - 1) • sphericalMean ρ y := by
  -- The sum is fixed by `GL_n(𝒪)`, so it equals its mean, and each term has the mean of `y`.
  have h_fixed :
      ∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z ∈ levelSpace ρ (localIntGL n w) := by
    refine mem_levelSpace.2 fun k ↦ ?_
    rw [MonoidHom.one_apply, one_smul]
    refine apply_sum_lineTranslate hy k (by simp) fun z ↦ ?_
    have h_inj : Function.Injective (reduceGL k).1.mulVec :=
      mulVec_injective_iff_isUnit.2 (reduceGL k).isUnit
    simpa only [mem_filter_univ, mulVec_zero] using (h_inj.ne_iff (x := z) (y := 0)).symm
  have h_term (z : n → ResField w) :
      sphericalMean ρ (lineTranslate i ρ y z) = sphericalMean ρ y :=
    sphericalMean_apply_translate hy _
  have h_card : (#{z : n → ResField w | z ≠ 0} : ℂ) = (w.q : ℂ) ^ Fintype.card n - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Nat.cast_pred Fintype.card_pos,
      Fintype.card_fun, ← Nat.card_eq_fintype_card, card_ResField, Nat.cast_pow]
  calc ∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z
    _ = sphericalMean ρ (∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z) :=
      (sphericalMean_eq_self h_fixed).symm
    _ = _ := by simp only [map_sum, h_term, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, h_card]
/-- Let `ρ` be a complex representation of `GL_n(E_w)` at a finite place `w` of the number field
`E`, and let `y` be a vector fixed by the stabiliser `J_line` in `GL_n(𝒪_w)` of the line of `e_i`
modulo `w`. Then `T⁺ T⁻ y = q ^ (n - 2) (y + (q ^ n - 1) e_sph y)`. Here `T⁺ = lineRaise i ρ` and
`T⁻ = lineLower i ρ` are the sums over the cosets in `J_line diag (ϖ, 1, …, 1) J_line / J_line` and
in `J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line`, `e_sph = sphericalMean ρ` is the action of the mean
of chosen lifts to `GL_n(𝒪_w)` of all elements of `GL_n` of the residue field, `q` is the order of
the residue field, and the exponent `n` stands for the number of indices. -/
theorem lineRaise_lineLower (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    lineRaise i ρ (lineLower i ρ y) = (w.q : ℂ) ^ (Fintype.card n - 2 : ℤ) •
      (y + ((w.q : ℂ) ^ Fintype.card n - 1) • sphericalMean ρ y) := by
  classical
  -- The line of `z` is reached once for each hyperplane that contains neither `e_i` nor `z`.
  have : Fintype (ResField w) := Fintype.ofFinite _
  calc lineRaise i ρ (lineLower i ρ y)
    _ = ∑ ξ : n → ResField w with ξ i = 1, ∑ z : n → ResField w with ξ ⬝ᵥ z = 1,
        lineTranslate i ρ y z := by
      rw [lineRaise_eq_sum (lineLower_mem hy)]
      exact sum_congr rfl fun ξ hξ ↦ raiseCosetRep_apply_lineLower hy (mem_filter.1 hξ).2
    _ = (w.q : ℂ) ^ (Fintype.card n - 2 : ℤ) •
        (y + ∑ z : n → ResField w with z ≠ 0, lineTranslate i ρ y z) := by
      rw [sum_sum_dotProduct_eq_one_eq_smul fun _ ↦ lineTranslate_eq_self hy,
        ← Nat.card_eq_fintype_card, card_ResField]
    _ = _ := by rw [sum_lineTranslate hy]

end FixedVectors

section LineOperators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}

/-- Let `W` carry a unitary representation of `GL_n` of the local field at `w`. On the vectors fixed
by the stabiliser `J_line` of the line of `e_i` modulo `w`, the operator `T⁻ = lineLower i ρ` of the
double coset of `diag (ϖ, 1, …, 1)⁻¹` is the adjoint of the operator `T⁺ = lineRaise i ρ` of the
double coset of `diag (ϖ, 1, …, 1)`. -/
theorem inner_lineRaise {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ρ : Representation ℂ (GL n (LocField w)) W}
    (hρ : ∀ (g : GL n (LocField w)) (x y : W), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {x y : W}
    (hx : x ∈ levelSpace ρ (lineStabilizer w i)) (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    ⟪lineRaise i ρ x, y⟫_ℂ = ⟪x, lineLower i ρ y⟫_ℂ := by
  classical
  -- The two double cosets are mutually inverse and have the same number of cosets.
  have : Fintype (ResField w) := Fintype.ofFinite _
  have h_inv : ⟪ρ (lineElement w i) x, y⟫_ℂ = ⟪x, ρ (lineElement w i)⁻¹ y⟫_ℂ := by
    rw [← hρ (lineElement w i) x, ρ.self_inv_apply]
  have h_raise : ⟪lineRaise i ρ x, y⟫_ℂ =
      #{ξ : n → ResField w | ξ i = 1} • ⟪ρ (lineElement w i) x, y⟫_ℂ := by
    rw [lineRaise_eq_sum hx, inner_sum_of_mem_doubleCoset hρ hx hy
      fun ξ hξ ↦ raiseCosetRep_mem_doubleCoset (mem_filter.1 hξ).2]
  have h_lower : ⟪lineLower i ρ y, x⟫_ℂ =
      #{z : n → ResField w | z i = 1} • ⟪ρ (lineElement w i)⁻¹ y, x⟫_ℂ := by
    rw [lineLower_eq_sum hy, inner_sum_of_mem_doubleCoset hρ hy hx
      fun z hz ↦ lowerCosetRep_mem_doubleCoset (mem_filter.1 hz).2]
  rw [h_raise, h_inv, ← inner_conj_symm x (lineLower i ρ y), h_lower, map_nsmul, inner_conj_symm]

/-! ### The support of the powers of `lineHecke` -/

variable {g h : GL n (LocField w)}

/-- The matrix `g` is integral and keeps the line of `e_i` modulo `w`, with an invertible action on
the quotient by that line. -/
structure KeepsLineMod (i : n) (g : GL n (LocField w)) : Prop where
  /-- The entries are integral. -/
  v_le_one : ∀ a b : n, v (g a b) ≤ 1
  /-- The reduction has the block shape `(∗ ∗; 0 g')` with `g'` invertible. -/
  keepsLine : KeepsLine i (g.1.map residueOrZero)

lemma KeepsLineMod.mul (hg : KeepsLineMod i g) (hh : KeepsLineMod i h) :
    KeepsLineMod i (g * h) where
  v_le_one a b := (v_matrix_mul_le hg.v_le_one hh.v_le_one a b).trans_eq (one_mul 1)
  keepsLine := by
    rw [Units.val_mul, map_residueOrZero_mul hg.v_le_one hh.v_le_one]
    exact hg.keepsLine.mul hh.keepsLine

/-- If two matrices are integral and keep the line of `e_i` modulo `w`, with invertible actions on
the quotient, then the `(i, i)` entry of their product reduces to the product of the reduced
`(i, i)` entries. -/
lemma KeepsLineMod.residue_mul_apply_self (hg : KeepsLineMod i g) (hh : KeepsLineMod i h) :
    residueOrZero ((g * h) i i) = residueOrZero (g i i) * residueOrZero (h i i) :=
  calc residueOrZero ((g * h) i i)
    _ = (g.1.map residueOrZero * h.1.map residueOrZero) i i :=
      congrFun₂ (map_residueOrZero_mul hg.v_le_one hh.v_le_one) i i
    _ = residueOrZero (g i i) * residueOrZero (h i i) := hh.keepsLine.mul_apply_self

/-- An element of the stabiliser of the line of `e_i` modulo `w` is integral and keeps this line,
with an invertible action on the quotient. -/
lemma keepsLineMod_of_mem (hg : g ∈ lineStabilizer w i) : KeepsLineMod i g where
  v_le_one := v_le_one_of_mem_localIntGL (lineStabilizer_le_localIntGL w i hg)
  keepsLine := by
    rw [← coe_reduceGL ⟨g, lineStabilizer_le_localIntGL w i hg⟩]
    exact keepsLine_of_mem_parabolic (coe_mem_lineStabilizer.1 hg)

/-- The matrix `diag (ϖ, 1, …, 1)`, with the uniformiser at the index `i`, is integral and keeps the
line of `e_i` modulo `w`, with an invertible action on the quotient. -/
lemma keepsLineMod_lineElement : KeepsLineMod i (lineElement w i) where
  v_le_one a b := by
    rw [coe_lineElement, diagonal_apply]
    split_ifs
    · exact v_uniformizer_lt_one.le
    all_goals simp
  keepsLine := by
    have h_zero : residueOrZero (0 : LocField w) = 0 := (residueOrZero_coe 0).trans (map_zero _)
    have h_one : residueOrZero (1 : LocField w) = 1 := (residueOrZero_coe 1).trans (map_one _)
    rw [coe_lineElement, diagonal_map h_zero]
    refine ⟨fun j hj ↦ diagonal_apply_ne _ hj, ?_⟩
    have h_block : (diagonal fun j : n ↦ residueOrZero (if j = i then (uniformizer w).1 else 1)
        ).toSquareBlockProp (· ≠ i) = 1 := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp [toSquareBlockProp_def, diagonal_apply, Matrix.one_apply, ha, h_one]
    simp [h_block]

/-- An element `g` of the double coset of `diag (ϖ, 1, …, 1)` by the stabiliser of the line of
`e_i` is integral, and modulo `w` it has the shape `(0 ∗; 0 g')` with `g'` invertible. -/
lemma keepsLineMod_of_mem_doubleCoset
    (hg : g ∈ doubleCoset (lineElement w i) (lineStabilizer w i) (lineStabilizer w i)) :
    KeepsLineMod i g ∧ residueOrZero (g i i) = 0 := by
  obtain ⟨j, hj, j', hj', rfl⟩ := mem_doubleCoset.1 hg
  have h_left : KeepsLineMod i (j * lineElement w i) :=
    (keepsLineMod_of_mem hj).mul keepsLineMod_lineElement
  have h_corner : residueOrZero (lineElement w i i i) = 0 := by
    simp [coe_lineElement, residueOrZero_eq_zero]
  refine ⟨h_left.mul (keepsLineMod_of_mem hj'), ?_⟩
  rw [h_left.residue_mul_apply_self (keepsLineMod_of_mem hj'),
    (keepsLineMod_of_mem hj).residue_mul_apply_self keepsLineMod_lineElement, h_corner, mul_zero,
    zero_mul]

lemma spanOn_mono {G : Type} [Group G] {D D' : Set G} (h_sub : D ⊆ D') :
    spanOn ℂ D ≤ spanOn ℂ D' :=
  Submodule.span_mono (Set.image_mono h_sub)

variable (w i) in
/-- For `m > 0`, the `m`-th power of the element `lineHecke w i` of the group algebra, which acts as
`T⁺`, is supported on the matrices `g` such that every element of `g J_line` is integral, with `0` a
simple root of its characteristic polynomial modulo `w`. Here `J_line` is the stabiliser of the line
of `e_i` modulo `w`. -/
theorem lineHecke_pow_mem_spanOn {m : ℕ} (hm : 0 < m) : lineHecke w i ^ m ∈
    spanOn ℂ {g : GL n (LocField w) | ∀ k ∈ lineStabilizer w i, HasSimpleZero (g * k)} := by
  -- The shape `(0 ∗; 0 g')` modulo `w` is kept by products and by right translation by `J_line`.
  let D : Set (GL n (LocField w)) := {g | KeepsLineMod i g ∧ residueOrZero (g i i) = 0}
  have h_mem : lineHecke w i ∈ spanOn ℂ D :=
    spanOn_mono (fun _ ↦ keepsLineMod_of_mem_doubleCoset)
      (doubleCosetSum_mem_spanOn (isHeckeFunction_indicator_doubleCoset w i _).1)
  have h_mul : ∀ g ∈ D, ∀ h : GL n (LocField w), KeepsLineMod i h → g * h ∈ D :=
    fun g ⟨hg, hg_zero⟩ h hh ↦
      ⟨hg.mul hh, by rw [hg.residue_mul_apply_self hh, hg_zero, zero_mul]⟩
  have h_pow : lineHecke w i ^ m ∈ spanOn ℂ D := by
    induction hm with
    | refl => rwa [pow_one]
    | step _ ih =>
      rw [pow_succ]
      exact spanOn.mul ih h_mem fun g hg h ⟨hh_keeps, _⟩ ↦ h_mul g hg h hh_keeps
  refine spanOn_mono ?_ h_pow
  intro g hg k hk
  obtain ⟨h_keeps, h_zero⟩ : g * k ∈ D := h_mul g hg k (keepsLineMod_of_mem hk)
  exact ⟨h_keeps.v_le_one, h_keeps.keepsLine.rootMultiplicity_charpoly h_zero⟩

end LineOperators
end New

end

end GrhPort7

-- Lib.Adelic.TraceFormula.OffPlace
section GrhPort8

/-!
# Test functions with a deeper level at an auxiliary place

Let `v` be a split place at which the level `K` is maximal, and let `K'` be the part of `K` whose
component at `v` lies in a subgroup `J` of `GL_n(E_v)`. For a group algebra element `a` that is
integral at `v`, removing the components at `v` and its conjugate gives an element whose function
of level `K'` is the function of `a` of level `K`, cut off to the points with component at `v` in
`J`. So it is cuspidal at a place `w` other than `v` and its conjugate if the function of `a` is.
The function of a product with a factor at `v` in a set `S` is supported at `v` in `S J`.

Notions from other files:

* `Gf E n` is the finite adelic unitary group, and `g.atPlace v` is the component of `g` at `v`.
* For a split place `v` (one that differs from its conjugate), `ofSplitPlace hv k` is the element
  with component `k` at `v`, the inverse conjugate transpose of `k` at the conjugate of `v`, and `1`
  at all other places.
* `spanOn ℂ S` is the space of the group algebra elements that are combinations of the elements
  of the set `S`.
* `convIndicator` sends a group algebra element `a` to the test function `a ⋆ 1_K` of level `K`.
* `maxCompactAt n v` is the group of integral elements supported at `v` and its conjugate, and
  `localIntGL n v` is `GL_n(O_v)`.

## Relation to the literature

Known result: Test functions with a deeper level at an auxiliary split place, by removing the
components there. It serves `Lib.Adelic.TraceFormula.CuspidalComparison`.
-/

open NumberField MonoidAlgebra

namespace New

open Variety

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {v w : FinPlace E}

/-- The homomorphism that removes from an element its components at the split place `v` and at
the conjugate of `v`. -/
noncomputable def offPlace (hv : v.IsSplit) : Gf E n →* Gf E n :=
  MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hv (g.atPlace v))⁻¹) fun g h ↦ by
    have h_comm : Commute (ofSplitPlace hv (g.atPlace v)) (h * (ofSplitPlace hv (h.atPlace v))⁻¹) :=
      Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hv _) (by simp)
    simp only [map_mul, mul_inv_rev, mul_assoc, h_comm.inv_left.eq]

/-- Removing the components of `g` at `v` and its conjugate is dividing `g` by the element
`ofSplitPlace hv (g.atPlace v)`, which has these components and is `1` at all other places. -/
lemma offPlace_apply (hv : v.IsSplit) (g : Gf E n) :
    offPlace hv g = g * (ofSplitPlace hv (g.atPlace v))⁻¹ := rfl

@[simp] lemma atPlace_offPlace (hv : v.IsSplit) (g : Gf E n) : (offPlace hv g).atPlace v = 1 := by
  simp [offPlace_apply]

variable {K : Subgroup (Gf E n)} {J : Subgroup (GL n (LocField v))}

open scoped Classical in
/-- Let `v` be a split place, let `K` be a compact open subgroup of the adelic unitary group
`Gf E n` that contains the maximal compact group at `v`, let `J` be a subgroup of `GL_n(E_v)`
such that `K ⊓ J.comap (Gf.atPlace v)` is compact open, and let `a` be a combination (`spanOn`)
of elements with component at `v` in `localIntGL n v = GL_n(O_v)`. Removing (`offPlace`)
the components of `a` at `v` and its conjugate and deepening the level to
`K ⊓ J.comap (Gf.atPlace v)` gives the function of `a` of level `K`, cut off outside the points
with component at `v` in `J`. Here `convIndicator` sends a group algebra element to its
convolution with the characteristic function of the level. -/
lemma convIndicator_mapDomain_offPlace {hK_open : IsOpen (K : Set (Gf E n))}
    {hK_compact : IsCompact (K : Set (Gf E n))}
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    (hv : v.IsSplit) (hK_max : maxCompactAt n v ≤ K) {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {x : Gf E n | x.atPlace v ∈ localIntGL n v}) (g : Gf E n) :
    (convIndicator hK'_open hK'_compact (mapDomain (offPlace hv) a)).1 g =
      if g.atPlace v ∈ J then (convIndicator hK_open hK_compact a).1 g else 0 := by
  -- By linearity we may take `a` to be a single element `x` that is integral at `v`. Its part at
  -- `v` then lies in `K`, so removing that part changes only the condition at `v`.
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ : ∃ x : Gf E n, x.atPlace v ∈ localIntGL n v ∧ of ℂ (Gf E n) x = a := ha
    have h_mem : ofSplitPlace hv (x.atPlace v) ∈ K :=
      hK_max ⟨(ofSplitPlace_mem_stdLevel hv _).2 hx, ofSplitPlace_mem_supportedOn hv _⟩
    have h_coset : (offPlace hv x)⁻¹ * g ∈ K ⊓ J.comap (Gf.atPlace v) ↔
        g.atPlace v ∈ J ∧ x⁻¹ * g ∈ K := by
      simp [offPlace_apply, mul_assoc, K.mul_mem_cancel_left h_mem, and_comm]
    simp [convIndicator_single, h_coset, ← ite_and]
  | zero => simp
  | add a b _ _ ha hb => simp [mapDomain_add, ha, hb, ite_add_zero]
  | smul c a _ ha => simp [mapDomain_smul, ha]

/-- Let `v` be a split place, let `K` be a compact open subgroup of the adelic unitary group
`Gf E n` that contains the maximal compact group at `v`, let `J` be a subgroup of `GL_n(E_v)`,
let `a` be a combination (`spanOn`) of elements that are integral at `v` (component in
`localIntGL n v`), and let `w` be a split place other than `v` and its conjugate. If the function
`a ⋆ 1_K` (`convIndicator`) is cuspidal at `w` (its sums of translates over the cosets of each
unipotent radical at `w` vanish), then so is the function of level `K ⊓ J.comap (Gf.atPlace v)`
of `a` with the components at `v` and its conjugate removed (`offPlace`). -/
lemma IsCuspidalAt.convIndicator_offPlace {hK_open : IsOpen (K : Set (Gf E n))}
    {hK_compact : IsCompact (K : Set (Gf E n))}
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hw : w.IsSplit} (hv : v.IsSplit) (h_ne : v ≠ w) (h_star_ne : star v ≠ w)
    (hK_max : maxCompactAt n v ≤ K) {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {x : Gf E n | x.atPlace v ∈ localIntGL n v})
    (h_cusp : IsCuspidalAt hw (convIndicator hK_open hK_compact a)) :
    IsCuspidalAt hw (convIndicator hK'_open hK'_compact (mapDomain (offPlace hv) a)) := by
  classical
  intro T hT_empty hT_univ t lift h_lift g
  -- A translation at `w` does not change the component at `v`.
  have h_place (k : GL n (LocField w)) : (g * ofSplitPlace hw k).atPlace v = g.atPlace v := by
    rw [map_mul, atPlace_ofSplitPlace_of_ne hw k h_ne h_star_ne, mul_one]
  simp only [convIndicator_mapDomain_offPlace (hK_open := hK_open) (hK_compact := hK_compact)
    hv hK_max ha, h_place]
  split_ifs
  exacts [h_cusp T hT_empty hT_univ t lift h_lift g, finsum_zero]

/-- Let `u` be a combination (`spanOn`) of elements of a set `S` of `GL_n(E_v)`, let `J` be a
subgroup of `GL_n(E_v)`, and let `b` be any element of the group algebra of the adelic unitary
group `Gf E n`. Form the product of `u`, placed at `v` by `ofSplitPlace`, with `b` after removing
(`offPlace`) its components at `v` and its conjugate, and take the function (`convIndicator`) of
level `K ⊓ J.comap (Gf.atPlace v)` of this product. Where it is not zero, the component at `v`
lies in `S J`. -/
lemma exists_atPlace_eq_of_convIndicator_ne_zero
    {hK'_open : IsOpen (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    {hK'_compact : IsCompact (↑(K ⊓ J.comap (Gf.atPlace v)) : Set (Gf E n))}
    (hv : v.IsSplit) {S : Set (GL n (LocField v))}
    {u : ℂ[GL n (LocField v)]} (hu : u ∈ spanOn ℂ S) (b : ℂ[Gf E n]) {g : Gf E n}
    (hg : (convIndicator hK'_open hK'_compact
      (mapDomain (ofSplitPlace hv) u * mapDomain (offPlace hv) b)).1 g ≠ 0) :
    ∃ x ∈ S, ∃ k ∈ J, g.atPlace v = x * k := by
  contrapose! hg
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    have h_notMem : x⁻¹ * g.atPlace v ∉ J := fun h_mem ↦
      hg x hx _ h_mem (mul_inv_cancel_left x _).symm
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' => simp_all [mapDomain_add, mul_add]
    | single y c =>
      have h_coset : (ofSplitPlace hv x * offPlace hv y)⁻¹ * g ∉ K ⊓ J.comap (Gf.atPlace v) := by
        simp [mul_assoc, h_notMem]
      -- `mul_inv_rev` would rewrite the element in the goal that `h_coset` is about.
      simp [convIndicator_single, h_coset, -mul_inv_rev]
  | zero => simp
  | add u u' _ _ hu hu' => simp [mapDomain_add, add_mul, hu, hu']
  | smul c u _ hu => simp [mapDomain_smul, hu]

end New

end GrhPort8
