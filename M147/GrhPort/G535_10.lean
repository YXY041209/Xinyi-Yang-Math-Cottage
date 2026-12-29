module

public import GrhPort.G430_11
public import GrhPort.G526_9
public import Lib.Adelic.Reduction.FirstMinimumShortBases
public import Lib.Adelic.AutomorphicForms.RealConvolution
public import Lib.Adelic.AutomorphicForms.Cuspidality
public import Lib.DiscreteSeries.Haar.CayleyChart
public import Lib.General.LinearAlgebra.Eigenvalues
public import Lib.Adelic.TraceFormula.ChangingSigns
public import Lib.Weil.Periods.Grading
public import GrhPort.G332_7
public import Lib.DiscreteSeries.Rigidity.KernelFixes

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.Adelic.TraceFormula.LevelCut
section GrhPort0

/-!
# Passage to the stabiliser of a line at an auxiliary place

Let `w` be a split place at which the level `K` is maximal, and let `K'` be the level that is the
stabiliser `J` of a line at `w` and agrees with `K` elsewhere. On the vectors of level `K'` of a
representation, an operator `A` that comes from the places off `w` commutes with the operators `T⁺`,
`T⁻` of `J`, and the mean `e` over `GL_n(𝒪_w)` projects onto the vectors of level `K`. If the
representation is unitary and the vectors of level `K'` form a finite-dimensional space, then the
traces of the `A ^ l * T⁺ ^ m`, `l, m ≥ 1`, at level `K'` determine the trace of `A` at level `K`
(`trace_eq_of_trace_cutLevel_eq`).

Notions from other files:
* `levelSpace ρ K`: the vectors of the representation `ρ` that are fixed by `K`; `levelAlgebra ρ K`:
  the elements of the group algebra that map this space to itself.
* `Gf E n`: the group of finite-adelic unitary elements, whose component at `w` is `g.atPlace w` in
  `GL n (LocField w)`; `localIntGL n w`: the group `GL_n(𝒪_w)`; `stdLevel E n`: the finite-adelic
  unitary elements that are integral at every place; `maxCompactAt n w`: those elements of
  `stdLevel E n` that are trivial away from `w` and its conjugate.
* `ofSplitPlace hw x`: the finite-adelic unitary element with component `x` at the split place `w`;
  `offPlace hw g`: the part of `g` away from `w` and its conjugate.
* `lineStabilizer w i`: the stabiliser in `GL_n(𝒪_w)` of the `i`-th coordinate line modulo `w`;
  `lineHecke w i` and `lineHeckeLower w i` act as its Hecke operators `T⁺` and `T⁻`.
* `LineRelation d c A T⁺ T⁻ e`: `T⁻` is adjoint to `T⁺`, `T⁺ T⁻ = d (1 + c e)`, `e` is idempotent,
  `A` commutes with `T⁺` and `T⁻`, and `d, c > 0`.
-/

noncomputable section

namespace New

open NumberField Module LinearMap MonoidAlgebra InnerProductSpace

open Variety (spanOn)

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

/-- The part of `K` whose component at `w` lies in `J`. -/
abbrev cutLevel (K : Subgroup (Gf E n)) (w : FinPlace E) (J : Subgroup (GL n (LocField w))) :
    Subgroup (Gf E n) := K ⊓ J.comap (Gf.atPlace w)

/-- The cut of a level by the stabiliser of a line at `w` is again a level: it is open and lies in
`stdLevel E n`, the subgroup of elements that are integral at every place. -/
instance isLevel_cutLevel_lineStabilizer (K : Subgroup (Gf E n)) [IsLevel K] (w : FinPlace E)
    (i : n) : IsLevel (cutLevel K w (lineStabilizer w i)) where
  le := inf_le_left.trans IsLevel.le
  isOpen := IsLevel.isOpen.inter ((isOpen_lineStabilizer w i).preimage (Gf.continuous_atPlace w))

/-- The part of `g` off the split place `w` commutes with every element supported at `w`. -/
lemma commute_offPlace_ofSplitPlace (hw : w.IsSplit) (g : Gf E n) (x : GL n (LocField w)) :
    Commute (offPlace hw g) (ofSplitPlace hw x) := by
  refine (Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hw x) ?_).symm
  simp [Gf.mem_trivialOn, atPlace_offPlace]

/-- If `K` contains the maximal compact subgroup at the split place `w`, it contains the image of
`GL_n(𝒪_w)` under `ofSplitPlace`. -/
lemma ofSplitPlace_mem_of_maxCompactAt_le (hw : w.IsSplit) {K : Subgroup (Gf E n)}
    (hK : maxCompactAt n w ≤ K) {x : GL n (LocField w)} (hx : x ∈ localIntGL n w) :
      ofSplitPlace hw x ∈ K :=
  hK ⟨(ofSplitPlace_mem_stdLevel hw x).2 hx, ofSplitPlace_mem_supportedOn hw x⟩

section Algebraic

variable (hw : w.IsSplit) {K : Subgroup (Gf E n)} {J : Subgroup (GL n (LocField w))}
  {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gf E n) M) [IsLevel K]

/-- The action of an element through its part off `w`. -/
abbrev offRep : Representation ℂ (Gf E n) M := ρ.comp (offPlace hw)

/-- The action of the group at `w`. -/
abbrev localRep : Representation ℂ (GL n (LocField w)) M := ρ.comp (ofSplitPlace hw)

/-- An element acts as its component at `w` followed by its part off `w`. -/
lemma apply_eq_offRep_localRep (g : Gf E n) (y : M) :
    ρ g y = offRep hw ρ g (localRep hw ρ (g.atPlace w) y) := by
  simp [← End.mul_apply, ← map_mul, offPlace_apply]

/-- The action of an element off `w` commutes with the action of the group algebra at `w`. -/
lemma commute_offRep_localRep (g : Gf E n) (u : ℂ[GL n (LocField w)]) :
    Commute (offRep hw ρ g) ((localRep hw ρ).asAlgebraHom u) :=
  commute_asAlgebraHom (fun x ↦ (commute_offPlace_ofSplitPlace hw g x).map ρ) u

/-- The action of an element at `w` commutes with the action of the group algebra through the parts
off `w`. -/
lemma commute_localRep_offRep (x : GL n (LocField w)) (a : ℂ[Gf E n]) :
    Commute (localRep hw ρ x) ((offRep hw ρ).asAlgebraHom a) :=
  commute_asAlgebraHom (fun g ↦ (commute_offPlace_ofSplitPlace hw g x).symm.map ρ) a

/-- Let `a` be a combination of group elements whose components at the split place `w` lie in
`GL_n(𝒪_w)`. On vectors that are spherical at `w` (fixed by the maximal compact subgroup there),
`a` acts through its part off `w`. -/
lemma asAlgebraHom_offRep_apply {a : ℂ[Gf E n]}
    (ha : a ∈ spanOn ℂ {g : Gf E n | g.atPlace w ∈ localIntGL n w}) {y : M}
      (hy : y ∈ sphericalAt ρ w) :
    (offRep hw ρ).asAlgebraHom a y = ρ.asAlgebraHom a y := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, hg, rfl⟩ := ha
    have h_fixed : localRep hw ρ (g.atPlace w) y = y :=
      ((mem_sphericalAt_iff hw).1 hy ⟨g.atPlace w, hg⟩).trans (one_smul ℂ y)
    simp only [Representation.asAlgebraHom_of, apply_eq_offRep_localRep hw ρ g, h_fixed]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The inclusion of the vectors of level `K` in those of the level that is cut down to the
stabiliser of the `i`-th coordinate line at `w`. -/
def cutInclusion (w : FinPlace E) (K : Subgroup (Gf E n)) {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (Gf E n) M) (i : n) :
    levelSpace ρ K →ₗ[ℂ] levelSpace ρ (cutLevel K w (lineStabilizer w i)) :=
  Submodule.inclusion (levelSpace_anti inf_le_left)

/-- If `K` contains the maximal compact subgroup at the split place `w` and `J ≤ GL_n(𝒪_w)`, a
vector is fixed by the cut level `{k ∈ K | k_w ∈ J}` exactly when it is fixed by the part of `K`
off `w` and by `J` acting at `w`. -/
lemma mem_levelSpace_cutLevel_iff (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) {y : M} :
    y ∈ levelSpace ρ (cutLevel K w J) ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) J := by
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k, hk⟩
    have hk_off : offPlace hw k ∈ K := K.mul_mem hk <| K.inv_mem <|
      ofSplitPlace_mem_of_maxCompactAt_le hw hK (mem_stdLevel_iff.1 (IsLevel.le hk) w)
    exact hy ⟨offPlace hw k, hk_off, by simp [atPlace_offPlace]⟩
  · rintro ⟨x, hx⟩
    exact hy ⟨ofSplitPlace hw x, ofSplitPlace_mem_of_maxCompactAt_le hw hK (hJ hx),
      by simpa [atPlace_ofSplitPlace] using hx⟩
  · rintro ⟨h_off, h_local⟩ ⟨k, hk, hk_local⟩
    rw [apply_eq_offRep_localRep hw, h_local ⟨k.atPlace w, hk_local⟩, MonoidHom.one_apply, one_smul]
    exact h_off ⟨k, hk⟩

/-- If `K` is maximal at `w`, a vector is fixed by `K` exactly when it is fixed by the part of `K`
off `w` and by `GL_n(𝒪_w)`. -/
lemma mem_levelSpace_iff_offRep_localRep (hK : maxCompactAt n w ≤ K) {y : M} :
    y ∈ levelSpace ρ K ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) (localIntGL n w) := by
  have h_cut : cutLevel K w (localIntGL n w) = K :=
    inf_eq_left.2 fun k hk ↦ mem_stdLevel_iff.1 (IsLevel.le hk) w
  rw [← mem_levelSpace_cutLevel_iff hw ρ hK le_rfl, h_cut]

/-- The elements of the group algebra that map the space of vectors fixed by the part of `K` off
`w` to itself act on the vectors of the cut level through their parts off `w`. -/
def offAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (offRep hw ρ) K →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (offPlace hw)).comp (levelAlgebra (offRep hw ρ) K).val).codRestrict _
      fun a y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (offPlace hw) a) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨a.2 y h_off, map_mem_levelSpace_of_commute h_local
          fun x ↦ commute_localRep_offRep hw ρ x a⟩

/-- The elements of the group algebra at `w` that map the space of vectors fixed by `J` to itself
act on the vectors of the cut level. -/
def localAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (localRep hw ρ) J →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (ofSplitPlace hw)).comp (levelAlgebra (localRep hw ρ) J).val).codRestrict
      _ fun u y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) u) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨map_mem_levelSpace_of_commute h_off fun k ↦ commute_offRep_localRep hw ρ k u,
          u.2 y h_local⟩

/-- On the vectors of the cut level, `offAction` of `a` is the action of `a` through the parts off
`w`. -/
lemma coe_offAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (y : levelSpace ρ (cutLevel K w J)) :
    (offAction hw ρ hK hJ a y : M) = (offRep hw ρ).asAlgebraHom a y := by
  change ρ.asAlgebraHom (mapDomain (offPlace hw) (a : ℂ[Gf E n])) y = _
  rw [asAlgebraHom_mapDomain]

/-- On the vectors of the cut level, `localAction` of `u` is the action of `u` at `w`. -/
lemma coe_localAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (u : levelAlgebra (localRep hw ρ) J) (y : levelSpace ρ (cutLevel K w J)) :
    (localAction hw ρ hK hJ u y : M) = (localRep hw ρ).asAlgebraHom u y := by
  change ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) (u : ℂ[GL n (LocField w)])) y = _
  rw [asAlgebraHom_mapDomain]

/-- On the vectors of the cut level, the operators from the parts off `w` commute with those from
the component at `w`. -/
lemma commute_offAction_localAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (u : levelAlgebra (localRep hw ρ) J) :
    Commute (offAction hw ρ hK hJ a) (localAction hw ρ hK hJ u) := by
  have h_comm : Commute ((offRep hw ρ).asAlgebraHom a) ((localRep hw ρ).asAlgebraHom u) :=
    commute_asAlgebraHom (fun x ↦ (commute_localRep_offRep hw ρ x a).symm) u
  ext y
  simpa [coe_offAction_apply, coe_localAction_apply] using LinearMap.congr_fun h_comm.eq y

/-- Let `a` map the vectors fixed by the part of `K` off `w` to themselves, and `u` those fixed by
`J` at `w`. On the cut level, the operator of `a` times that of `u` is the action of the product of
the images of `u` under `ofSplitPlace` and of `a` under `offPlace`. -/
lemma coe_offAction_mul_localAction_apply (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w)
    (a : levelAlgebra (offRep hw ρ) K) (u : levelAlgebra (localRep hw ρ) J)
    (y : levelSpace ρ (cutLevel K w J)) :
    ((offAction hw ρ hK hJ a * localAction hw ρ hK hJ u) y : M) =
      ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) u * mapDomain (offPlace hw) a) y := by
  calc ((offAction hw ρ hK hJ a * localAction hw ρ hK hJ u) y : M)
    _ = (localRep hw ρ).asAlgebraHom u ((offRep hw ρ).asAlgebraHom a y) := by
      rw [(commute_offAction_localAction hw ρ hK hJ a u).eq, End.mul_apply, coe_localAction_apply,
        coe_offAction_apply]
    _ = _ := by rw [map_mul, End.mul_apply, asAlgebraHom_mapDomain, asAlgebraHom_mapDomain]

/-- The operator `T⁺` at `w` on the vectors whose level is the stabiliser of the `i`-th coordinate
line at `w` and `K` elsewhere. -/
def raiseAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHecke w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHecke] using lineRaise_mem hy⟩

/-- The operator `T⁻` at `w` on the vectors whose level is the stabiliser of the `i`-th coordinate
line at `w` and `K` elsewhere. -/
def lowerAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHeckeLower w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHeckeLower] using lineLower_mem hy⟩

/-- The mean over `GL_n(𝒪_w)`, from the level that is cut at `w` to the level `K`. -/
def meanAt (hK : maxCompactAt n w ≤ K) (i : n) :
    levelSpace ρ (cutLevel K w (lineStabilizer w i)) →ₗ[ℂ] levelSpace ρ K :=
  (sphericalMean (localRep hw ρ)).restrict fun y hy ↦ by
    obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK
      (lineStabilizer_le_localIntGL w i)).1 hy
    rw [mem_levelSpace_iff_offRep_localRep hw ρ hK]
    refine ⟨map_mem_levelSpace_of_commute h_off fun k ↦ ?_, sphericalMean_mem h_local⟩
    simpa only [asAlgebraHom_sphericalMeanElement] using commute_offRep_localRep hw ρ k
      (sphericalMeanElement n w)

/-- `raiseAt` is the restriction of the operator `T⁺ = lineRaise` of the representation at `w`. -/
lemma coe_raiseAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    (raiseAt hw ρ hK i y : M) = lineRaise i (localRep hw ρ) y := by
  rw [raiseAt, coe_localAction_apply, asAlgebraHom_lineHecke]

/-- `lowerAt` is the restriction of the operator `T⁻ = lineLower` of the representation at `w`. -/
lemma coe_lowerAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    (lowerAt hw ρ hK i y : M) = lineLower i (localRep hw ρ) y := by
  rw [lowerAt, coe_localAction_apply, asAlgebraHom_lineHeckeLower]

omit [IsLevel K] in
lemma coe_cutInclusion_apply (i : n) (y : levelSpace ρ K) : (cutInclusion w K ρ i y : M) = y := rfl

/-- `meanAt`, followed by the inclusion of the vectors of level `K`, is `sphericalMean`, the mean
over `GL_n(𝒪_w)`. -/
lemma coe_cutInclusion_meanAt_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    ((cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i) y : M) = sphericalMean (localRep hw ρ) y := rfl

/-- If `K` contains the maximal compact subgroup at the split place `w`, the mean over `GL_n(𝒪_w)`
fixes the vectors of level `K`: `meanAt` is a left inverse of the inclusion `cutInclusion` of these
vectors in those of the level cut by the stabiliser of the `i`-th coordinate line at `w`. -/
lemma meanAt_comp_cutInclusion (hK : maxCompactAt n w ≤ K) (i : n) :
    meanAt hw ρ hK i ∘ₗ cutInclusion w K ρ i = .id := by
  ext ⟨y, hy⟩
  exact sphericalMean_eq_self ((mem_levelSpace_iff_offRep_localRep hw ρ hK).1 hy).right

/-- Let `K` contain the maximal compact subgroup at the split place `w`, and let the vectors of the
level cut by the stabiliser of a line at `w` form a finite-dimensional space. Let `a` map the space
of vectors fixed by the part of `K` off `w` to itself, let `A` and `T` be its actions through the
parts off `w` at the cut level and at level `K`, and let `e` be the mean over `GL_n(𝒪_w)`
(`meanAt` followed by the inclusion `cutInclusion`). Then `A * e` and `T` have the same trace. -/
lemma trace_offAction_mul_mean (hK : maxCompactAt n w ≤ K) (i : n)
    [Module.Finite ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))]
    (a : levelAlgebra (offRep hw ρ) K) {T : End ℂ (levelSpace ρ K)}
    (hT : ∀ y : levelSpace ρ K, (T y : M) = (offRep hw ρ).asAlgebraHom a y) :
    trace ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))
        (offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a *
          (cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i)) =
      trace ℂ (levelSpace ρ K) T := by
  have : Module.Finite ℂ (levelSpace ρ K) :=
    .of_injective (cutInclusion w K ρ i) (Submodule.inclusion_injective _)
  have h_restrict : offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a ∘ₗ cutInclusion w K ρ i =
      cutInclusion w K ρ i ∘ₗ T := by
    ext y
    simp [coe_offAction_apply, coe_cutInclusion_apply, hT]
  rw [End.mul_eq_comp, ← comp_assoc, h_restrict, trace_comp_comm', ← comp_assoc,
    meanAt_comp_cutInclusion, id_comp]

/-- Let `K` contain the maximal compact subgroup at the split place `w` and let `a` map the space of
vectors fixed by the part of `K` off `w` to itself. On the level cut by the stabiliser of the `i`-th
coordinate line at `w`, the `l`-th power of the operator of `a` times `(T⁺) ^ m` (`T⁺ = raiseAt`)
is the action of the group algebra element obtained from `lineHecke w i ^ m` by `ofSplitPlace`
(placing it at `w`), times the one obtained from `a ^ l` by `offPlace` (taking the part off `w`). -/
lemma coe_offAction_pow_mul_raiseAt_pow_apply (hK : maxCompactAt n w ≤ K) (i : n)
    (a : levelAlgebra (offRep hw ρ) K) (l m : ℕ)
    (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
    ((offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a ^ l * raiseAt hw ρ hK i ^ m) y : M) =
      ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) (lineHecke w i ^ m) *
        mapDomain (offPlace hw) ((a : ℂ[Gf E n]) ^ l)) y := by
  simp only [raiseAt, ← map_pow, coe_offAction_mul_localAction_apply, SubmonoidClass.coe_pow]

end Algebraic

variable {K : Subgroup (Gf E n)} {M M' : Type}
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup M'] [InnerProductSpace ℂ M']
  {ρ : Representation ℂ (Gf E n) M} {ρ' : Representation ℂ (Gf E n) M'} [IsLevel K]

/-- Let `K` contain the maximal compact subgroup at the split place `w`, whose residue field has
`q` elements, and let `a` map the vectors fixed by the part of `K` off `w` to themselves. In a
unitary representation, on the level cut by the stabiliser of a line at `w`, the operator `A` of
`a`, the operators `T⁺`, `T⁻` and the mean `e` over `GL_n(𝒪_w)` satisfy `LineRelation d c` with
`d = q ^ (n - 2)` and `c = q ^ n - 1`: `T⁻` is adjoint to `T⁺`, `T⁺ T⁻ = d (1 + c e)`, `e` is
idempotent, and `A` commutes with `T⁺` and `T⁻`. -/
lemma lineRelation_offAction (hw : w.IsSplit) (hK : maxCompactAt n w ≤ K) (i : n)
    (hρ : ∀ (g : Gf E n) (x y : M), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (a : levelAlgebra (offRep hw ρ) K) :
    LineRelation ((w.q : ℝ) ^ (Fintype.card n - 2 : ℤ)) ((w.q : ℝ) ^ Fintype.card n - 1)
      (offAction hw ρ hK (lineStabilizer_le_localIntGL w i) a) (raiseAt hw ρ hK i)
        (lowerAt hw ρ hK i)
      (cutInclusion w K ρ i ∘ₗ meanAt hw ρ hK i) := by
  have hq : (1 : ℝ) < w.q := Nat.one_lt_cast.2 w.one_lt_q
  have h_local (y : levelSpace ρ (cutLevel K w (lineStabilizer w i))) :
      (y : M) ∈ levelSpace (localRep hw ρ) (lineStabilizer w i) :=
    ((mem_levelSpace_cutLevel_iff hw ρ hK (lineStabilizer_le_localIntGL w i)).1 y.property).right
  exact
    { d_pos := by positivity
      c_pos := sub_pos.2 (one_lt_pow₀ hq (Fintype.card_pos_iff.2 ⟨i⟩).ne')
      idem := by
        rw [IsIdempotentElem, End.mul_eq_comp, comp_assoc, ← comp_assoc (meanAt hw ρ hK i),
          meanAt_comp_cutInclusion, id_comp]
      adjoint x y := by
        simpa only [Submodule.coe_inner, coe_raiseAt_apply, coe_lowerAt_apply] using
          inner_lineRaise (fun g ↦ hρ (ofSplitPlace hw g)) (h_local x) (h_local y)
      mul_eq := by
        ext y
        simp [coe_raiseAt_apply, coe_lowerAt_apply, lineRaise_lineLower (h_local y),
          ← coe_cutInclusion_meanAt_apply hw ρ hK i]
      commute_plus := commute_offAction_localAction hw ρ hK (lineStabilizer_le_localIntGL w i) a _
      commute_minus :=
        commute_offAction_localAction hw ρ hK (lineStabilizer_le_localIntGL w i) a _ }

/-- Let the level `K` contain the maximal compact subgroup at the split place `w`, and let `a` be
in `universalLevelAlgebra K` (it maps the space of `K`-fixed vectors to itself in every
representation) and be a combination of elements that are integral at `w`. Consider two unitary
representations whose spaces of vectors of level `K'`, the level cut by the stabiliser of a line at
`w`, are finite-dimensional. Suppose that for all `l`, `m` the element
`b = (T⁺) ^ (m + 1) * a' ^ (l + 1)` of the group algebra, with `T⁺ = lineHecke w i` placed at `w`
and `a'` the part of `a` off `w`, has the same trace in both at level `K'` (`h_trace`, where `S`,
`S'` are the two operators by which `b` acts there). Then `a` has the same trace at level `K` in
both. -/
theorem trace_eq_of_trace_cutLevel_eq (hw : w.IsSplit) (hK : maxCompactAt n w ≤ K) (i : n)
    (hρ : ∀ (g : Gf E n) (x y : M), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hρ' : ∀ (g : Gf E n) (x y : M'), ⟪ρ' g x, ρ' g y⟫_ℂ = ⟪x, y⟫_ℂ)
    [Module.Finite ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i)))]
    [Module.Finite ℂ (levelSpace ρ' (cutLevel K w (lineStabilizer w i)))]
    {a : ℂ[Gf E n]} (ha : a ∈ universalLevelAlgebra K)
    (h_int : a ∈ spanOn ℂ {g : Gf E n | g.atPlace w ∈ localIntGL n w})
    (h_trace : ∀ (l m : ℕ) (S : End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))))
      (S' : End ℂ (levelSpace ρ' (cutLevel K w (lineStabilizer w i)))),
      let K' : Subgroup (Gf E n) := cutLevel K w (lineStabilizer w i)
      let b : ℂ[Gf E n] := mapDomain (ofSplitPlace hw) (lineHecke w i ^ (m + 1)) *
        mapDomain (offPlace hw) (a ^ (l + 1))
      (∀ y : levelSpace ρ K', (S y : M) = ρ.asAlgebraHom b y) →
      (∀ y : levelSpace ρ' K', (S' y : M') = ρ'.asAlgebraHom b y) →
        trace ℂ (levelSpace ρ K') S = trace ℂ (levelSpace ρ' K') S')
    {T : End ℂ (levelSpace ρ K)} {T' : End ℂ (levelSpace ρ' K)}
    (hT : ∀ y : levelSpace ρ K, (T y : M) = ρ.asAlgebraHom a y)
    (hT' : ∀ y : levelSpace ρ' K, (T' y : M') = ρ'.asAlgebraHom a y) :
    trace ℂ (levelSpace ρ K) T = trace ℂ (levelSpace ρ' K) T' := by
  let a₁ : levelAlgebra (offRep hw ρ) K := ⟨a, universalLevelAlgebra_le K (offRep hw ρ) ha⟩
  let a₂ : levelAlgebra (offRep hw ρ') K := ⟨a, universalLevelAlgebra_le K (offRep hw ρ') ha⟩
  -- Vectors of level `K` are spherical at `w`, so `a` acts on them through its part off `w`.
  have hT_off (y : levelSpace ρ K) : (T y : M) = (offRep hw ρ).asAlgebraHom a y :=
    (hT y).trans (asAlgebraHom_offRep_apply hw ρ h_int (levelSpace_anti hK y.2)).symm
  have hT_off' (y : levelSpace ρ' K) : (T' y : M') = (offRep hw ρ').asAlgebraHom a y :=
    (hT' y).trans (asAlgebraHom_offRep_apply hw ρ' h_int (levelSpace_anti hK y.2)).symm
  rw [← trace_offAction_mul_mean hw ρ hK i a₁ hT_off,
    ← trace_offAction_mul_mean hw ρ' hK i a₂ hT_off']
  -- By the line relation it suffices to compare the traces of the products of positive powers.
  refine (lineRelation_offAction hw hK i hρ a₁).trace_mul_mean_eq
    (lineRelation_offAction hw hK i hρ' a₂) fun l m ↦ ?_
  exact h_trace l m _ _ (coe_offAction_pow_mul_raiseAt_pow_apply hw ρ hK i a₁ (l + 1) (m + 1))
    (coe_offAction_pow_mul_raiseAt_pow_apply hw ρ' hK i a₂ (l + 1) (m + 1))

end New


end

end GrhPort0

-- Lib.Adelic.TraceFormula.IsotropicStabiliser
section GrhPort1

/-!
# The stabiliser of an isotropic subspace

Let `J` be a nondegenerate hermitian form and `A` an isotropic subspace, spanned by the columns of
a matrix `X`. An isometry that keeps `A ≠ 0` has a reducible characteristic polynomial. If an
isometry keeps `A`, its characteristic polynomial does not change under left multiplication by the
unipotent radical of the stabiliser of `A`.

Notions from other files:
* `U J` is the unitary group of `J`: the invertible matrices `g` with `gᴴ * J * g = J`.
* `dilationGroup X` consists of the pairs `(g, c)` of an isometry and a unit such that
  `g * X = c • X` and `g` is the identity on `A^⊥` modulo its radical. Its members with `c = 1`
  form the unipotent radical.
-/

open Matrix Polynomial

namespace New

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n]

/-- If `γ * A = A * r` and `s * A = 0`, then `γ + A * s` has the characteristic polynomial of
`γ`. In words: `γ` keeps the span of the columns of `A`, and the added matrix has values in this
span and maps it to `0`. -/
lemma charpoly_add_mul_of_mul_eq_zero {γ A r s : Matrix n n E} (h_keeps : γ * A = A * r)
    (h_zero : s * A = 0) : (γ + A * s).charpoly = γ.charpoly := by
  -- The two products of the same two block matrices are block triangular, with the diagonal
  -- blocks `r`, `γ + A * s` and `r`, `γ`.
  have h_left : fromBlocks 1 0 A 1 * fromBlocks r s (-(A * r)) γ
      = fromBlocks r s 0 (γ + A * s) := by simp [fromBlocks_multiply, add_comm]
  have h_right : fromBlocks r s (-(A * r)) γ * fromBlocks 1 0 A 1 = fromBlocks r s 0 γ := by
    simp [fromBlocks_multiply, h_keeps, h_zero]
  have h_eq : r.charpoly * (γ + A * s).charpoly = r.charpoly * γ.charpoly := by
    rw [← charpoly_fromBlocks_zero₂₁ r s, ← charpoly_fromBlocks_zero₂₁ r s, ← h_left, ← h_right,
      charpoly_mul_comm]
  exact mul_left_cancel₀ r.charpoly_monic.ne_zero h_eq

/-- An invertible matrix `γ` with `γ * X = X * r`, where `X ≠ 0` and `r` is singular, has a
reducible characteristic polynomial. -/
lemma not_irreducible_charpoly_of_mul_eq_mul {γ X r : Matrix n n E} (hγ : γ.det ≠ 0) (hX : X ≠ 0)
    (h_keeps : γ * X = X * r) (hr : r.det = 0) : ¬Irreducible γ.charpoly := by
  intro h_irred
  -- The polynomial of `r`, taken at `γ`, kills `X`. So it has a common factor with the
  -- polynomial of `γ`, hence equals it, and then `γ` is singular.
  have h_kills : aeval γ r.charpoly * X = 0 := by
    rw [← aeval_semiconj h_keeps.symm, aeval_self_charpoly, mul_zero]
  have h_dvd : γ.charpoly ∣ r.charpoly := by
    by_contra h_not_dvd
    have h_unit : IsUnit (aeval γ r.charpoly) :=
      isUnit_aeval_iff_isCoprime.2 (h_irred.coprime_iff_not_dvd.2 h_not_dvd)
    exact hX (h_unit.mul_right_eq_zero.1 h_kills)
  have h_eq : r.charpoly = γ.charpoly :=
    eq_of_monic_of_dvd_of_natDegree_le γ.charpoly_monic r.charpoly_monic h_dvd (by simp)
  exact hγ (by rw [det_eq_sign_charpoly_coeff, ← h_eq, ← det_eq_sign_charpoly_coeff, hr])

variable [StarRing E]

/-- The stabiliser in the unitary group `U J` of the span of the columns of `X`: the isometries
`γ` of `J` with `γ * X = X * r` for some matrix `r`. -/
def spanStabilizer (J X : Matrix n n E) : Subgroup (U J) where
  carrier := {γ : U J | ∃ r : Matrix n n E, γ * X = X * r}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨r, hr⟩ ⟨t, ht⟩
    exact ⟨r * t, by
      rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, ht, ← mul_assoc, hr, mul_assoc]⟩
  inv_mem' := by
    rintro γ ⟨r, hr⟩
    -- The inverse of `γ` is a polynomial in `γ`.
    obtain ⟨p, q, hpq⟩ : IsCoprime (γ : Matrix n n E).charpoly Polynomial.X :=
      isUnit_aeval_iff_isCoprime.1 (by simpa only [aeval_X] using γ.1.isUnit)
    have h_inv : aeval (γ : Matrix n n E) q * (γ : Matrix n n E) = 1 := by
      simpa [aeval_self_charpoly] using congrArg (aeval (γ : Matrix n n E)) hpq
    exact ⟨aeval r q,
      by rw [aeval_semiconj hr.symm, Subgroup.coe_inv, Units.inv_eq_of_mul_eq_one_left h_inv]⟩

variable {J X Y : Matrix n n E}

omit [DecidableEq n] in
/-- Orthogonality for a hermitian matrix `J` is symmetric: `vᴴ J w = 0` implies `wᴴ J v = 0`. -/
lemma gram_eq_zero_symm (hJ : J.IsHermitian) {v w : Matrix n n E}
    (hvw : vᴴ * (J * w) = 0) : wᴴ * (J * v) = 0 := by
  simpa [hJ.eq, mul_assoc] using congrArg conjTranspose hvw

lemma mem_spanStabilizer {γ : U J} :
    γ ∈ spanStabilizer J X ↔ ∃ r : Matrix n n E, γ * X = X * r := .rfl

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members `(g, c)` satisfy `g * X = c • X`,
then `ν` fixes the columns of `X`. -/
lemma mul_eq_self_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν * X = X := by
  obtain ⟨h_dilates, -⟩ := hν
  simpa using h_dilates

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members act as the identity on the
orthogonal of `X` modulo its radical, then `wᴴ J (ν v) = wᴴ J v` for all `v` and `w` orthogonal to
the columns of `X`. -/
lemma gram_mul_eq_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X)
    {v w : Matrix n n E} (hv : Xᴴ * (J * v) = 0) (hw : Xᴴ * (J * w) = 0) :
    wᴴ * (J * (ν * v)) = wᴴ * (J * v) := by
  obtain ⟨-, h_gram⟩ := hν
  exact h_gram v w hv hw

/-- An isometry `ν` with `(ν, 1)` in the dilation group of `X` fixes the columns of `X`, so it lies
in the stabiliser of their span. -/
lemma mem_spanStabilizer_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν ∈ spanStabilizer J X :=
  mem_spanStabilizer.2 ⟨1, by rw [mul_eq_self_of_mem_dilationGroup hν, mul_one]⟩

/-- For a nondegenerate hermitian form `J`, the columns of `X` span an isotropic subspace `A` and
the columns of `Y` span its orthogonal `A^⊥`. -/
structure IsIsotropicFrame (J X Y : Matrix n n E) : Prop where
  /-- The form is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The form is nondegenerate. -/
  isUnit : IsUnit J
  /-- The subspace `A` is isotropic. -/
  isotropic : Xᴴ * (J * X) = 0
  /-- The columns of `Y` lie in `A^⊥`. -/
  orthogonal : Xᴴ * (J * Y) = 0
  /-- There are matrices `e` and `b` with `Y * e + b * (Xᴴ * J) = 1`. So every `v` in `A^⊥` is
  `Y * (e * v)`, that is, the columns of `Y` span `A^⊥`. -/
  spans : ∃ e b : Matrix n n E, Y * e + b * (Xᴴ * J) = 1

namespace IsIsotropicFrame

/-- In an isotropic frame `(J, X, Y)`, every vector orthogonal to the columns of `X` is a
combination of those of `Y`, with coefficients given by one matrix `e`: `Xᴴ J v = 0` implies
`Y * (e * v) = v`. -/
lemma exists_mul_mul_eq_of_orthogonal_left (h : IsIsotropicFrame J X Y) :
    ∃ e : Matrix n n E, ∀ v : Matrix n n E, Xᴴ * (J * v) = 0 → Y * (e * v) = v := by
  obtain ⟨e, b, h_one⟩ := h.spans
  refine ⟨e, fun v hv ↦ ?_⟩
  calc Y * (e * v) = (Y * e + b * (Xᴴ * J)) * v := by simp [add_mul, mul_assoc, hv]
    _ = v := by rw [h_one, one_mul]

/-- In an isotropic frame `(J, X, Y)`, every vector orthogonal to the columns of `Y` is a
combination of those of `X`, with coefficients given by one matrix `c`: `Yᴴ J v = 0` implies
`X * (c * v) = v`. -/
lemma exists_mul_mul_eq_of_orthogonal_right (h : IsIsotropicFrame J X Y) :
    ∃ c : Matrix n n E, ∀ v : Matrix n n E, Yᴴ * (J * v) = 0 → X * (c * v) = v := by
  obtain ⟨e, b, h_one⟩ := h.spans
  have h_adjoint : eᴴ * Yᴴ + J * X * bᴴ = 1 := by
    simpa [h.isHermitian.eq, mul_assoc] using congrArg conjTranspose h_one
  refine ⟨bᴴ * J, fun v hv ↦ h.isUnit.mul_left_cancel ?_⟩
  calc J * (X * (bᴴ * J * v)) = (eᴴ * Yᴴ + J * X * bᴴ) * (J * v) := by
        simp [add_mul, mul_assoc, hv]
    _ = J * v := by rw [h_adjoint, one_mul]

/-- In an isotropic frame `(J, X, Y)`, where `X` spans `A` and `Y` spans `A^⊥`, an isometry `γ`
keeps `A` exactly if it maps `A` into the orthogonal of `A^⊥`, because `A = (A^⊥)^⊥`. -/
lemma mem_spanStabilizer_iff (h : IsIsotropicFrame J X Y) {γ : U J} :
    γ ∈ spanStabilizer J X ↔ Yᴴ * (J * (γ * X)) = 0 := by
  refine mem_spanStabilizer.trans ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    rw [hr, ← mul_assoc J, ← mul_assoc, gram_eq_zero_symm h.isHermitian h.orthogonal, zero_mul]
  · obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
    exact fun h_orth ↦ ⟨c * (γ * X), (hc _ h_orth).symm⟩

/-- In an isotropic frame `(J, X, Y)`, where `X` spans `A` and `Y` spans `A^⊥`, an isometry `γ`
that keeps `A` also keeps `A^⊥`: it maps the columns of `Y` into the orthogonal of `A`. -/
lemma orthogonal_mul (h : IsIsotropicFrame J X Y) {γ : U J} (hγ : γ ∈ spanStabilizer J X) :
    Xᴴ * (J * (γ * Y)) = 0 := by
  -- Apply the isometry `γ⁻¹`, which keeps the span, to both arguments of the form.
  let β : U J := γ⁻¹
  obtain ⟨r, hr⟩ : ∃ r : Matrix n n E, β * X = X * r := mem_spanStabilizer.1 (inv_mem hγ)
  calc Xᴴ * (J * (γ * Y)) = ((β : Matrix n n E) * X)ᴴ * J * (β * (γ * Y)) := by
        rw [U.gram_invariant, mul_assoc]
    _ = rᴴ * (Xᴴ * (J * Y)) := by rw [hr]; simp [β, mul_assoc]
    _ = 0 := by rw [h.orthogonal, mul_zero]

/-- In an isotropic frame `(J, X, Y)`, the matrix `X ≠ 0` is singular, since its columns span an
isotropic subspace for the nondegenerate form `J`. -/
lemma det_eq_zero (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) : X.det = 0 := by
  by_contra h_ne
  have h_unit : IsUnit Xᴴ := ((isUnit_iff_isUnit_det X).2 (Ne.isUnit h_ne)).star
  have h_zero : J * X = 0 := h_unit.mul_right_eq_zero.1 h.isotropic
  exact hX (h.isUnit.mul_right_eq_zero.1 h_zero)

/-- In an isotropic frame `(J, X, Y)` with `X ≠ 0`, an isometry that keeps the isotropic subspace
spanned by the columns of `X` has a reducible characteristic polynomial. -/
lemma not_irreducible_charpoly (h : IsIsotropicFrame J X Y) (hX : X ≠ 0) {γ : U J}
    (hγ : γ ∈ spanStabilizer J X) : ¬Irreducible (γ : Matrix n n E).charpoly := by
  obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
  have h_keeps : γ * X = X * (c * (γ * X)) := (hc _ (h.mem_spanStabilizer_iff.1 hγ)).symm
  have h_singular : (c * (γ * X)).det = 0 := by simp [h.det_eq_zero hX]
  exact not_irreducible_charpoly_of_mul_eq_mul (GeneralLinearGroup.det_ne_zero (γ : GL n E))
    hX h_keeps h_singular

/-- In an isotropic frame `(J, X, Y)` (a nondegenerate hermitian `J`, the columns of `X` spanning
an isotropic subspace `A` and those of `Y` its orthogonal `A^⊥`), let the isometry `γ` keep `A`
and let the isometry `ν` lie in the unipotent radical of the stabiliser of `A`, that is, `(ν, 1)`
is in the dilation group of `X`: `ν` fixes `A` and is the identity on `A^⊥` modulo `A`. Then
`ν * γ` has the characteristic polynomial of `γ`. -/
lemma charpoly_radical_mul (h : IsIsotropicFrame J X Y) {ν γ : U J}
    (hν : (ν, 1) ∈ dilationGroup X) (hγ : γ ∈ spanStabilizer J X) :
    ((ν * γ : U J) : Matrix n n E).charpoly = (γ : Matrix n n E).charpoly := by
  -- The matrix `N = ν - 1` maps the space into `A^⊥`, `A^⊥` into `A` and `A` to `0`. With the
  -- projection `Y * e` on `A^⊥` and `P = 1 - Y * e`, add `N γ` to `γ` in two steps: first `N γ P`,
  -- which maps into `A^⊥` and kills `A^⊥`, then `N γ Y e`, which maps into `A` and kills `A`.
  obtain ⟨e, he⟩ := h.exists_mul_mul_eq_of_orthogonal_left
  obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
  obtain ⟨r, hr⟩ : ∃ r : Matrix n n E, γ * X = X * r := mem_spanStabilizer.1 hγ
  set N : Matrix n n E := ν - 1 with hN
  have h_fix : ν * X = X := mul_eq_self_of_mem_dilationGroup hν
  have h_kills : N * (γ * X) = 0 := by simp [hN, hr, sub_mul, ← mul_assoc, h_fix]
  have h_gram : Xᴴ * J * ν = Xᴴ * J := by
    simpa only [h_fix, mul_one] using U.gram_invariant ν X (1 : Matrix n n E)
  have h_into_perp : Xᴴ * (J * N) = 0 := by simp [hN, ← mul_assoc, mul_sub, h_gram]
  have h_perp_into : Yᴴ * (J * (N * (γ * Y))) = 0 := by
    rw [hN, sub_mul, one_mul, mul_sub, mul_sub,
      gram_mul_eq_of_mem_dilationGroup hν (h.orthogonal_mul hγ) h.orthogonal, sub_self]
  set P : Matrix n n E := 1 - Y * e with hP
  have hP_perp {v : Matrix n n E} (hv : Xᴴ * (J * v) = 0) : P * v = 0 := by
    rw [hP, sub_mul, one_mul, mul_assoc, he v hv, sub_self]
  -- The first step, from `γ` to `δ`.
  set δ : Matrix n n E := γ + Y * (e * (N * (γ * P))) with hδ
  have h_first : δ.charpoly = (γ : Matrix n n E).charpoly := by
    have h_keeps : γ * Y = Y * (e * (γ * Y)) := (he _ (h.orthogonal_mul hγ)).symm
    have h_zero : e * (N * (γ * P)) * Y = 0 := by simp [mul_assoc, hP_perp h.orthogonal]
    exact charpoly_add_mul_of_mul_eq_zero h_keeps h_zero
  -- The second step, from `δ` to `ν * γ`.
  have h_second : (δ + X * (c * (N * (γ * Y)) * e)).charpoly = δ.charpoly := by
    have h_keeps : δ * X = X * r := by simp [hδ, add_mul, mul_assoc, hP_perp h.isotropic, hr]
    have h_zero : c * (N * (γ * Y)) * e * X = 0 := by
      simp only [mul_assoc, he X h.isotropic, h_kills, mul_zero]
    exact charpoly_add_mul_of_mul_eq_zero h_keeps h_zero
  have h_sum : δ + X * (c * (N * (γ * Y)) * e) = (ν : Matrix n n E) * γ := by
    have h_perp : Xᴴ * (J * (N * (γ * P))) = 0 := by
      rw [← mul_assoc J, ← mul_assoc, h_into_perp, zero_mul]
    have h_part : X * (c * (N * (γ * Y)) * e) = N * (γ * Y) * e := by
      rw [← mul_assoc X, hc _ h_perp_into]
    rw [hδ, he _ h_perp, h_part, hN, hP]
    noncomm_ring
  rw [← h_first, ← h_second, h_sum, Subgroup.coe_mul, Units.val_mul]

end IsIsotropicFrame

end New

end GrhPort1

-- Lib.Adelic.TraceFormula.Stretch
section GrhPort2

/-!
# Rational points that pair short lattice vectors non-trivially

Let `y, y'` be vectors of the lattice of `V.move x` whose lengths have product at most `δ`, and let
`γ` be a rational point such that `x⁻¹ γ x` has finite part in a compact set. If `⟨y', γ y⟩` is not
`0`, then `(c δ)^f` times the product of `‖x⁻¹ γ x‖` over the `f` infinite places is at least `1`,
for a constant `c` that depends only on `V` and the compact set, because a non-zero algebraic
integer has norm at least `1`.

* `New.Space.exists_one_le_pow_mul_prod_norm`: the lower bound.

Notions from other files:
* `Space E n s`: a matrix `V.J` of a hermitian form on `E^n`, for `E` a field with a CM type
  (`CMType E`) whose embedding `Φ w` into `ℂ` gives the infinite place `w`, with an adelic basis
  `V.x` in which the form is `diag s` at infinity and `1` at the finite places; `V.move g` has the
  basis `V.x g`.
* `V.vecAtPoint y` is the adelic vector of coordinates of `y` in the basis `V.x`; `V.archCoords y`
  is its archimedean part, `V.coordsAt w y` its part at the infinite place `w`, and `V.baseLattice`
  is the lattice of the `y` for which its finite part is integral.
* `G E s` is the adelic unitary group, the product of the part at infinity and the finite part
  `Gf E n`; `V.ratEmbed γ` is the element of `G E s` given by a rational point `γ` of `U V.J`, the
  unitary group of the form `V.J` over `E`, in the basis `V.x`.
-/

open NumberField Matrix Fintype Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- For `x` in the adelic unitary group `G E s` and a rational point `γ` of the unitary group of
the form `V.J`, the adelic coordinates `vecAtPoint` of `γ b` in `V.move x` (the space `V` with its
basis moved by `x`) are those of `b` multiplied by the matrix `adeleMatrix` of `x⁻¹ γ x`, where `γ`
is embedded in `G E s` by `ratEmbed`. -/
lemma vecAtPoint_move_mulVec (x : G E s) (γ : U V.J) (b : n → E) :
    (V.move x).vecAtPoint ((γ : Matrix n n E) *ᵥ b) =
      (x⁻¹ * V.ratEmbed γ * x).adeleMatrix *ᵥ (V.move x).vecAtPoint b := by
  rw [vecAtPoint_move, vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, mulVec_mulVec, mulVec_mulVec,
    ← G.adeleMatrix_mul, ← G.adeleMatrix_mul, mul_inv_cancel_right]

/-- Let `x` lie in the adelic unitary group `G E s` (first factor: the part at infinity) and let
`γ` be a rational point of `U V.J`, embedded by `ratEmbed`. At an infinite place `w` the length of
`γ b` in the coordinates `coordsAt w` of `V.move x` (the space `V` with its basis moved by `x`) is
at most the length of `b` times the operator norm of the component at `w` of `x⁻¹ γ x`. -/
lemma norm_coordsAt_mulVec_le (x : G E s) (γ : U V.J) (w : InfinitePlace E) (b : n → E) :
    ‖(V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b)‖ ≤
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ * ‖(V.move x).coordsAt w b‖ := by
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  have h_mulVec : (V.move x).coordsAt w ((γ : Matrix n n E) *ᵥ b) =
      WithLp.toLp 2 ((t.1 w : Matrix n n ℂ) *ᵥ WithLp.ofLp ((V.move x).coordsAt w b)) := by
    ext i
    simp only [coordsAt, vecAtPoint_move_mulVec, mulVec, dotProduct, Prod.fst_sum, Prod.fst_mul,
      Finset.sum_apply, Pi.mul_apply, G.adeleMatrix_fst, t]
  rw [h_mulVec]
  exact l2_opNorm_mulVec _ _

/-- If `⟨y', γ y⟩ ≠ 0` for short lattice vectors `y` and `y'`, then `x⁻¹ γ x` is large at infinity.
Here `x` lies in the adelic unitary group `G E s`, whose two factors are the part at infinity and
the finite part, and `γ` is a rational point of `U V.J`, embedded in `G E s` by `ratEmbed`. For a
compact set `Ω` of finite parts there is `c ≥ 0` with the following property. Let `y` and `y'` lie
in the lattice of `V.move x` (the form of `V` with the basis moved by `x`), let their lengths
`‖archCoords‖` there have product at most `δ`, let the finite part of `x⁻¹ γ x` lie in `Ω`, and
let `⟨y', γ y⟩ ≠ 0`. Then `(c δ)^f` times the product of the operator norms of `x⁻¹ γ x` at the
infinite places is at least `1`, where `f` is the number of these places. -/
theorem exists_one_le_pow_mul_prod_norm {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≥ (0 : ℝ), ∀ (x : G E s) (γ : U V.J) (y y' : n → E) (δ : ℝ),
      y ∈ (V.move x).baseLattice → y' ∈ (V.move x).baseLattice →
      ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ →
      (x⁻¹ * V.ratEmbed γ * x).2 ∈ Ω → star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) ≠ 0 →
      1 ≤ (c * δ) ^ Core.numInfPlaces E *
        ∏ w : InfinitePlace E, ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by
  -- The integer `c` clears denominators, so `c ⟨y', γ y⟩` is a non-zero algebraic integer, of norm
  -- at least `1`. Cauchy–Schwarz bounds it at each infinite place.
  obtain ⟨c, hc, h_denom⟩ := V.exists_smul_mulVec_mem_latticeBall hΩ
  refine ⟨c, c.cast_nonneg, fun x γ y y' δ hy hy' hδ hγ h_ne ↦ ?_⟩
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  set γy : n → E := (γ : Matrix n n E) *ᵥ y
  set z : E := star y' ⬝ᵥ V.J *ᵥ γy with hz
  -- `h_denom` needs one bound on the operator norms at all infinite places; take their supremum.
  have h_norm_le (w : InfinitePlace E) :
      ‖(t.1 w : Matrix n n ℂ)‖ ≤ ‖fun v : InfinitePlace E ↦ (t.1 v : Matrix n n ℂ)‖ :=
    norm_le_pi_norm (fun v : InfinitePlace E ↦ (t.1 v : Matrix n n ℂ)) w
  have h_mem : (c : E) • γy ∈ (V.move x).baseLattice := (h_denom hγ h_norm_le y hy).1
  have h_int : IsIntegral ℤ ((c : E) * z) := by
    simpa only [hz, move_J, mulVec_smul, dotProduct_smul, smul_eq_mul] using
      (V.move x).isIntegral_form hy' h_mem
  have h_place (w : InfinitePlace E) :
      ‖Φ w (c * z)‖ ≤ c * δ * ‖(t.1 w : Matrix n n ℂ)‖ :=
    calc ‖Φ w (c * z)‖
        = c * ‖Φ w z‖ := by rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      _ ≤ c * (‖(V.move x).coordsAt w y'‖ * ‖(V.move x).coordsAt w γy‖) := by
          gcongr
          exact (V.move x).norm_form_le w y' γy
      _ ≤ c * (‖(V.move x).archCoords y'‖ *
            (‖(t.1 w : Matrix n n ℂ)‖ * ‖(V.move x).archCoords y‖)) := by
          grw [V.norm_coordsAt_mulVec_le x γ w y, (V.move x).norm_coordsAt_le w y',
            (V.move x).norm_coordsAt_le w y]
      _ = c * (‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖) *
            ‖(t.1 w : Matrix n n ℂ)‖ := by ring
      _ ≤ c * δ * ‖(t.1 w : Matrix n n ℂ)‖ := by gcongr
  calc 1 ≤ ∏ w : InfinitePlace E, ‖Φ w (c * z)‖ :=
        one_le_prod_norm_Φ h_int (mul_ne_zero (Nat.cast_ne_zero.2 hc) h_ne)
    _ ≤ ∏ w : InfinitePlace E, c * δ * ‖(t.1 w : Matrix n n ℂ)‖ :=
        Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ h_place w
    _ = (c * δ) ^ Core.numInfPlaces E * ∏ w : InfinitePlace E, ‖(t.1 w : Matrix n n ℂ)‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end New.Space

end GrhPort2

-- Lib.Adelic.TraceFormula.KernelBound
section GrhPort3

/-!
# The sum of a majorant over the rational points

For a test function `φ` on the finite points, the sum of `|φ(y_fin)| ‖y_∞‖ ^ (-8 n² - 1)` over all
`y = g⁻¹ γ x`, `γ` rational, is bounded by a constant times `Ht(x) ^ (4 f n²)`, uniformly in `g`.
Here `‖y_∞‖` is the product of the operator norms at the infinite places, `Ht(x)` is `V.height x`,
`f` is the number of infinite places, and in such exponents `n` stands for the dimension `card n`.
The translates `g⁻¹ γ x B` of a small box `B` are disjoint, the majorant at the base point of each
is at most a bounded multiple of its values there, and it is integrable.

* `New.tsum_mul_measure_le_lintegral`: a sum over disjoint translates against an integral.
* `New.Space.exists_levelBox_disjoint`: the translates of the box `New.levelBox` are disjoint.
* `New.Space.exists_tsum_majorant_le`: the bound for the sum of `New.Space.majorant`.

Notions from other files:
* `G E s = GInf E s × Gf E n` is the adelic unitary group: one copy of the real unitary group
  `USign s` of the signs `s` at each infinite place, times the finite adelic group `Gf E n`.
* `stdLevel E n` is the subgroup of integral points of `Gf E n`; a level is an open subgroup of it.
* For `V : Space E n s`, a hermitian space on `Eⁿ` with a base lattice `V.baseLattice`, `U V.J` is
  the group of rational points and `V.ratEmbed` its embedding into `G E s`.
* `V.height x` is the inverse of the first minimum, cut off at `1`, of the lattice of `V` at `x`,
  that is, of the base lattice of the translate `V.move x`.
* `TestFunction (Gf E n)` is the Schwartz–Bruhat space of `Gf E n` (locally constant functions of
  compact support).

## Relation to the literature

Known result: Sum over the rational points of a majorant of a test function, bounded by a power of
the height. This is the standard estimate for the kernel of a trace formula.
-/

open NumberField MeasureTheory Matrix Fintype Norms.L2Operator ENNReal

noncomputable section

namespace New

/-- If the translates `y i * B` are disjoint and `f x ≤ c * f (x * z)` for `z ∈ B`, then the sum of
the values `f (y i)`, times the measure of `B`, is at most `c` times the integral of `f`. -/
lemma tsum_mul_measure_le_lintegral {G I : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [Countable I] {y : I → G} {B : Set G}
    (hB : MeasurableSet B) (h_disjoint : ∀ i j : I, ∀ z ∈ B, ∀ z' ∈ B, y i * z = y j * z' → i = j)
    {f : G → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h_le : ∀ x : G, ∀ z ∈ B, f x ≤ c * f (x * z)) :
    (∑' i : I, f (y i)) * μ B ≤ c * ∫⁻ x : G, f x ∂μ := by
  let S (i : I) : Set G := (fun x ↦ (y i)⁻¹ * x) ⁻¹' B
  have hS (i : I) : MeasurableSet (S i) := measurable_const_mul _ hB
  have hS_disjoint : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.2 fun x hi hj ↦ hij (h_disjoint i j _ hi _ hj (by simp))
  have h_term (i : I) : f (y i) * μ B ≤ ∫⁻ x in S i, c * f x ∂μ := by
    rw [← measure_preimage_mul μ (y i)⁻¹ B, ← setLIntegral_const]
    exact setLIntegral_mono' (hS i) fun x hx ↦ by simpa using h_le (y i) _ hx
  calc (∑' i : I, f (y i)) * μ B ≤ ∑' i : I, ∫⁻ x in S i, c * f x ∂μ :=
        ENNReal.tsum_mul_right.ge.trans (ENNReal.tsum_le_tsum h_term)
    _ = ∫⁻ x in ⋃ i : I, S i, c * f x ∂μ := (lintegral_iUnion hS hS_disjoint _).symm
    _ ≤ ∫⁻ x, c * f x ∂μ := setLIntegral_le_lintegral _ _
    _ = c * ∫⁻ x, f x ∂μ := lintegral_const_mul' _ _ hc

/-- A test function `φ` on the finite adelic unitary group is invariant on both sides under some
level `J`, that is, under some open subgroup of the integral points. -/
lemma TestFunction.exists_isLevel_invariant {E n : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] (φ : TestFunction (Gf E n)) : ∃ J : Subgroup (Gf E n), IsLevel J ∧
      (∀ u ∈ J, ∀ y : Gf E n, φ.1 (u⁻¹ * y) = φ.1 y) ∧
      ∀ u ∈ J, ∀ y : Gf E n, φ.1 (y * u) = φ.1 y := by
  have h_fixed : ∀ᶠ p in nhds (1 : Gf E n × Gf E n), TestFunction.translate p φ = φ :=
    IsSmoothRep.eventually_fixed φ
  have h_left : ∀ᶠ u in nhds (1 : Gf E n), TestFunction.translate (u, 1) φ = φ :=
    ((Continuous.prodMk_left 1).tendsto 1).eventually h_fixed
  have h_right : ∀ᶠ u in nhds (1 : Gf E n), TestFunction.translate (1, u) φ = φ :=
    ((Continuous.prodMk_right 1).tendsto 1).eventually h_fixed
  obtain ⟨M, hM, h_sub⟩ : ∃ M : ℕ, M ≠ 0 ∧ (principalLevel n (M : 𝓞 E) : Set (Gf E n)) ⊆
      {u : Gf E n | TestFunction.translate (u, 1) φ = φ ∧ TestFunction.translate (1, u) φ = φ} :=
    exists_principalLevel_subset (h_left.and h_right)
  refine ⟨principalLevel n M,
    ⟨principalLevel_le_stdLevel, isOpen_principalLevel (Nat.cast_ne_zero.2 hM)⟩,
    fun u hu y ↦ ?_, fun u hu y ↦ ?_⟩
  · obtain ⟨hu_left, -⟩ := h_sub hu
    conv_rhs => rw [← hu_left, TestFunction.translate_apply, mul_one]
  · obtain ⟨-, hu_right⟩ := h_sub hu
    conv_rhs => rw [← hu_right, TestFunction.translate_apply, inv_one, one_mul]

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ}

/-- An element of a real unitary group within distance `1` of the identity has norm at most `2`. -/
lemma norm_le_two_of_norm_sub_one_le {z : USign s} (hz : ‖z.val.val - 1‖ ≤ 1) : ‖z.val.val‖ ≤ 2 :=
  calc ‖z.val.val‖ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖z.val.val - 1‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ 1 + 1 := add_le_add norm_one.le hz
    _ = 2 := one_add_one_eq_two

/-- The quotient of two elements of a real unitary group within distance `δ ≤ 1` of the identity is
within distance `4 δ` of it. -/
lemma norm_mul_inv_sub_one_le {z z' : USign s} {δ : ℝ} (hδ : δ ≤ 1) (hz : ‖z.val.val - 1‖ ≤ δ)
    (hz' : ‖z'.val.val - 1‖ ≤ δ) : ‖(z' * z⁻¹).val.val - 1‖ ≤ 4 * δ := by
  have h_factor : (z' * z⁻¹).val.val - 1 =
      ((z'.val.val - 1) - (z.val.val - 1)) * z⁻¹.val.val := by simp [sub_mul]
  have h_inv : ‖z⁻¹.val.val‖ ≤ 2 :=
    (U.norm_inv z).trans_le (norm_le_two_of_norm_sub_one_le (hz.trans hδ))
  calc ‖(z' * z⁻¹).val.val - 1‖ ≤ (δ + δ) * 2 := by
        rw [h_factor]
        exact norm_mul_le_of_le (norm_sub_le_of_le hz' hz) h_inv
    _ = 4 * δ := by ring

variable (E s) in
/-- The box of the points whose real components are within distance `δ` of the identity and whose
finite component lies in `J`. -/
def levelBox (δ : ℝ) (J : Subgroup (Gf E n)) : Set (G E s) :=
  (Set.univ.pi fun _ : InfinitePlace E ↦ {z : USign s | ‖z.val.val - 1‖ ≤ δ}) ×ˢ
    (J : Set (Gf E n))

omit [Nonempty n] in
/-- A point lies in the box `levelBox E s δ J` if and only if each real component is within
distance `δ` of the identity and the finite component lies in `J`. -/
lemma mem_levelBox {δ : ℝ} {J : Subgroup (Gf E n)} {z : G E s} :
    z ∈ levelBox E s δ J ↔ (∀ w : InfinitePlace E, ‖(z.1 w).val.val - 1‖ ≤ δ) ∧ z.2 ∈ J := by
  simp only [levelBox, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, SetLike.mem_coe]

omit [Nonempty n] in
/-- The box `levelBox E s δ J` is measurable if the subgroup `J` is open. -/
lemma measurableSet_levelBox (δ : ℝ) {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    MeasurableSet (levelBox E s δ J) :=
  (MeasurableSet.univ_pi fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet).prod hJ.measurableSet

variable (s) in
/-- For an open subgroup `J` of the finite points there is a positive constant `v` such that, for
every `D ≥ 1`, the volume of the box `levelBox E s D⁻¹ J` is at least `v (12 D) ^ (-2 n² f)`, with
`f` the number of infinite places. -/
lemma exists_le_mul_volume_levelBox {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    ∃ v ≠ (0 : ℝ≥0∞), ∀ D ≥ (1 : ℝ), v ≤ ENNReal.ofReal
      ((12 * D) ^ (2 * card n ^ 2 * Core.numInfPlaces E)) * volume (levelBox E s D⁻¹ J) := by
  -- The set `‖z‖ ≤ 2` is covered by `(12 D) ^ (2 n²)` translates of the set `‖z - 1‖ ≤ D⁻¹`.
  let bigVol : ℝ≥0∞ := volume {z : USign s | ‖z.val.val‖ ≤ 2}
  have h_bigVol : bigVol ≠ 0 :=
    measure_sublevel_ne_zero volume (norm_one.trans_lt one_lt_two) (by fun_prop)
  refine ⟨bigVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n)),
    mul_ne_zero (pow_ne_zero _ h_bigVol) (hJ.measure_ne_zero _ ⟨1, J.one_mem⟩), fun D hD ↦ ?_⟩
  set count : ℝ≥0∞ := .ofReal ((12 * D) ^ (2 * card n ^ 2))
  set smallVol : ℝ≥0∞ := volume {z : USign s | ‖z.val.val - 1‖ ≤ D⁻¹}
  have h_cover : bigVol ≤ count * smallVol := by
    simpa using DiscreteSeries.measure_ball_le_covering volume
      (MonoidHom.id (USign s)) 1 hD one_le_two (K := 12 * D) (by linarith)
  have h_box : volume (levelBox E s D⁻¹ J) =
      smallVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n)) := by
    simp [levelBox, Measure.volume_eq_prod, volume_pi_pi, smallVol]
  calc bigVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n))
      ≤ (count * smallVol) ^ Core.numInfPlaces E * volume (J : Set (Gf E n)) := by gcongr
    _ = ENNReal.ofReal ((12 * D) ^ (2 * card n ^ 2 * Core.numInfPlaces E)) *
          volume (levelBox E s D⁻¹ J) := by
      rw [h_box, pow_mul, ENNReal.ofReal_pow (by positivity), mul_pow, mul_assoc]

namespace Space

variable (V : Space E n s)

instance : Countable (GL n E) := Units.val_injective.countable

omit [Nonempty n] in
/-- If, for a natural number `b`, the element `x⁻¹ γ x` is integral at the finite places and within
distance `((b + 1) Ht(x)²)⁻¹` of the identity at the infinite places, then the rational point `γ`
fixes every vector of length at most `b Ht(x)` of the lattice of `V.move x`, the translate of `V`
by `x`. Here `Ht(x) = V.height x` is the inverse of the first minimum of that lattice, this minimum
being cut off at `1` from above, so that `Ht(x) ≥ 1`. -/
lemma mulVec_eq_self_of_norm_sub_one_le {x : G E s} {γ : U V.J} {b : ℕ}
    (h_int : (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n)
    (h_close : ∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ ((b + 1) * V.height x ^ 2)⁻¹)
    {y : n → E} (hy : y ∈ (V.move x).latticeBall (b * V.height x)) :
    γ.val.val *ᵥ y = y := by
  -- Otherwise `γ y - y` would be a nonzero lattice vector shorter than the first minimum.
  obtain ⟨hy_mem, hy_norm⟩ := hy
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  have h_arch (w : InfinitePlace E) :
      ‖(t.adeleMatrix - 1).map fun a : 𝔸 E ↦ a.1 w‖ ≤ ((b + 1) * V.height x ^ 2)⁻¹ := by
    convert h_close w
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  -- The factor `1` here and below is the common denominator that `mem_and_norm_le_of_vecAtPoint`
  -- allows for the entries of the matrix.
  have h_fin (i j : n) : ((1 : ℕ) : 𝔸f E) * ((t.adeleMatrix - 1) i j).2 ∈ Ô E := by
    rw [Nat.cast_one, one_mul]
    refine sub_mem (mem_stdLevel.1 h_int i j) ?_
    rcases eq_or_ne i j with rfl | hij <;> simp [one_mem, zero_mem, *]
  have h_coords : (V.move x).vecAtPoint (γ.val.val *ᵥ y - y) =
      1 • (t.adeleMatrix - 1) *ᵥ (V.move x).vecAtPoint y := by
    rw [one_smul, sub_mulVec, one_mulVec, map_sub, vecAtPoint_move_mulVec]
  obtain ⟨h_mem_of_integral, h_norm⟩ :=
    (V.move x).mem_and_norm_le_of_vecAtPoint _ (V.move x) y (t.adeleMatrix - 1) 1 h_arch h_coords
  have h_mem : γ.val.val *ᵥ y - y ∈ (V.move x).baseLattice := h_mem_of_integral h_fin hy_mem
  by_contra h_ne
  refine (firstMinimum_le h_mem (sub_ne_zero.2 h_ne)).not_gt ?_
  have h_height : 0 < V.height x := V.height_pos x
  rw [Nat.cast_one, one_mul] at h_norm
  calc ‖(V.move x).archCoords (γ.val.val *ᵥ y - y)‖
      ≤ ((b + 1) * V.height x ^ 2)⁻¹ * (b * V.height x) := h_norm.trans (by gcongr)
    _ < (V.height x)⁻¹ := by field_simp; exact lt_add_one _
    _ = (V.move x).firstMinimum := by rw [Space.height, inv_inv]

omit [Nonempty n] in
/-- There is a constant `c ≥ 1` such that a rational point `γ` is trivial if `x⁻¹ γ x` is integral
at the finite places (lies in `stdLevel E n`) and within distance `(c Ht(x)²)⁻¹` of the identity at
the infinite places. Here `Ht(x) = V.height x ≥ 1` is the inverse of the first minimum, cut off at
`1` from above, of the lattice of `V` at `x`. -/
theorem exists_eq_one_of_norm_sub_one_le : ∃ c ≥ (1 : ℝ), ∀ (x : G E s) (γ : U V.J),
    (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n →
    (∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ (c * V.height x ^ 2)⁻¹) → γ = 1 := by
  -- `γ` fixes a basis of `Eⁿ` consisting of short lattice vectors at `x`.
  obtain ⟨b, h_short⟩ := V.exists_short_basis_matrix
  refine ⟨b + 1, le_add_of_nonneg_left b.cast_nonneg, fun x γ h_int h_close ↦ ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ (V.move x).latticeBall (b * V.height x) := h_short x
  have h_mul : γ.val.val * Y.val = 1 * Y.val := ext_col fun j ↦ by
    rw [one_mul]
    exact V.mulVec_eq_self_of_norm_sub_one_le h_int h_close (hY j)
  exact Subtype.ext (Units.ext (Y.mul_left_inj.1 h_mul))

/-- Let `J` be a subgroup of the integral finite points. There is `c ≥ 1` such that, for all adelic
points `g`, `x` and for the box `B` of points within distance `δ = (c Ht(x)²)⁻¹` of the identity at
the infinite places and in `J` at the finite ones (`levelBox E s δ J`, with `Ht(x) = V.height x`),
the translates `g⁻¹ γ x B` by the rational points `γ` are disjoint. -/
theorem exists_levelBox_disjoint {J : Subgroup (Gf E n)} (hJ : J ≤ stdLevel E n) :
    ∃ c ≥ (1 : ℝ), ∀ (g x : G E s) (γ γ' : U V.J),
      ∀ z ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J, ∀ z' ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J,
      g⁻¹ * V.ratEmbed γ * x * z = g⁻¹ * V.ratEmbed γ' * x * z' → γ = γ' := by
  -- The quotient `γ'⁻¹ γ` is conjugate to `z' z⁻¹`, which is integral and close to the identity.
  obtain ⟨c, hc, h_one⟩ := V.exists_eq_one_of_norm_sub_one_le
  refine ⟨4 * c, by linarith, fun g x γ γ' z hz z' hz' h_eq ↦ ?_⟩
  obtain ⟨hz_inf, hz_fin⟩ := mem_levelBox.1 hz
  obtain ⟨hz'_inf, hz'_fin⟩ := mem_levelBox.1 hz'
  have h_quot : x⁻¹ * V.ratEmbed (γ'⁻¹ * γ) * x = z' * z⁻¹ :=
    calc x⁻¹ * V.ratEmbed (γ'⁻¹ * γ) * x
        = (g⁻¹ * V.ratEmbed γ' * x)⁻¹ * (g⁻¹ * V.ratEmbed γ * x * z) * z⁻¹ := by
          simp [mul_assoc]
      _ = z' * z⁻¹ := by rw [h_eq, inv_mul_cancel_left]
  have h_radius : (4 * c * V.height x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (V.one_le_height x)))
  have h_int : (z' * z⁻¹).2 ∈ stdLevel E n := hJ (J.mul_mem hz'_fin (J.inv_mem hz_fin))
  have h_close (w : InfinitePlace E) :
      ‖((z' * z⁻¹).1 w).val.val - 1‖ ≤ (c * V.height x ^ 2)⁻¹ :=
    (norm_mul_inv_sub_one_le h_radius (hz_inf w) (hz'_inf w)).trans_eq (by ring)
  rw [← h_quot] at h_int h_close
  exact (inv_mul_eq_one.1 (h_one x (γ'⁻¹ * γ) h_int h_close)).symm

/-- The majorant `|φ(y_fin)| ‖y_∞‖ ^ (-A)`, where `‖y_∞‖` is the product of the operator norms at
the infinite places. -/
def majorant (φ : Gf E n → ℂ) (A : ℕ) (y : G E s) : ℝ :=
  ‖φ y.2‖ * ((∏ w : InfinitePlace E, ‖(y.1 w).val.val‖) ^ A)⁻¹

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- If `φ` is invariant on the right under `J`, then the majorant of exponent `A` grows at most by
the factor `2 ^ (f A)`, with `f` the number of infinite places, when it is evaluated at `y` instead
of `y * z`, for `z` in a box `levelBox E s δ J` with `δ ≤ 1` (real components within distance `δ` of
the identity, finite component in `J`). -/
lemma majorant_le_mul_majorant_mul {φ : Gf E n → ℂ} {J : Subgroup (Gf E n)}
    (h_invariant : ∀ u ∈ J, ∀ y : Gf E n, φ (y * u) = φ y) (A : ℕ) {δ : ℝ} (hδ : δ ≤ 1) (y : G E s)
    {z : G E s} (hz : z ∈ levelBox E s δ J) :
    majorant φ A y ≤ (2 ^ Core.numInfPlaces E) ^ A * majorant φ A (y * z) := by
  obtain ⟨hz_inf, hz_fin⟩ := mem_levelBox.1 hz
  set p : ℝ := ∏ w : InfinitePlace E, ‖(y.1 w).val.val‖
  set q : ℝ := ∏ w : InfinitePlace E, ‖((y * z).1 w).val.val‖
  have h_norm : q ≤ 2 ^ Core.numInfPlaces E * p :=
    calc q ≤ ∏ w : InfinitePlace E, ‖(y.1 w).val.val‖ * 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦
            norm_mul_le_of_le le_rfl (norm_le_two_of_norm_sub_one_le ((hz_inf w).trans hδ))
      _ = 2 ^ Core.numInfPlaces E * p := by simp [Finset.prod_mul_distrib, mul_comm, p]
  have hq_pos : 0 < q := one_pos.trans_le (le_prod_opNorm _).1
  have hp_pos : 0 < p := one_pos.trans_le (le_prod_opNorm _).1
  have h_inv : (p ^ A)⁻¹ ≤ (2 ^ Core.numInfPlaces E) ^ A * (q ^ A)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    gcongr
  calc majorant φ A y ≤ ‖φ y.2‖ * ((2 ^ Core.numInfPlaces E) ^ A * (q ^ A)⁻¹) :=
        mul_le_mul_of_nonneg_left h_inv (norm_nonneg _)
    _ = (2 ^ Core.numInfPlaces E) ^ A * majorant φ A (y * z) := by
        rw [majorant, Prod.snd_mul, h_invariant _ hz_fin, mul_left_comm]

-- Sealed so that definitional checks do not unfold the products over the infinite places.
seal Finset.univ in
/-- The majorant `|φ(y_fin)| ‖y_∞‖ ^ (-A)` of a test function `φ` is integrable for the volume on
the adelic group as soon as its exponent `A` exceeds `8 n²`. -/
lemma integrable_majorant (φ : TestFunction (Gf E n)) {A : ℕ} (hA : 8 * card n ^ 2 < A) :
    Integrable fun y : G E s ↦ majorant φ A y := by
  have h_place : Integrable fun z : USign s ↦ (‖z.val.val‖ ^ A)⁻¹ := by
    have h_decay : Integrable fun z : USign s ↦ (2 / ‖z.val.val‖) ^ A := by
      obtain ⟨h_integrable, -⟩ :=
        DiscreteSeries.integral_decay_le volume IsProperMap.monoidHom_id hA (1 : USign s)
      simpa using h_integrable
    exact (h_decay.const_mul (2 ^ A)⁻¹).congr (.of_forall fun z ↦ by simp [div_eq_mul_inv, mul_pow])
  have h_inf : Integrable fun z : GInf E s ↦ ∏ w : InfinitePlace E, (‖(z w).val.val‖ ^ A)⁻¹ :=
    .fintype_prod fun _ ↦ h_place
  obtain ⟨h_const, h_compact, -⟩ := φ.property
  have h_fin : Integrable φ.1 := h_const.continuous.integrable_of_hasCompactSupport h_compact
  have h_eq (y : G E s) :
      (∏ w : InfinitePlace E, (‖(y.1 w).val.val‖ ^ A)⁻¹) * ‖φ.1 y.2‖ = majorant φ.1 A y := by
    simp [majorant, Finset.prod_pow, mul_comm]
  exact (h_inf.mul_prod h_fin.norm).congr (.of_forall h_eq)

/-- Let `E` be a CM field and `V` a hermitian space with a point. Let `φ` be a test function on the
finite unitary group, a locally constant, compactly supported complex function. Then there is a
constant `C ≥ 0` such that, for all adelic points `g` and `x`, the following holds with `f` the
number of infinite places and `V.height x` equal to `1/λ`, where `λ` is the first minimum, capped at
1, of the space `V` moved by `x`: the sum of the majorant `|φ(y_fin)| ‖y_∞‖ ^ (-8 n² - 1)` over all
`y = g⁻¹ · V.ratEmbed γ · x`, with `γ` running over the rational unitary group `U(V.J)` and `‖y_∞‖`
the product of the operator norms at the infinite places, is at most `C * V.height x ^ (4 f n²)`. -/
theorem exists_tsum_majorant_le (φ : TestFunction (Gf E n)) : ∃ C ≥ (0 : ℝ), ∀ g x : G E s,
    ∑' γ : U V.J, ENNReal.ofReal (majorant φ (8 * card n ^ 2 + 1) (g⁻¹ * V.ratEmbed γ * x)) ≤
      .ofReal (C * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by
  -- Compare the sum, times the volume of a box of radius `(c Ht(x)²)⁻¹`, with the integral.
  obtain ⟨J, hJ, -, hJ_fix⟩ := TestFunction.exists_isLevel_invariant φ
  obtain ⟨c, hc, h_disjoint⟩ := V.exists_levelBox_disjoint hJ.le
  -- `v` is a lower bound for `(12 D) ^ d` times the volume of the box of radius `D⁻¹`.
  obtain ⟨v, hv, h_volume⟩ := exists_le_mul_volume_levelBox s hJ.isOpen
  set A : ℕ := 8 * card n ^ 2 + 1
  set d : ℕ := 2 * card n ^ 2 * Core.numInfPlaces E with hd
  let factor : ℝ := (2 ^ Core.numInfPlaces E) ^ A
  let bound : ℝ≥0∞ := .ofReal factor * ∫⁻ y : G E s, .ofReal (majorant φ A y)
  have h_bound_ne_top : bound ≠ ⊤ :=
    mul_ne_top ofReal_ne_top (integrable_majorant φ (Nat.lt_succ_self _)).lintegral_lt_top.ne
  refine ⟨(12 * c) ^ d * (bound / v).toReal, by positivity, fun g x ↦ ?_⟩
  have hD : 1 ≤ c * V.height x ^ 2 :=
    one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (V.one_le_height x))
  set S : ℝ≥0∞ := ∑' γ : U V.J, ENNReal.ofReal (majorant φ A (g⁻¹ * V.ratEmbed γ * x))
  set B : Set (G E s) := levelBox E s (c * V.height x ^ 2)⁻¹ J
  set cover : ℝ := (12 * (c * V.height x ^ 2)) ^ d
  have h_sum : S * volume B ≤ bound := by
    have h1 : MeasurableSet B := measurableSet_levelBox ((c * V.height x ^ 2)⁻¹) hJ.isOpen
    have h2 : ∀ i j : U V.J, ∀ z ∈ B, ∀ z' ∈ B,
        (fun γ ↦ g⁻¹ * V.ratEmbed γ * x) i * z = (fun γ ↦ g⁻¹ * V.ratEmbed γ * x) j * z' →
          i = j := h_disjoint g x
    have h3 : (ENNReal.ofReal factor : ℝ≥0∞) ≠ ⊤ := ofReal_ne_top
    have h4 : ∀ y : G E s, ∀ z ∈ B, ENNReal.ofReal (majorant φ A y) ≤
        ENNReal.ofReal factor * ENNReal.ofReal (majorant φ A (y * z)) := fun y z hz ↦ by
      have hx : 0 ≤ factor := by positivity
      calc ENNReal.ofReal (majorant φ A y)
          ≤ ENNReal.ofReal (factor * majorant φ A (y * z)) :=
            ofReal_le_ofReal
              (majorant_le_mul_majorant_mul hJ_fix A (inv_le_one_of_one_le₀ hD) y hz)
        _ = ENNReal.ofReal factor * ENNReal.ofReal (majorant φ A (y * z)) := ofReal_mul hx
    exact tsum_mul_measure_le_lintegral (G := G E s) (I := U V.J) volume h1 h2 h3 h4
  have h_le : S * v ≤ .ofReal cover * bound :=
    calc S * v ≤ S * (.ofReal cover * volume B) := by gcongr; exact h_volume _ hD
      _ = .ofReal cover * (S * volume B) := mul_left_comm _ _ _
      _ ≤ .ofReal cover * bound := by gcongr
  calc S ≤ .ofReal cover * bound / v :=
        (ENNReal.le_div_iff_mul_le (.inl hv)
          (.inr (mul_ne_top ofReal_ne_top h_bound_ne_top))).2 h_le
    _ = .ofReal (cover * (bound / v).toReal) := by
        rw [mul_div_assoc, ofReal_mul (by positivity), ofReal_toReal (div_ne_top h_bound_ne_top hv)]
    _ = .ofReal ((12 * c) ^ d * (bound / v).toReal *
          V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by
        simp only [cover, hd]
        ring_nf

end Space

end New

end

end GrhPort3

-- Lib.Adelic.TraceFormula.Convergence
section GrhPort4

/-!
# Convergence of the geometric side

Let `k` be a function on the real points that decays against a high power of the norm, and let `φ`
be a test function on the finite points. The sums of `(k ⊗ φ)(x⁻¹ γ x)` over rational points `γ`
converge absolutely, with a bound by a power of the height of `x`. High in a cusp, short lattice
vectors span an isotropic subspace `A`, and the bound improves: for the `γ` that move `A`, the
points `x⁻¹ γ x` are large at infinity, and, if `k` is a cusp kernel, the terms of the `γ` that keep
`A` cancel along the unipotent radical. So the sum over the `γ` whose characteristic polynomial lies
in a given set is bounded uniformly in `x` and in the set, and the sum over the `γ` with irreducible
polynomial is bounded absolutely. These are known arguments for convergence in a simple trace
formula (cf. Flicker and Kazhdan).

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic point. `G E s` is the unitary
  group `GInf E s × Gf E n`, and `V.ratEmbed` embeds the rational unitary group `U V.J` in it.
* `New.Space.height`: `V.height x` is the inverse of the first minimum, cut off at `1`, of the space
  `V.move x` whose point is moved by `x`.
* `New.IsCuspKernel B k`: `k` is a minimal idempotent kernel on the real points with decay of order
  `B`, an integrable moment and a compactly supported function that reproduces it.

## Main definitions and results

* `New.Space.exists_tsum_enorm_kernelTerm_le_height`: the bound by a power of the height.
* `New.Space.exists_norm_tsum_polyTerm_le`: the uniform bound for a set of polynomials.
* `New.Space.exists_tsum_enorm_irreducibleTerm_le`: the absolute bound for irreducible polynomials.
-/

open NumberField MeasureTheory Matrix Polynomial Fintype Norms.L2Operator

noncomputable section

namespace New

/-- If the sum of the moduli of the terms of a complex family is at most `T ≥ 0`, then so is the
modulus of the sum. -/
lemma norm_tsum_le_of_tsum_enorm_le {I : Type*} {f : I → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∑' i : I, ‖f i‖ₑ ≤ ENNReal.ofReal T) : ‖∑' i : I, f i‖ ≤ T :=
  ENNReal.toReal_le_of_le_ofReal hT (enorm_tsum_le_tsum_enorm.trans h)

/-- An order of decay of `13 n³` leaves `4 n³` to spare over the order `8 n² + 1` that the bound for
the kernel needs. -/
lemma add_le_of_thirteen_mul_cube_le {n B : ℕ} (hn : 0 < n) (hB : 13 * n ^ 3 ≤ B) :
    8 * n ^ 2 + 1 + 4 * n ^ 3 ≤ B := by
  nlinarith

lemma eight_mul_sq_lt_of_thirteen_mul_cube_le {n B : ℕ} (hn : 0 < n) (hB : 13 * n ^ 3 ≤ B) :
    8 * n ^ 2 < B :=
  Nat.le_of_add_right_le (add_le_of_thirteen_mul_cube_le hn hB)

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} (V : Space E n s)

/-- The term of the rational point `γ`, with the weight `a γ`, in the kernel of `k ⊗ φ` at the
pair of points `g, x`: the weight times the value of `k ⊗ φ` at `g⁻¹ γ x`. -/
def kernelTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (a : U V.J → ℂ) (g : G E s) (γ : U V.J)
    (x : G E s) : ℂ :=
  a γ * (k (g⁻¹ * V.ratEmbed γ * x).1 * φ (g⁻¹ * V.ratEmbed γ * x).2)

/-- The value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ` lies in `S`, and
`0` otherwise. -/
abbrev polyTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (S : Set E[X]) (γ : U V.J) (x : G E s) : ℂ :=
  V.kernelTerm k φ (fun γ : U V.J ↦ S.indicator 1 ((γ : GL n E) : Matrix n n E).charpoly) x γ x

/-- The value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ` is irreducible, and
`0` otherwise. -/
abbrev irreducibleTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) (x : G E s) : ℂ :=
  V.polyTerm k φ {P : E[X] | Irreducible P} γ x

section

omit [Nonempty n]
/-- The term of a set `S` of polynomials is the term of the kernel whose weight is the indicator
of the rational points with characteristic polynomial in `S`. -/
lemma polyTerm_eq_kernelTerm_indicator (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (S : Set E[X])
    (γ : U V.J) (x : G E s) :
    V.polyTerm k φ S γ x = V.kernelTerm k φ
      ({γ : U V.J | ((γ : GL n E) : Matrix n n E).charpoly ∈ S}.indicator 1) x γ x :=
  rfl

/-- The part of the kernel of `k ⊗ φ` at `g, x` that comes from the rational points in `Z`. -/
def partialKernel (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (Z : Set (U V.J)) (g x : G E s) : ℂ :=
  ∑' γ : U V.J, V.kernelTerm k φ (Z.indicator 1) g γ x

/-- For measurable `k` and a test function `φ`, each term of the kernel is measurable in the pair
of points. -/
@[fun_prop] lemma measurable_kernelTerm {k : GInf E s → ℂ} (φ : TestFunction (Gf E n))
    (a : U V.J → ℂ) (γ : U V.J) (hk : Measurable k) :
    Measurable fun ((g, x) : G E s × G E s) ↦ V.kernelTerm k φ a g γ x := by
  have h_cont : Continuous (φ : Gf E n → ℂ) := φ.property.1.continuous
  fun_prop [kernelTerm]

/-- The partial kernel of the rational points in `Z` is left invariant in `g` under every rational
point `ν` with `ν Z = Z`. -/
lemma partialKernel_ratEmbed_mul {k : GInf E s → ℂ} (φ : Gf E n → ℂ) {Z : Set (U V.J)} {ν : U V.J}
    (hν : ∀ γ : U V.J, ν * γ ∈ Z ↔ γ ∈ Z) (g x : G E s) :
    V.partialKernel k φ Z (V.ratEmbed ν * g) x = V.partialKernel k φ Z g x := by
  classical
  have h_point (γ : U V.J) :
      (V.ratEmbed ν * g)⁻¹ * V.ratEmbed (ν * γ) * x = g⁻¹ * V.ratEmbed γ * x := by simp [mul_assoc]
  calc V.partialKernel k φ Z (V.ratEmbed ν * g) x
      = ∑' γ : U V.J, V.kernelTerm k φ (Z.indicator 1) (V.ratEmbed ν * g) (ν * γ) x :=
        ((Equiv.mulLeft ν).tsum_eq _).symm
    _ = V.partialKernel k φ Z g x :=
        tsum_congr fun γ ↦ by simp [kernelTerm, Set.indicator, hν]

/-- For a hermitian space `V` with a point, the partial kernel `V.partialKernel k φ Z g x` is the
part of the kernel of `k ⊗ φ` at `g, x` coming from the rational points in `Z ⊆ U V.J`; in each of
its terms, `g` enters only through left multiplication by `g⁻¹`. If `φ` on `Gf E n` satisfies
`φ (u⁻¹ * y) = φ y` for all `u ∈ J`, then as a function of `g` the partial kernel has level `J`,
i.e. it is right invariant under `J ⊆ G_f`. -/
lemma hasLevel_partialKernel {k : GInf E s → ℂ} {φ : Gf E n → ℂ} {J : Subgroup (Gf E n)}
    (h_level : ∀ u ∈ J, ∀ y : Gf E n, φ (u⁻¹ * y) = φ y) (Z : Set (U V.J)) (x : G E s) :
    HasLevel (fun g : G E s ↦ V.partialKernel k φ Z g x) J := by
  intro u hu g
  refine tsum_congr fun γ ↦ ?_
  have h_point : (g * (1, u))⁻¹ * V.ratEmbed γ * x = (1, u⁻¹) * (g⁻¹ * V.ratEmbed γ * x) := by
    simp [mul_assoc]
  rw [kernelTerm, h_point, Prod.fst_mul, Prod.snd_mul, one_mul, h_level u hu, kernelTerm]

/-- A minimal idempotent kernel `k` on the real points satisfies `k * k = k`, so each term of the
kernel of `k ⊗ φ`, as a function of `g`, is fixed by right convolution with `k`. -/
lemma integral_mul_kernelTerm {k : GInf E s → ℂ} (φ : Gf E n → ℂ) (he : IsIdempotentKernel k)
    (a : U V.J → ℂ) (g : G E s) (γ : U V.J) (x : G E s) :
    ∫ h : GInf E s, k h * V.kernelTerm k φ a (g * (h, 1)) γ x = V.kernelTerm k φ a g γ x := by
  set y : G E s := g⁻¹ * V.ratEmbed γ * x with hy
  have h_point (h : GInf E s) : (g * (h, 1))⁻¹ * V.ratEmbed γ * x = (h⁻¹, 1) * y := by
    simp [hy, mul_assoc]
  calc ∫ h : GInf E s, k h * V.kernelTerm k φ a (g * (h, 1)) γ x
      = ∫ h : GInf E s, a γ * φ y.2 * (k h * k (h⁻¹ * y.1)) := by
        congr 1 with h
        rw [kernelTerm, h_point, Prod.fst_mul, Prod.snd_mul, one_mul]
        ring
    _ = a γ * φ y.2 * k y.1 := by rw [integral_const_mul, he.convolution_self]
    _ = V.kernelTerm k φ a g γ x := by rw [kernelTerm]; ring

/-- Let `k` be a minimal idempotent kernel on the real points (in particular continuous and
integrable, with `k * k = k`). If the sums of the moduli of the terms in a partial kernel (the sum
of the terms of the rational points in `Z`) are bounded in `g`, then the partial kernel, as a
function of `g`, is fixed by right convolution with `k`. -/
lemma realConv_partialKernel {k : GInf E s → ℂ} (φ : TestFunction (Gf E n))
    (he : IsIdempotentKernel k) {Z : Set (U V.J)} {x : G E s} {T : ℝ}
    (hT : ∀ g : G E s,
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤ ENNReal.ofReal T) :
    realConv k (fun g : G E s ↦ V.partialKernel k φ Z g x) =
      fun g : G E s ↦ V.partialKernel k φ Z g x := by
  ext g
  have hk : Measurable k := he.continuous.measurable
  let term (γ : U V.J) (h : GInf E s) : ℂ :=
    k h * V.kernelTerm k φ (Z.indicator 1) (g * (h, 1)) γ x
  have h_finite : ∫⁻ h : GInf E s, ∑' γ : U V.J, ‖term γ h‖ₑ < ⊤ :=
    calc _ ≤ ∫⁻ h : GInf E s, ‖k h‖ₑ * ENNReal.ofReal T := by
          simp only [term, enorm_mul, ENNReal.tsum_mul_left]
          exact lintegral_mono fun h ↦ mul_le_mul_right (hT _) _
      _ < ⊤ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top he.integrable.hasFiniteIntegral ENNReal.ofReal_lt_top
  simp only [realConv, partialKernel, ← tsum_mul_left]
  -- Exchange sum and integral, which `h_finite` allows.
  rw [← (hasSum_integral_of_lintegral_tsum_lt_top h_finite (by fun_prop)).tsum_eq]
  exact tsum_congr fun γ ↦ V.integral_mul_kernelTerm φ he (Z.indicator 1) g γ x

/-- The matrices `A.isotropicCols` and `A.perpCols` of a cusp frame `A` of size `δ` for `V.move x`
(their columns are lattice vectors whose length bounds have product at most `δ`) span an isotropic
subspace and its orthogonal for the hermitian form `V.J`, which is the condition
`New.IsIsotropicFrame`. -/
lemma CuspFrame.isIsotropicFrame {V : Space E n s} {x : G E s} {δ : ℝ}
    (A : (V.move x).CuspFrame δ) : IsIsotropicFrame V.J A.isotropicCols A.perpCols :=
  ⟨V.isHermitian_J, V.isUnit_J, A.isotropic, A.orthogonal, A.spans⟩

/-- The height is positive, so multiplying it by `δ ^ card n` with `1 ≤ δ` does not decrease it. -/
lemma height_le_pow_mul_height {δ : ℝ} (hδ : 1 ≤ δ) (x : G E s) :
    V.height x ≤ δ ^ card n * V.height x :=
  le_mul_of_one_le_left (V.height_pos x).le (one_le_pow₀ hδ)
end

/-- If `k` has decay of order `B`, that is, `‖k g‖ ‖g‖ ^ B ≤ C` for the product `‖g‖` of the
operator norms at the infinite places, then `|k ⊗ φ|` is at most `C` times the majorant
`|φ(y_f)| / ‖y_∞‖ ^ B` of exponent `B`. -/
lemma norm_mul_le_majorant {B : ℕ} {k : GInf E s → ℂ} {C : ℝ}
    (hC : ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (φ : Gf E n → ℂ) (y : G E s) : ‖k y.1 * φ y.2‖ ≤ C * majorant φ B y := by
  set N : ℝ := ∏ w : InfinitePlace E, ‖((y.1 w : GL n ℂ) : Matrix n n ℂ)‖
  have hN : 1 ≤ N := (le_prod_opNorm y.1).1
  have h_decay : ‖k y.1‖ ≤ C * (N ^ B)⁻¹ := (le_mul_inv_iff₀ (by positivity)).2 (hC y.1)
  calc ‖k y.1 * φ y.2‖ ≤ C * (N ^ B)⁻¹ * ‖φ y.2‖ := by rw [norm_mul]; gcongr
    _ = C * majorant φ B y := by rw [majorant]; ring

/-- Let `‖y_∞‖` be the product of the operator norms of `y` at the infinite places. If
`A + j ≤ B` and `1 ≤ r ‖y_∞‖` unless `φ(y_f) = 0`, then the majorant
`|φ(y_f)| / ‖y_∞‖ ^ B` of exponent `B` is at most `r ^ j` times that of exponent `A`. -/
lemma majorant_le_pow_mul {B : ℕ} {φ : Gf E n → ℂ} {A j : ℕ} (hB : A + j ≤ B) {r : ℝ} {y : G E s}
    (hr : φ y.2 ≠ 0 → 1 ≤ r * ∏ w : InfinitePlace E, ‖((y.1 w : GL n ℂ) : Matrix n n ℂ)‖) :
    majorant φ B y ≤ r ^ j * majorant φ A y := by
  by_cases hφ : φ y.2 = 0
  · simp [majorant, hφ]
  set N : ℝ := ∏ w : InfinitePlace E, ‖((y.1 w : GL n ℂ) : Matrix n n ℂ)‖
  have hN : 1 ≤ N := (le_prod_opNorm y.1).1
  have h_gain : (N ^ B)⁻¹ ≤ r ^ j * (N ^ A)⁻¹ :=
    calc (N ^ B)⁻¹ ≤ (r * N) ^ j * (N ^ (A + j))⁻¹ :=
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ hN hB)).trans
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hr hφ)))
      _ = r ^ j * (N ^ A)⁻¹ := by field_simp; ring
  simpa [majorant, mul_left_comm] using mul_le_mul_of_nonneg_left h_gain (norm_nonneg (φ y.2))


/-- The bound for the kernel, with the gain from rational points that are large at infinity. Let
`k` have decay of order `B ≥ 8 n² + 1 + j` against the product of the operator norms at the
infinite places (here `n` is short for `card n`), and let `r` times this product be at least `1`
at the points `g⁻¹ γ x` with `γ ∈ Z` at whose finite component `φ` does not vanish. Then the sum of
the moduli of the terms of `Z` in the kernel is at most a constant times `r ^ j` times a power of
the height of `x` (the inverse of the first minimum of the moved space, cut off at `1`). -/
theorem exists_tsum_enorm_kernelTerm_le {B : ℕ} {k : GInf E s → ℂ} {j : ℕ}
    (hB : 8 * card n ^ 2 + 1 + j ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (Z : Set (U V.J)) (g x : G E s), ∀ r ≥ (0 : ℝ),
      (∀ γ ∈ Z, (φ : Gf E n → ℂ) (g⁻¹ * V.ratEmbed γ * x).2 ≠ 0 →
        1 ≤ r * ∏ w : InfinitePlace E,
          ‖(((g⁻¹ * V.ratEmbed γ * x).1 w : GL n ℂ) : Matrix n n ℂ)‖) →
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤
        ENNReal.ofReal (C * r ^ j * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by
  obtain ⟨C, hC⟩ := hk
  obtain ⟨D, hD, h_crude⟩ := V.exists_tsum_majorant_le φ
  have hC_nonneg : 0 ≤ C := le_trans (by positivity) (hC 1)
  set d : ℕ := 4 * Core.numInfPlaces E * card n ^ 2
  refine ⟨C * D, mul_nonneg hC_nonneg hD, fun Z g x r hr h_large ↦ ?_⟩
  have h_term (γ : U V.J) : ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
      C * r ^ j * majorant φ (8 * card n ^ 2 + 1) (g⁻¹ * V.ratEmbed γ * x) := by
    by_cases hγ : γ ∈ Z
    · have h_gain : majorant φ B (g⁻¹ * V.ratEmbed γ * x) ≤
          r ^ j * majorant φ (8 * card n ^ 2 + 1) (g⁻¹ * V.ratEmbed γ * x) :=
        majorant_le_pow_mul hB (h_large γ hγ)
      rw [kernelTerm, Set.indicator_of_mem hγ, Pi.one_apply, one_mul, mul_assoc C]
      exact (norm_mul_le_majorant hC φ _).trans (mul_le_mul_of_nonneg_left h_gain hC_nonneg)
    · simp only [kernelTerm, Set.indicator_of_notMem hγ, zero_mul, norm_zero, majorant]
      positivity
  calc ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ
      ≤ ∑' γ : U V.J, .ofReal (C * r ^ j) *
          ENNReal.ofReal (majorant φ (8 * card n ^ 2 + 1) (g⁻¹ * V.ratEmbed γ * x)) := by
        simp only [← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ C * r ^ j by positivity)]
        exact ENNReal.tsum_le_tsum fun γ ↦ ENNReal.ofReal_le_ofReal (h_term γ)
    _ ≤ .ofReal (C * r ^ j) * .ofReal (D * V.height x ^ d) :=
        ENNReal.tsum_mul_left.trans_le (mul_le_mul_right (h_crude g x) _)
    _ = .ofReal (C * D * r ^ j * V.height x ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- If `k` has decay of order `B > 8 (card n)²`, then the sum of the moduli of the terms of any
set `Z` of rational points in the kernel of `k ⊗ φ` at `g, x` is bounded by a power of the height of
`x`, uniformly in `Z` and `g`. In particular the kernel converges absolutely. -/
theorem exists_tsum_enorm_kernelTerm_le_height {B : ℕ} {k : GInf E s → ℂ}
    (hB : 8 * card n ^ 2 < B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (Z : Set (U V.J)) (g x : G E s),
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ₑ ≤
        ENNReal.ofReal (C * V.height x ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le (j := 0) hB φ hk
  refine ⟨C, hC, fun Z g x ↦ ?_⟩
  -- Apply the bound with `r = 1`, since the product of the operator norms is at least `1`.
  simpa only [pow_zero, mul_one] using
    h_bound Z g x 1 zero_le_one fun γ _ _ ↦ (le_prod_opNorm _).1.trans_eq (one_mul _).symm

/-- If `k` has decay of order at least `13 (card n)³`, then the terms of the rational points in
`Z` in the kernel of `k ⊗ φ` are summable. -/
theorem summable_kernelTerm {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (Z : Set (U V.J)) (g x : G E s) :
    Summable fun γ : U V.J ↦ V.kernelTerm k φ (Z.indicator 1) g γ x := by
  obtain ⟨C, -, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le_height
    (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) φ hk
  exact Summable.of_enorm ((h_bound Z g x).trans_lt ENNReal.ofReal_lt_top).ne

/-- If `k` has decay of order at least `13 (card n)³`, then the values of `k ⊗ φ` at `x⁻¹ γ x`,
for the rational points `γ` with characteristic polynomial in `S`, are summable. -/
theorem summable_polyTerm {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C)
    (S : Set E[X]) (x : G E s) :
    Summable fun γ : U V.J ↦ V.polyTerm k φ S γ x := by
  simpa only [polyTerm_eq_kernelTerm_indicator] using V.summable_kernelTerm hB φ hk _ x x

/-- Let `‖k(g)‖ ‖g‖^B` be bounded with `B ≥ 13 (card n)³`, where `‖g‖` is the product of the
operator norms. Let `A` be a cusp frame of size `δ` for `V.move x`, the space with its point moved
by `x`. This is a nonzero rational isotropic subspace such that it and its orthogonal are spanned by
lattice vectors whose length bounds have product at most `δ`. If no `γ ∈ Z` stabilises this
subspace, then `∑_{γ ∈ Z} ‖(k ⊗ φ)(x⁻¹ γ x)‖` is at most `C (δ ^ card n * height x) ^ (4 *
numInfPlaces * card n ^ 2)`. Here `C` does not depend on `x`, `δ`, `A` or `Z`, and `height x` is
`1 / min(1, first minimum of V.move x)`. -/
theorem exists_tsum_enorm_kernelTerm_le_of_notMem {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ (x : G E s), ∀ δ ≥ (0 : ℝ), ∀ (A : (V.move x).CuspFrame δ) (Z : Set (U V.J)),
      (∀ γ ∈ Z, γ ∉ spanStabilizer V.J A.isotropicCols) →
      ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) x γ x‖ₑ ≤
        ENNReal.ofReal
          (C * (δ ^ card n * V.height x) ^ (4 * Core.numInfPlaces E * card n ^ 2)) := by
  set f : ℕ := Core.numInfPlaces E
  set d : ℕ := 4 * f * card n ^ 2
  obtain ⟨C, hC, h_bound⟩ :=
    V.exists_tsum_enorm_kernelTerm_le (add_le_of_thirteen_mul_cube_le card_pos hB) φ hk
  obtain ⟨-, h_compact, -⟩ := φ.property
  -- If `⟨y', γ y⟩ ≠ 0` for short lattice vectors, then `x⁻¹ γ x` is large at infinity, provided
  -- that its finite component lies in the support of `φ`.
  obtain ⟨c, hc, h_large⟩ := V.exists_one_le_pow_mul_prod_norm h_compact.isCompact
  refine ⟨C * (c ^ card n) ^ d, by positivity, fun x δ hδ A Z hZ ↦ ?_⟩
  have h_norm (γ : U V.J) (hγ : γ ∈ Z) (hφ : (φ : Gf E n → ℂ) (x⁻¹ * V.ratEmbed γ * x).2 ≠ 0) :
      1 ≤ (c * δ) ^ f * ∏ w : InfinitePlace E,
        ‖(((x⁻¹ * V.ratEmbed γ * x).1 w : GL n ℂ) : Matrix n n ℂ)‖ := by
    -- As `γ A ⊄ A = (A^⊥)^⊥`, some `⟨y', γ y⟩` is not zero, for a column `y` of `A.isotropicCols`
    -- and a column `y'` of `A.perpCols`.
    obtain ⟨i, j, hij⟩ : ∃ i j : n,
        star (A.perpCols.col i) ⬝ᵥ V.J *ᵥ (((γ : GL n E) : Matrix n n E) *ᵥ A.isotropicCols.col j) ≠
          0 := by
      by_contra! h_zero
      have h_prod : A.perpColsᴴ * (V.J * (((γ : GL n E) : Matrix n n E) * A.isotropicCols)) = 0 :=
        Matrix.ext h_zero
      exact hZ γ hγ (A.isIsotropicFrame.mem_spanStabilizer_iff.2 h_prod)
    obtain ⟨hX_mem, hX_short⟩ := A.col_isotropicCols_mem j
    obtain ⟨hY_mem, hY_short⟩ := A.col_perpCols_mem i
    have h_short : ‖(V.move x).archCoords (A.isotropicCols.col j)‖ * ‖(V.move x).archCoords
      (A.perpCols.col i)‖ ≤ δ :=
      (mul_le_mul hX_short hY_short (norm_nonneg _) ((norm_nonneg _).trans hX_short)).trans
        A.length_mul_le
    exact h_large x γ _ _ δ hX_mem hY_mem h_short (subset_tsupport _ hφ) hij
  calc ∑' γ : U V.J, ‖V.kernelTerm k φ (Z.indicator 1) x γ x‖ₑ
      ≤ ENNReal.ofReal (C * ((c * δ) ^ f) ^ (4 * card n ^ 3) * V.height x ^ d) :=
        h_bound Z x x ((c * δ) ^ f) (by positivity) h_norm
    _ = ENNReal.ofReal (C * (c ^ card n) ^ d * (δ ^ card n * V.height x) ^ d) := by ring_nf!

/-- If `k` has decay of order at least `13 (card n)³`, then the sum of the moduli of the values of
`k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ` with irreducible characteristic polynomial, is
bounded in `x`. -/
theorem exists_tsum_enorm_irreducibleTerm_le {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖((g w : GL n ℂ) : Matrix n n ℂ)‖) ^ B ≤ C) :
    ∃ C : ℝ, ∀ x : G E s, ∑' γ : U V.J, ‖V.irreducibleTerm k φ γ x‖ₑ ≤ ENNReal.ofReal C := by
  -- Either the height of `x` is bounded, or `x` is high in a cusp with an isotropic subspace,
  -- which no rational point with irreducible polynomial keeps.
  set d : ℕ := 4 * Core.numInfPlaces E * card n ^ 2
  obtain ⟨κ, -, h_cusp⟩ := exists_cuspFrame_of_height (s := s) (⊤ : OpenSubgroup (Gf E n))
  obtain ⟨C₀, hC₀, h_low⟩ := V.exists_tsum_enorm_kernelTerm_le_height
    (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) φ hk
  obtain ⟨C₁, -, h_moves⟩ := V.exists_tsum_enorm_kernelTerm_le_of_notMem hB φ hk
  refine ⟨max (C₀ * κ ^ d) (C₁ * κ ^ d), fun x ↦ ?_⟩
  have h_height : 0 < V.height x := V.height_pos x
  -- The equation `δ ^ card n * V.height x = κ` eliminates `κ`.
  obtain ⟨δ, hδ, rfl, h_frame⟩ := h_cusp V x
  simp only [irreducibleTerm, polyTerm_eq_kernelTerm_indicator]
  obtain h_one | h_one := le_total 1 δ
  · -- The height is bounded, so the bound by a power of the height suffices.
    refine (h_low _ x x).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_))
    gcongr
    exact V.height_le_pow_mul_height h_one x
  -- High in a cusp, a point with irreducible polynomial moves the isotropic subspace.
  obtain ⟨A, -⟩ := h_frame h_one
  exact (h_moves x δ hδ.le A _ fun γ hγ h_keeps ↦
    A.isIsotropicFrame.not_irreducible_charpoly A.ne_zero h_keeps hγ).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- Let `k` be a cusp kernel of order `B ≥ 13 (card n)³`: a minimal idempotent with `α ∗ k = k` for
some continuous compactly supported `α`, and with `‖g‖^(B+1) k` integrable and `‖g‖^B k` bounded,
where `‖g‖` is the product of the operator norms. Let `φ` be left invariant under the level `J`, an
open subgroup of `Gf E n`. Let `A` be a cusp frame of size `δ` for `V.move x`, the space with its
point moved by `x`. This is a nonzero rational isotropic subspace such that it and its orthogonal
are spanned by lattice vectors whose length bounds have product at most `δ`. Assume its radical is
covered: `N_A x ⊆ (Γ ∩ N_A) x Z_δ J`, with `Z_δ` the real `δ`-ball about `1`. Then the norm of the
sum of `(k ⊗ φ)(x⁻¹ γ x)` over the rational isometries `γ` that keep the subspace and have
characteristic polynomial in `S` is at most `C (δ ^ card n * height x) ^ (4 * numInfPlaces * card n
^ 2)`. Here `C` does not depend on `x`, `δ`, `A` or `S`, and `height x` is
`1 / min(1, first minimum of V.move x)`. -/
theorem exists_norm_partialKernel_spanStabilizer_le {B : ℕ} {k : GInf E s → ℂ}
    (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n)) (he : IsCuspKernel B k)
    {J : Subgroup (Gf E n)} [hJ : IsLevel J]
    (h_level : ∀ u ∈ J, ∀ y : Gf E n, (φ : Gf E n → ℂ) (u⁻¹ * y) = (φ : Gf E n → ℂ) y) :
    ∃ C : ℝ, ∀ (x : G E s), ∀ δ ≥ (0 : ℝ), ∀ A : (V.move x).CuspFrame δ,
      (V.move x).RadicalCovered A.isotropicCols δ J → ∀ S : Set E[X],
      ‖V.partialKernel k φ {γ : U V.J | γ ∈ spanStabilizer V.J A.isotropicCols ∧
          ((γ : GL n E) : Matrix n n E).charpoly ∈ S} x x‖ ≤
        C * (δ ^ card n * V.height x) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by
  set d : ℕ := 4 * Core.numInfPlaces E * card n ^ 2
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le_height
    (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) φ he.decay
  -- In a cusp of size `δ`, a bounded continuous function of level `J` that is fixed by `k` and
  -- invariant under the rational radical is at most `(δ / δ₀) ^ (card n * d)` times its bound.
  obtain ⟨δ₀, hδ₀, h_decay⟩ := exists_norm_le_of_radicalCovered (s := s) he (card n * d)
  refine ⟨C / δ₀ ^ (card n * d), fun x δ hδ A h_cover S ↦ ?_⟩
  set Z : Set (U V.J) :=
    {γ | γ ∈ spanStabilizer V.J A.isotropicCols ∧ ((γ : GL n E) : Matrix n n E).charpoly ∈ S}
  have hk : Measurable k := he.continuous.measurable
  have h_height : 0 < V.height x := V.height_pos x
  -- The rational radical keeps `Z`, since `ν γ` and `γ` have the same polynomial.
  have h_keeps (ν : U V.J) (hν : (ν, 1) ∈ dilationGroup A.isotropicCols) (γ : U V.J) :
    ν * γ ∈ Z ↔ γ ∈ Z := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      mul_mem_cancel_left (mem_spanStabilizer_of_mem_dilationGroup hν)]
    refine and_congr_right fun hγ ↦ ?_
    rw [A.isIsotropicFrame.charpoly_radical_mul hν hγ]
    exact Iff.rfl
  -- As a function of `g`, the partial kernel is bounded, of level `J` and fixed by `k`, hence
  -- continuous.
  let F (g : G E s) : ℂ := V.partialKernel k φ Z g x
  have hF_bound (g : G E s) : ‖F g‖ ≤ C * V.height x ^ d :=
    norm_tsum_le_of_tsum_enorm_le (by positivity) (h_bound Z g x)
  have hF_level : HasLevel F J := V.hasLevel_partialKernel h_level Z x
  -- Convolution with `k` fixes `F`, since the sums of moduli are bounded.
  have hF_fix : realConv k F = F :=
    V.realConv_partialKernel φ he.toIsIdempotentKernel fun g ↦ h_bound Z g x
  have hF_meas : Measurable F := by fun_prop [partialKernel]
  have hF_cont : Continuous F := by
    rw [← hF_fix]
    exact continuous_realConv ⟨J, hJ.isOpen⟩ ⟨hF_meas.stronglyMeasurable, _, hF_bound⟩ hF_level
      he.integrable
  calc ‖F x‖ ≤ (δ / δ₀) ^ (card n * d) * (C * V.height x ^ d) :=
        h_decay J V x δ A.isotropicCols hδ A.ne_zero A.isotropic h_cover F _ hF_cont hF_bound hF_fix
          hF_level
          fun ν hν g ↦ V.partialKernel_ratEmbed_mul φ (h_keeps ν hν) g x
    _ = C / δ₀ ^ (card n * d) * (δ ^ card n * V.height x) ^ d := by ring

/-- If `k` is a cusp kernel (a minimal idempotent kernel with decay, an integrable moment and a
reproducing function of compact support) of order at least `13 (card n)³`, then the sums of
`k ⊗ φ` at `x⁻¹ γ x` over the rational points `γ` with characteristic polynomial in `S` are
bounded uniformly in the point `x` and in the set `S` of polynomials. -/
theorem exists_norm_tsum_polyTerm_le {B : ℕ} {k : GInf E s → ℂ} (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B k) :
    ∃ D : ℝ, ∀ (x : G E s) (S : Set E[X]), ‖∑' γ : U V.J, V.polyTerm k φ S γ x‖ ≤ D := by
  -- Bound the sum by the height where this is bounded. High in a cusp, split it into the points
  -- that move the isotropic subspace and those that keep it.
  classical
  obtain ⟨J, hJ, h_level, -⟩ := TestFunction.exists_isLevel_invariant φ
  obtain ⟨κ, -, h_cusp⟩ :=
    exists_cuspFrame_of_height (s := s) (⟨J, hJ.isOpen⟩ : OpenSubgroup (Gf E n))
  set d : ℕ := 4 * Core.numInfPlaces E * card n ^ 2
  obtain ⟨C₀, hC₀, h_low⟩ := V.exists_tsum_enorm_kernelTerm_le_height
    (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) φ he.decay
  obtain ⟨C₁, hC₁, h_moves⟩ := V.exists_tsum_enorm_kernelTerm_le_of_notMem hB φ he.decay
  obtain ⟨C₂, h_keeps⟩ := V.exists_norm_partialKernel_spanStabilizer_le hB φ he h_level
  refine ⟨max (C₀ * κ ^ d) (C₂ * κ ^ d + C₁ * κ ^ d), fun x S ↦ ?_⟩
  have h_height : 0 < V.height x := V.height_pos x
  -- The equation `δ ^ card n * V.height x = κ` eliminates `κ`.
  obtain ⟨δ, hδ, rfl, h_frame⟩ := h_cusp V x
  let inS : Set (U V.J) := {γ | ((γ : GL n E) : Matrix n n E).charpoly ∈ S}
  have h_sum : ∑' γ : U V.J, V.polyTerm k φ S γ x = V.partialKernel k φ inS x x :=
    tsum_congr fun γ ↦ V.polyTerm_eq_kernelTerm_indicator k φ S γ x
  rw [h_sum]
  obtain h_one | h_one := le_total 1 δ
  · -- The height is bounded, so the bound by a power of the height suffices.
    have h_norm : ‖V.partialKernel k φ inS x x‖ ≤ C₀ * V.height x ^ d :=
      norm_tsum_le_of_tsum_enorm_le (by positivity) (h_low inS x x)
    refine le_max_of_le_left (h_norm.trans ?_)
    gcongr
    exact V.height_le_pow_mul_height h_one x
  -- High in a cusp, split the sum according to whether `γ` keeps the isotropic subspace.
  obtain ⟨A, h_cover⟩ := h_frame h_one
  let stab : Set (U V.J) := spanStabilizer V.J A.isotropicCols
  have h_split : V.partialKernel k φ inS x x =
      V.partialKernel k φ (stab ∩ inS) x x + V.partialKernel k φ (inS \ stab) x x := by
    simp only [partialKernel, ← (V.summable_kernelTerm hB φ he.decay _ x x).tsum_add
      (V.summable_kernelTerm hB φ he.decay _ x x)]
    refine tsum_congr fun γ ↦ ?_
    by_cases hγ : γ ∈ stab <;> simp [kernelTerm, Set.indicator, hγ]
  have h_move : ‖V.partialKernel k φ (inS \ stab) x x‖ ≤ C₁ * (δ ^ card n * V.height x) ^ d :=
    norm_tsum_le_of_tsum_enorm_le (by positivity) (h_moves x δ hδ.le A _ fun γ hγ ↦ hγ.2)
  rw [h_split]
  exact le_max_of_le_right (norm_add_le_of_le (h_keeps x δ hδ.le A h_cover S) h_move)

end Space

end New

end

end GrhPort4

-- Lib.Adelic.TraceFormula.FibreIntegral
section GrhPort5

/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open Set Topology Filter MeasureTheory Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The action of `Γ` on the test functions on `G` by conjugation through `j : Γ → G`. -/
def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

/-- The conjugate of the test function `f` by `g ∈ Γ` through `j : Γ → G` takes the value
`f ((j g)⁻¹ * x * j g)` at `x`. -/
lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).1 x = f.1 ((j g)⁻¹ * x * j g) := rfl

/-- The action of `Γ` on the test functions on `G` by conjugation through `j` is smooth: every test
function is fixed by the elements of a neighbourhood of `1`. -/
instance TestFunction.isSmoothRep_conjugate [WeaklyLocallyCompactSpace G] (j : Γ →ₜ* G) :
    IsSmoothRep (conjugate j) where
  eventually_fixed f :=
    ((j.continuous.prodMk j.continuous).tendsto' 1 1 (Prod.ext (map_one j) (map_one j))).eventually
      (IsSmoothRep.eventually_fixed (ρ := TestFunction.translate) f)

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value of a test function at a point, as a linear form. -/
def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.1 x := rfl
lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.1 :=
  f.2.1

lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.1 :=
  f.2.2.1

/-- A test function is integrable for every measure that is finite on compact sets. -/
lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.1 μ :=
  (isLocallyConstant f).continuous.integrable_of_hasCompactSupport (hasCompactSupport f)

variable [T2Space Y] [T2Space Z]

/-- The product `(y, z) ↦ a y * b z` of two test functions. -/
def TestFunction.tensor (a : TestFunction Y) (b : TestFunction Z) : TestFunction (Y × Z) :=
  ⟨fun p : Y × Z ↦ a.1 p.1 * b.1 p.2,
    ((isLocallyConstant a).comp_continuous continuous_fst).mul
      ((isLocallyConstant b).comp_continuous continuous_snd),
    HasCompactSupport.intro ((hasCompactSupport a).isCompact.prod (hasCompactSupport b).isCompact)
      fun p hp ↦ by
      rcases not_and_or.1 hp with ha | hb
      · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hb, mul_zero],
    subset_univ _⟩

/-- The product of the test functions `a` and `b` takes the value `a y * b z` at `(y, z)`. -/
lemma TestFunction.tensor_apply (a : TestFunction Y) (b : TestFunction Z) (y : Y) (z : Z) :
    (tensor a b).1 (y, z) = a.1 y * b.1 z := rfl

/-- The test function `z ↦ Ψ (y, z)`. -/
def TestFunction.partialApply (Ψ : TestFunction (Y × Z)) (y : Y) : TestFunction Z :=
  ⟨fun z : Z ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.snd (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_snd⟩

/-- For a test function `Ψ` on `Y × Z`, the function `y ↦ Ψ (y, z)` is integrable for every measure
that is finite on compact sets. -/
lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.1 (y, z)) μ :=
  TestFunction.integrable ⟨fun y : Y ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.fst (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_fst⟩ μ

/-- The characteristic function of a compact open set. -/
noncomputable def TestFunction.setIndicator {V : Set Y} (hV_open : IsOpen V)
    (hV_compact : IsCompact V) : TestFunction Y :=
  ⟨V.indicator 1,
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant,
    HasCompactSupport.intro hV_compact fun _ hy ↦ indicator_of_notMem hy _, subset_univ _⟩

/-- The characteristic function of `V`, as a test function, is `V.indicator 1`. -/
lemma TestFunction.setIndicator_apply {V : Set Y} (hV_open : IsOpen V) (hV_compact : IsCompact V)
    (y : Y) : (setIndicator hV_open hV_compact).1 y = V.indicator 1 y := rfl

end Space

section Extension

/-- In a locally compact non-archimedean group, a compact open set lies between any compact set and
any open set containing it. -/
lemma exists_isCompact_isOpen_superset_subset {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {S U : Set G} (hS : IsCompact S)
    (hU : IsOpen U) (hSU : S ⊆ U) : ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ S ⊆ V ∧ V ⊆ U := by
  -- Take `V = S M` for a small compact open subgroup `M`.
  obtain ⟨N, hN, hSN⟩ := compact_open_separated_mul_right hS hU hSU
  obtain ⟨N', hN'_compact, hN'⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨M, hM⟩ : ∃ M : OpenSubgroup G, (M : Set G) ⊆ N ∩ N' :=
    NonarchimedeanGroup.is_nonarchimedean (N ∩ N') (inter_mem hN hN')
  have hM_compact : IsCompact (M : Set G) :=
    hN'_compact.of_isClosed_subset M.isClosed (hM.trans inter_subset_right)
  exact ⟨S * (M : Set G), M.isOpen.mul_left, hS.mul hM_compact, subset_mul_left S M.one_mem,
    (mul_subset_mul_left (hM.trans inter_subset_left)).trans hSN⟩

/-- A compact open subset of a closed subset `C` of a locally compact Hausdorff non-archimedean
group is cut out by a compact open subset of the group. -/
lemma exists_isCompact_isOpen_preimage_eq {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    {A : Set C} (hA_open : IsOpen A) (hA_compact : IsCompact A) :
    ∃ V : Set G, IsOpen V ∧ IsCompact V ∧ ∀ x : C, (x : G) ∈ V ↔ x ∈ A := by
  have h_rest : IsClosed (Subtype.val '' Aᶜ) := hC.isClosedMap_subtype_val _ hA_open.isClosed_compl
  have h_disjoint : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  obtain ⟨V, hV_open, hV_compact, h_subset_V, hV_subset⟩ :=
    exists_isCompact_isOpen_superset_subset (hA_compact.image continuous_subtype_val)
      h_rest.isOpen_compl h_disjoint.subset_compl_right
  exact ⟨V, hV_open, hV_compact, fun x ↦
    ⟨fun hx ↦ by_contra fun h_notMem ↦ hV_subset hx ⟨x, h_notMem, rfl⟩,
      fun hx ↦ h_subset_V ⟨x, hx, rfl⟩⟩⟩

/-- A test function on a closed subset `C` of a locally compact Hausdorff non-archimedean group is
the restriction of a test function on the group. -/
theorem TestFunction.exists_extension {G : Type} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [WeaklyLocallyCompactSpace G] {C : Set G} (hC : IsClosed C)
    (F : TestFunction C) : ∃ f : TestFunction G, ∀ x : C, f.1 x = F.1 x := by
  classical
  -- `F` takes finitely many values; extend its part on each level set and add up.
  obtain ⟨hF_const, hF_compact, -⟩ := F.2
  have h_part (c : ℂ) : ∃ a : TestFunction G, ∀ x : C, a.1 x = if F.1 x = c then c else 0 := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, fun x ↦ (ite_self 0).symm⟩
    have h_level : IsCompact {x : C | F.1 x = c} :=
      hF_compact.isCompact.of_isClosed_subset (hF_const.isClosed_fiber c) fun x hx ↦
        subset_tsupport _ (ne_of_eq_of_ne hx hc)
    obtain ⟨V, hV_open, hV_compact, hV⟩ :=
      exists_isCompact_isOpen_preimage_eq hC (hF_const.isOpen_fiber c) h_level
    exact ⟨c • setIndicator hV_open hV_compact, fun x ↦ by
      simp [setIndicator_apply, indicator_apply, hV x]⟩
  choose a ha using h_part
  obtain ⟨values, h_values⟩ := hF_compact.isCompact.elim_finite_subcover _ hF_const.isOpen_fiber
    fun x _ ↦ mem_iUnion.2 ⟨F.1 x, rfl⟩
  refine ⟨∑ c ∈ values, a c, fun x ↦ ?_⟩
  suffices F.1 x ∉ values → F.1 x = 0 by simpa [ha, ite_eq_left_iff, eq_comm]
  exact fun h_notMem ↦ image_eq_zero_of_notMem_tsupport fun hx ↦
    h_notMem (by simpa using h_values hx)

end Extension

/-! ### Invariant distributions -/
open New.TestFunction

/-- `I` is an invariant distribution on `C`: a linear form on the test functions on `G` that is
invariant under conjugation by `Γ` and depends only on the restriction to `C`. -/
structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where
  /-- `I` is invariant under conjugation by `Γ`. -/
  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f
  /-- `I` kills the test functions that vanish on `C`. -/
  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.1 y = 0) → I f = 0

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ} [WeaklyLocallyCompactSpace G]
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

/-- An invariant distribution `I` on `C`, for conjugation by `Γ` through `j`, takes the same value
at a test function and at the mean of its conjugates over a compact subgroup `L` of `Γ`. -/
lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f :=
  map_compactMean_of_const I fun l _ ↦ hI.map_conjugate l f

/-- Let `κ` be a finite family in `Γ` and `φ` a test function on `G`. Suppose that, for each `k` in
the compact subgroup `K`, the right translates of `φ` by the elements `j (κ i * k)` sum to zero.
Then the mean `ψ` of the conjugates of `φ` over `K` satisfies `∑ i, ψ (x * j (κ i)) = 0`. -/
lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).1 (x * j (κ i)) = 0 := by
  -- The sum of the values at the points `x * j (κ i)` kills every conjugate of `φ` under `K`.
  have h_mean : (∑ i : ι, eval (x * j (κ i))) (compactMean (conjugate j) K φ) = 0 := by
    refine map_compactMean_of_const _ fun k hk ↦ ?_
    have h_eval : ∑ i : ι, eval ((j k)⁻¹ * x) (translate (1, j (κ i * k)) φ) = 0 := by
      rw [← map_sum, h_sum k hk, map_zero]
    rw [LinearMap.sum_apply, ← h_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_apply, conjugate_apply, translate_apply, inv_one, one_mul, map_mul, mul_assoc]
  simpa only [LinearMap.sum_apply, eval_apply] using h_mean

end Mean

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

section Haar

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {Y : Type} [TopologicalSpace Y] [T2Space Y]

omit [T2Space Γ] [T2Space Y] in
/-- There is an open subgroup of `Γ` whose elements fix a given test function `Ψ` on `Γ × Y` under
right translation in the first variable. -/
lemma TestFunction.exists_isOpen_subgroup_forall_mul_right_eq (Ψ : TestFunction (Γ × Y)) :
    ∃ S : Subgroup Γ, IsOpen (S : Set Γ) ∧
      ∀ o ∈ S, ∀ (g : Γ) (y : Y), Ψ.1 (g * o, y) = Ψ.1 (g, y) := by
  let S : Subgroup Γ :=
    { carrier := {o : Γ | ∀ (g : Γ) (y : Y), Ψ.1 (g * o, y) = Ψ.1 (g, y)}
      one_mem' := fun g y ↦ by rw [mul_one]
      mul_mem' := fun ha hb g y ↦ by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g y ↦ by rw [← ha, inv_mul_cancel_right] }
  have h_const : IsLocallyConstant fun (o : Γ) (p : Γ × Y) ↦ Ψ.1 (p.1 * o, p.2) :=
    schwartzBruhat.isLocallyConstant_curry Ψ.2 (fun (o : Γ) (p : Γ × Y) ↦ (p.1 * o, p.2))
      (fun (o : Γ) (p : Γ × Y) ↦ (p.1 * o⁻¹, p.2)) (fun o p ↦ by rw [mul_inv_cancel_right])
  refine ⟨S, S.isOpen_of_mem_nhds (g := 1) ?_, fun o ho ↦ ho⟩
  filter_upwards [h_const.eventually_eq 1] with o ho g y using by simpa using congrFun ho (g, y)

/-- If `Γ` has a compact open subgroup `K`, every test function on `Γ × Y` is a finite sum of
products `(g, y) ↦ 1_{a O} g * ψ y`, for one compact open subgroup `O`, cosets `a O` and test
functions `ψ` on `Y`; here `tensor` is the product, `indicator _ _` is the characteristic function
of the compact open subgroup `O`, and `translate (a, 1) (indicator _ _)` is the characteristic
function of `a O`. -/
lemma TestFunction.exists_eq_sum_tensor {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ))
    (hK_compact : IsCompact (K : Set Γ)) (Ψ : TestFunction (Γ × Y)) :
    ∃ (O : Subgroup Γ) (hO_open : IsOpen (O : Set Γ)) (hO_compact : IsCompact (O : Set Γ))
      (cosets : Finset (Γ ⧸ O)) (ψ : Γ ⧸ O → TestFunction Y),
      Ψ = ∑ q ∈ cosets, tensor (translate (q.out, 1) (indicator hO_open hO_compact)) (ψ q) := by
  classical
  -- Let `O` be an open subgroup of `K` whose right translations fix `Ψ`. The support of `Ψ`
  -- meets finitely many cosets of `O`.
  obtain ⟨S, hS_open, hS_fixes⟩ := exists_isOpen_subgroup_forall_mul_right_eq Ψ
  let O : Subgroup Γ := K ⊓ S
  have hO_open : IsOpen (O : Set Γ) := hK_open.inter hS_open
  have hO_compact : IsCompact (O : Set Γ) :=
    hK_compact.inter_right (S.isClosed_of_isOpen hS_open)
  have : DiscreteTopology (Γ ⧸ O) := QuotientGroup.discreteTopology hO_open
  have h_finite : ((fun p : Γ × Y ↦ (p.1 : Γ ⧸ O)) '' tsupport Ψ.1).Finite :=
    ((hasCompactSupport Ψ).isCompact.image (by fun_prop)).finite_of_discrete
  let cosets : Finset (Γ ⧸ O) := h_finite.toFinset
  refine ⟨O, hO_open, hO_compact, cosets, fun q : Γ ⧸ O ↦ partialApply Ψ q.out, ?_⟩
  ext ⟨g, y⟩
  have h_out : Ψ.1 ((g : Γ ⧸ O).out, y) = Ψ.1 (g, y) := by
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O g
    rw [ho, hS_fixes o (Subgroup.mem_inf.1 o.2).2]
  have h_term (q : Γ ⧸ O) :
      (tensor (translate (q.out, 1) (indicator hO_open hO_compact)) (partialApply Ψ q.out)).1
        (g, y) = if (g : Γ ⧸ O) = q then Ψ.1 (q.out, y) else 0 := by
    rw [tensor_apply, translate_apply, mul_one]
    change (O : Set Γ).indicator 1 (q.out⁻¹ * g) * Ψ.1 (q.out, y) = _
    simp [indicator_apply, ← QuotientGroup.eq, eq_comm]
  suffices Ψ.1 (g, y) = if (g : Γ ⧸ O) ∈ cosets then Ψ.1 (g, y) else 0 by simpa [h_term, h_out]
  rw [eq_comm, ite_eq_left_iff]
  exact fun h_notMem ↦ (image_eq_zero_of_notMem_tsupport fun hp ↦
    h_notMem (h_finite.mem_toFinset.2 ⟨(g, y), hp, rfl⟩)).symm

/-- **Uniqueness of Haar measure, with a parameter.** Let the group `Γ` have a compact open subgroup
`K`, and let `Λ` be a linear form on the test functions (locally constant, of compact support) on
`Γ × Y` that is invariant under left translations in the first variable and kills the functions
that vanish on `Γ × X`. Then `Λ Ψ = 0` if the integral of `Ψ (·, y)` for a left Haar measure `μ`
vanishes for each `y ∈ X`. -/
theorem TestFunction.map_eq_zero_of_integral_eq_zero [MeasurableSpace Γ] [BorelSpace Γ]
    {K : Subgroup Γ} (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {X : Set Y} {Λ : TestFunction (Γ × Y) →ₗ[ℂ] ℂ}
    (h_left : ∀ (a : Γ) (Ψ Ψ' : TestFunction (Γ × Y)),
      (∀ (g : Γ) (y : Y), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) → Λ Ψ' = Λ Ψ)
    (h_zero : ∀ Ψ : TestFunction (Γ × Y), (∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) → Λ Ψ = 0)
    {Ψ : TestFunction (Γ × Y)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0) : Λ Ψ = 0 := by
  -- Write `Ψ = ∑ 1_{a O} ⊗ ψ_a`. Then `Λ Ψ = Λ (∑ 1_O ⊗ ψ_a)`, and `vol O * ∑ ψ_a` is the
  -- integral of `Ψ` over `Γ`.
  obtain ⟨O, hO_open, hO_compact, cosets, ψ, rfl⟩ := exists_eq_sum_tensor hK_open hK_compact Ψ
  set e : TestFunction Γ := indicator hO_open hO_compact
  have h_integral (a : Γ) : ∫ g : Γ, (translate (a, 1) e).1 g ∂μ = μ.real O := by
    simp only [translate_apply, mul_one, integral_mul_left_eq_self e.1 a⁻¹]
    exact (integral_indicator_const (1 : ℂ) hO_open.measurableSet).trans (by simp)
  have h_vol : (μ.real O : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| ENNReal.toReal_ne_zero.2
    ⟨hO_open.measure_ne_zero μ ⟨1, O.one_mem⟩, hO_compact.measure_ne_top⟩
  have h_sum (y : Y) (hy : y ∈ X) : ∑ q ∈ cosets, (ψ q).1 y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left h_vol
    calc (μ.real O : ℂ) * ∑ q ∈ cosets, (ψ q).1 y
        = ∑ q ∈ cosets, ∫ g : Γ, (translate (q.out, 1) e).1 g * (ψ q).1 y ∂μ := by
          simp only [integral_mul_const, h_integral, Finset.mul_sum]
      _ = ∫ g : Γ, ∑ q ∈ cosets, (translate (q.out, 1) e).1 g * (ψ q).1 y ∂μ :=
          (integral_finsetSum _ fun q _ ↦ (TestFunction.integrable _ μ).mul_const _).symm
      _ = 0 := by simpa [tensor_apply] using hΨ y hy
  calc Λ (∑ q ∈ cosets, tensor (translate (q.out, 1) e) (ψ q))
      = Λ (∑ q ∈ cosets, tensor e (ψ q)) := by
        simp only [map_sum]
        exact Finset.sum_congr rfl fun q _ ↦ h_left q.out _ _ fun g y ↦ by
          simp [tensor_apply, translate_apply]
    _ = 0 := h_zero _ fun g y hy ↦ by simp [tensor_apply, ← Finset.mul_sum, h_sum y hy]

end Haar

/-! ### Step 1: slices and images -/

/-- `X` is a slice of the closed set `C ⊆ G` for conjugation by `Γ` through `j`: the map
`(g, y) ↦ g y g⁻¹` takes `Γ × X` onto `C`, its fibres are the orbits `{(g h, h⁻¹ y h) | h ∈ H}` of
the closed subgroup `H`, and it is open in the sense of `eventually_exists_conj_mem`. -/
structure IsSlice (j : Γ →ₜ* G) (H : Subgroup Γ) (C X : Set G) : Prop where
  /-- `H` is closed. -/
  isClosed_subgroup : IsClosed (H : Set Γ)
  /-- `C` is closed. -/
  isClosed : IsClosed C
  /-- `C` is the set of the conjugates of the elements of `X`. -/
  mem_iff : ∀ x : G, x ∈ C ↔ ∃ g : Γ, (j g)⁻¹ * x * j g ∈ X
  /-- A conjugate of an element of `X` lies in `X` exactly if the conjugating element is in `H`. -/
  conj_mem_iff : ∀ y ∈ X, ∀ g : Γ, (j g)⁻¹ * y * j g ∈ X ↔ g ∈ H
  /-- For every neighbourhood `O` of `1` in `Γ`, the points of `C` near a point of `X` are conjugate
  into `X` by elements of `O`. -/
  eventually_exists_conj_mem :
    ∀ O ∈ 𝓝 (1 : Γ), ∀ y ∈ X, ∀ᶠ x : G in 𝓝[C] y, ∃ o ∈ O, (j o)⁻¹ * x * j o ∈ X

omit [IsTopologicalGroup G] [T2Space G] in
/-- The set `C` of the conjugates of the elements of a slice `X` is stable under conjugation by
`Γ`. -/
lemma IsSlice.conj_mem {j : Γ →ₜ* G} {H : Subgroup Γ} {C X : Set G} (hX : IsSlice j H C X) {x : G}
    (hx : x ∈ C) (a : Γ) : (j a)⁻¹ * x * j a ∈ C := by
  obtain ⟨g, hg⟩ := (hX.mem_iff x).1 hx
  exact (hX.mem_iff _).2 ⟨a⁻¹ * g, by simpa [mul_assoc] using hg⟩

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

/-- The integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` of `(g, y)`, for a measure `ν` on
`H`; here `h` acts on `y` through `j`. -/
noncomputable def fibreIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ∂ν

/-- `f` is an image of `Ψ`: its value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ`
over the `H`-orbit of `(g, y)`. -/
def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.1 (j g * y * (j g)⁻¹) = fibreIntegral j ν Ψ g y

variable {j : Γ →ₜ* G} {H : Subgroup Γ} {ν : Measure H} {C X : Set G}
  {Ψ Ψ' : TestFunction (Γ × G)} {f f' : TestFunction G} {I : TestFunction G →ₗ[ℂ] ℂ}

/-- The integral `fibreIntegral j ν Ψ g y` of a test function `Ψ` over the orbit
`{(g h, h⁻¹ y h) | h ∈ H}` is locally constant in `(g, y)`. -/
lemma isLocallyConstant_fibreIntegral [IsTopologicalGroup G] [IsTopologicalGroup Γ]
    (Ψ : TestFunction (Γ × G)) :
    IsLocallyConstant fun p : Γ × G ↦ fibreIntegral j ν Ψ p.1 p.2 := by
  -- The integrand, as a function of `h`, is itself locally constant in `(g, y)`.
  let orbit : Γ × G → Γ → Γ × G := fun p h ↦ (p.1 * h, (j h)⁻¹ * p.2 * j h)
  have h_const : IsLocallyConstant fun (p : Γ × G) (h : Γ) ↦ Ψ.1 (orbit p h) :=
    schwartzBruhat.isLocallyConstant_curry Ψ.2 (f := orbit) (g := fun (p q : Γ × G) ↦ p.1⁻¹ * q.1)
      (fun p h ↦ inv_mul_cancel_left p.1 h) (by fun_prop) (by fun_prop)
  exact h_const.comp fun u : Γ → ℂ ↦ ∫ h : H, u h ∂ν

/-- If the integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` is not zero, then `g y g⁻¹` is
`g' y' g'⁻¹` for a point `(g', y')` in the support of `Ψ`. -/
lemma mem_image_tsupport_of_fibreIntegral_ne_zero {g : Γ} {y : G}
    (h_ne : fibreIntegral j ν Ψ g y ≠ 0) :
    j g * y * (j g)⁻¹ ∈ (fun p : Γ × G ↦ j p.1 * p.2 * (j p.1)⁻¹) '' tsupport Ψ.1 := by
  obtain ⟨h, hΨ⟩ : ∃ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ≠ 0 := by
    by_contra! h_all
    exact h_ne (by simp only [fibreIntegral, h_all, integral_zero])
  exact ⟨(g * h, (j h)⁻¹ * y * j h), subset_tsupport _ hΨ, by simp [mul_assoc]⟩

lemma IsImage.smul (hf : IsImage j ν X Ψ f) (c : ℂ) : IsImage j ν X (c • Ψ) (c • f) :=
  fun g y hy ↦ by simp [hf g y hy, fibreIntegral, integral_const_mul]

/-- Let `f` be an image of `Ψ` (its value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the
`H`-orbit of `(g, y)`), and let `Ψ'` be the left translate of `Ψ` by `a` in the first variable. Then
the conjugate `x ↦ f (a⁻¹ x a)` is an image of `Ψ'`. -/
lemma IsImage.conjugate [IsTopologicalGroup G] [T2Space G] (hf : IsImage j ν X Ψ f) {a : Γ}
    (h_left : ∀ (g : Γ) (y : G), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) :
    IsImage j ν X Ψ' (conjugate j a f) := by
  intro g y hy
  have h_conj : (j a)⁻¹ * (j g * y * (j g)⁻¹) * j a = j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹ := by
    simp [mul_assoc]
  calc (TestFunction.conjugate j a f).1 (j g * y * (j g)⁻¹)
      = f.1 (j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹) := by rw [conjugate_apply, h_conj]
    _ = fibreIntegral j ν Ψ (a⁻¹ * g) y := hf (a⁻¹ * g) y hy
    _ = fibreIntegral j ν Ψ' g y := by simp only [fibreIntegral, h_left, mul_assoc]

/-- Let `X` be a slice, so that `H` conjugates `X` into itself. If `Ψ` vanishes on `Γ × X`, then its
integrals over the `H`-orbits in `Γ × X` vanish, that is, `0` is an image of `Ψ`. -/
lemma IsSlice.isImage_zero (hX : IsSlice j H C X) (h_zero : ∀ g : Γ, ∀ y ∈ X, Ψ.1 (g, y) = 0) :
    IsImage j ν X Ψ 0 := by
  intro g y hy
  simp [fibreIntegral, fun h : H ↦ h_zero (g * h) _ ((hX.conj_mem_iff y hy h).2 h.2)]

/-- Let `X` be a slice of `C`, so that `C` consists of the conjugates of the elements of `X`. Two
images `f` and `f'` of `Ψ` agree on `C`, since both are given there by the integrals of `Ψ` over
`H`-orbits. Hence an invariant distribution `I` on `C`, a linear form that is invariant under
conjugation and depends only on the restriction to `C`, has the same value on them. -/
lemma IsInvariantDistribution.eq_of_isImage [IsTopologicalGroup G] [T2Space G]
    (hI : IsInvariantDistribution j C I)
    (hX : IsSlice j H C X) (hf : IsImage j ν X Ψ f) (hf' : IsImage j ν X Ψ f') : I f = I f' := by
  rw [← sub_eq_zero, ← map_sub]
  refine hI.eq_zero _ fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := (hX.mem_iff x).1 hx
  have hx_conj : x = j g * ((j g)⁻¹ * x * j g) * (j g)⁻¹ := by group
  rw [Submodule.coe_sub, Pi.sub_apply, hx_conj, hf g _ hg, hf' g _ hg, sub_self]

variable [IsTopologicalGroup Γ] [BorelSpace Γ] [ν.IsHaarMeasure]

/-- For a left Haar measure `ν` on `H`, the integral of `Ψ` over the orbit
`{(g h, h⁻¹ y h) | h ∈ H}` does not change when `(g, y)` is replaced by another point
`(g a, a⁻¹ y a)` of the orbit. -/
lemma fibreIntegral_mul_conj (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) (a : H) :
    fibreIntegral j ν Ψ (g * a) ((j a)⁻¹ * y * j a) = fibreIntegral j ν Ψ g y := by
  simpa [fibreIntegral, mul_assoc] using
    integral_mul_left_eq_self (μ := ν) (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) a

/-- For a closed subgroup `H` and a Haar measure `ν` on it, a test function on `Γ × G` is integrable
along the orbit `h ↦ (g h, h⁻¹ y h)`. -/
lemma TestFunction.integrable_mul_conj [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) :
    Integrable (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ν := by
  obtain ⟨h_const, h_compact, -⟩ :
      (fun h : Γ ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ∈ TestFunction Γ :=
    schwartzBruhat.comp Ψ.2 (fun p : Γ × G ↦ g⁻¹ * p.1) (fun h ↦ inv_mul_cancel_left g h)
      (mapsTo_univ _ _) (by fun_prop) (by fun_prop)
  exact (h_const.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (h_compact.comp_isClosedEmbedding hH.isClosedEmbedding_subtypeVal)

/-- Let `H` be closed, and let `f` and `f'` be images of `Ψ` and `Ψ'` (their values at `g y g⁻¹`,
for `y ∈ X`, are the integrals over the `H`-orbit of `(g, y)`). Then `f + f'` is an image of
`Ψ + Ψ'`. -/
lemma IsImage.add [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (hf : IsImage j ν X Ψ f)
    (hf' : IsImage j ν X Ψ' f') : IsImage j ν X (Ψ + Ψ') (f + f') := by
  intro g y hy
  simp only [Submodule.coe_add, Pi.add_apply, hf g y hy, hf' g y hy, fibreIntegral]
  exact (integral_add (integrable_mul_conj hH Ψ g y) (integrable_mul_conj hH Ψ' g y)).symm

/-- Let `X` be a slice. The integral of `Ψ` over the `H`-orbit of `(g, g⁻¹ x g)` is the same for all
`g` that conjugate `x` into `X`, since two such `g` differ by an element of `H`. -/
lemma IsSlice.fibreIntegral_conj_eq (hX : IsSlice j H C X) (Ψ : TestFunction (Γ × G)) {x : G}
    {g g' : Γ} (hg : (j g)⁻¹ * x * j g ∈ X) (hg' : (j g')⁻¹ * x * j g' ∈ X) :
    fibreIntegral j ν Ψ g' ((j g')⁻¹ * x * j g') = fibreIntegral j ν Ψ g ((j g)⁻¹ * x * j g) := by
  have h_conj : (j (g⁻¹ * g'))⁻¹ * ((j g)⁻¹ * x * j g) * j (g⁻¹ * g') = (j g')⁻¹ * x * j g' := by
    simp [mul_assoc]
  have h_mem : g⁻¹ * g' ∈ H := (hX.conj_mem_iff _ hg (g⁻¹ * g')).1 (by rwa [h_conj])
  rw [← fibreIntegral_mul_conj Ψ g ((j g)⁻¹ * x * j g) ⟨g⁻¹ * g', h_mem⟩, h_conj,
    mul_inv_cancel_left]

/-- Let `X` be a slice of `C` (the conjugates of `X` make up `C`, and nearby points of `C` are
conjugated into `X` by elements near `1`), and for each `x ∈ C` let `g x` conjugate `x` into `X` (no
continuity of `g` is assumed). The integral of `Ψ` over the `H`-orbit of `(g x, (g x)⁻¹ x (g x))` is
a locally constant function of `x`. -/
lemma IsSlice.isLocallyConstant_fibreIntegral_conj [IsTopologicalGroup G] (hX : IsSlice j H C X)
    (Ψ : TestFunction (Γ × G)) {g : C → Γ} (hg : ∀ x : C, (j (g x))⁻¹ * x * j (g x) ∈ X) :
    IsLocallyConstant fun x : C ↦ fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x)) := by
  -- A point `x` near `x₀` is conjugated into `X` by some `g x₀ * o` with `o` near `1`, and the
  -- integral over the orbit is locally constant in `(o, x)`.
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  let Φ : Γ × C → ℂ := fun p ↦
    fibreIntegral j ν Ψ (g x₀ * p.1) ((j (g x₀ * p.1))⁻¹ * p.2 * j (g x₀ * p.1))
  have hΦ : IsLocallyConstant Φ :=
    (isLocallyConstant_fibreIntegral Ψ).comp_continuous
      (f := fun p : Γ × C ↦ (g x₀ * p.1, (j (g x₀ * p.1))⁻¹ * p.2 * j (g x₀ * p.1))) (by fun_prop)
  obtain ⟨O, hO, V, hV, hΦ_near⟩ :
      ∃ O ∈ 𝓝 (1 : Γ), ∃ V ∈ 𝓝 x₀, O ×ˢ V ⊆ {p : Γ × C | Φ p = Φ (1, x₀)} :=
    mem_nhds_prod_iff.1 (hΦ.eventually_eq (1, x₀))
  have h_tendsto : Tendsto (fun x : C ↦ (j (g x₀))⁻¹ * x * j (g x₀)) (𝓝 x₀)
      (𝓝[C] ((j (g x₀))⁻¹ * x₀ * j (g x₀))) :=
    tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto (by fun_prop) x₀,
      .of_forall fun x ↦ hX.conj_mem x.2 (g x₀)⟩
  have h_section : ∀ᶠ x : C in 𝓝 x₀, ∃ o ∈ O, (j o)⁻¹ * ((j (g x₀))⁻¹ * x * j (g x₀)) * j o ∈ X :=
    h_tendsto.eventually (hX.eventually_exists_conj_mem O hO _ (hg x₀))
  filter_upwards [hV, h_section] with x hx ⟨o, ho, hox⟩
  have h_mem : (j (g x₀ * o))⁻¹ * x * j (g x₀ * o) ∈ X := by simpa [mul_assoc] using hox
  calc fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x))
      = Φ (o, x) := hX.fibreIntegral_conj_eq Ψ h_mem (hg x)
    _ = Φ (1, x₀) := hΦ_near (mk_mem_prod ho hx)
    _ = _ := by simp only [Φ, mul_one]

section Main

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  {H : Subgroup Γ} [BorelSpace Γ]
  {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {j : Γ →ₜ* G} {C X : Set G}

/-- **Images.** Let `X` be a slice of `C` for conjugation by `Γ`: the map `(g, y) ↦ g y g⁻¹` from
`Γ × X` onto `C` is open, and its fibres are the orbits of the closed subgroup `H` of `Γ`. For a
Haar measure `ν` on `H`, every test function `Ψ` on `Γ × G` has an image: a test function `f` on `G`
whose value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the orbit of `(g, y)`. -/
theorem IsSlice.exists_isImage (hX : IsSlice j H C X) (ν : Measure H) [ν.IsHaarMeasure]
    (Ψ : TestFunction (Γ × G)) : ∃ f : TestFunction G, IsImage j ν X Ψ f := by
  -- Choose `g x` conjugating `x ∈ C` into `X`, and integrate over the orbit of
  -- `(g x, (g x)⁻¹ x (g x))`.
  choose g hg using fun x : C ↦ (hX.mem_iff x).1 x.2
  let F : C → ℂ := fun x ↦ fibreIntegral j ν Ψ (g x) ((j (g x))⁻¹ * x * j (g x))
  have hF_compact : HasCompactSupport F := by
    let S : Set G := (fun p : Γ × G ↦ j p.1 * p.2 * (j p.1)⁻¹) '' tsupport Ψ.1
    have hS_compact : IsCompact S := (hasCompactSupport Ψ).isCompact.image (by fun_prop)
    have h_support (x : C) (h_ne : F x ≠ 0) : (x : G) ∈ S := by
      simpa [S, mul_assoc] using mem_image_tsupport_of_fibreIntegral_ne_zero h_ne
    exact HasCompactSupport.of_support_subset_isCompact
      (hX.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS_compact) h_support
  let F' : TestFunction C :=
    ⟨F, hX.isLocallyConstant_fibreIntegral_conj Ψ hg, hF_compact, subset_univ _⟩
  obtain ⟨f, hf⟩ : ∃ f : TestFunction G, ∀ x : C, f.1 x = F x := exists_extension hX.isClosed F'
  refine ⟨f, fun a y hy ↦ ?_⟩
  have h_conj : (j a)⁻¹ * (j a * y * (j a)⁻¹) * j a = y := by group
  have h_mem : (j a)⁻¹ * (j a * y * (j a)⁻¹) * j a ∈ X := by rwa [h_conj]
  let x : C := ⟨j a * y * (j a)⁻¹, (hX.mem_iff _).2 ⟨a, h_mem⟩⟩
  calc f.1 x = F x := hf x
    _ = fibreIntegral j ν Ψ a ((j a)⁻¹ * x * j a) := hX.fibreIntegral_conj_eq Ψ h_mem (hg x)
    _ = fibreIntegral j ν Ψ a y := by rw [h_conj]

/-! ### Step 2: invariant distributions on images -/

/-- Let `X` be a slice of `C` and `I` an invariant distribution on `C` (a linear form on the test
functions on `G`, invariant under conjugation by `Γ` and depending only on the restriction to `C`).
There is a linear form `Λ` on the test functions on `Γ × G` such that `Λ Ψ = I f` for every image
`f` of `Ψ` under integration over the fibres of `Γ × X → C`. -/
lemma IsInvariantDistribution.exists_linearMap_eq_of_isImage [T2Space Γ]
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ Λ : TestFunction (Γ × G) →ₗ[ℂ] ℂ,
      ∀ (Ψ : TestFunction (Γ × G)) (f : TestFunction G), IsImage j ν X Ψ f → Λ Ψ = I f := by
  choose image h_image using hX.exists_isImage ν
  have h_eq {Ψ : TestFunction (Γ × G)} {f : TestFunction G} (hf : IsImage j ν X Ψ f) :
      I (image Ψ) = I f := hI.eq_of_isImage hX (h_image Ψ) hf
  have h_add (Ψ Ψ' : TestFunction (Γ × G)) : I (image (Ψ + Ψ')) = I (image Ψ) + I (image Ψ') := by
    rw [h_eq ((h_image Ψ).add hX.isClosed_subgroup (h_image Ψ')), map_add]
  have h_smul (c : ℂ) (Ψ : TestFunction (Γ × G)) : I (image (c • Ψ)) = c • I (image Ψ) := by
    rw [h_eq ((h_image Ψ).smul c), map_smul]
  exact ⟨{ toFun := fun Ψ ↦ I (image Ψ), map_add' := h_add, map_smul' := h_smul },
    fun Ψ f hf ↦ h_eq hf⟩

/-- **Descent to a slice.** Let `Γ` have a compact open subgroup `K` and let `μ` and `ν` be Haar
measures on `Γ` and on `H`. Let `X` be a slice of `C` with the fibres of `Γ × X → C` the orbits of
`H`, and let `I` be an invariant distribution on `C`: a linear form on the test functions on `G`
that is invariant under conjugation by `Γ` and depends only on the restriction to `C`. If the
integral of `Ψ (·, y)` over `Γ` vanishes for each `y ∈ X`, then `I f = 0` for every image `f` of
`Ψ`: a test function whose value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ` over
the orbit of `(g, y)`. -/
theorem IsInvariantDistribution.eq_zero_of_isImage [T2Space Γ] {K : Subgroup Γ}
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I) (hX : IsSlice j H C X)
    (hK_open : IsOpen (K : Set Γ)) (hK_compact : IsCompact (K : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    {Ψ : TestFunction (Γ × G)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.1 (g, y) ∂μ = 0)
    {f : TestFunction G} (hf : IsImage j ν X Ψ f) : I f = 0 := by
  -- The value of `I` on the image is a linear form in `Ψ` that left translations do not change.
  obtain ⟨Λ, hΛ⟩ := hI.exists_linearMap_eq_of_isImage hX ν
  have h_left (a : Γ) (Φ Φ' : TestFunction (Γ × G))
      (h_translate : ∀ (g : Γ) (y : G), Φ'.1 (g, y) = Φ.1 (a⁻¹ * g, y)) : Λ Φ' = Λ Φ := by
    obtain ⟨φ, hφ⟩ := hX.exists_isImage ν Φ
    rw [hΛ Φ' (conjugate j a φ) (hφ.conjugate h_translate), hI.map_conjugate, hΛ Φ φ hφ]
  have h_zero (Φ : TestFunction (Γ × G)) (hΦ : ∀ g : Γ, ∀ y ∈ X, Φ.1 (g, y) = 0) : Λ Φ = 0 := by
    rw [hΛ Φ 0 (hX.isImage_zero hΦ), map_zero]
  rw [← hΛ Ψ f hf]
  exact map_eq_zero_of_integral_eq_zero hK_open hK_compact μ h_left h_zero hΨ

end Main

end New

end GrhPort5

-- Lib.Adelic.TraceFormula.CoprimeFactors
section GrhPort6

/-!
# Coprime factors

Let `w` be a split place, `A, B` coprime non-units of `E_w[X]`, and `C` the set of elements of the
finite adelic group `Gf E n` with characteristic polynomial `A B` at `w`. An invariant distribution
`I` on `C` kills every test function `φ` that is cuspidal at `w` (`eq_zero_of_coprime_factors`).

Let `H` be the block diagonal subgroup of `GL_n(E_w)` with blocks of sizes `deg A` and `deg B`, `N`
the group of the unipotent matrices `1 + z` with `z` an upper right block, and `X ⊆ C` the set of
the `y` whose component `y_w` is block diagonal, with `A, B` as characteristic polynomials of the
blocks up to scalars. First `φ` is replaced by the mean of its conjugates under `GL_n(O_w)`.

* Step 1, images. The projection onto the kernel of `A(y_w)` along the kernel of `B(y_w)` is a fixed
  polynomial in `y_w` for `y ∈ C`. So `X` is a slice of `C` for `H` (`isSlice_blockLocus`), and test
  functions `Ψ` on `GL_n(E_w) × X` can be integrated over the fibres of `(g, y) ↦ g y g⁻¹`.
* Step 2. If the integrals of `Ψ (·, y)` vanish, then `I` kills the image of `Ψ`. This is
  `IsInvariantDistribution.eq_zero_of_isImage`, proved for any slice.
* Step 3, the choice of `Ψ`. Put `Ψ (g, y) = φ (g y g⁻¹)` for `g` in `U = GL_n(O_w) N` and `0`
  otherwise. This is the restriction to `GL_n(E_w) × X` of a test function on `GL_n(E_w) × Gf E n`
  (`exists_testFunction_eq_indicator`), its image is `φ` times the volume of `H ∩ GL_n(O_w)`
  (`isImage_blockLocus_smul`), and its integrals over `GL_n(E_w)` vanish because the conjugates of
  `y ∈ X` under `N` fill the coset `y N` (`integral_indicator_iwasawaSet_eq_zero`).

Notions from other files:
* `upperBlocks ε` is the set of the upper right blocks, the matrices `z` with `ε z = z` and
  `z ε = 0`.
* `radicalHom hε Y` is `1 + ε Y (1 - ε)`, an element of the unipotent radical that belongs to the
  idempotent `ε`; `coordProjector T` is the projector on the coordinates in `T`.
* `intGL n O` is `GL_n(O)`, and `localIntGL n w` is `GL_n(O_w)`. A `TestFunction` on a space is a
  locally constant function to `ℂ` with compact support; `φ.1` is the function itself.
* `IsSlice j H C X`, for a continuous homomorphism `j` of `Γ` into a group, says that
  `(g, y) ↦ j g * y * (j g)⁻¹` takes `Γ × X` onto the closed set `C`, has local sections, and has
  the orbits of `H` as fibres; `IsImage j ν X Ψ f` says that `f` is the integral of `Ψ` over the
  fibres.

## Relation to the literature

Part of a known result: in a simple trace formula with a cuspidal test function the terms that are
not elliptic vanish (Deligne and Kazhdan). The proof here is a descent of invariant distributions to
the block diagonal subgroup.
-/

open NumberField Polynomial Matrix Topology Filter Pointwise Multiplicative MeasureTheory

namespace New

/-! ### The block diagonal group and the radical of an idempotent -/

section Levi

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k} {O : Subring k}

variable (ε) in
/-- The invertible matrices that commute with `ε`: for an idempotent `ε`, the block diagonal group
of the decomposition into the image and the kernel of `ε`. -/
def blockDiagonalGroup : Subgroup (GL n k) where
  carrier := {h : GL n k | Commute h.1 ε}
  one_mem' := Commute.one_left ε
  mul_mem' ha hb := Commute.mul_left ha hb
  inv_mem' ha := Commute.units_inv_left ha

lemma mem_blockDiagonalGroup {h : GL n k} : h ∈ blockDiagonalGroup ε ↔ h.1 * ε = ε * h.1 := Iff.rfl

/-- The radical of the idempotent `ε` consists of the `u` for which `u - 1` is an upper right
block. -/
lemma mem_range_radicalHom (hε : IsIdempotentElem ε) {u : GL n k} :
    u ∈ (radicalHom hε).range ↔ u.1 - 1 ∈ upperBlocks ε := by
  refine ⟨?_, fun hu ↦ ⟨ofAdd (u.1 - 1), Units.ext ?_⟩⟩
  · rintro ⟨Y, rfl⟩
    simpa [coe_radicalHom] using mul_mul_one_sub_mem_upperBlocks hε Y.toAdd
  · rw [coe_radicalHom_of_mem hε hu, add_sub_cancel]

/-- The block diagonal group of an idempotent `ε` normalises the radical of `ε`. -/
lemma conj_mem_range_radicalHom (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    h⁻¹ * u * h ∈ (radicalHom hε).range := by
  have h_keeps {g : GL n k} (hg : g ∈ blockDiagonalGroup ε) : ε * (g.1 * ε) = g.1 * ε := by
    rw [← mul_assoc, ← mem_blockDiagonalGroup.1 hg, mul_assoc, hε.eq]
  have h_eq : (h⁻¹ * u * h).1 - 1 = h⁻¹.1 * (u.1 - 1) * h.1 := by simp [mul_sub, sub_mul]
  rw [mem_range_radicalHom, h_eq]
  exact mul_mem_upperBlocks_right (h_keeps hh)
    (mul_mem_upperBlocks_left (h_keeps (inv_mem hh)) ((mem_range_radicalHom hε).1 hu))

/-- For `h` block diagonal and `u` in the radical of the idempotent `ε`, the two diagonal blocks of
`h u` add up to `h`. -/
lemma diagonal_blocks_mul_radical (hε : IsIdempotentElem ε) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range) :
    ε * (h * u).1 * ε + (1 - ε) * (h * u).1 * (1 - ε) = h.1 := by
  obtain ⟨h_left, h_right⟩ : ε * (u.1 - 1) = u.1 - 1 ∧ (u.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hu
  have h_comm : h.1 * ε = ε * h.1 := mem_blockDiagonalGroup.1 hh
  have h_fix : u.1 * ε = ε := by linear_combination (norm := noncomm_ring) h_right
  have h_first : ε * (h.1 * u.1) * ε = h.1 * ε := by
    rw [mul_assoc, mul_assoc, h_fix, h_comm, ← mul_assoc, hε.eq]
  have h_second : (1 - ε) * (h.1 * u.1) = h.1 * (1 - ε) := by
    linear_combination (norm := noncomm_ring) h_comm * u.1 - h.1 * h_left
  simp [h_first, h_second, mul_assoc h.1, hε.one_sub.eq, ← mul_add]

/-- Let the idempotent `ε` have entries in the subring `O`. If `h u` lies in `GL_n(O)`, with `h`
block diagonal and `u` in the radical, then `h` lies in `GL_n(O)`. -/
lemma mem_intGL_of_mul_radical (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {h u : GL n k}
    (hh : h ∈ blockDiagonalGroup ε) (hu : u ∈ (radicalHom hε).range)
    (h_int : h * u ∈ intGL n O) : h ∈ intGL n O := by
  have h_entries {g v : GL n k} (hg : g ∈ blockDiagonalGroup ε) (hv : v ∈ (radicalHom hε).range)
      (hgv : (g * v).1 ∈ O.matrix) : g.1 ∈ O.matrix := by
    have h_compl : 1 - ε ∈ O.matrix := sub_mem (one_mem _) hε_int
    rw [← diagonal_blocks_mul_radical hε hg hv]
    apply_rules [add_mem, mul_mem]
  have h_inv : (h * u)⁻¹ = h⁻¹ * (h⁻¹⁻¹ * u⁻¹ * h⁻¹) := by group
  obtain ⟨h_val, h_val_inv⟩ := mem_intGL.1 h_int
  rw [h_inv] at h_val_inv
  exact mem_intGL.2 ⟨h_entries hh hu h_val, h_entries (inv_mem hh)
    (conj_mem_range_radicalHom hε (inv_mem hh) (inv_mem hu)) h_val_inv⟩

/-- The set `GL_n(O) N`, with `N` the radical of the idempotent `ε`. -/
noncomputable def iwasawaSet (hε : IsIdempotentElem ε) (O : Subring k) : Set (GL n k) :=
  (intGL n O : Set (GL n k)) * ((radicalHom hε).range : Set (GL n k))

/-- The set `GL_n(O) N` is invariant under right translation by the radical `N`. -/
lemma mul_radical_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) {g m : GL n k}
    (hm : m ∈ (radicalHom hε).range) : g * m ∈ iwasawaSet hε O ↔ g ∈ iwasawaSet hε O := by
  constructor
  · rintro ⟨a, ha, u, hu, h_eq⟩
    exact ⟨a, ha, u * m⁻¹, mul_mem hu (inv_mem hm), by simp [← mul_assoc, h_eq]⟩
  · rintro ⟨a, ha, u, hu, rfl⟩
    exact ⟨a, ha, u * m, mul_mem hu hm, (mul_assoc a u m).symm⟩

/-- Let the idempotent `ε` have entries in `O`, and let `N` be its radical. For `g` in `GL_n(O) N`
and `h` block diagonal, `g h` lies in `GL_n(O) N` exactly if `h` lies in `GL_n(O)`. -/
lemma mul_mem_iwasawaSet_iff (hε : IsIdempotentElem ε) (hε_int : ε ∈ O.matrix) {g h : GL n k}
    (hg : g ∈ iwasawaSet hε O) (hh : h ∈ blockDiagonalGroup ε) :
    g * h ∈ iwasawaSet hε O ↔ h ∈ intGL n O := by
  obtain ⟨a, ha, u, hu, rfl⟩ := hg
  have hu_conj : h⁻¹ * u * h ∈ (radicalHom hε).range := conj_mem_range_radicalHom hε hh hu
  refine ⟨?_, fun h_int ↦ ⟨a * h, mul_mem ha h_int, h⁻¹ * u * h, hu_conj, by group⟩⟩
  rintro ⟨a', ha', u', hu', h_eq⟩
  have h_quot : h * (h⁻¹ * u * h * u'⁻¹) = a⁻¹ * a' := by
    rw [eq_mul_inv_of_mul_eq h_eq]
    group
  refine mem_intGL_of_mul_radical hε hε_int hh (mul_mem hu_conj (inv_mem hu')) ?_
  simpa only [h_quot] using mul_mem (inv_mem ha) ha'

/-- If `e` is a projection onto the image of the idempotent `ε`, then the element `1 + (ε - e)` of
the radical conjugates `ε` to `e`. -/
lemma semiconjBy_radicalHom_sub (hε : IsIdempotentElem ε) {e : Matrix n n k}
    (h_range : ε * e = e) (h_fix : e * ε = ε) :
    SemiconjBy (radicalHom hε (ofAdd (ε - e))).1 ε e := by
  have h_mem : ε - e ∈ upperBlocks ε :=
    ⟨by rw [mul_sub, hε.eq, h_range], by rw [sub_mul, hε.eq, h_fix, sub_self]⟩
  have h_idem : e * e = e := by rw [← h_range, mul_assoc, ← mul_assoc e, h_fix, ← mul_assoc, hε.eq]
  rw [SemiconjBy, coe_radicalHom_mul_idempotent, coe_radicalHom_of_mem hε h_mem, mul_add, mul_sub,
    h_fix,
    h_idem, mul_one, add_sub_cancel]

/-- An element `u` of the radical is recovered from the idempotent `e = u ε u⁻¹` as
`1 + (ε - e)`. -/
lemma radicalHom_sub_eq (hε : IsIdempotentElem ε) {u : GL n k} (hu : u ∈ (radicalHom hε).range)
    {e : Matrix n n k} (he : SemiconjBy u.1 ε e) : radicalHom hε (ofAdd (ε - e)) = u := by
  obtain ⟨h_left, h_right⟩ : ε * (u.1 - 1) = u.1 - 1 ∧ (u.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hu
  have h_fix : u.1 * ε = ε := by linear_combination (norm := noncomm_ring) h_right
  have h_sq : (u.1 - 1) * (u.1 - 1) = 0 := mul_eq_zero_of_mem_upperBlocks ⟨h_left, h_right⟩ h_left
  have h_sub : ε - e = u.1 - 1 := u.isUnit.mul_right_cancel <| by
    linear_combination (norm := noncomm_ring) he.eq - h_fix + h_left - h_sq
  exact Units.ext (by rw [h_sub, coe_radicalHom_of_mem hε ⟨h_left, h_right⟩, add_sub_cancel])

end Levi

/-! ### The Iwasawa decomposition and the projection of a coprime factorisation -/

section ColumnSpace

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {a b : Matrix n n k}

/-- The matrices whose columns lie in the image of `a`. This set stands for the image of `a`, and
`GL n k` acts on such sets by left multiplication. -/
def columnSpace (a : Matrix n n k) : Set (Matrix n n k) := Set.range fun M : Matrix n n k ↦ a * M

/-- If `a u = g b` with `u` and `g` invertible, then `g` moves the image of `b` onto that of `a`. -/
lemma columnSpace_eq_smul (g u : GL n k) (h_eq : a * u.1 = g.1 * b) :
    columnSpace a = g • columnSpace b := by
  ext M
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨b * (u⁻¹.1 * N), Set.mem_range_self _, by simp [← mul_assoc, ← h_eq]⟩
  · rintro ⟨M', ⟨N, rfl⟩, rfl⟩
    exact ⟨u.1 * N, by simp [← mul_assoc, h_eq]⟩

/-- An idempotent fixes the columns of every matrix with the same image. -/
lemma mul_eq_of_columnSpace_eq (ha : IsIdempotentElem a) (h_col : columnSpace b = columnSpace a) :
    a * b = b := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix n n k, a * M = b := h_col.subset ⟨1, mul_one b⟩
  rw [← hM, ← mul_assoc, ha.eq]

/-- The permutation matrix of `σ` moves the coordinate subspace of `T` onto that of `σ T`. -/
lemma columnSpace_coordProjector_map (T : Finset n) (σ : Equiv.Perm n) :
    columnSpace (coordProjector (k := k) (T.map σ.toEmbedding)) =
      permGL (R := k) σ • columnSpace (coordProjector T) := by
  have h_comm : coordProjector (T.map σ.toEmbedding) * (permGL (R := k) σ).1 =
      (permGL (R := k) σ).1 * coordProjector T := by
    ext i j
    obtain rfl | hij := eq_or_ne (σ.symm i) j <;>
      simp [coordProjector, permMatrixHom, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, *]
  exact columnSpace_eq_smul (permGL σ) (permGL σ) h_comm

end ColumnSpace

section Projector

variable {n F : Type} [Fintype n] [DecidableEq n] [Field F]

/-- In characteristic zero an element of the radical of `ε` is conjugate to its square, by the
matrix `1 + ε`, which is `2` on the image of `ε` and `1` on its kernel. -/
lemma isConj_mul_self_of_mem_range_radicalHom [CharZero F] {ε : Matrix n n F}
    (hε : IsIdempotentElem ε) {m : GL n F} (hm : m ∈ (radicalHom hε).range) : IsConj m (m * m) := by
  have h_inv : (1 + ε) * (1 - (2⁻¹ : F) • ε) = 1 := by
    simp [mul_sub, add_mul, hε.eq, ← two_smul F, smul_smul]
  obtain ⟨h_left, h_right⟩ : ε * (m.1 - 1) = m.1 - 1 ∧ (m.1 - 1) * ε = 0 :=
    (mem_range_radicalHom hε).1 hm
  have h_sq : (m.1 - 1) * (m.1 - 1) = 0 := mul_eq_zero_of_mem_upperBlocks ⟨h_left, h_right⟩ h_left
  -- With `m = 1 + z`, both sides equal `1 + ε + 2 z`.
  have h_semiconj : (1 + ε) * m.1 = m.1 * m.1 * (1 + ε) := by
    linear_combination (norm := noncomm_ring) h_left - h_sq - (m.1 + 1) * h_right
  exact isConj_iff.2 ⟨⟨1 + ε, 1 - (2⁻¹ : F) • ε, h_inv, mul_eq_one_comm.1 h_inv⟩,
    mul_inv_eq_iff_eq_mul.2 (Units.ext h_semiconj)⟩

/-- The image of a diagonal matrix is the coordinate subspace of its non-zero entries. -/
lemma columnSpace_diagonal {d : n → F} {T : Finset n} (hT : ∀ i : n, i ∈ T ↔ d i ≠ 0) :
    columnSpace (diagonal d) = columnSpace (coordProjector T) := by
  classical
  let t : n → Fˣ := fun i ↦ if h : d i = 0 then 1 else Units.mk0 (d i) h
  have h_factor : coordProjector T * (diagGL t).1 = (1 : GL n F).1 * diagonal d := by
    rw [Units.val_one, one_mul, coordProjector, coe_diagGL, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    by_cases hi : d i = 0 <;> simp [t, hT, hi]
  rw [columnSpace_eq_smul 1 (diagGL t) h_factor, one_smul]

/-- **Iwasawa decomposition, for subspaces.** Let `O` be a subring of `F` with `IsValuationPair O`
(of any two elements of `F` one is a multiple of the other by an element of `O`, for instance a
valuation subring), and let `T` be a set of coordinates with as many elements as the rank
of `e`. Then some element of `GL_n(O)`, the group `intGL n O`, moves the coordinate subspace of `T`,
the image of `coordProjector T`, onto the image of `e`, given by `columnSpace e`. -/
lemma exists_columnSpace_eq_smul_coordProjector {O : Subring F} (hO : IsValuationPair O)
    (e : Matrix n n F) {T : Finset n} (hT : T.card = e.rank) :
    ∃ a ∈ intGL n O, columnSpace e = a • columnSpace (coordProjector T) := by
  classical
  -- Write `e = a d b` in Smith normal form and permute `T` onto the support of `d`.
  obtain ⟨a, ha, b, -, d, h_smith⟩ := hO.smith_normal_form e
  have h_rank : T.card = (Finset.univ.filter fun i : n ↦ d i ≠ 0).card := by
    rw [hT, h_smith, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units b),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units a), rank_diagonal,
      Fintype.card_subtype]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_rank
  refine ⟨a * permGL σ, mul_mem ha (permGL_mem_intGL σ), ?_⟩
  calc columnSpace e = a • columnSpace (diagonal d) :=
        columnSpace_eq_smul a b⁻¹ (by simp [h_smith])
    _ = a • columnSpace (coordProjector (T.map σ.toEmbedding)) := by
        rw [hσ, columnSpace_diagonal Finset.mem_filter_univ]
    _ = (a * permGL σ) • columnSpace (coordProjector T) := by
        rw [columnSpace_coordProjector_map, mul_smul]

lemma rank_coordProjector (T : Finset n) : (coordProjector T : Matrix n n F).rank = T.card := by
  classical
  simp [coordProjector, rank_diagonal]

/-- **Iwasawa decomposition, for idempotents.** Let `O` be a subring of `F` with `IsValuationPair O`
(for instance a valuation subring). An idempotent `e` of rank `|T|` is `g ε g⁻¹`, with `ε` the
coordinate projector of `T`, for some `g` in `GL_n(O) N`, where `N` is the radical of `ε`. -/
lemma exists_mem_iwasawaSet_semiconjBy {O : Subring F} (hO : IsValuationPair O) {e : Matrix n n F}
    (he : IsIdempotentElem e) {T : Finset n} (hT : T.card = e.rank) :
    ∃ g ∈ iwasawaSet (isIdempotentElem_coordProjector T) O,
      SemiconjBy g.1 (coordProjector T) e := by
  -- An integral `a` matches the images; then `a⁻¹ e a` projects onto the coordinate subspace.
  obtain ⟨a, ha, h_col⟩ := exists_columnSpace_eq_smul_coordProjector hO e hT
  set e' : Matrix n n F := a⁻¹.1 * e * a.1 with he'
  have h_semiconj : SemiconjBy a.1 e' e := by simp [SemiconjBy, he', mul_assoc]
  have h_idem : IsIdempotentElem e' := by
    simp [IsIdempotentElem, he', mul_assoc, ← mul_assoc e, he.eq]
  have h_col' : columnSpace e' = columnSpace (coordProjector T) := by
    rw [columnSpace_eq_smul a⁻¹ a⁻¹ h_semiconj.units_inv_symm_left.eq.symm, h_col, inv_smul_smul]
  refine ⟨a * radicalHom (isIdempotentElem_coordProjector T) (ofAdd (coordProjector T - e')),
    Set.mul_mem_mul ha ⟨_, rfl⟩, h_semiconj.mul_left ?_⟩
  exact semiconjBy_radicalHom_sub _ (mul_eq_of_columnSpace_eq (isIdempotentElem_coordProjector T)
    h_col')
    (mul_eq_of_columnSpace_eq h_idem h_col'.symm)

/-- **Iwasawa decomposition.** Let `O` be a subring of `F` with `IsValuationPair O` (for instance a
valuation subring). Every invertible matrix lies in `GL_n(O) N H`, with `N` the radical and `H` the
block diagonal group of the coordinate projector of `T`. -/
lemma exists_mul_mem_iwasawaSet {O : Subring F} (hO : IsValuationPair O) (T : Finset n)
    (g : GL n F) : ∃ h ∈ blockDiagonalGroup (coordProjector T),
      g * h ∈ iwasawaSet (isIdempotentElem_coordProjector T) O := by
  set e : Matrix n n F := g.1 * coordProjector T * g⁻¹.1 with he
  have h_semiconj : SemiconjBy g.1 (coordProjector T) e := by simp [SemiconjBy, he]
  have h_idem : IsIdempotentElem e := by
    simp [IsIdempotentElem, he, mul_assoc, ← mul_assoc (coordProjector T),
      (isIdempotentElem_coordProjector T).eq]
  have h_rank : T.card = e.rank := by
    rw [he, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units g⁻¹),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units g), rank_coordProjector]
  obtain ⟨u, hu, hu_semiconj⟩ := exists_mem_iwasawaSet_semiconjBy hO h_idem h_rank
  exact ⟨g⁻¹ * u, h_semiconj.units_inv_symm_left.mul_left hu_semiconj, by simpa using hu⟩

/-- Over an algebraically closed field the trace of `p(y)` is the sum of `p` over the roots of the
characteristic polynomial of `y`, with multiplicity. -/
lemma trace_aeval_eq_sum_roots [IsAlgClosed F] (y : Matrix n n F) (p : F[X]) :
    (aeval y p).trace = (y.charpoly.roots.map p.eval).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Multiset.sum_map_add]
  | monomial m c =>
    simp [aeval_monomial, ← Algebra.smul_def, trace_pow_eq_sum_roots, Multiset.sum_map_mul_left]

variable {A B u v : F[X]} {y : Matrix n n F}

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then `(v B)(y)` is
idempotent (it is the projection onto the kernel of `A(y)` along the kernel of `B(y)`). -/
lemma isIdempotentElem_aeval_of_charpoly_eq (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    IsIdempotentElem (aeval y (v * B)) := by
  have h_poly : v * B * (v * B) = v * B - u * v * y.charpoly := by
    linear_combination (v * B) * huv + u * v * hy
  simp only [IsIdempotentElem, ← map_mul, h_poly]
  simp [aeval_self_charpoly]

/-- If `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the projection `(v B)(y)`
onto the kernel of `A(y)` has trace `deg A`. -/
lemma trace_aeval_eq_natDegree (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).trace = A.natDegree := by
  -- Over an algebraic closure, `v B` is `1` at the roots of `A` and `0` at the roots of `B`.
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hAB : A.map f * B.map f ≠ 0 := by simpa [hy] using (y.charpoly_monic.map f).ne_zero
  have hA (x : AlgebraicClosure F) (hx : x ∈ (A.map f).roots) : ((v * B).map f).eval x = 1 := by
    simp [eq_sub_of_add_eq' huv, (isRoot_of_mem_roots hx).eq_zero, -eval_map_algebraMap]
  have hB (x : AlgebraicClosure F) (hx : x ∈ (B.map f).roots) : ((v * B).map f).eval x = 0 := by
    simp [(isRoot_of_mem_roots hx).eq_zero]
  apply f.injective
  calc f (aeval y (v * B)).trace
      = ((A.map f * B.map f).roots.map ((v * B).map f).eval).sum := by
        rw [AddMonoidHom.map_trace, map_aeval_matrix, trace_aeval_eq_sum_roots, charpoly_map, hy,
          Polynomial.map_mul (p := A)]
    _ = ((A.map f).roots.map fun _ ↦ 1).sum + ((B.map f).roots.map fun _ ↦ 0).sum := by
        rw [roots_mul hAB, Multiset.map_add, Multiset.sum_add, Multiset.map_congr rfl hA,
          Multiset.map_congr rfl hB]
    _ = f A.natDegree := by simp [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

/-- In characteristic zero, if `u A + v B = 1` and `y` has characteristic polynomial `A B`, then the
projection `(v B)(y)` onto the kernel of `A(y)` has rank `deg A`. -/
lemma rank_aeval_eq_natDegree [CharZero F] (huv : u * A + v * B = 1) (hy : y.charpoly = A * B) :
    (aeval y (v * B)).rank = A.natDegree := by
  rw [← Nat.cast_inj (R := F), ← trace_eq_rank_of_isIdempotentElem
    (isIdempotentElem_aeval_of_charpoly_eq huv hy), trace_aeval_eq_natDegree huv hy]

/-- If `A B` is a characteristic polynomial and neither factor is a unit, some proper non-empty set
of coordinates has `deg A` elements. -/
lemma exists_finset_card_eq_natDegree (hA : ¬IsUnit A) (hB : ¬IsUnit B) (hy : y.charpoly = A * B) :
    ∃ T : Finset n, T ≠ ∅ ∧ T ≠ Finset.univ ∧ T.card = A.natDegree := by
  obtain ⟨hA_ne, hB_ne⟩ : A ≠ 0 ∧ B ≠ 0 := by simpa [hy] using y.charpoly_monic.ne_zero
  have hA_pos : 0 < A.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hA_ne hA
  have hB_pos : 0 < B.natDegree := natDegree_pos_iff_degree_pos.2 <|
    degree_pos_of_ne_zero_of_nonunit hB_ne hB
  have h_sum : A.natDegree + B.natDegree = (Finset.univ : Finset n).card := by
    rw [← natDegree_mul hA_ne hB_ne, ← hy, charpoly_natDegree_eq_dim, Finset.card_univ]
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (Nat.le.intro h_sum)
  exact ⟨T, by grind, by grind, hT⟩

end Projector

/-! ### Step 1: the block diagonal elements form a slice -/

section Topology

variable {n F : Type} [Fintype n] [DecidableEq n]

/-- Over a Hausdorff topological ring the matrices with a given characteristic polynomial form a
closed set. -/
lemma isClosed_setOf_charpoly_eq [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (P : F[X]) : IsClosed {M : Matrix n n F | M.charpoly = P} := by
  -- Each coefficient of the characteristic polynomial is a polynomial in the entries.
  have h_eval (i : ℕ) (M : Matrix n n F) :
      MvPolynomial.eval (fun p : n × n ↦ M p.1 p.2) ((charpoly.univ F n).coeff i) =
        M.charpoly.coeff i :=
    charpoly.univ_coeff_eval₂Hom n (RingHom.id F) (fun p : n × n ↦ M p.1 p.2) i
  have h_coeff (i : ℕ) : Continuous fun M : Matrix n n F ↦ M.charpoly.coeff i :=
    ((MvPolynomial.continuous_eval _).comp (by fun_prop)).congr (h_eval i)
  simp only [Polynomial.ext_iff, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_eq (h_coeff i) continuous_const

variable [NormedField F]

open scoped Matrix.Norms.Operator in
/-- Over a complete normed field `GL_n` is open in the space of matrices. -/
lemma isOpenEmbedding_coe_generalLinearGroup [CompleteSpace F] :
    IsOpenEmbedding fun g : GL n F ↦ g.1 := by
  -- `Units.isOpenEmbedding_val` asks for completeness in the uniform structure of the norm.
  let _ : UniformSpace (Matrix n n F) := PseudoMetricSpace.toUniformSpace
  have : CompleteSpace (Matrix n n F) := Pi.complete _
  exact Units.isOpenEmbedding_val

/-- Over a complete normed field, let the idempotent matrices `e y` tend to the idempotent `e₀`
along a filter, and let `O` be a neighbourhood of `1` in `GL_n(F)`. Then eventually `e y` is
`g e₀ g⁻¹` for some `g ∈ O`. -/
lemma eventually_exists_semiconjBy_of_isIdempotentElem [CompleteSpace F] {Y : Type} {l : Filter Y}
    {e : Y → Matrix n n F} {e₀ : Matrix n n F} (h_lim : Tendsto e l (𝓝 e₀))
    (h_idem₀ : IsIdempotentElem e₀) (h_idem : ∀ᶠ y : Y in l, IsIdempotentElem (e y))
    {O : Set (GL n F)} (hO : O ∈ 𝓝 (1 : GL n F)) :
    ∀ᶠ y : Y in l, ∃ g ∈ O, SemiconjBy g.1 e₀ (e y) := by
  -- The matrix `e e₀ + (1 - e) (1 - e₀)` intertwines `e₀` and `e`, and tends to `1` as `e → e₀`.
  have h_tendsto : Tendsto (fun y : Y ↦ e y * e₀ + (1 - e y) * (1 - e₀)) l (𝓝 (1 : GL n F).1) := by
    simpa [h_idem₀.eq, h_idem₀.one_sub.eq] using
      (h_lim.mul_const e₀).add ((h_lim.const_sub 1).mul_const (1 - e₀))
  filter_upwards [h_idem, h_tendsto.eventually
    (isOpenEmbedding_coe_generalLinearGroup.image_mem_nhds.2 hO)] with y hy ⟨g, hg, hg_val⟩
  refine ⟨g, hg, ?_⟩
  calc g.1 * e₀ = e y * e₀ := by
        simp [hg_val, add_mul, mul_assoc, h_idem₀.eq, h_idem₀.one_sub_mul_self]
    _ = e y * g.1 := by simp [hg_val, mul_add, ← mul_assoc, hy.eq, hy.mul_one_sub_self]

end Topology

section Place

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} (hw : w.IsSplit)

open New.TestFunction

/-- The embedding of `GL_n(E_w)` into `Gf E n` at the split place `w`, as a continuous
homomorphism. -/
noncomputable def atSplitContinuous : GL n (LocField w) →ₜ* Gf E n :=
  ⟨ofSplitPlace hw, continuous_ofSplitPlace hw⟩

lemma atSplitContinuous_apply (g : GL n (LocField w)) :
  atSplitContinuous hw g = ofSplitPlace hw g := rfl

/-- Let `y_w` be the component of `y` at the split place `w`. If `a⁻¹ y_w a = y_w b` in
`GL_n(E_w)`, then `a⁻¹ y a = y b` with `a` and `b` embedded at `w` (by `ofSplitPlace`). -/
lemma ofSplitPlace_conj_eq_mul {y : Gf E n} {a b : GL n (LocField w)}
    (h_semiconj : SemiconjBy a (y.atPlace w * b) (y.atPlace w)) :
    (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = y * ofSplitPlace hw b := by
  set g : GL n (LocField w) := y.atPlace w with hg
  set c : Gf E n := y * (ofSplitPlace hw g)⁻¹ with hc
  have hc_trivial : c ∈ Gf.trivialOn n {w} :=
    Gf.mem_trivialOn.2 <| by simp [hc, hg, atPlace_ofSplitPlace]
  have h_comm : Commute (ofSplitPlace hw a⁻¹) c :=
    Gf.commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn hw a⁻¹) hc_trivial
  have hy : y = c * ofSplitPlace hw g := (inv_mul_cancel_right y _).symm
  calc (ofSplitPlace hw a)⁻¹ * y * ofSplitPlace hw a = c * ofSplitPlace hw (a⁻¹ * (g * a)) := by
        rw [hy, ← map_inv, ← mul_assoc, h_comm.eq, map_mul, map_mul, mul_assoc, mul_assoc]
    _ = y * ofSplitPlace hw b := by
        rw [← h_semiconj.eq, inv_mul_cancel_left, map_mul, ← mul_assoc, ← hy]

variable (n) in
/-- The elements of `Gf E n` whose component at `w` has characteristic polynomial `P`. -/
def charpolyLocus (P : (LocField w)[X]) : Set (Gf E n) :=
  {y : Gf E n | (y.atPlace w : Matrix n n (LocField w)).charpoly = P}

/-- An element lies in `charpolyLocus n P` exactly if its component at `w` has the characteristic
polynomial `P`. -/
lemma mem_charpolyLocus {P : (LocField w)[X]} {y : Gf E n} :
    y ∈ charpolyLocus n P ↔ (y.atPlace w : Matrix n n (LocField w)).charpoly = P :=
  Iff.rfl

variable (n) in
/-- The elements `y` with characteristic polynomial `P` at `w` and `p(y_w) = ε`. If `p(y_w)` is the
projection that belongs to a coprime factorisation of `P` and `ε` is a coordinate projector, these
are the `y` for which `y_w` is block diagonal and the two blocks have the two factors as their
characteristic polynomials, up to scalars. -/
def blockLocus (P p : (LocField w)[X]) (ε : Matrix n n (LocField w)) : Set (Gf E n) :=
  {y ∈ charpolyLocus n P | aeval (y.atPlace w).1 p = ε}

/-- For `g` embedded at `w` and a polynomial `p`, the matrix `g` conjugates `p((g⁻¹ x g)_w)` to
`p(x_w)`. -/
lemma semiconjBy_aeval_atPlace_conj (g : GL n (LocField w)) (x : Gf E n) (p : (LocField w)[X]) :
    SemiconjBy g.1 (aeval (((ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g).atPlace w).1 p)
      (aeval (x.atPlace w).1 p) :=
  aeval_semiconj (by simp [atPlace_ofSplitPlace, ← mul_assoc]) p

/-- The conjugate `g⁻¹ x g` has characteristic polynomial `P` and `p`-value `ε` at `w` exactly if
`x` has characteristic polynomial `P` at `w` and `p(x_w) = g ε g⁻¹`. -/
lemma conj_mem_blockLocus_iff {P p : (LocField w)[X]} {ε : Matrix n n (LocField w)}
    {g : GL n (LocField w)} {x : Gf E n} :
    (ofSplitPlace hw g)⁻¹ * x * ofSplitPlace hw g ∈ blockLocus n P p ε ↔
      x ∈ charpolyLocus n P ∧ SemiconjBy g.1 ε (aeval (x.atPlace w).1 p) := by
  refine and_congr ?_ ?_
  · simp [mem_charpolyLocus, atPlace_ofSplitPlace, charpoly_units_conj']
  · rw [SemiconjBy, ← (semiconjBy_aeval_atPlace_conj hw g x p).eq, Units.mul_right_inj, eq_comm]

lemma continuous_aeval_atPlace (p : (LocField w)[X]) :
    Continuous fun y : Gf E n ↦ aeval (y.atPlace w).1 p :=
  p.continuous_aeval.comp (Units.continuous_val.comp (Gf.continuous_atPlace w))

variable {A B u v : (LocField w)[X]}

/-- Let `u A + v B = 1` and `|T| = deg A`. The projection onto the kernel of `A(y_w)` is the fixed
polynomial `v B` in `y_w`, so the block diagonal elements form a slice of the set of elements with
characteristic polynomial `A B`, for the block diagonal group. -/
lemma isSlice_blockLocus (huv : u * A + v * B = 1) {T : Finset n} (hT : T.card = A.natDegree) :
    IsSlice (atSplitContinuous hw) (blockDiagonalGroup (coordProjector T)) (charpolyLocus n (A * B))
      (blockLocus n (A * B) (v * B) (coordProjector T)) where
  isClosed_subgroup := isClosed_eq (by fun_prop) (by fun_prop)
  isClosed := (isClosed_setOf_charpoly_eq (A * B)).preimage
    (Units.continuous_val.comp (Gf.continuous_atPlace w))
  mem_iff x := by
    refine ⟨fun hx ↦ ?_, fun ⟨g, hg⟩ ↦ ((conj_mem_blockLocus_iff hw).1 hg).1⟩
    obtain ⟨g, -, hg⟩ := exists_mem_iwasawaSet_semiconjBy
      (isValuationPair_valuationSubring (LocInt w)) (isIdempotentElem_aeval_of_charpoly_eq huv hx)
      (hT.trans (rank_aeval_eq_natDegree huv hx).symm)
    exact ⟨g, (conj_mem_blockLocus_iff hw).2 ⟨hx, hg⟩⟩
  conj_mem_iff y hy g := by
    rw [atSplitContinuous_apply, conj_mem_blockLocus_iff, hy.2, and_iff_right hy.1,
      mem_blockDiagonalGroup, SemiconjBy]
  eventually_exists_conj_mem O hO y hy := by
    have h_lim : Tendsto (fun x : Gf E n ↦ aeval (x.atPlace w).1 (v * B))
        (𝓝[charpolyLocus n (A * B)] y) (𝓝 (coordProjector T)) :=
      (continuous_aeval_atPlace (v * B)).continuousWithinAt.tendsto.mono_right (by rw [hy.2])
    have h_idem : ∀ᶠ x : Gf E n in 𝓝[charpolyLocus n (A * B)] y,
        IsIdempotentElem (aeval (x.atPlace w).1 (v * B)) :=
      eventually_mem_nhdsWithin.mono fun x hx ↦ isIdempotentElem_aeval_of_charpoly_eq huv hx
    filter_upwards [eventually_mem_nhdsWithin, eventually_exists_semiconjBy_of_isIdempotentElem
      h_lim (isIdempotentElem_coordProjector T) h_idem hO] with x hx ⟨g, hg, hg_semiconj⟩
    exact ⟨g, hg, (conj_mem_blockLocus_iff hw).2 ⟨hx, hg_semiconj⟩⟩

/-! ### Step 3: the choice of the function `Ψ` -/

/-- For a compact open subset `V` of `GL_n(E_w)`, the function `(g, y) ↦ φ (g y g⁻¹)` on
`V × Gf E n`, extended by zero, is a test function. -/
lemma exists_testFunction_eq_indicator_of_isCompact {V : Set (GL n (LocField w))}
    (hV_open : IsOpen V) (hV_compact : IsCompact V) (φ : TestFunction (Gf E n)) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ (g : GL n (LocField w)) (y : Gf E n),
      Ψ.1 (g, y) = V.indicator 1 g * φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹) := by
  obtain ⟨hφ_const, hφ_compact, -⟩ := φ.2
  have h_cont : Continuous (ofSplitPlace (n := n) hw) := continuous_ofSplitPlace hw
  have hV_const : IsLocallyConstant (V.indicator (1 : GL n (LocField w) → ℂ)) :=
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant
  have h_shear : Continuous fun z : GL n (LocField w) × Gf E n ↦
      (z.1, (ofSplitPlace hw z.1)⁻¹ * z.2 * ofSplitPlace hw z.1) := by fun_prop
  refine ⟨⟨fun z ↦ V.indicator 1 z.1 * φ.1 (ofSplitPlace hw z.1 * z.2 * (ofSplitPlace hw z.1)⁻¹),
    (hV_const.comp_continuous continuous_fst).mul (hφ_const.comp_continuous (by fun_prop)),
    .of_support_subset_isCompact ((hV_compact.prod hφ_compact).image h_shear) fun z hz ↦ ?_,
    Set.subset_univ _⟩, fun _ _ ↦ rfl⟩
  exact ⟨(z.1, ofSplitPlace hw z.1 * z.2 * (ofSplitPlace hw z.1)⁻¹),
    ⟨Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩, by simp [mul_assoc]⟩

/-- Let `w` be a split finite place of the CM field `E`, let `ε` be an idempotent matrix over `E_w`,
and let `iwasawaSet hε O_w` be the set `GL_n(O_w) N`, with `N` the unipotent radical of the
parabolic subgroup of `GL_n(E_w)` attached to `ε`. Suppose the test function `φ` on `G_f` is
invariant under conjugation by the images `ofSplitPlace hw k` of all `k ∈ GL_n(O_w)`. Then there is
a test function `Ψ` on `GL_n(E_w) × G_f` such that, for every `y` whose component `y_w` satisfies
`p(y_w) = ε`, `Ψ (g, y) = φ (g y g⁻¹)` when `g ∈ GL_n(O_w) N` and `Ψ (g, y) = 0` otherwise (with `g`
acting through `ofSplitPlace hw`). -/
lemma exists_testFunction_eq_indicator {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    (p : (LocField w)[X]) {φ : TestFunction (Gf E n)}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ.1 (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ.1 x) :
    ∃ Ψ : TestFunction (GL n (LocField w) × Gf E n), ∀ y : Gf E n, aeval (y.atPlace w).1 p = ε →
      ∀ g : GL n (LocField w), Ψ.1 (g, y) = (iwasawaSet hε (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g := by
  -- If `g = k r` with `r ∈ N` and `x = r y r⁻¹` lies in the support of `φ`, then `r = ρ x` for a
  -- continuous `ρ`, so `g` lies in a fixed compact open set `V`.
  let ρ (x : Gf E n) : GL n (LocField w) := radicalHom hε (ofAdd (ε - aeval (x.atPlace w).1 p))
  have hρ : Continuous ρ := (continuous_radicalHom hε).comp
    (continuous_ofAdd.comp (continuous_const.sub (continuous_aeval_atPlace p)))
  obtain ⟨-, hφ_compact, -⟩ := φ.2
  let V : Set (GL n (LocField w)) := (localIntGL n w : Set (GL n (LocField w))) * ρ '' tsupport φ.1
  obtain ⟨Ψ, hΨ⟩ := exists_testFunction_eq_indicator_of_isCompact hw (V := V)
    (isOpen_localIntGL w).mul_right ((isCompact_localIntGL w).mul (hφ_compact.isCompact.image hρ)) φ
  refine ⟨Ψ, fun y hy g ↦ ?_⟩
  rw [hΨ]
  by_cases h_zero : φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹) = 0
  · rw [h_zero, mul_zero, Set.indicator_apply_eq_zero.2]
    exact fun _ ↦ h_zero
  by_cases hg : g ∈ iwasawaSet hε (LocInt w).toSubring
  · obtain ⟨k, hk, r, hr, rfl⟩ := hg
    set x : Gf E n := ofSplitPlace hw r * y * (ofSplitPlace hw r)⁻¹ with hx
    have hx_supp : φ.1 x ≠ 0 := by
      rw [← h_inv k hk x]
      simpa [hx, mul_assoc] using h_zero
    have h_semiconj : SemiconjBy r.1 ε (aeval (x.atPlace w).1 p) := by
      simpa [hx, mul_assoc, hy] using semiconjBy_aeval_atPlace_conj hw r x p
    have h_mem : k * r ∈ V :=
      Set.mul_mem_mul hk ⟨x, subset_tsupport _ hx_supp, radicalHom_sub_eq hε hr h_semiconj⟩
    rw [Set.indicator_of_mem h_mem, Set.indicator_of_mem (s := iwasawaSet hε _)
      (Set.mul_mem_mul hk hr), Pi.one_apply, one_mul]
  · have h_subset : V ⊆ iwasawaSet hε (LocInt w).toSubring :=
      Set.mul_subset_mul_left (Set.image_subset_iff.2 fun x _ ↦ ⟨_, rfl⟩)
    simp [hg, Set.notMem_subset h_subset hg]

omit [IsCMField E] in
/-- For every `g`, the set of the block diagonal `h` with `g h` in `GL_n(O_w) N` is a coset of the
integral block diagonal group, so the integral over `h` of a constant `c` on this set is the volume
of the integral block diagonal group times `c`. -/
lemma integral_indicator_iwasawaSet_mul (T : Finset n)
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] (g : GL n (LocField w)) (c : ℂ) :
    ∫ h : blockDiagonalGroup (coordProjector T : Matrix n n (LocField w)),
        (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator (fun _ ↦ c)
          (g * h) ∂ν =
      ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) • c := by
  obtain ⟨h₀, hh₀, hg⟩ :=
    exists_mul_mem_iwasawaSet (isValuationPair_valuationSubring (LocInt w)) T g
  have h_int : (coordProjector T : Matrix n n (LocField w)) ∈ (LocInt w).toSubring.matrix :=
    fun i j ↦ by by_cases h : i = j <;> simp [coordProjector, h, apply_ite]
  rw [← integral_mul_left_eq_self _ (⟨h₀, hh₀⟩ : blockDiagonalGroup (coordProjector T)),
    ← integral_indicator_const c (Subgroup.subgroupOf_isOpen _ _
      (isOpen_localIntGL w)).measurableSet]
  classical
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp [Set.indicator_apply, ← mul_assoc, mul_mem_iwasawaSet_iff _ h_int hg h.2,
    Subgroup.mem_subgroupOf]

/-- Let `Ψ (g, y)` be `φ (g y g⁻¹)` for `g` in `GL_n(O_w) N` and `0` otherwise, for all `y` with
`p(y_w)` the coordinate projector of `T`. Then `φ` times the volume of the integral block diagonal
group is an image of `Ψ`, the integral of `Ψ` over the orbits of the block diagonal group. -/
lemma isImage_blockLocus_smul {T : Finset n} {P p : (LocField w)[X]}
    (ν : Measure (blockDiagonalGroup (coordProjector T : Matrix n n (LocField w))))
    [ν.IsMulLeftInvariant] {φ : TestFunction (Gf E n)}
    {Ψ : TestFunction (GL n (LocField w) × Gf E n)}
    (hΨ : ∀ y : Gf E n, aeval (y.atPlace w).1 p = coordProjector T → ∀ g : GL n (LocField w),
      Ψ.1 (g, y) = (iwasawaSet (isIdempotentElem_coordProjector T) (LocInt w).toSubring).indicator
        (fun g : GL n (LocField w) ↦ φ.1 (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g) :
    IsImage (atSplitContinuous hw) ν (blockLocus n P p (coordProjector T)) Ψ
      ((ν.real ((localIntGL n w).subgroupOf (blockDiagonalGroup (coordProjector T))) : ℂ) • φ) := by
  intro g y hy
  rw [Submodule.coe_smul, Pi.smul_apply, Complex.coe_smul,
    ← integral_indicator_iwasawaSet_mul T ν g]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have h_mem : (ofSplitPlace hw h)⁻¹ * y * ofSplitPlace hw h ∈ blockLocus n P p
    (coordProjector T) := by
    rw [conj_mem_blockLocus_iff, hy.2]
    exact ⟨hy.1, h.2⟩
  classical
  simp only [atSplitContinuous_apply, hΨ _ h_mem.2]
  simp [Set.indicator_apply, mul_assoc]

omit [IsCMField E] in
/-- The integral points of a closed subgroup of `GL_n(E_w)` have finite non-zero Haar measure. -/
lemma measureReal_subgroupOf_localIntGL_ne_zero {H : Subgroup (GL n (LocField w))}
    (hH : IsClosed (H : Set (GL n (LocField w)))) (ν : Measure H) [ν.IsHaarMeasure] :
    ν.real ((localIntGL n w).subgroupOf H) ≠ 0 := by
  have h_compact : IsCompact ((localIntGL n w).subgroupOf H : Set H) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_localIntGL w)
  rw [measureReal_ne_zero_iff h_compact.measure_ne_top]
  exact (Subgroup.subgroupOf_isOpen _ _ (isOpen_localIntGL w)).measure_ne_zero ν ⟨1, one_mem _⟩

omit [IsCMField E] in
/-- Haar measure on `GL_n(E_w)` is invariant under right translation by the radical of an
idempotent. -/
lemma map_mul_right_eq_self_of_mem_range_radicalHom (μ : Measure (GL n (LocField w)))
    [μ.IsHaarMeasure] [μ.InnerRegular]
    {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {m : GL n (LocField w)}
    (hm : m ∈ (radicalHom hε).range) : μ.map (· * m) = μ := by
  -- As `m` is conjugate to `m ^ 2`, the value `Δ` of the modular character has `Δ = Δ ^ 2`.
  have h_sq : Measure.modularCharacter m =
      Measure.modularCharacter m * Measure.modularCharacter m := by
    simpa using Measure.modularCharacter.map_isConj (isConj_mul_self_of_mem_range_radicalHom hε hm)
  have h_one : Measure.modularCharacterFun m = 1 :=
    (left_eq_mul₀ (Measure.modularCharacterFun_pos m).ne').1 h_sq
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul, h_one, one_smul]

/-- If `p(y_w)` is the idempotent `ε`, the conjugates of `y` under the radical `N` of `ε` fill the
coset `y N`. -/
lemma exists_conj_eq_mul_radicalHom {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {p : (LocField w)[X]} {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (Z : Multiplicative (Matrix n n (LocField w))) :
    ∃ m ∈ (radicalHom hε).range,
      ofSplitPlace hw m * y * (ofSplitPlace hw m)⁻¹ = y * ofSplitPlace hw (radicalHom hε Z) := by
  set x : GL n (LocField w) := y.atPlace w * radicalHom hε Z with hx
  have h_semiconj : SemiconjBy
      (radicalHom hε (ofAdd (aeval x.1 p - aeval (y.atPlace w).1 p))) x (y.atPlace w) :=
    semiconjBy_radicalHom_aeval_sub hε (by rw [hy, hε.eq]) (by rw [hy, hε.eq]) 1 Z (by simp [hx])
  exact ⟨_, inv_mem ⟨_, rfl⟩, by rw [map_inv, inv_inv, ofSplitPlace_conj_eq_mul hw h_semiconj]⟩

/-- Let `φ` be invariant under conjugation by `GL_n(O_w)`, let its right translates by the elements
`radicalHom hε (κ i)` of the radical `N` of `ε`, embedded at `w`, have sum zero, and let `m i ∈ N`
conjugate `y` to the translate of `y` by the same element. Then the right translates by the `m i` of
the function `g ↦ φ (g y g⁻¹)` on `GL_n(O_w) N`, extended by zero, have sum zero. -/
lemma sum_indicator_iwasawaSet_mul_eq_zero {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε)
    {ι : Type} [Fintype ι] {κ : ι → Multiplicative (Matrix n n (LocField w))} {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} {m : ι → GL n (LocField w)} (hm : ∀ i : ι, m i ∈ (radicalHom hε).range)
    (h_conj : ∀ i : ι,
      ofSplitPlace hw (m i) * y * (ofSplitPlace hw (m i))⁻¹ = y * ofSplitPlace hw
        (radicalHom hε (κ i)))
    (g : GL n (LocField w)) :
    ∑ i : ι, (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) (g * m i) =
        0 := by
  by_cases hg : g ∈ iwasawaSet hε (LocInt w).toSubring
  · -- For `g = k u`, put `ν i = radicalHom hε (κ i)`. The value at `g * m i` is `φ (u y u⁻¹ ν i)`,
    -- since `N` is commutative.
    simp only [Set.indicator_of_mem ((mul_radical_mem_iwasawaSet_iff hε (hm _)).2 hg)]
    obtain ⟨k, hk, _, ⟨Y, rfl⟩, rfl⟩ := hg
    set u : GL n (LocField w) := radicalHom hε Y
    rw [← h_sum (ofSplitPlace hw u * y * (ofSplitPlace hw u)⁻¹)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_comm : Commute (ofSplitPlace hw (radicalHom hε (κ i))) (ofSplitPlace hw u)⁻¹ :=
      (((Commute.all (κ i) Y).map (radicalHom hε)).map (ofSplitPlace hw)).inv_right
    calc φ (ofSplitPlace hw (k * u * m i) * y * (ofSplitPlace hw (k * u * m i))⁻¹)
        = φ (ofSplitPlace hw k * (ofSplitPlace hw u *
          (ofSplitPlace hw (m i) * y * (ofSplitPlace hw (m i))⁻¹) *
            (ofSplitPlace hw u)⁻¹) * (ofSplitPlace hw k)⁻¹) := by
          simp only [map_mul, _root_.mul_inv_rev, mul_assoc]
      _ = φ (ofSplitPlace hw u * (y * ofSplitPlace hw (radicalHom hε (κ i))) *
        (ofSplitPlace hw u)⁻¹) := by
          rw [h_inv k hk, h_conj]
      _ = φ (ofSplitPlace hw u * y * (ofSplitPlace hw u)⁻¹ * ofSplitPlace hw
        (radicalHom hε (κ i))) := by
          simp only [mul_assoc, h_comm.eq]
  · simp [mul_radical_mem_iwasawaSet_iff hε (hm _), hg]

/-- Let `φ` be invariant under conjugation by `GL_n(O_w)`, let its right translates by a non-empty
finite family in the radical `N` of `ε` have sum zero, and let `p(y_w) = ε`. Then the integral of
`φ (g y g⁻¹)` over `g ∈ GL_n(O_w) N` vanishes, if it converges. -/
lemma integral_indicator_iwasawaSet_eq_zero (μ : Measure (GL n (LocField w))) [μ.IsHaarMeasure]
    [μ.InnerRegular] {ε : Matrix n n (LocField w)} (hε : IsIdempotentElem ε) {p : (LocField w)[X]}
    {ι : Type} [Fintype ι] [Nonempty ι] {κ : ι → Multiplicative (Matrix n n (LocField w))}
    {φ : Gf E n → ℂ}
    (h_inv : ∀ k ∈ localIntGL n w, ∀ x : Gf E n,
      φ (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = φ x)
    (h_sum : ∀ x : Gf E n, ∑ i : ι, φ (x * ofSplitPlace hw (radicalHom hε (κ i))) = 0)
    {y : Gf E n} (hy : aeval (y.atPlace w).1 p = ε)
    (h_int : Integrable ((iwasawaSet hε (LocInt w).toSubring).indicator
      fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) μ) :
    ∫ g : GL n (LocField w), (iwasawaSet hε (LocInt w).toSubring).indicator
      (fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)) g ∂μ = 0 := by
  -- Right translates of the integrand `F` by elements `m i` of `N` add up to zero, and each of them
  -- has the integral of `F`.
  have h_fill (i : ι) : ∃ m ∈ (radicalHom hε).range,
      ofSplitPlace hw m * y * (ofSplitPlace hw m)⁻¹ = y * ofSplitPlace hw (radicalHom hε (κ i)) :=
    exists_conj_eq_mul_radicalHom hw hε hy (κ i)
  choose m hm h_conj using h_fill
  set F : GL n (LocField w) → ℂ := (iwasawaSet hε (LocInt w).toSubring).indicator
    fun g : GL n (LocField w) ↦ φ (ofSplitPlace hw g * y * (ofSplitPlace hw g)⁻¹)
  have h_translate (g : GL n (LocField w)) : ∑ i : ι, F (g * m i) = 0 :=
    sum_indicator_iwasawaSet_mul_eq_zero hw hε h_inv h_sum hm h_conj g
  have h_preserving (i : ι) : MeasurePreserving (fun g : GL n (LocField w) ↦ g * m i) μ μ :=
    ⟨measurable_mul_const _, map_mul_right_eq_self_of_mem_range_radicalHom μ hε (hm i)⟩
  have h_integral (i : ι) : ∫ g, F (g * m i) ∂μ = ∫ g, F g ∂μ :=
    (h_preserving i).integral_comp (measurableEmbedding_mulRight (m i)) F
  have h_card : (Fintype.card ι : ℂ) * ∫ g, F g ∂μ = 0 :=
    calc _ = ∑ i : ι, ∫ g, F (g * m i) ∂μ := by simp [h_integral]
      _ = ∫ g, ∑ i : ι, F (g * m i) ∂μ :=
        (integral_finsetSum _ fun i _ ↦ (h_preserving i).integrable_comp_of_integrable h_int).symm
      _ = 0 := by simp [h_translate]
  simpa using h_card

/-! ### The three steps together -/

/-- **Coprime factors.** Let `A, B` be coprime non-units of `E_w[X]` for a split place `w`, and let
`I` be a linear form on the test functions on the finite adelic group `Gf E n` that is invariant
under conjugation (`translate (g, g) f` is `x ↦ f (g⁻¹ x g)`) and depends only on the restriction to
the set of elements with characteristic polynomial `A B` at `w`. Then `I` kills every `φ` that is
cuspidal at `w`, that is, whose sums of translates over the unipotent radicals of the proper
coordinate parabolic subgroups over the residue field at `w` vanish. -/
theorem eq_zero_of_coprime_factors (hAB : IsCoprime A B) (hA : ¬IsUnit A) (hB : ¬IsUnit B)
    (I : TestFunction (Gf E n) →ₗ[ℂ] ℂ)
    (h_conj : ∀ (g : Gf E n) (f : TestFunction (Gf E n)), I (translate (g, g) f) = I f)
    (h_supp : ∀ f : TestFunction (Gf E n),
      (∀ y : Gf E n, (y.atPlace w).1.charpoly = A * B → f.1 y = 0) → I f = 0)
    {φ : TestFunction (Gf E n)} (hφ : IsCuspidalAt hw φ) : I φ = 0 := by
  obtain ⟨u, v, huv⟩ := hAB
  have hI : IsInvariantDistribution (atSplitContinuous hw) (charpolyLocus n (A * B)) I :=
    { map_conjugate := fun g ↦ h_conj (ofSplitPlace hw g), eq_zero := h_supp }
  obtain h_empty | ⟨y₀, hy₀⟩ := (charpolyLocus n (A * B)).eq_empty_or_nonempty
  · exact hI.eq_zero φ (by simp [h_empty])
  obtain ⟨T, hT_empty, hT_univ, hT_card⟩ := exists_finset_card_eq_natDegree hA hB hy₀
  obtain ⟨ι, _, _, κ, hκ⟩ := hφ.exists_sum_translate_eq_zero hT_empty hT_univ
  -- Replace `φ` by the mean `ψ` of its conjugates under `GL_n(O_w)`.
  set ψ : TestFunction (Gf E n) := compactMean (conjugate (atSplitContinuous hw)) (localIntGL n w) φ
  have h_inv (k : GL n (LocField w)) (hk : k ∈ localIntGL n w) (x : Gf E n) :
      ψ.1 (ofSplitPlace hw k * x * (ofSplitPlace hw k)⁻¹) = ψ.1 x := by
    have h_fixed : conjugate (atSplitContinuous hw) k⁻¹ ψ = ψ := apply_compactMean (inv_mem hk) φ
    simpa [conjugate_apply, atSplitContinuous_apply] using congrFun (congrArg Subtype.val h_fixed) x
  have h_sum (x : Gf E n) :
      ∑ i : ι, ψ.1 (x * ofSplitPlace hw (radicalHom (isIdempotentElem_coordProjector T) (κ i))) =
        0 :=
    sum_compactMean_conjugate_eq_zero (j := atSplitContinuous hw) hκ x
  -- Step 1: the block diagonal elements `X` form a slice for the block diagonal group `H`.
  let H : Subgroup (GL n (LocField w)) := blockDiagonalGroup (coordProjector T)
  let X : Set (Gf E n) := blockLocus n (A * B) (v * B) (coordProjector T)
  have h_slice : IsSlice (atSplitContinuous hw) H (charpolyLocus n (A * B)) X :=
    isSlice_blockLocus hw huv hT_card
  have : LocallyCompactSpace H := h_slice.isClosed_subgroup.locallyCompactSpace
  -- Step 3: a non-zero multiple of `ψ` is the image of a function `Ψ`, equal to `ψ (g y g⁻¹)` on
  -- `GL_n(O_w) N × X` and to `0` on the rest of `GL_n(E_w) × X`, whose integrals over `g` vanish.
  obtain ⟨Ψ, hΨ⟩ := exists_testFunction_eq_indicator hw (isIdempotentElem_coordProjector T) (v * B)
    h_inv
  let vol : ℝ := (Measure.haar : Measure H).real ((localIntGL n w).subgroupOf H)
  have h_vol : vol ≠ 0 := measureReal_subgroupOf_localIntGL_ne_zero h_slice.isClosed_subgroup _
  have h_image : IsImage (atSplitContinuous hw) (Measure.haar : Measure H) X Ψ ((vol : ℂ) • ψ) :=
    isImage_blockLocus_smul hw Measure.haar hΨ
  have h_integral (y : Gf E n) (hy : y ∈ X) :
      ∫ g : GL n (LocField w), Ψ.1 (g, y) ∂Measure.haar = 0 := by
    simp only [hΨ y hy.2]
    exact integral_indicator_iwasawaSet_eq_zero hw _ _ h_inv h_sum hy.2
      (by simpa only [hΨ y hy.2] using integrable_prodMk_left Ψ Measure.haar y)
  -- Step 2: `I` kills the image of `Ψ`.
  have h_zero : I ((vol : ℂ) • ψ) = 0 :=
    hI.eq_zero_of_isImage h_slice (isOpen_localIntGL w) (isCompact_localIntGL w) Measure.haar
      h_integral h_image
  rw [map_smul, hI.map_compactMean] at h_zero
  simpa [h_vol] using h_zero

end Place

end New

end GrhPort6

-- Lib.Adelic.TraceFormula.ReduciblePolynomials
section GrhPort7

/-!
# The geometric side, polynomial by polynomial

The geometric side of the trace formula is the integral over `x ∈ [G]` of the sum of the values
of `k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ`. For a cusp kernel `k` of large enough order
it is the sum of the parts given by the characteristic polynomials `R` of the `γ`. If moreover `φ`
is cuspidal at one split place and, on its support, `0` is a simple root of the characteristic
polynomial modulo a place `w'`, then the part of an `R` that is not irreducible is `0`.

Notions from other files:
* `Space E n s`: a hermitian space `V` over `E`, with a matrix `V.J` and an adelic point;
  `U V.J` is its group of rational points and `V.ratEmbed` maps that group into `G E s`.
* `G E s`: the adelic unitary group, with factors `GInf E s` at the infinite places and `Gf E n`
  at the finite ones; `V.Γ` is the image of `U V.J` in it and `V.quotMeasure` computes integrals
  over the quotient `[G] = V.Γ \ G E s`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of
  `γ` lies in `S`, and `0` otherwise.
* `IsCuspKernel B k`: the kernel `k` on `GInf E s` is a minimal idempotent for convolution that is
  reproduced by a compactly supported function and decays to order `B`.
* `IsCuspidalAt hw φ`: at the split place `w` the sums of the translates of `φ` over the unipotent
  radicals of the proper parabolic subgroups over the residue field vanish.

Part of a known result: Comparison of simple trace formulas for unitary groups that differ only at
real places. See `Lib.Adelic.TraceFormula.TraceComparison`.
-/

open MeasureTheory Matrix Polynomial Filter Topology

noncomputable section

namespace New

/-- A monic polynomial that is neither irreducible nor a proper power is a product of two coprime
polynomials of positive degree. -/
lemma exists_isCoprime_mul_of_not_irreducible {F : Type} [Field F] {R : F[X]} (h_monic : R.Monic)
    (h_red : ¬Irreducible R) (h_pow : ∀ (Q : F[X]) (j : ℕ), 1 < j → R ≠ Q ^ j) :
    ∃ A B : F[X], IsCoprime A B ∧ ¬IsUnit A ∧ ¬IsUnit B ∧ R = A * B := by
  have h_not_unit : ¬IsUnit R := fun h_unit ↦
    h_pow 1 2 one_lt_two (by simp [h_monic.isUnit_iff.1 h_unit])
  -- Split off the largest power of a monic irreducible factor `Q`.
  obtain ⟨Q, hQ_monic, hQ_irred, hQ_dvd⟩ := R.exists_monic_irreducible_factor h_not_unit
  obtain ⟨i, A, h_not_dvd, rfl⟩ : ∃ (i : ℕ) (A : F[X]), ¬Q ∣ A ∧ R = Q ^ i * A :=
    WfDvdMonoid.max_power_factor h_monic.ne_zero hQ_irred
  have hi : i ≠ 0 := fun hi ↦ h_not_dvd (by simpa [hi] using hQ_dvd)
  refine ⟨Q ^ i, A, (hQ_irred.coprime_iff_not_dvd.2 h_not_dvd).pow_left,
    mt (isUnit_pow_iff hi).1 hQ_irred.not_isUnit, fun h_unit ↦ ?_, rfl⟩
  obtain rfl : A = 1 := ((hQ_monic.pow i).of_mul_monic_left h_monic).isUnit_iff.1 h_unit
  obtain rfl | hi_gt : i = 1 ∨ 1 < i := by omega
  · exact h_red (by simpa using hQ_irred)
  · exact h_pow Q i hi_gt (mul_one _)

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) {B : ℕ} {k : GInf E s → ℂ}

/-- Let `γ` be a rational point of the space `V`, embedded by `V.ratEmbed` in the adelic group, and
`x` an adelic point. At a finite place `w`, the characteristic polynomial of the component of
`x⁻¹ γ x` is the image over the completion `LocField w` of the characteristic polynomial of `γ`. -/
lemma charpoly_atPlace_conj_ratEmbed (w : FinPlace E) (γ : U V.J) (x : G E s) :
    ((x⁻¹ * V.ratEmbed γ * x).2.atPlace w).1.charpoly
      = (γ : Matrix n n E).charpoly.map (algebraMap E (LocField w)) := by
  set y : Gf E n := (x⁻¹ * V.ratEmbed γ * x).2
  -- Over the finite adeles, `y` is conjugate to the image of `γ`.
  set z : GL n (𝔸f E) := V.xFin * x.2
  have h_conj : (y : GL n (𝔸f E)) =
      z⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ.1 * z := by
    change (x.2 : GL n (𝔸f E))⁻¹ * V.embFin γ * x.2 = _
    simp [z, coe_embFin, mul_assoc]
  calc _ = (y : Matrix n n (𝔸f E)).charpoly.map (evalAt w) := charpoly_map _ _
    _ = ((γ : Matrix n n E).map (algebraMap E (𝔸f E))).charpoly.map (evalAt w) := by
      rw [h_conj, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']
      rfl
    _ = (γ : Matrix n n E).charpoly.map (algebraMap E (LocField w)) := by
      rw [charpoly_map, Polynomial.map_map]
      rfl

/-- For a set `S` of polynomials, the sum of `V.polyTerm k φ S γ x` over the rational points `γ`,
that is, of the values of `k ⊗ φ` at `x⁻¹ γ x` for the `γ` with characteristic polynomial in `S`,
does not change when `x` is multiplied on the left by a rational point `δ`. -/
lemma tsum_polyTerm_ratEmbed_mul (φ : Gf E n → ℂ) (S : Set E[X]) (δ : U V.J) (x : G E s) :
    ∑' γ : U V.J, V.polyTerm k φ S γ (V.ratEmbed δ * x) = ∑' γ : U V.J, V.polyTerm k φ S γ x := by
  rw [← (MulAut.conj δ).toEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  have h_charpoly : ((δ * γ * δ⁻¹ : U V.J) : Matrix n n E).charpoly =
      (γ : Matrix n n E).charpoly := by
    simp
  have h_point : (V.ratEmbed δ * x)⁻¹ * V.ratEmbed (δ * γ * δ⁻¹) * (V.ratEmbed δ * x)
      = x⁻¹ * V.ratEmbed γ * x := by simp [mul_assoc]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, kernelTerm,
    h_charpoly, h_point]

variable [Nonempty n]

omit [Nonempty n] in
/-- For a measurable `k` and a test function `φ`, the sum of the values of `k ⊗ φ` at `x⁻¹ γ x`,
over the rational points `γ` with characteristic polynomial in `S`, is measurable in `x`. -/
lemma measurable_tsum_polyTerm (hk : Measurable k) (φ : TestFunction (Gf E n)) (S : Set E[X]) :
    Measurable fun x : G E s ↦ ∑' γ : U V.J, V.polyTerm k φ S γ x := by
  fun_prop

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3` (`IsCuspKernel`), and `φ` a test
function. The sum of the values of `k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ` with
characteristic polynomial in `S`, is integrable in `x` over the quotient `[G]` of the adelic
group by the rational points, for the measure `V.quotMeasure`. -/
lemma integrable_tsum_polyTerm (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (φ : TestFunction (Gf E n)) (S : Set E[X]) :
    Integrable (fun x : G E s ↦ ∑' γ : U V.J, V.polyTerm k φ S γ x) V.quotMeasure := by
  obtain ⟨D, hD⟩ := V.exists_norm_tsum_polyTerm_le hB φ he
  exact .of_bound (V.measurable_tsum_polyTerm he.continuous.measurable φ S).aestronglyMeasurable D
    (.of_forall fun x ↦ hD x S)

/-- The part of the geometric side given by the polynomials in `S`: the integral over `[G]` of the
sum of the values of `k ⊗ φ` at `x⁻¹ γ x`, over the rational points `γ` whose characteristic
polynomial lies in `S`. Here `k` is a cusp kernel of order `B ≥ 13 * card n ^ 3`, so the sum is
integrable. It is a linear form in the test function `φ : TestFunction (Gf E n)`, which has an
underlying function `φ.1 : Gf E n → ℂ`. -/
def geometricSide (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k) (S : Set E[X]) :
    TestFunction (Gf E n) →ₗ[ℂ] ℂ where
  toFun φ := ∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ S γ x ∂V.quotMeasure
  map_add' φ ψ := by
    rw [← integral_add (V.integrable_tsum_polyTerm hB he φ S)
      (V.integrable_tsum_polyTerm hB he ψ S)]
    congr with x
    rw [← (V.summable_polyTerm hB φ he.decay S x).tsum_add (V.summable_polyTerm hB ψ he.decay S x)]
    simp [kernelTerm, mul_add]
  map_smul' c φ := by
    simp [← integral_const_mul, ← tsum_mul_left, kernelTerm, mul_left_comm _ c]

/-- The value of the linear form `geometricSide` at `φ`, as an integral over `[G]`. -/
lemma geometricSide_apply (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (φ : TestFunction (Gf E n)) : V.geometricSide hB he S φ =
      ∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ S γ x ∂V.quotMeasure := rfl

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3` and `φ` a test function. For a finite
set `F` of polynomials, the part `geometricSide F` of the geometric side, which is the integral
over `[G]` of the sum of the values of `k ⊗ φ` at `x⁻¹ γ x` over the rational points `γ` with
characteristic polynomial in `F`, is the sum of the parts given by the elements of `F`. -/
lemma geometricSide_coe_finset (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (F : Finset E[X]) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he F φ = ∑ R ∈ F, V.geometricSide hB he {R} φ := by
  classical
  simp only [geometricSide_apply]
  rw [← integral_finsetSum F fun R _ ↦ V.integrable_tsum_polyTerm hB he φ {R}]
  congr with x
  change ∑' γ : U V.J, V.polyTerm k φ F γ x = ∑ R ∈ F, ∑' γ : U V.J, V.polyTerm k φ {R} γ x
  rw [← Summable.tsum_finsetSum fun R _ ↦ V.summable_polyTerm hB φ he.decay {R} x]
  exact tsum_congr fun γ ↦ by simp [kernelTerm, Set.indicator_apply]

/-- Let `V` be a hermitian space with a point over the CM field `E`, and let `φ` be a test function
on `G_f`. Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3` on `G_∞`: a minimal idempotent for
which `‖x‖^(B+1) k(x)` is integrable, `‖x‖^B k(x)` is bounded, and `α ∗ k = k` for some continuous
compactly supported `α`. The geometric side, which is the integral over `[G]` of the sum of the
values of `k ⊗ φ` at `x⁻¹ γ x` over all rational points `γ`, is the convergent sum over the
polynomials `R` of its parts given by the `γ` with characteristic polynomial `R`. -/
theorem hasSum_geometricSide (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (φ : TestFunction (Gf E n)) :
    HasSum (fun R : E[X] ↦ V.geometricSide hB he {R} φ) (V.geometricSide hB he .univ φ) := by
  classical
  -- Let `F` increase through the finite sets of polynomials. The sums over the `γ` with
  -- polynomial in `F` converge at each point and are uniformly bounded.
  have : Countable E[X] := (AddMonoidAlgebra.coeff_injective.comp toFinsupp_injective).countable
  have h_pointwise (x : G E s) :
      Tendsto (fun F : Finset E[X] ↦ ∑' γ : U V.J, V.polyTerm k φ F γ x) atTop
        (𝓝 (∑' γ : U V.J, V.polyTerm k φ .univ γ x)) := by
    refine tendsto_tsum_of_dominated_convergence (V.summable_polyTerm hB φ he.decay .univ x).norm
      (fun γ ↦ tendsto_const_nhds.congr' ?_) (.of_forall fun F γ ↦ ?_)
    · filter_upwards [eventually_finset_mem_atTop (γ : Matrix n n E).charpoly] with F hF
      simp [kernelTerm, hF]
    · -- Each term is dominated by the term for the set of all polynomials.
      simp only [polyTerm, kernelTerm, norm_mul]
      gcongr
      exact norm_indicator_le_of_subset (Set.subset_univ _) 1 _
  obtain ⟨D, hD⟩ := V.exists_norm_tsum_polyTerm_le hB φ he
  have h_limit : Tendsto (fun F : Finset E[X] ↦ V.geometricSide hB he F φ) atTop
      (𝓝 (V.geometricSide hB he .univ φ)) :=
    tendsto_integral_filter_of_norm_le_const
      (.of_forall fun F ↦ (V.integrable_tsum_polyTerm hB he φ F).aestronglyMeasurable)
      ⟨D, .of_forall fun F ↦ .of_forall fun x ↦ hD x F⟩ (.of_forall h_pointwise)
  exact h_limit.congr fun F ↦ V.geometricSide_coe_finset hB he F φ

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3`. Each part `geometricSide S` of the
geometric side, an integral over the quotient of the adelic group by the image `V.Γ` of the rational
points, is invariant under the conjugation `TestFunction.translate (g, g)` of the test function,
`y ↦ φ(g⁻¹ y g)`, by a finite adelic point `g`. The proof is the substitution `x ↦ x * (1, g)`. -/
lemma geometricSide_translate (hB : 13 * Fintype.card n ^ 3 ≤ B) (he : IsCuspKernel B k)
    (S : Set E[X]) (g : Gf E n) (φ : TestFunction (Gf E n)) :
    V.geometricSide hB he S (TestFunction.translate (g, g) φ) = V.geometricSide hB he S φ := by
  have h_term (γ : U V.J) (x : G E s) :
      V.polyTerm k (TestFunction.translate (g, g) φ) S γ x = V.polyTerm k φ S γ (x * (1, g)) := by
    simp [kernelTerm, TestFunction.translate_apply, mul_assoc]
  have : IsScalarTower V.Γ (G E s) (G E s) := ⟨fun δ x y ↦ mul_assoc δ.1 x y⟩
  have h_inv : ∀ (δ : V.Γ) (x : G E s),
      ∑' γ : U V.J, V.polyTerm k φ S γ (δ • x) = ∑' γ : U V.J, V.polyTerm k φ S γ x := by
    rintro ⟨_, δ₀, rfl⟩ x
    exact V.tsum_polyTerm_ratEmbed_mul φ S δ₀ x
  simp only [geometricSide_apply, h_term]
  exact (identDistrib_orbitMeasure_mul_right (X := G E s) (1, g) h_inv
    (V.measurable_tsum_polyTerm he.continuous.measurable φ S)).integral_eq

/-- For a cusp kernel `k` of order `B ≥ 13 * card n ^ 3`, the part of the geometric side given by
the polynomial `R` (the integral of the sum over the rational points with characteristic polynomial
`R`) is `0` if the test function `φ`, with underlying function `φ.1`, vanishes at all finite adelic
points whose component at the finite place `w` has as characteristic polynomial the image of `R`
over the completion `LocField w`. -/
lemma geometricSide_singleton_eq_zero_of_forall (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (he : IsCuspKernel B k) (w : FinPlace E) {R : E[X]}
    {φ : TestFunction (Gf E n)} (h_zero : ∀ y : Gf E n,
      (y.atPlace w).1.charpoly = R.map (algebraMap E (LocField w)) → φ.1 y = 0) :
    V.geometricSide hB he {R} φ = 0 := by
  have h_term (γ : U V.J) (x : G E s) : V.polyTerm k φ {R} γ x = 0 := by
    by_cases hγ : (γ : Matrix n n E).charpoly = R
    · rw [polyTerm, kernelTerm, h_zero _ (by rw [charpoly_atPlace_conj_ratEmbed, hγ])]
      simp
    · simp [kernelTerm, hγ]
  simp [geometricSide_apply, h_term]

/-- Let `k` be a cusp kernel of order `B ≥ 13 * card n ^ 3`. Let the test function `φ` be cuspidal
at the split place `w` (the sums of its translates over the unipotent radicals of the proper
parabolic subgroups over the residue field vanish), and let each point of the support of `φ` be
integral at `w'` with `0` a simple root of its characteristic polynomial modulo `w'`
(`HasSimpleZero`). If the polynomial `R` is not irreducible, then the part of the geometric side
given by `R`, the integral of the sum over the rational points with characteristic polynomial `R`,
is `0`. -/
theorem geometricSide_singleton_eq_zero (hB : 13 * Fintype.card n ^ 3 ≤ B)
    (hk : IsCuspKernel B k) {w w' : FinPlace E} {hw : w.IsSplit} {φ : TestFunction (Gf E n)}
    (h_cusp : IsCuspidalAt hw φ)
    (h_supp : ∀ g : Gf E n, φ.1 g ≠ 0 → HasSimpleZero (g.atPlace w')) {R : E[X]}
    (hR : ¬Irreducible R) : V.geometricSide hB hk {R} φ = 0 := by
  by_contra h_ne
  -- Some point of the support has the image of `R` as its polynomial at `w'`.
  -- Hence `R` is not a proper power.
  obtain ⟨y, hy_charpoly, hy_ne⟩ : ∃ y : Gf E n,
      (y.atPlace w').1.charpoly = R.map (algebraMap E (LocField w')) ∧ φ.1 y ≠ 0 := by
    by_contra! h_zero
    exact h_ne (V.geometricSide_singleton_eq_zero_of_forall hB hk w' h_zero)
  have h_monic : R.Monic := monic_map_iff.1 <| by
    simpa only [hy_charpoly] using charpoly_monic (y.atPlace w' : Matrix n n (LocField w'))
  have h_pow (Q : E[X]) (j : ℕ) (hj : 1 < j) : R ≠ Q ^ j := fun hQ ↦
    (h_supp y hy_ne).charpoly_ne_pow (Q.map (algebraMap E _)) hj (by simp [hy_charpoly, hQ])
  obtain ⟨A, C, h_coprime, hA, hC, rfl⟩ :=
    exists_isCoprime_mul_of_not_irreducible h_monic hR h_pow
  -- The part of `R = A * C` is an invariant linear form that only sees the fibre of `R` at `w`.
  set f : E →+* LocField w := algebraMap E (LocField w)
  have h_fibre (ψ : TestFunction (Gf E n))
      (h_zero : ∀ y : Gf E n, (y.atPlace w).1.charpoly = A.map f * C.map f → ψ.1 y = 0) :
      V.geometricSide hB hk {A * C} ψ = 0 :=
    V.geometricSide_singleton_eq_zero_of_forall hB hk w (by rwa [Polynomial.map_mul])
  exact h_ne (eq_zero_of_coprime_factors hw (h_coprime.map (mapRingHom f))
    (mt (isUnit_map f).1 hA) (mt (isUnit_map f).1 hC) _ (V.geometricSide_translate hB hk _)
    h_fibre h_cusp)

end Space

end New

end

end GrhPort7

-- Lib.Adelic.TraceFormula.OrbitalUnfolding
section GrhPort8

/-!
# Kernels of levels as forms, and unfolding of orbital integrals

This file shows that the conjugate of the kernel of a level `K` is a form of type `e`. It expands
the kernel of `e ⊗ (a ⋆ 1_K)` in an orthonormal basis of forms. It writes `vol K` times the trace
on forms as the integral over `[G] = Γ \ G` of the kernel on the diagonal. It introduces classes
of pairs (finite frame, rational matrix) and orbital integrals, and it unfolds the term of an
irreducible characteristic polynomial into orbital integrals. It ends with triple kernels, the
rotation of triples and the trace property of this rotation.

## Main definitions and results

* `New.Space.exists_kernel_form`, `New.Space.partialKernel_convIndicator_eq_sum`: the conjugate of
  the kernel of a level `K` is a form, and the kernel of `e ⊗ (a ⋆ 1_K)`, for `a` in the group
  algebra of `G_f`, expands in an orthonormal basis.
* `New.Space.volume_mul_trace_eq`: the volume of the level times the trace on forms is the integral
  over `Γ \ G` of the kernel on the diagonal.
* `New.frameClass`, `New.Space.orbitalIntegral_unfold`: classes of pairs (finite frame, rational
  matrix) index the conjugacy classes of all spaces at once, and for irreducible `R` the term of `R`
  unfolds into orbital integrals.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which are the bounded automorphic
  functions on `G` fixed by `e`; a level `K` is an open subgroup of the standard compact subgroup.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

noncomputable section

/-! ## The kernel of a level is a form -/

open MeasureTheory Fintype

/-- Let `e` be a cusp kernel of order `B > 8 n ^ 2` on the real group of a space `V` and `K` a
level, that is, an open subgroup of the standard compact subgroup of `G_f`. For fixed `x` there is a
form of type `e` (a bounded automorphic function fixed by `e`) of level `K` whose conjugate is the
kernel `g ↦ ∑_γ (e ⊗ 1_K)(x γ g)`, the sum over the rational points. -/
theorem New.Space.exists_kernel_form {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} (V : Space E n s) {e : GInf E s → ℂ} {B : ℕ} (hB : 8 * card n ^ 2 < B)
    (he : IsCuspKernel B e) (x : G E s) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    ∃ k : levelSpace (V.formRep e) K, ∀ g : G E s, starRingEnd ℂ (k.val g) =
      ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
  classical
  -- The conjugate is `F g = ∑_γ (e ⊗ 1_K)(g⁻¹ γ x⁻¹)`. The moduli of its terms have a bounded sum,
  -- each term is fixed by `e`, and `F` is left invariant under `V.Γ` and of level `K`.
  let φ : TestFunction (Gf E n) := TestFunction.indicator hK.isOpen hK.isCompact
  let F (g : G E s) : ℂ := V.partialKernel e φ .univ g x⁻¹
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le_height hB φ he.decay
  have h_height : 0 < V.height x⁻¹ := V.height_pos x⁻¹
  have he_meas : Measurable e := he.continuous.measurable
  have hF_bdd : IsBoundedMeasurable F :=
    ⟨Measurable.stronglyMeasurable (by fun_prop [partialKernel]), _, fun g ↦
      norm_tsum_le_of_tsum_enorm_le (by positivity) (h_bound .univ g x⁻¹)⟩
  have hF_fix : realConv e F = F :=
    V.realConv_partialKernel φ he.toIsIdempotentKernel fun g ↦ h_bound .univ g x⁻¹
  have hF_rat : V.Γ.FixesLeft F := by
    rintro _ ⟨ν, rfl⟩ g
    exact V.partialKernel_ratEmbed_mul φ (fun _ ↦ .rfl) g x⁻¹
  have hF_level : HasLevel F K := V.hasLevel_partialKernel
    (fun u hu y ↦ by simp [φ, TestFunction.indicator, Set.indicator,
      K.mul_mem_cancel_left (inv_mem hu)]) .univ x⁻¹
  obtain ⟨k, hk⟩ : ∃ k : levelSpace (V.formRep e) K, k.val.val = realConv e F :=
    exists_form_eq_realConv ⟨K, hK.isOpen⟩ hF_bdd hF_rat hF_level he.toIsIdempotentKernel
  refine ⟨k, fun g ↦ ?_⟩
  -- Conjugate term by term and replace `γ` by `γ⁻¹`, using `e y⁻¹ = conj (e y)`.
  have hφ_inv (y : Gf E n) : starRingEnd ℂ (φ.1 y⁻¹) = Set.indicator K 1 y := by
    simp [φ, TestFunction.indicator, Set.indicator, apply_ite (starRingEnd ℂ)]
  have h_term (γ : U V.J) :
      starRingEnd ℂ (V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) =
        e (x * V.ratEmbed γ * g).1 * Set.indicator K 1 (x * V.ratEmbed γ * g).2 := by
    rw [kernelTerm, show g⁻¹ * V.ratEmbed γ⁻¹ * x⁻¹ = (x * V.ratEmbed γ * g)⁻¹ by simp [mul_assoc],
      Prod.fst_inv, Prod.snd_inv, he.apply_inv, map_mul, map_mul, hφ_inv, Complex.conj_conj,
      Set.indicator_univ, Pi.one_apply, map_one, one_mul]
  let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
  calc starRingEnd ℂ (k.val g) = starRingEnd ℂ (F g) := by rw [← hF_fix, ← hk]
    _ = starRingEnd ℂ (∑' γ : U V.J, V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) :=
        congrArg _ ((Equiv.inv (U V.J)).tsum_eq fun γ ↦ V.kernelTerm e φ _ g γ x⁻¹).symm
    _ = ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
        rw [Complex.conj_tsum, ← i.tsum_eq]
        exact tsum_congr h_term

/-! ## Orbital integrals and the comparison of traces -/

open NumberField Measure Matrix Polynomial Module Subgroup Complex MulAction New.Variety Finset
  Equiv Real ConjAct ENNReal
open scoped Norms.L2Operator InnerProductSpace ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Classes of pairs `(x, y)` of a finite adelic frame `x`, up to the unitary group on the right,
and an invertible rational matrix `y`, under `z • (x, y) = (z x, z y z⁻¹)` for rational `z`. For a
space `V` the class of `(V.xFin, γ)` records the conjugacy class of the rational isometry `γ`, so
that the conjugacy classes of different spaces can be compared. A pair is stored as a marked triple
with the trivial mark. -/
abbrev FrameClass (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] : Type :=
  orbitRel.Quotient (GL n E) (MarkedTriple (U (1 : Matrix n n (𝔸f E))) Unit)

/-- The class of a frame and a rational matrix. -/
def frameClass (a : GL n (𝔸f E) × GL n E) : FrameClass E n :=
  Quotient.mk (orbitRel (GL n E) (MarkedTriple (U 1) Unit)) (⟦a.1⟧, a.2, ())

/-- Two pairs of a finite adelic frame and a rational matrix have the same class if and only if a
rational matrix `z` carries the coset `x' G_f` to `x G_f` and conjugates `y'` to `y`; here `G_f` is
the unitary group of the identity over the finite adeles. -/
lemma frameClass_eq_iff {x x' : GL n (𝔸f E)} {y y' : GL n E} :
    frameClass (x, y) = frameClass (x', y') ↔
      ∃ z : GL n E, x⁻¹ * toFinGL z * x' ∈ U 1 ∧ z * y' * z⁻¹ = y := by
  refine Quotient.eq.trans (exists_congr fun z ↦ ?_)
  -- Write out the action of `z` on a marked triple and compare the components.
  change ((⟦toFinGL z * x'⟧, z * y' * z⁻¹, ()) :
    (GL n (𝔸f E) ⧸ U (1 : Matrix n n (𝔸f E))) × GL n E × Unit) = (⟦x⟧, y, ()) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, eq_comm]
  simp [← QuotientGroup.eq, mul_assoc]

/-- The classes of the pairs `(x, y)` in which `y` has the characteristic polynomial `R` and is an
elliptic isometry, with the signs `ε` on its eigenlines, of a form for which `x` is an orthonormal
frame. -/
def signedClasses (R : E[X]) (ε : InfinitePlace E → n → ℤˣ) : Set (FrameClass E n) :=
  {c : FrameClass E n | ∃ (x : GL n (𝔸f E)) (y : GL n E),
    y.1.charpoly = R ∧ HasSignType ε 1 y {1} x ∧ frameClass (x, y) = c}

namespace Space

variable {s : n → ℤˣ} (V : Space E n s) {B : ℕ} {k e : GInf E s → ℂ}

/-- The term `(k ⊗ φ)(x⁻¹ γ x)` of a rational point `γ`. -/
def orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) (x : G E s) : ℂ :=
  k (x⁻¹ * V.ratEmbed γ * x).1 * φ (x⁻¹ * V.ratEmbed γ * x).2

/-- The orbital integral `I_γ`: the integral of the term of `γ` over `G` modulo the rational
centraliser of `γ`. -/
def orbitalIntegral (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) : ℂ :=
  ∫ x : G E s, V.orbitalIntegrand k φ γ x ∂((centralizer {γ}).map V.ratEmbed).quotMeasure

/-- For a function `k` on the real group and `φ` on the finite adelic one, the contribution of the
class `c` to the integral of the terms with polynomial `R`: the sum of their integrals against
`V.quotMeasure` for the rational points `γ` such that `(V.xFin, γ)` lies in `c`. -/
def classIntegral (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (R : E[X]) (c : FrameClass E n) : ℂ :=
  ∑' γ : (fun γ : U V.J ↦ frameClass (V.xFin, (γ : GL n E))) ⁻¹' {c},
    ∫ x : G E s, V.polyTerm k φ {R} γ x ∂V.quotMeasure

/-- Let `y` be a finite adelic orthonormal frame of the form `β` and `V` a space with form `J` and
finite frame `V.xFin`. A rational matrix `z` carries `y` into the coset `V.xFin G_f` if and only if
`zᴴ J z = β`. -/
lemma mem_U_one_iff_gram_eq {y : GL n (𝔸f E)} {z : GL n E} {β : Matrix n n E}
    (hy : (y : Matrix n n (𝔸f E))ᴴ * β.map (algebraMap E (𝔸f E)) * y = 1) :
    V.xFin⁻¹ * toFinGL z * y ∈ U 1 ↔ (z : Matrix n n E)ᴴ * V.J * z = β := by
  -- `V.xFin` is a frame of `V.J` and `y` is a frame of `β`; compose the changes of basis.
  have h_map : (z.1ᴴ * V.J * z.1).map (algebraMap E (𝔸f E)) =
      (toFinGL z).1ᴴ * V.J.map (algebraMap E (𝔸f E)) * (toFinGL z).1 :=
    map_conjTranspose_mul_mul _ (by simp) _ _
  refine ⟨fun hz ↦ map_injective (algebraMap E (𝔸f E)).injective (h_map.trans ?_), fun hz ↦ ?_⟩
  · -- The three factors of `toFinGL z = V.xFin * (V.xFin⁻¹ * toFinGL z * y) * y⁻¹` carry `V.J` to
    -- `1`, `1` to `1`, and `1` to `β`.
    simpa [mul_assoc] using
      gram_mul_of_gram_eq (gram_mul_of_gram_eq V.gram_xFin hz) (gram_inv_of_gram_eq hy)
  · -- The factors of `V.xFin⁻¹ * toFinGL z * y` carry `1` to `V.J`, to `β`, then to `1`.
    exact gram_mul_of_gram_eq
      (gram_mul_of_gram_eq (gram_inv_of_gram_eq V.gram_xFin) (by rw [← h_map, hz])) hy

/-- For a space `V = (J, x)`, let `V.xFin` be the finite part of `x`. Pairs of a finite adelic frame
and a rational matrix are identified under `(x, y) ~ (z x, z y z⁻¹)` for rational `z`, with frames
taken up to the unitary group on the right. Two rational points `γ`, `δ` of `U(J)`, each paired with
the frame `V.xFin`, give the same class exactly if they are conjugate in `U(J)(E)`. -/
lemma frameClass_eq_iff_mem_orbit (γ δ : U V.J) :
    frameClass (V.xFin, (δ : GL n E)) = frameClass (V.xFin, (γ : GL n E)) ↔
      γ ∈ orbit (ConjAct (U V.J)) δ := by
  refine frameClass_eq_iff.trans ?_
  simp only [V.mem_U_one_iff_gram_eq gram_xFin, mem_orbit_conjAct, isConj_iff, Subtype.ext_iff,
    Subgroup.coe_mul, Subgroup.coe_inv, Subtype.exists, mem_U, exists_prop]

/-- The component of a rational point `γ` at an infinite place `w` is the image of the matrix `γ`
under the embedding at `w`, read in the frame `V.x` of the space. -/
lemma coe_ratEmbed_fst (γ : U V.J) (w : InfinitePlace E) :
    ((V.ratEmbed γ).1 w : Matrix n n ℂ) =
      ((V.x.map (evalInf w))⁻¹ : GL n ℂ) * (γ : Matrix n n E).map (Φ w) *
        (V.x.map (evalInf w) : GL n ℂ) := by
  have h_comp : evalInf w ∘ toAdele = (Φ w : E → ℂ) := rfl
  change (V.ratEmbed γ).adeleMatrix.map (evalInf w) = _
  rw [adeleMatrix_ratEmbed, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, h_comp, ← map_inv]
  rfl

/-- The term of a rational point `γ` for its own characteristic polynomial is the integrand of the
orbital integral of `γ`. -/
lemma polyTerm_charpoly (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    V.polyTerm k φ {(γ : Matrix n n E).charpoly} γ = V.orbitalIntegrand k φ γ := by
  funext x
  simp [kernelTerm, orbitalIntegrand]

/-- Translating `x` on the left by a rational point `t` that commutes with `γ` does not change
`x⁻¹ γ x`. -/
lemma conj_ratEmbed_mul {γ t : U V.J} (ht : Commute γ t) (x : G E s) :
    (V.ratEmbed t * x)⁻¹ * V.ratEmbed γ * (V.ratEmbed t * x) = x⁻¹ * V.ratEmbed γ * x := by
  simp only [_root_.mul_inv_rev, mul_assoc, (ht.map V.ratEmbed).left_comm, inv_mul_cancel_left]

/-- The integrand of the orbital integral of `γ` is left invariant under the image in `G` of the
rational centraliser of `γ`. -/
lemma fixesLeft_orbitalIntegrand (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J) :
    ((centralizer {γ}).map V.ratEmbed).FixesLeft (V.orbitalIntegrand k φ γ) := by
  rintro _ ⟨t, ht, rfl⟩ x
  rw [orbitalIntegrand, V.conj_ratEmbed_mul (ht γ rfl), orbitalIntegrand]

/-- The term of `γ` is measurable if the kernel `k` on the real group is. -/
@[fun_prop] lemma measurable_orbitalIntegrand (hk : Measurable k) (φ : TestFunction (Gf E n))
    (γ : U V.J) : Measurable (V.orbitalIntegrand k φ γ) := by
  have hφ : Measurable φ.1 := φ.2.1.continuous.measurable
  fun_prop [orbitalIntegrand]

/-- For a hermitian space `V = (J, x)` over the CM field `E`, let `V.xFin` be the finite part of
`x`. If the contribution `V.classIntegral k φ R c` of the class `c` to the terms with polynomial `R`
is not zero, then `c` is the class of `(V.xFin, γ)` for some rational isometry `γ` of `J`
(`γ : U V.J`) with characteristic polynomial `R`. -/
lemma exists_frameClass_eq_of_classIntegral_ne_zero {φ : Gf E n → ℂ} {R : E[X]} {c : FrameClass E n}
    (hc : V.classIntegral k φ R c ≠ 0) :
    ∃ γ : U V.J, (γ : Matrix n n E).charpoly = R ∧ frameClass (V.xFin, (γ : GL n E)) = c := by
  by_contra h_none
  refine hc ((tsum_congr fun γ ↦ ?_).trans tsum_zero)
  have h_ne : γ.1.1.1.charpoly ∉ ({R} : Set E[X]) := fun h ↦ h_none ⟨γ.1, h, γ.2⟩
  simp only [kernelTerm, Set.indicator_of_notMem h_ne, zero_mul, integral_zero]

/-! ### The kernel -/

/-- Let `e` be a cusp kernel, `K` a level, and `F` the form of type `e` and level `K` whose
conjugate is the kernel of `e ⊗ 1_K` at `g`. The inner product of `F` with a form `v` of this type
and level is `vol K` times the value of `v` at `g`. -/
lemma inner_kernel_form {K : Subgroup (Gf E n)} [hK : IsLevel K] (he : IsCuspKernel B e)
    {g : G E s} {F : levelSpace (V.formRep e) K}
    (hF : ∀ g' : G E s, starRingEnd ℂ ((F : V.Form e).1 g') =
      ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2)
    (v : levelSpace (V.formRep e) K) :
    ⟪F, v⟫_ℂ = volume.real (K : Set (Gf E n)) * (v : V.Form e).1 g := by
  classical
  -- Unfold the sum over `V.Γ`, and use that `K` and `e` fix `v`.
  let χ : Gf E n → ℂ := Set.indicator K 1
  have hχ : ∫ y, χ y = volume.real (K : Set (Gf E n)) := by
    simp [χ, Pi.one_def, integral_indicator_const, hK.isOpen.measurableSet]
  have hχ_int : Integrable χ :=
    .of_integral_ne_zero (hχ.trans_ne (ofReal_ne_zero.2 (measureReal_pos_of_isLevel K).ne'))
  have h_int : Integrable fun y : G E s ↦ e (g⁻¹ * y).1 * χ (g⁻¹ * y).2 * v.1.1 y :=
    v.1.2.isBoundedMeasurable.integrable_mul_comp
      (.comp_mul_left (μ := volume) (he.integrable.mul_prod hχ_int) g⁻¹) id measurable_id
  calc ⟪F, v⟫_ℂ
      = ∫ y : G E s, e (g⁻¹ * y).1 * χ (g⁻¹ * y).2 * v.1.1 y := by
        rw [← (integral_quotMeasure_tsum V.Γ h_int).2]
        have h_rat (γ : V.Γ) (y : G E s) : v.1.1 (γ * y) = v.1.1 y := v.1.2.rat_mul γ γ.2 y
        -- Insert the kernel for the conjugate of `F` in the Petersson product.
        simp [χ, inner_eq_petersson, petersson, hF, h_rat, mul_assoc, ← tsum_mul_right]
    _ = ∫ y : G E s, e y.1 * v.1.1 (g * (y.1, 1)) * χ y.2 := by
        rw [← integral_mul_left_eq_self _ g]
        congr with y
        -- Where `χ` is not `0`, right translation by the finite part fixes `v`, of level `K`.
        have h_level (hy : y.2 ∈ K) : v.1.1 (g * y) = v.1.1 (g * (y.1, 1)) := by
          simpa [Prod.mul_def] using mem_levelSpace_formRep_iff.1 v.2 y.2 hy (g.1 * y.1, g.2)
        simp +contextual [χ, Set.indicator, h_level]
    _ = realConv e v.1.1 g * ∫ y, χ y := integral_prod_mul (fun y ↦ e y * v.1.1 (g * (y, 1))) _
    _ = volume.real (K : Set (Gf E n)) * v.1.1 g := by
        rw [v.1.2.realConv_eq he.integrable, hχ, mul_comm]

/-- The kernel for the characteristic function of the level: if `e` is a cusp kernel of order
`B ≥ 13 n ^ 3`, `K` a level and `b` an orthonormal basis of the forms of type `e` and level `K`,
then `∑_γ (e ⊗ 1_K)(g⁻¹ γ g') = vol K ∑_i b_i(g) conj(b_i(g'))`. -/
theorem tsum_kernel_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (g g' : G E s) :
    ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2 =
      volume.real (K : Set (Gf E n)) *
        ∑ i : ι, (b i : V.Form e).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by
  -- The conjugate of the left side is a form `F` in `g'`; expand it in the basis.
  obtain ⟨F, hF⟩ : ∃ F : levelSpace (V.formRep e) K, ∀ g' : G E s, starRingEnd ℂ (F.1.1 g') =
      ∑' γ : V.Γ, e (g⁻¹ * γ * g').1 * Set.indicator K 1 (g⁻¹ * γ * g').2 :=
    V.exists_kernel_form (eight_mul_sq_lt_of_thirteen_mul_cube_le card_pos hB) he g⁻¹ K
  let ev : levelSpace (V.formRep e) K →ₗ[ℂ] ℂ :=
    { toFun v := v.1.1 g', map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h_expand : ev F = ∑ i : ι, ⟪b i, F⟫_ℂ * ev (b i) := by
    simpa only [_root_.map_sum, map_smul, smul_eq_mul] using congrArg ev (b.sum_repr' F).symm
  calc _ = starRingEnd ℂ (ev F) := (hF g').symm
    _ = ∑ i : ι, ⟪F, b i⟫_ℂ * starRingEnd ℂ (ev (b i)) := by
        simp only [h_expand, _root_.map_sum, map_mul, inner_conj_symm]
    _ = volume.real (K : Set (Gf E n)) * ∑ i : ι, (b i).1.1 g * starRingEnd ℂ (ev (b i)) := by
        simp only [V.inner_kernel_form he hF, Finset.mul_sum, mul_assoc]

/-- The kernel: let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`, `K` a level, `b` an orthonormal
basis of the forms of type `e` and level `K`, and `a` an element of the group algebra of `G_f`. Then
the kernel `∑_γ (e ⊗ (a ⋆ 1_K))(g⁻¹ γ g')`, the sum over all rational points, is
`vol K ∑_i (a b_i)(g) conj(b_i(g'))`. Here `convIndicator` forms `a ⋆ 1_K`. -/
theorem partialKernel_convIndicator_eq_sum {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (levelSpace (V.formRep e) K)) (a : MonoidAlgebra ℂ (Gf E n))
    (g g' : G E s) :
    V.partialKernel e (convIndicator hK.isOpen hK.isCompact a) .univ g g' =
      volume.real (K : Set (Gf E n)) * ∑ i : ι,
        ((V.formRep e).asAlgebraHom a (b i)).1 g * starRingEnd ℂ ((b i : V.Form e).1 g') := by
  classical
  -- Both sides are linear in `a`, and for a group element `h` this is the case of `1_K` at `g h`.
  have h_add (y y' : V.Form e) : (y + y').1 g = y.1 g + y'.1 g := rfl
  have h_smul (c : ℂ) (y : V.Form e) : (c • y).1 g = c * y.1 g := rfl
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one, formRep_apply]
    rw [← V.tsum_kernel_eq_sum hB he b (g * (1, h)) g']
    let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
    have hi (γ : U V.J) : (i γ : G E s) = V.ratEmbed γ := rfl
    rw [← i.tsum_eq]
    refine tsum_congr fun γ ↦ ?_
    simp [kernelTerm, convIndicator_single, Set.indicator, hi, mul_assoc]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, h_add, add_mul, sum_add_distrib, mul_add]
    rw [← ha, ← ha', partialKernel, partialKernel, partialKernel,
      ← (V.summable_kernelTerm hB _ he.decay .univ g g').tsum_add
        (V.summable_kernelTerm hB _ he.decay .univ g g')]
    simp [kernelTerm, mul_add]
  | smul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, h_smul, mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm, ← ha, partialKernel, partialKernel, ← tsum_mul_left]
    simp [kernelTerm, mul_left_comm _ c]

/-- Let `e` be a cusp kernel of order `B ≥ 13 n ^ 3`, `K` a level, and `T` an operator that acts as
the element `a` of the group algebra on the forms of type `e` and level `K`. Then `vol K` times the
trace of `T` is `V.geometricSide` of all polynomials at `a ⋆ 1_K`, that is, the integral over `[G]`
of the kernel of `e ⊗ (a ⋆ 1_K)` on the diagonal. -/
theorem volume_mul_trace_eq {K : Subgroup (Gf E n)} [hK : IsLevel K] [Nonempty n]
    (hB : 13 * card n ^ 3 ≤ B) (he : IsCuspKernel B e) {a : MonoidAlgebra ℂ (Gf E n)}
    {T : End ℂ (levelSpace (V.formRep e) K)}
    (hT : ∀ y : levelSpace (V.formRep e) K, (T y : V.Form e) = (V.formRep e).asAlgebraHom a y) :
    volume.real (K : Set (Gf E n)) * LinearMap.trace ℂ (levelSpace (V.formRep e) K) T =
      V.geometricSide hB he .univ (convIndicator hK.isOpen hK.isCompact a) := by
  have : Module.Finite ℂ (levelSpace (V.formRep e) K) := V.finite_levelSpace he ⟨K, hK.isOpen⟩
  let b := stdOrthonormalBasis ℂ (levelSpace (V.formRep e) K)
  -- Put `g' = g` in the expansion of the kernel and integrate.
  have h_diag (x : G E s) :
      ∑' γ : U V.J, V.polyTerm e (convIndicator hK.isOpen hK.isCompact a) .univ γ x =
        volume.real (K : Set (Gf E n)) * ∑ i, (T (b i)).1.1 x * starRingEnd ℂ ((b i).1.1 x) := by
    simp [hT, ← V.partialKernel_convIndicator_eq_sum hB he b a x x, partialKernel, kernelTerm]
  have h_int (v : levelSpace (V.formRep e) K) :
      Integrable (fun x ↦ (T v).1.1 x * starRingEnd ℂ (v.1.1 x)) V.quotMeasure :=
    (T v).1.2.memLp.integrable_mul v.1.2.memLp.star
  simp only [geometricSide_apply, h_diag]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_int (b i),
    LinearMap.trace_eq_sum_inner T b]
  simp only [Submodule.coe_inner, inner_eq_petersson, petersson, mul_comm]

/-! ### Unfolding -/

/-- For a test function `φ` and a function `k` on the real group of a space `V` with decay of order
`B ≥ 13 n ^ 3`, the terms with an irreducible polynomial `R` converge absolutely in sum and
integral over `[G]`. -/
lemma lintegral_tsum_polyTerm_lt_top [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    {R : E[X]} (hR : Irreducible R) :
    ∫⁻ x : G E s, ∑' γ : U V.J, ‖V.polyTerm k φ {R} γ x‖ₑ ∂V.quotMeasure < ∞ := by
  -- The sum over the `γ` with irreducible polynomial is bounded, and `[G]` has finite volume.
  obtain ⟨C, hC⟩ := V.exists_tsum_enorm_irreducibleTerm_le hB φ hk
  have h_le (γ : U V.J) (x : G E s) :
      ‖V.polyTerm k φ {R} γ x‖ₑ ≤ ‖V.irreducibleTerm k φ γ x‖ₑ := by
    by_cases hγ : (γ : Matrix n n E).charpoly = R
    · simp [kernelTerm, hγ, hR]
    · simp [kernelTerm, hγ]
  calc _ ≤ ∫⁻ _ : G E s, ENNReal.ofReal C ∂V.quotMeasure :=
        lintegral_mono fun x ↦ (ENNReal.tsum_le_tsum fun γ ↦ h_le γ x).trans (hC x)
    _ < ∞ := lintegral_const_lt_top ofReal_ne_top

/-- Let `φ` be a test function on `G_f`, let `k` be measurable on `G_∞` with
`‖k g‖ (∏_w ‖g_w‖) ^ B` bounded, where `B ≥ 13 n ^ 3`, and let `R` be irreducible. The integral over
`[G]` of the sum of the terms `(k ⊗ φ)(x⁻¹ γ x)`, over the rational points `γ` with characteristic
polynomial `R`, is the sum over all classes `c` of their contributions `V.classIntegral k φ R c`. -/
theorem hasSum_classIntegral [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {R : E[X]} (hR : Irreducible R) :
    HasSum (V.classIntegral k φ R)
      (∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ {R} γ x ∂V.quotMeasure) := by
  -- Integrate term by term, and group the terms by the class of the rational point.
  have h_terms : HasSum (fun γ : U V.J ↦ ∫ x : G E s, V.polyTerm k φ {R} γ x ∂V.quotMeasure)
      (∫ x : G E s, ∑' γ : U V.J, V.polyTerm k φ {R} γ x ∂V.quotMeasure) :=
    hasSum_integral_of_lintegral_tsum_lt_top (V.lintegral_tsum_polyTerm_lt_top hB φ hk hR)
      fun γ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  exact h_terms.tsum_fiberwise fun γ : U V.J ↦ frameClass (V.xFin, (γ : GL n E))

/-- Unfolding: let `φ` be a test function on `G_f` and `k` a measurable function on the real group
with `‖k g‖ (∏_w ‖g_w‖) ^ B` bounded, where `B ≥ 13 n ^ 3`. If the rational isometry `γ` has an
irreducible characteristic polynomial, then its term `(k ⊗ φ)(x⁻¹ γ x)` is integrable over `G`
modulo the rational centraliser. Moreover, its orbital integral equals the sum of the integrals over
`Γ \ G` of the terms of the rational points `γ'` whose pair `(V.xFin, γ')` lies in the class of
`(V.xFin, γ)`. Here `V.xFin` is the finite part of the frame of `V`. -/
theorem orbitalIntegral_unfold [Nonempty n] (hB : 13 * card n ^ 3 ≤ B) (φ : TestFunction (Gf E n))
    (hk : ∃ C : ℝ, ∀ g : GInf E s,
      ‖k g‖ * (∏ w : InfinitePlace E, ‖(g w : Matrix n n ℂ)‖) ^ B ≤ C)
    (hk_meas : Measurable k) {γ : U V.J} (hγ : Irreducible (γ : Matrix n n E).charpoly) :
    Integrable (V.orbitalIntegrand k φ γ) ((centralizer {γ}).map V.ratEmbed).quotMeasure ∧
    V.classIntegral k φ (γ : Matrix n n E).charpoly (frameClass (V.xFin, (γ : GL n E))) =
      V.orbitalIntegral k φ γ := by
  -- The fibre of `frameClass` through `γ` is its conjugacy class, an orbit of `ConjAct`.
  have h_equivariant (t : ConjAct (U V.J)) (δ : U V.J) (x : G E s) :
      V.polyTerm k φ {γ.1.1.charpoly} (t • δ) (V.ratEmbed (ofConjAct t) * x) =
        V.polyTerm k φ {γ.1.1.charpoly} δ x := by
    simp [kernelTerm, ConjAct.smul_def, mul_assoc, charpoly_mul_comm _ (_ * _⁻¹)]
  obtain ⟨h_int, -, h_sum⟩ := integral_tsum_orbit_of_lt_top_or_integrable
    (i := V.ratEmbed.comp ofConjAct.toMonoidHom)
    (Γ := V.Γ) (μ := volume) (S := (centralizer {γ}).map V.ratEmbed)
    (D := {δ : U V.J | frameClass (V.xFin, δ.1) = frameClass (V.xFin, γ.1)})
    (k := V.polyTerm k φ {γ.1.1.charpoly}) V.ratEmbed_injective rfl (by fun_prop) h_equivariant
    (congrArg _ (stabilizer_eq_centralizer γ)) (V.frameClass_eq_iff_mem_orbit γ)
    (.inl (V.lintegral_tsum_polyTerm_lt_top hB φ hk hγ))
  rw [polyTerm_charpoly] at h_int
  refine ⟨h_int, ?_⟩
  rw [classIntegral, orbitalIntegral, ← polyTerm_charpoly]
  -- `h_sum` says this, with the fibre of `frameClass` written as a set of rational points.
  exact h_sum

/-! ### Two lemmas on matrices, and triple kernels -/

/-- If the invertible matrix `k` conjugates `A` to a diagonal matrix with distinct entries `d`, then
a matrix `t` that commutes with `A` multiplies the `i`-th row of `k` by a scalar, the `i`-th
diagonal entry of `k t k⁻¹`. -/
lemma row_mul_eq_smul_of_commute {A t : Matrix n n ℂ} {k : (Matrix n n ℂ)ˣ} {d : n ↪ ℂ}
    (hk : SemiconjBy (k : Matrix n n ℂ) A (diagonal d)) (ht : Commute t A) (i : n) :
    diagonal (Pi.single i 1) * (k : Matrix n n ℂ) * t =
      (k * t * (k⁻¹ : (Matrix n n ℂ)ˣ)) i i •
        (diagonal (Pi.single i 1) * (k : Matrix n n ℂ)) := by
  -- `k t k⁻¹` commutes with `diagonal d`, so its `i`-th row vanishes off the diagonal.
  let M : Matrix n n ℂ := k * t * k⁻¹.1
  have h_comm : diagonal d * M = M * diagonal d := by
    simpa only [M, mul_assoc] using ((hk.mul_left ht).mul_left hk.units_inv_symm_left).eq.symm
  have h_off (b : n) (hb : b ≠ i) : M i b = 0 := by
    have h_entry : d i * M i b = M i b * d b := by simpa using congrFun₂ h_comm i b
    simpa [mul_comm (d i), d.injective.eq_iff, hb.symm] using h_entry
  have h_row : diagonal (Pi.single i 1) * M = M i i • diagonal (Pi.single i 1) := by
    ext a b
    obtain rfl | ha := eq_or_ne a i
    · obtain rfl | hb := eq_or_ne b a <;> simp [*, Ne.symm]
    · simp [ha, diagonal_apply]
  calc diagonal (Pi.single i 1) * k.1 * t = diagonal (Pi.single i 1) * M * k.1 := by
        simp only [M, mul_assoc, Units.inv_mul, mul_one]
    _ = M i i • (diagonal (Pi.single i 1) * k.1) := by rw [h_row, smul_mul_assoc]

omit [CMType E] in
/-- For a nonzero matrix `Q` and points `a`, `b` of the real group, multiplying `a` by `b` on the
right moves `log ‖Q a_w‖` by at most `‖b_w‖`, in the operator norm. -/
lemma abs_log_norm_mul_sub_le [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q ≠ 0) (w : InfinitePlace E)
    (a b : GInf E s) :
    |‖Q * ((a * b) w : Matrix n n ℂ)‖.log - ‖Q * (a w : Matrix n n ℂ)‖.log| ≤
      ‖(b w : Matrix n n ℂ)‖ := by
  -- One side follows from `log r ≤ r`; the other too, as `b⁻¹` has the same norm as `b`.
  have h_le (a b : GInf E s) :
      ‖Q * ((a * b) w).1.1‖.log - ‖Q * (a w).1.1‖.log ≤ ‖(b w).1.1‖ := by
    have h_pos (c : GInf E s) : 0 < ‖Q * (c w).1.1‖ :=
      norm_pos_iff.2 ((c w).1.isUnit.mul_left_eq_zero.ne.2 hQ)
    calc _ = (‖Q * ((a * b) w).1.1‖ / ‖Q * (a w).1.1‖).log :=
          (log_div (h_pos _).ne' (h_pos _).ne').symm
      _ ≤ ‖Q * ((a * b) w).1.1‖ / ‖Q * (a w).1.1‖ := log_le_self (by positivity)
      _ ≤ ‖(b w).1.1‖ := by
          rw [div_le_iff₀' (h_pos a)]
          simpa [mul_assoc] using norm_mul_le (Q * (a w).1.1) (b w).1.1
  refine abs_sub_le_iff.2 ⟨h_le a b, .trans_eq ?_ (U.norm_inv (b w))⟩
  simpa using h_le (a * b) b⁻¹

/-- The measure on triples `(x, y, u)`, with `x` in `G` modulo the rational centraliser of `γ` and
`y`, `u` in the real group. -/
abbrev tripleMeasure (γ : U V.J) : Measure (G E s × GInf E s × GInf E s) :=
  ((centralizer {γ}).map V.ratEmbed).quotMeasure.prod (volume.prod volume)

/-- The integrand of `I_γ` with `e` written as a triple convolution, at a triple `(x, y, u)` with
`x` in `G` and `y`, `u` in the real group. For the kernel `p(a, b) = e(a⁻¹ b)` on the real group
its factor at infinity is `p(x, x y) p(x y, x y u) p(x y u, γ x)`. -/
def tripleKernel (e : GInf E s → ℂ) (φ : Gf E n → ℂ) (γ : U V.J)
    (p : G E s × GInf E s × GInf E s) : ℂ :=
  e p.2.1 * (e p.2.2 * e (p.2.2⁻¹ * (p.2.1⁻¹ * (p.1⁻¹ * V.ratEmbed γ * p.1).1))) *
    φ (p.1⁻¹ * V.ratEmbed γ * p.1).2

/-- The map of triples `(x, y, u)` that replaces the points `x, x y, x y u` by
`x y, x y u, x ((x⁻¹ γ x)_∞, 1)`. -/
def tripleRotate (γ : U V.J) (p : G E s × GInf E s × GInf E s) : G E s × GInf E s × GInf E s :=
  (p.1 * (p.2.1, 1), p.2.2, p.2.2⁻¹ * (p.2.1⁻¹ * (p.1⁻¹ * V.ratEmbed γ * p.1).1))

/-- The triple kernel is invariant under the rotation of triples. -/
lemma tripleKernel_tripleRotate (φ : Gf E n → ℂ) (γ : U V.J) (p : G E s × GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.tripleRotate γ p) = V.tripleKernel e φ γ p := by
  simp [tripleKernel, tripleRotate, mul_assoc]
  ring

/-- The triple kernel of `γ` is left invariant in `x` under the rational points commuting with
`γ`. -/
lemma tripleKernel_ratEmbed_mul (φ : Gf E n → ℂ) {γ t : U V.J} (ht : Commute γ t) (x : G E s)
    (q : GInf E s × GInf E s) :
    V.tripleKernel e φ γ (V.ratEmbed t * x, q) = V.tripleKernel e φ γ (x, q) := by
  simp only [tripleKernel, V.conj_ratEmbed_mul ht]

/-- The triple kernel of `γ` is measurable if the kernel `e` on the real group is. -/
@[fun_prop] lemma measurable_tripleKernel (φ : TestFunction (Gf E n)) (he : Measurable e)
    (γ : U V.J) : Measurable (V.tripleKernel e φ γ) := by
  have hφ : Measurable φ.1 := φ.2.1.continuous.measurable
  fun_prop [tripleKernel]

/-- The trace property: for a rational point `γ`, composing with the rotation `V.tripleRotate γ` of
triples does not change the integral for `V.tripleMeasure γ` of a measurable integrable function
`f`, integrable also after the rotation, that is left invariant in `x` under the rational
centraliser of `γ`. Here `V.tripleMeasure γ` lives on triples `(x, y, u)` in `G × G_∞ × G_∞`, with
`x` taken modulo that centraliser, and `V.tripleRotate γ` sends the points `x, x y, x y u` to
`x y, x y u, x ((x⁻¹ γ x)_∞, 1)`. -/
lemma integral_comp_tripleRotate {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf_meas : Measurable f) (hf : Integrable f (V.tripleMeasure γ))
    (hf_rotate : Integrable (fun p : G E s × GInf E s × GInf E s ↦ f (V.tripleRotate γ p))
      (V.tripleMeasure γ))
    (hf_inv : ∀ t : U V.J, Commute γ t → ∀ (x : G E s) (q : GInf E s × GInf E s),
      f (V.ratEmbed t * x, q) = f (x, q)) :
    ∫ p : G E s × GInf E s × GInf E s, f (V.tripleRotate γ p) ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ := by
  -- The rotation translates `x` by `y` and then, at the translated point `x'`, applies to `(y, u)`
  -- a substitution `T x'` that preserves Haar measure.
  let ν : Measure (G E s) := ((centralizer {γ}).map V.ratEmbed).quotMeasure
  let μ : Measure (GInf E s × GInf E s) := volume.prod volume
  let T (x : G E s) (q : GInf E s × GInf E s) : GInf E s × GInf E s :=
    (q.2, q.2⁻¹ * ((x⁻¹ * V.ratEmbed γ * x).1 / q.1))
  have hT (x : G E s) : μ.map (T x) = μ := ((measurePreserving_prod_inv_mul_swap volume volume).comp
    ((measurePreserving_div_left volume _).prod (.id volume))).map_eq
  have h_rotate (x : G E s) (q : GInf E s × GInf E s) :
      V.tripleRotate γ (x, q) = (x * (q.1, 1), T (x * (q.1, 1)) q) := by
    simp [tripleRotate, T, div_eq_mul_inv, mul_assoc]
  have h_fix (q : GInf E s × GInf E s) (t : (centralizer {γ}).map V.ratEmbed) (x : G E s) :
      f (t • x, T (t • x) q) = f (x, T x q) := by
    obtain ⟨_, τ, hτ, rfl⟩ := t
    simp only [T, Subgroup.smul_def, smul_eq_mul, V.conj_ratEmbed_mul (hτ γ rfl),
      hf_inv τ (hτ γ rfl)]
  calc ∫ p, f (V.tripleRotate γ p) ∂V.tripleMeasure γ
      = ∫ q, ∫ x, f (x * (q.1, 1), T (x * (q.1, 1)) q) ∂ν ∂μ := by
        simpa only [h_rotate] using integral_prod_symm _ hf_rotate
    _ = ∫ q, ∫ x, f (x, T x q) ∂ν ∂μ := by
        congr with q
        exact (identDistrib_orbitMeasure_mul_right (F := fun x ↦ f (x, T x q)) (q.1, 1)
          (h_fix q) (by fun_prop)).integral_eq
    _ = ∫ x, ∫ q, f (x, q) ∂μ ∂ν := integral_integral_skew_product hT hf (by fun_prop)
    _ = ∫ p, f p ∂V.tripleMeasure γ := (integral_prod _ hf).symm

/-- Let `e` be a cusp kernel of order `B ≥ 13 (card n)^3`, `φ` a test function on `G_f`, and `γ` a
rational point of `U V.J` with irreducible characteristic polynomial. Let `a` be a measurable weight
on triples `(x, y, u)` (`x` in `G`; `y`, `u` in the real group) with `|a (x, y, u)| ≤ ‖y‖ ‖u‖`, each
norm being the product over the infinite places of the operator norms. Then `a` times
`V.tripleKernel e φ γ` is integrable for `V.tripleMeasure γ` (the measure on such triples with `x`
taken modulo the rational centraliser of `γ`). Here `V.tripleKernel e φ γ` is the integrand of `I_γ`
with `e` written as a triple convolution; its factor at infinity is
`p(x, x y) p(x y, x y u) p(x y u, γ x)` for `p(a, b) = e(a⁻¹ b)`. -/
lemma integrable_mul_tripleKernel [Nonempty n] (hB : 13 * card n ^ 3 ≤ B)
    (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e) {γ : U V.J}
    (hγ : Irreducible (γ : Matrix n n E).charpoly) {a : G E s × GInf E s × GInf E s → ℝ}
    (ha_meas : Measurable a)
    (ha : ∀ (x : G E s) (y u : GInf E s), |a (x, y, u)| ≤
      (∏ w : InfinitePlace E, ‖(y w : Matrix n n ℂ)‖) *
        ∏ w : InfinitePlace E, ‖(u w : Matrix n n ℂ)‖) :
    Integrable (fun p : G E s × GInf E s × GInf E s ↦ a p * V.tripleKernel e φ γ p)
      (V.tripleMeasure γ) := by
  -- Compare with the integrand of `I_γ` for the kernel `‖·‖ ^ (-B)`, times the moments of order
  -- `B + 1` of `e` in `y` and in `u`.
  let N (y : GInf E s) : ℝ := ∏ w : InfinitePlace E, ‖(y w : Matrix n n ℂ)‖
  obtain ⟨C, h_decay⟩ : ∃ C : ℝ, ∀ x : GInf E s, ‖e x‖ * N x ^ B ≤ C := he.decay
  have h_meas : Measurable e := he.continuous.measurable
  have hN_pos (y : GInf E s) : 0 < N y := one_pos.trans_le (le_prod_opNorm y).1
  have hN_mul (a b : GInf E s) : N (a * b) ≤ N a * N b := (prod_le_prod₀
    (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_mul_le _ _).trans_eq prod_mul_distrib
  -- The kernel `‖·‖ ^ (-B)` has decay of order `B`, so its orbital integral converges.
  have h_inv_decay (y : GInf E s) : ‖((N y : ℂ) ^ B)⁻¹‖ * N y ^ B ≤ 1 := by
    simp [N, inv_mul_le_one]
  have h_orb : Integrable (V.orbitalIntegrand (fun y ↦ ((N y : ℂ) ^ B)⁻¹) φ γ)
      ((centralizer {γ}).map V.ratEmbed).quotMeasure :=
    (V.orbitalIntegral_unfold hB φ ⟨1, h_inv_decay⟩ (by fun_prop) hγ).1
  have h_moment : Integrable fun y : GInf E s ↦ ‖e y‖ * N y ^ (B + 1) := he.integrable_moment
  refine .mono' ((h_orb.norm.mul_prod (h_moment.mul_prod h_moment)).const_mul C) (by fun_prop)
    (.of_forall fun ⟨x, y, u⟩ ↦ ?_)
  let c : G E s := x⁻¹ * V.ratEmbed γ * x
  let z : GInf E s := u⁻¹ * (y⁻¹ * c.1)
  have hc : N c.1 ≤ N y * N u * N z := calc
    N c.1 = N (y * u * z) := by simp only [z, mul_assoc, mul_inv_cancel_left]
    _ ≤ N y * N u * N z := by grw [hN_mul, hN_mul]
  have hz : ‖e z‖ ≤ C * (N y * N u) ^ B / N c.1 ^ B := by
    rw [le_div_iff₀ (pow_pos (hN_pos _) B)]
    calc ‖e z‖ * N c.1 ^ B ≤ ‖e z‖ * (N y * N u * N z) ^ B := by gcongr
      _ = ‖e z‖ * N z ^ B * (N y * N u) ^ B := by ring
      _ ≤ C * (N y * N u) ^ B := by grw [h_decay z]
  calc ‖a (x, y, u) * V.tripleKernel e φ γ (x, y, u)‖
      = |a (x, y, u)| * (‖e y‖ * (‖e u‖ * ‖e z‖) * ‖φ.1 c.2‖) := by
        simp only [tripleKernel, norm_mul, norm_real, Real.norm_eq_abs, c, z]
    _ ≤ N y * N u * (‖e y‖ * (‖e u‖ * (C * (N y * N u) ^ B / N c.1 ^ B)) * ‖φ.1 c.2‖) := by
        gcongr
        exact ha x y u
    _ = C * (‖((N c.1 : ℂ) ^ B)⁻¹ * φ.1 c.2‖ *
          (‖e y‖ * N y ^ (B + 1) * (‖e u‖ * N u ^ (B + 1)))) := by
        rw [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg (hN_pos _).le]
        ring

/-- Fubini's theorem for an integrable function of triples `(x, y, u)`, after a substitution `S` in
`(y, u)` that preserves measure. -/
lemma integral_tripleMeasure {γ : U V.J} {f : G E s × GInf E s × GInf E s → ℂ}
    (hf : Integrable f (V.tripleMeasure γ)) {S : GInf E s × GInf E s → GInf E s × GInf E s}
    (hS : MeasurePreserving S (volume.prod volume) (volume.prod volume)) :
    ∫ p : G E s × GInf E s × GInf E s, f p ∂V.tripleMeasure γ =
      ∫ x : G E s, ∫ y : GInf E s, ∫ u : GInf E s, f (x, S (y, u)) ∂volume ∂volume
        ∂((centralizer {γ}).map V.ratEmbed).quotMeasure := by
  obtain ⟨h_int, h_eq⟩ := ((MeasurePreserving.id _).prod hS).fubini hf
  rw [← h_eq]
  exact integral_congr_ae (h_int.prod_right_ae.mono fun x ↦ integral_prod _)

/-- Let `e` be a cusp kernel, `φ` a test function, and `b` a weight such that both integrands below
are integrable. As `e ⋆ e = e`, the weight may be read at `y u` or at `y` against the triple kernel
of `γ`: both integrals reduce to that of `b(x, y) p(x, x y) p(x y, γ x)` times the factor of `φ`,
where `p(g, h) = e(g⁻¹ h)` on the real group. -/
lemma integral_mul_tripleKernel_mul (φ : TestFunction (Gf E n)) (he : IsCuspKernel B e)
    {γ : U V.J} {b : G E s → GInf E s → ℝ}
    (h_mul : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p) (V.tripleMeasure γ))
    (h_fst : Integrable (fun p : G E s × GInf E s × GInf E s ↦
      b p.1 p.2.1 * V.tripleKernel e φ γ p) (V.tripleMeasure γ)) :
    ∫ p : G E s × GInf E s × GInf E s, b p.1 (p.2.1 * p.2.2) * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ =
      ∫ p : G E s × GInf E s × GInf E s, b p.1 p.2.1 * V.tripleKernel e φ γ p
        ∂V.tripleMeasure γ := by
  -- On the left substitute `(y, u) ↦ (u, u⁻¹ y)`; then integrate over `u` on both sides.
  rw [V.integral_tripleMeasure h_mul (measurePreserving_prod_inv_mul_swap volume volume),
    V.integral_tripleMeasure h_fst (.id _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  -- On each side the factors that depend on `u` form a convolution `e ⋆ e = e`.
  let c : G E s := x⁻¹ * V.ratEmbed γ * x
  calc _ = ∫ u, b x y * (e u * e (u⁻¹ * y) * e (y⁻¹ * c.1) * φ.1 c.2) := by
        simp [tripleKernel, c, mul_assoc]
    _ = b x y * (e y * e (y⁻¹ * c.1) * φ.1 c.2) := by
        simp only [integral_const_mul, integral_mul_const, he.convolution_self]
    _ = ∫ u, b x y * V.tripleKernel e φ γ (x, y, u) := by
        simp only [tripleKernel, c, integral_const_mul, integral_mul_const, he.convolution_self]

end Space

end New

end

end GrhPort8

-- Lib.DiscreteSeries.Character.MultiplicityOrbitalIntegral
section GrhPort9

/-!
# K-type multiplicities of the discrete series and orbital integrals as Laurent polynomials

Let `G = New.USign ε` be the unitary group of `diag ε`, and let `K = New.maxCompactU ε` be its
subgroup of unitary matrices. Let `ψ = New.HCParam.dsCoeff l` be the discrete series coefficient
with parameter `l = 2λ`. On the torus `New.diagTorus ε`, consider the normalised orbital integral
Θ(x) = `New.HCParam.formalDegree l` ∫_G ψ(g⁻¹ x g) dg. Θ times suitable products of differences
`x_a - x_b` is a Laurent polynomial, and the integrality of the multiplicities is the key input for
this.

## Main definitions and results

* `New.Orbital.exists_kType_multiplicity`: for a dominant weight ν and a large gap,
  `formalDegree * ∫_G ∫_K conj (kTypeChar ν k) ψ(g⁻¹ k g)` is a natural number, `1` for ν equal to
  the lowest `K`-type `New.HCParam.lowestKType l` and `0` for ν off
  `lowestKType l + New.HCParam.rootCone l`.
* `New.Orbital.integrable_mul_dsCoeff_conj`: for the gap 500 n³ + 10 n⁵, the orbital integrals times
  a power of the product over the noncompact roots converge absolutely, uniformly on `K`.
* `New.Orbital.IsConeSeriesMultiple`: `P` is `D` times a formal series with coefficient `1` at
  `x^a` whose exponents lie in alternants of weights in `a` plus the root cone.
* `New.Orbital.exists_laurent_orbital_integral`: the orbital integral times the denominators is a
  Laurent polynomial that is such a multiple.

Notions from other files:
* `New.weightMinors`: the coefficient m_ν of a highest vector of weight ν, a product of principal
  minors and a power of the determinant.
* `New.HCParam.HasLargeGap`: l = 2λ is a parameter with |λ_i - λ_j| ≥ 500 n³ + A whenever
  ε_i ≠ ε_j.
* `New.IsKDominant ε (-l) ν`, below "`K`-dominant in the order of `-l`": `ν j ≤ ν i` whenever
  `ε i = ε j` and `l j < l i`, so ν is dominant for the compact roots that are positive for l.
* `New.HCParam.lowestKType`: Λ = λ + ρ - 2ρ_c, the highest weight of the lowest K-type.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the compact dual measure.

## Relation to the literature

See `Lib.DiscreteSeries.Character.FormalDegree`.
-/

/-!
## Multiplicities of K-types computed via characters

`K` carries the Haar probability measure `New.haarK ε`. `New.HCParam.kTypeChar ν` is the mean over
conjugation by `K` of `New.weightMinors ν`, divided by `New.HCParam.kTypeNormSq ν`.
-/

namespace New.Orbital

open Matrix MeasureTheory Finset ComplexConjugate DiscreteSeries InnerProductSpace GlModule
  Norms.L2Operator HCParam

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {A : ℕ} {l ν : HCParam (n := n) ε}

/-- For continuous `f`, the integral over `K` of `f` against `conj (kTypeChar ν)` is the mean over
`y ∈ K` of the integrals of `k ↦ f (y k y⁻¹)` against `conj (weightMinors ν)`, divided by
`kTypeNormSq ν`. -/
lemma integral_mul_conj_kTypeChar {f : maxCompactU ε → ℂ} (hf : Continuous f := by fun_prop) :
    ∫ k : maxCompactU ε, f k * conj (ν.kTypeChar k) ∂haarK ε =
      ∫ y : maxCompactU ε, (∫ k : maxCompactU ε,
        conj (weightMinors ν k.val) * f (y * k * y⁻¹) ∂haarK ε) / ν.kTypeNormSq ∂haarK ε := by
  -- Fubini, after the substitution `k ↦ y⁻¹ * k * y` in the inner integral.
  let F (y k : maxCompactU ε) : ℂ := f (y * k * y⁻¹) * conj (weightMinors ν k)
  have h_skew : ∫ k, ∫ y, F y (y⁻¹ * k * y) ∂haarK ε ∂haarK ε =
      ∫ y, ∫ k, F y k ∂haarK ε ∂haarK ε :=
    (integral_skew_product (f := F.uncurry)
      (fun y ↦ ((measurePreserving_mul_left _ y⁻¹).mul_right _ y).map_eq)
      (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))).2
  have h_integrand (k : maxCompactU ε) : f k * conj (ν.kTypeChar k) =
      (∫ y : maxCompactU ε, F y (y⁻¹ * k * y) ∂haarK ε) / ν.kTypeNormSq := by
    have hF (y : maxCompactU ε) : F y (y⁻¹ * k * y) =
        f k * conj (weightMinors ν (y⁻¹ * k * y).1) := by
      dsimp only [F]
      rw [show y * (y⁻¹ * k * y) * y⁻¹ = k by simp [mul_assoc]]
    have hR : (∫ y : maxCompactU ε, F y (y⁻¹ * k * y) ∂haarK ε) =
        f k * ∫ y : maxCompactU ε, conj (weightMinors ν (y⁻¹ * k * y).1) ∂haarK ε :=
      (integral_congr_ae (ae_of_all _ hF)).trans (integral_const_mul _ _)
    have hL : conj (ν.kTypeChar k) =
        (∫ y : maxCompactU ε, conj (weightMinors ν (y⁻¹ * k * y).1) ∂haarK ε) / ν.kTypeNormSq := by
      rw [show ν.kTypeChar k =
          (∫ y : maxCompactU ε, weightMinors ν (y⁻¹ * k * y).1 ∂haarK ε) / ν.kTypeNormSq from rfl,
        map_div₀, ← integral_conj, Complex.conj_ofReal]
    rw [hL, hR, mul_div]
  simp_rw [h_integrand, integral_div, h_skew, F, mul_comm]

/-- Orthogonality to the trivial character: `∫_K conj (kTypeChar ν)` is `1` for `ν = 0` and `0`
otherwise. -/
lemma integral_conj_kTypeChar :
    ∫ k : maxCompactU ε, 1 * conj (ν.kTypeChar k) ∂haarK ε = if ν = 0 then 1 else 0 := by
  refine .trans integral_mul_conj_kTypeChar ?_
  split_ifs with hν
  · simp [hν, kTypeNormSq, Pi.zero_def, GeneralLinearGroup.det_ne_zero]
  -- Left invariance under the torus gives `t ^ ν * I = I` for all `t`, which forces `I = 0`.
  let I : ℂ := ∫ k : maxCompactU ε, weightMinors ν k ∂haarK ε
  suffices hI : I = 0 by simp [integral_conj, I, hI]
  by_contra hI
  have h_eval (t : n → Circle) : torusEval t (.single ν I) = torusEval t (.single 0 I) := by
    simpa [torusEval, diagTorus, I, hI, GeneralLinearGroup.det_ne_zero, integral_const_mul] using
      integral_mul_left_eq_self (μ := haarK ε) (weightMinors ν ·) (diagTorusK t)
  exact hν (AddMonoidAlgebra.single_left_injective hI (eq_of_torusEval_eq h_eval))

/-- Let `l` have a large gap and let `ν` be `K`-dominant in the order of `-l`. For
`u = l.dsGenerator` and `ι = hg.toL2` the embedding of the discrete series module in `L²`, let
`φ w = ∫_K conj (weightMinors ν k) * ⟪ι u, rightRegularL2 x (rightRegularL2 k w)⟫`. For indices
`a`, `c` with `ε a = ε c` and `l c ≤ l a`, applying the matrix unit `E c a` to a vector `y` of the
module multiplies `φ (ι y)` by `ν c` if `c = a`, and by `0` otherwise. -/
lemma mean_coefficient_lowering [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε)
    (y : l.DsModule) {a c : n} (hε : ε a = ε c) (hl : l c ≤ l a) :
    φ (hg.toL2 (l.dsAction.E c a y)) = (if c = a then (ν c : ℂ) else 0) * φ (hg.toL2 y) := by
  -- Extend `j ↦ φ (rightRegularL2 j (ι y))` from `K` to a function `Φ` analytic at `1`, and
  -- differentiate it in two ways.
  have h_mem : Matrix.single c a 1 ∈ blockDiagAlg ε := mem_blockDiagAlg.2 fun i j hij ↦
    single_apply_of_ne (h := fun ⟨hi, hj⟩ ↦ hij (by rw [← hi, ← hj, hε])) ..
  let Φ (g : Matrix n n ℂ) : ℂ :=
    ∫ k : maxCompactU ε, weightMinors ν (g * k⁻¹) * y.val.val (x * k) ∂haarK ε
  have Φ_an : AnalyticAt ℂ Φ 1 := IsAnalyticFamily.analyticAt_integral _
    (.of_analyticAt (.prodMk (by fun_prop) (by fun_prop))
      (fun (g, p, q) ↦ weightMinors ν (g * p) * q)
      (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
  have hΦ : HasFDerivAt Φ (fderiv ℂ Φ 1) 1 := Φ_an.differentiableAt.hasFDerivAt
  have Φ_K (j : maxCompactU ε) : φ (rightRegularL2 j (hg.toL2 y)) = Φ j := by
    refine .trans ?_ (integral_mul_right_eq_self _ j)
    simp [hφ, ← weightMinors_unitary_inv, -map_mul, hg.inner_toL2_dsGenerator_rightRegularL2,
      rep_apply_apply]
  -- Along the Lie algebra of `K`, hence on all of `blockDiagAlg ε`, the derivative is the action
  -- `l.dsAction`.
  have h_lie : fderiv ℂ Φ 1 (Matrix.single c a 1) = φ (hg.toL2 (l.dsAction.E c a y)) := by
    refine fderiv_eq_on_blockDiagAlg hΦ (φ.toLinearMap ∘ₗ hg.toL2 ∘ₗ l.dsAction.ρ.flip y)
      (fun Y hY ↦ ?_) h_mem
    simpa [Φ_K ⟨_, hY _⟩] using ((hg.isDerivedAction_toL2 Y y).map_clm φ).deriv
  -- On triangular `g ∈ blockDiagAlg ε`, `Φ g = diagChar ν g * Φ 1`, as `ν` is `K`-dominant.
  have h_equivariant : ∀ᶠ g : Matrix n n ℂ in nhds 1, ∀ b ∈ blockDiagAlg ε,
      IsBorelMatrix (- -l) b → g = id b → Φ g = diagChar ν b * Φ 1 := by
    simp +contextual [Φ, hν.weightMinors_oppBorel_mul hg.neg.injective,
      GeneralLinearGroup.det_ne_zero, mul_assoc, integral_const_mul]
  have h_tri : fderiv ℂ Φ 1 (Matrix.single c a 1) = (if c = a then (ν c : ℂ) else 0) * Φ 1 :=
    fderiv_eq_of_borel_equivariant ε hΦ (o := -l) (by simpa) hε.symm id h_equivariant fun _ ↦ rfl
  have Φ_one : φ (hg.toL2 y) = Φ 1 := by simpa using Φ_K 1
  rw [← h_lie, h_tri, Φ_one]

/-- Let `l = 2λ` have a large gap and let `ν` be `K`-dominant in the order of `-l`. Let `φ` be the
mean `w ↦ ∫_K conj (weightMinors ν k) * ⟪ι u, rightRegularL2 x (rightRegularL2 k w)⟫`, where
`weightMinors ν` is the product of principal minors of weight `ν`, `u = l.dsGenerator` is `c_λ` as
generator of the discrete series module `U(𝔤)c_λ`, and `ι = hg.toL2` (`f ↦ √deg_λ · f`) is its
embedding in `L²`. Let `s` bound the excess of the `K`-Casimir eigenvalue of `ν` over that of the
lowest `K`-type. Then some vector of weight `ν` in step `s` of the filtration (increasing
finite-dimensional subspaces, each stable under `E c a` for `ε a = ε c`), killed by the compact
raising operators, represents `y ↦ φ (ι y)` on every step. -/
lemma exists_isKHighest_inner_eq_mean_coefficient [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε) :
    ∃ v ∈ l.dsAction.filtration ε l.dsGenerator s, l.IsKHighest l.dsAction ν v ∧
      ∀ t : ℕ, ∀ y ∈ l.dsAction.filtration ε l.dsGenerator t, φ (hg.toL2 y) = ⟪v, y⟫_ℂ := by
  let W : ℕ → Submodule ℂ l.DsModule := l.dsAction.filtration ε l.dsGenerator
  have h_high : l.IsKHighest l.dsAction l.lowestKType l.dsGenerator := isKHighest_dsGenerator hg
  have h_inv : IsUnitaryCasimirGe l l.dsAction := hg.isUnitaryCasimirGe
  have h_fin : ∀ t : ℕ, Module.Finite ℂ (W t) := h_high.finite_filtration h_inv
  -- `z t` represents the functional `φ ∘ ι` on the finite-dimensional space `W t`.
  let z (t : ℕ) : W t := ((φ.toLinearMap ∘ₗ hg.toL2).domRestrict (W t)).adjoint 1
  have hz {t t' : ℕ} {y : l.DsModule} (hy : y ∈ W t) (ht : t ≤ t') :
      ⟪(z t').val, y⟫_ℂ = φ (hg.toL2 y) :=
    (LinearMap.adjoint_inner_left _ (⟨y, filtration_mono ht hy⟩ : W t') 1).trans (by simp)
  -- By `mean_coefficient_lowering` and the invariance of the inner product, `z t` is `K`-highest of
  -- weight `ν`.
  have z_high (t : ℕ) : l.IsKHighest l.dsAction ν (z t).val := by
    refine .of_E_eq_smul fun a c hε hl ↦ Subtype.mk.inj (ext_inner_right ℂ (x := ⟨_,
      E_mem_filtration (z t).2 hε⟩) (y := (if a = c then (ν a : ℂ) else 0) • z t) fun y ↦ ?_)
    calc
      _ = φ (hg.toL2 (l.dsAction.E c a y.val)) := by
        simp [h_inv.inner_E_left a, hε, hz (E_mem_filtration y.2 hε.symm) le_rfl]
      _ = _ := by
        rw [mean_coefficient_lowering hν hφ y hε hl]
        simp +contextual [↓inner_smul_left, hz y.2 le_rfl, apply_ite conj, eq_comm (a := c)]
  -- Rigidity: `z (s ⊔ t) - z s` is an eigenvector of `casimirK` orthogonal to `W s`. Since
  -- `casimirK` grows along the filtration and `s` is large, it is orthogonal to `W t`.
  refine ⟨z s, (z s).prop, z_high s, fun t y hy ↦ ?_⟩
  have h_perp : (z (s ⊔ t)).val - z s ∈ (W t)ᗮ :=
    mem_orthogonal_filtration_of_casimirK (θ := l.casimirKValue ν) s h_inv h_high _
      (by simp [(z_high _).casimirK_eq_smul, smul_sub]) (sub_le_iff_le_add'.1 hs)
      (fun y' hy' ↦ inner_eq_zero_symm.mpr (by simp [hz hy', inner_sub_left])) t
  simpa [hz hy, sub_eq_zero, inner_sub_left] using congrArg conj (h_perp y hy)

/-- Let `n` be nonempty, let `l = 2λ` have a large gap (`hg : l.HasLargeGap A`), and let `ν` be
`K`-dominant in the order of `-l`. Let `s` bound the excess of the `K`-Casimir eigenvalue of `ν`
over that of the lowest `K`-type. Let `b` be an orthonormal basis of the space `V` of `K`-highest
vectors of weight `ν` in step `s` of the filtration (increasing finite-dimensional subspaces, each
stable under `E c a` for `ε a = ε c`) of the discrete series module `U(𝔤)c_λ` generated by
`dsGenerator = c_λ`; its elements are functions on the group, and `b i x` is the value at `x`. Then
the mean `∫_K conj (weightMinors ν k) * dsCoeff (x * k * x⁻¹)`, divided by
`ν.kTypeNormSq = ∫_K |weightMinors ν k|²`, is `∑ i, |b i x|²`. Here `dsCoeff` is `c_λ`,
`weightMinors ν` is the product of principal minors of weight `ν`, and `K` carries Haar measure of
mass one. -/
lemma mean_coefficient_eq_sum_norm_sq [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s) {V : Submodule ℂ l.DsModule}
    (hV : ∀ v : DsModule (l := l),
      v ∈ V ↔ l.IsKHighest l.dsAction ν v ∧ v ∈ l.dsAction.filtration ε l.dsGenerator s)
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℂ V) (x : USign ε) :
    (ν.kTypeNormSq : ℂ)⁻¹ *
        ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε =
      ∑ i : I, (b i).val.val.val x * conj ((b i).val.val.val x) := by
  -- With `u = l.dsGenerator` and `ι = hg.toL2`, put `φ w = ∫_K conj (weightMinors ν k) * ⟪ι u,
  -- rightRegularL2 x (rightRegularL2 k w)⟫`. A vector `v` of `V` represents `φ ∘ ι`; compare the
  -- two at the translate `rightRegularL2 x⁻¹ (ι u)`.
  have hd : IsDerivedAction rightRegularL2 hg.toL2 l.dsAction := hg.isDerivedAction_toL2
  have h_coef (y : l.DsModule) (g : USign ε) :
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g :=
    hg.inner_toL2_dsGenerator_rightRegularL2 y g
  have h_cont : ∀ w : Lp ℂ 2 volume, Continuous fun g : USign ε ↦ rightRegularL2 g w :=
    (isUnitaryRep_rightRegularL2 (ε := ε)).continuous
  let T : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ := innerSL ℂ (hg.toL2 l.dsGenerator) ∘L rightRegularL2 x
  let φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ :=
    strongIntegral (haarK ε) fun k ↦ conj (weightMinors ν k) • T ∘L rightRegularL2 k
  have hφ (w : Lp ℂ 2 volume) : φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε :=
    strongIntegral_apply _ _ (fun _ ↦ by
      simpa using integrable_of_compactSpace
        (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))) w
  obtain ⟨v, v_mem, v_high, v_rep⟩ := exists_isKHighest_inner_eq_mean_coefficient hν hs hφ
  have norm_eq (g : USign ε) (y : l.DsModule) : ‖rightRegularL2 g (hg.toL2 y)‖ = ‖y‖ :=
    -- the norm of `y` is by definition that of `hg.toL2 y`
    show _ = ‖hg.toL2 y‖ by simp [rightRegularL2]
  -- `u` is an analytic vector: a bounded coefficient map that kills all steps of the filtration at
  -- `1` kills `u` at every group element. So `v` also represents `φ` at the translate of `u`.
  have h_rep : (φ - innerSL ℂ (hg.toL2 v)) (rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)) = 0 :=
    (isKHighest_dsGenerator hg).coeffMap_eq_zero hg.isUnitaryCasimirGe
      (hd.isCoeffMap (φ - innerSL ℂ (hg.toL2 v)))
      (fun g y ↦ (φ - _).le_opNorm_of_le (norm_eq g y).le)
      (fun t y hy ↦ by simpa [sub_eq_zero] using! v_rep t y hy) x⁻¹
  -- Compute both terms; for the second expand `v` in the basis `b`.
  have φ_u : φ (rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)) = ∫ k : maxCompactU ε,
      conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε := by
    simp [hφ, -map_mul, h_coef, rep_apply_apply, mul_assoc]
  -- The mean against `conj (weightMinors ν)` multiplies a highest vector of weight `ν` by
  -- `ν.kTypeNormSq`.
  have v_b (i : I) : ⟪v, (b i).val⟫_ℂ = ν.kTypeNormSq * (b i).val.val.val x := by
    obtain ⟨b_high, b_mem⟩ := (hV _).mp (b i).prop
    rw [← v_rep s _ b_mem, (hφ (hg.toL2 (b i))).trans
      (b_high.integral_conj_weightMinors_mul isUnitaryRep_rightRegularL2 hd hν T)]
    simp [T, h_coef]
  have b_u (i : I) : ⟪hg.toL2 (b i), rightRegularL2 x⁻¹ (hg.toL2 l.dsGenerator)⟫_ℂ =
      conj ((b i).val.val.val x) := by
    simpa [← h_coef] using isUnitaryRep_rightRegularL2.form_apply_eq_form_inv_apply x⁻¹
      (hg.toL2 (b i)) (hg.toL2 l.dsGenerator)
  have v_sum : hg.toL2 v = ∑ i : I, ⟪(b i).val, v⟫_ℂ • hg.toL2 (b i) := by
    simpa using (congrArg (fun w : V ↦ hg.toL2 w) (b.sum_repr' ⟨v, (hV v).2 ⟨v_high, v_mem⟩⟩)).symm
  simpa [φ_u, v_sum, v_b, b_u, ← mul_sum, sub_eq_zero, ← inv_mul_eq_iff_eq_mul₀, mul_assoc,
    ne_of_gt] using h_rep

/-- Let `n` be nonempty, let `l = 2λ` have a large gap (`New.HCParam.HasLargeGap` with constant `A`)
and let `ν` be `K`-dominant in the order of `-l`. Put `R g = ∫_K ψ(g⁻¹ k g) conj (kTypeChar ν k) dk`
with `ψ = New.HCParam.dsCoeff l` the discrete series coefficient and `kTypeChar ν` the character of
the `K`-type of highest weight `ν`. Then `R` is integrable over the group, and
`formalDegree l * ∫ R` is a natural number `m`, the multiplicity of that `K`-type: `m = 1` for the
lowest `K`-type `ν = lowestKType l`, and `m = 0` unless `ν - lowestKType l` lies in the cone
`rootCone l` of positive roots. Here `m` is the dimension of the space of `K`-highest vectors of
weight `ν` in a large step of the filtration of the discrete series; no formula for `m` is given. -/
lemma exists_kType_multiplicity [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν) :
    let R (g : USign ε) :=
      ∫ k : maxCompactU ε, l.dsCoeff (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε
    Integrable R ∧ ∃ m : ℕ, l.formalDegree * ∫ g : USign ε, R g = m ∧
      (ν = l.lowestKType → m = 1) ∧ (m ≠ 0 → ν - l.lowestKType ∈ l.rootCone) := by
  -- The multiplicity is the dimension of the space `V` of `K`-highest vectors of weight `ν` in a
  -- large step `s` of the filtration: integrate `key` over the group.
  obtain ⟨s, hs⟩ := exists_nat_ge (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ)
  have h_fin := (isKHighest_dsGenerator hg).finite_filtration hg.isUnitaryCasimirGe s
  let V : Submodule ℂ l.DsModule :=
    .ofLinearComb {v | l.IsKHighest l.dsAction ν v} ⟨0, by simp [IsKHighest]⟩ (by simp +contextual
      [smul_smul, mul_comm, IsKHighest]) ⊓ l.dsAction.filtration ε l.dsGenerator s
  let b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  let S (g : USign ε) : ℂ := ∑ i, (b i).val.val.val g * conj ((b i).val.val.val g)
  have key (x : USign ε) : (ν.kTypeNormSq : ℂ)⁻¹ * ∫ k : maxCompactU ε,
      conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε = S x :=
    mean_coefficient_eq_sum_norm_sq hν hs (fun _ ↦ .rfl) b x
  have h_int (y : l.DsModule) : Integrable fun g : USign ε ↦ y.val.val g * conj (y.val.val g) := by
    simpa [Pi.mul_def] using (hg.memLp y).integrable_mul (hg.memLp y).star
  have b_norm (i : Fin (Module.finrank ℂ V)) : ‖hg.toL2 (b i)‖ = 1 := b.norm_eq_one i
  have b_int (i : Fin (Module.finrank ℂ V)) :
      l.formalDegree * ∫ g : USign ε, (b i).val.val.val g * conj ((b i).val.val.val g) = 1 := by
    simpa [b_norm] using (hg.inner_toL2_rightRegularL2 (b i) (b i) 1).symm
  have h_dim : (Module.finrank ℂ V : ℂ) = l.formalDegree * ∫ g : USign ε, S g := by
    simp [S, integral_finsetSum, h_int, mul_sum, b_int]
  intro R
  -- `ν.kTypeChar` is the mean of `weightMinors ν / ν.kTypeNormSq` under conjugation by `y ∈ K`;
  -- this mean is absorbed by the invariance of the measure under `g ↦ g⁻¹ * y`.
  have hR : R = fun g ↦ ∫ y : maxCompactU ε, S (g⁻¹ * y) ∂haarK ε :=
    funext fun g ↦ .trans integral_mul_conj_kTypeChar (by simp [← key, div_eq_inv_mul, mul_assoc])
  have S_int : Integrable S := integrable_finsetSum univ fun i _ ↦ h_int (b i)
  obtain ⟨R_int, R_eq⟩ := integral_skew_product
    (fun y : maxCompactU ε ↦ ((Measure.measurePreserving_inv _).mul_right _ y.val).map_eq)
    (S_int.comp_snd (haarK ε))
  refine ⟨by rwa [hR], Module.finrank ℂ V, by simp [hR, h_dim, R_eq], ?_, fun hm ↦ ?_⟩
  · -- For `ν = l.lowestKType` the left side of `key` is `|dsCoeff x|²`, of integral
    -- `1 / l.formalDegree`.
    rintro rfl
    have hS (x : USign ε) : S x = l.dsCoeff x * conj (l.dsCoeff x) := by
      rw [← key, integral_conj_weightMinors_lowestKType_mul_dsCoeff hg x x⁻¹]
      simp [↓dsCoeff_inv, ne_of_gt]
    exact Nat.cast_eq_one.1 (h_dim.trans (by simpa [hS] using dsCoeff_schur_orthogonality hg 1 1))
  · -- Off the cone the left side of `key` vanishes.
    by_contra h_cone
    have hS (x : USign ε) : S x = 0 := by
      rw [← key, integral_conj_weightMinors_mul_dsCoeff_eq_zero hg x x⁻¹ hν h_cone, mul_zero]
    exact hm (by simpa [hS] using h_dim)

end New.Orbital

/-!
## Orbital integrals times root products as Laurent polynomials

The idea: let D be a power of the product of `x_a - x_b` over `ε a ≠ ε b`, `l a < l b`. Then D Θ
converges and extends to a continuous class function on K. Its coefficients against the characters
of K are integers (`New.Orbital.exists_kType_multiplicity`) and square-summable, so only finitely
many are not zero.

Conventions: `ℂ[n → ℤ]` is the ring of Laurent polynomials, `P.coeff` the coefficient function,
`New.Orbital.torusEval x` evaluation at a point of the torus. `New.HCParam.rootProd l r` is the
product of `x_a - x_b` over the pairs with `r (ε a) (ε b)`, `l b < l a`. `New.Orbital.alternant ε μ`
is the alternant ∑ sgn(w) x^(μ ∘ w) over the permutations w that preserve `ε`; for injective `l`,
δ = `l.lowerCount Eq` is the exponent whose alternant is the Weyl denominator `l.rootProd Eq`.
-/

section OrbitalLaurent

open Matrix MeasureTheory Finset AddMonoidAlgebra Equiv ConjAct InnerProductSpace ContinuousMap
  CStarRing Norms.L2Operator Fintype Metric Int

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam ε)

/-- `P` is `D` times a formal series `t` with `t a = 1`, each of whose exponents occurs in the
alternant `New.Orbital.alternant ε μ` for some `μ` such that `μ - a` lies in the cone of positive
roots `New.HCParam.rootCone l`. -/
def New.Orbital.IsConeSeriesMultiple (a : n → ℤ) (D P : ℂ[n → ℤ]) : Prop :=
  ∃ t : (n → ℤ) → ℂ,
    (∀ γ : n → ℤ, P.coeff γ = D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * t (-β + γ)) ∧
    t a = 1 ∧
    ∀ γ : n → ℤ, t γ ≠ 0 → ∃ μ : n → ℤ, (alternant ε μ).coeff γ ≠ 0 ∧ μ - a ∈ l.rootCone

/-- Let `n` be nonempty, `u` in `U(diag ε)` and `t` a point of the torus, and put `g = u⁻¹ t u`.
For the operator norms `(‖u‖ / 2)² |∏ (t_a - t_b)| ≤ (2 ‖g‖)^m`, the product being over the
`m` pairs in `oppositePairs ε`, those with `ε a = 1 ≠ ε b`. -/
lemma New.Orbital.sq_norm_mul_norm_prod_sub_le [Nonempty n] (u : USign ε) (t : n → Circle) :
    (‖u.val.val‖ / 2) ^ 2 * ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ≤
      (2 * ‖(u⁻¹ * diagTorus ε t * u).val.val‖) ^ #(oppositePairs ε) := by
  -- Bound both sides against the principal minor on the signs + of ∏ (g - t_i) over ε i ≠ 1.
  set g : USign ε := u⁻¹ * diagTorus ε t * u
  -- `φ v = u⁻¹ diag(v) u`, so `φ t = g`
  let φ : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ :=
    (MulSemiringAction.toAlgHom ℂ (Matrix n n ℂ) (toConjAct u.val⁻¹)).comp (diagonalAlgHom ℂ)
  have φ_eq (v : n → ℂ) : φ v = u⁻¹.val.val * diagonal v * u.val.val := rfl
  have norm_prod (s : Finset n) :
      ‖φ (∏ i ∈ s, ((t · : n → ℂ) - (t i).val • 1))‖ ≤ (‖g.val.val‖ + ‖g.val.val‖) ^ #s := by
    induction s using cons_induction with
    | empty => simp
    | cons i s hi ih => simp [ih, hi, show φ (t ·) = g.val.val from rfl, pow_succ', norm_smul,
        norm_mul_le_of_le, norm_sub_le_of_le, U.one_le_norm, Circle.norm_coe]
  calc
    _ ≤ ‖principalMinor (φ (∏ i with ε i ≠ 1, ((t · : n → ℂ) - (t i).val • 1))) (ε · = 1)‖ := by
      -- The matrix is u⁻¹ T u with T diagonal and zero on the signs -, so the minor factors. The
      -- minors of u and u⁻¹ are conjugate, with product of modulus at least (‖u‖ / 2)².
      grw [sq_le_norm_det_blockDiagPart, norm_det_blockDiagPart 1, φ_eq, principalMinor_mul,
        principalMinor_mul, U.principalMinor_coe_inv]
      · -- the minor of T is the product of the t_a - t_b
        simp [principalMinor_eq_det (x := diagonal _), oppositePairs, prod_product,
          ← diagonal_one, sub_ite, sq, mul_right_comm, prod_ite]
      · -- T is diagonal
        exact fun _ j k _ hj hk ↦ .inr (diagonal_apply_ne _ (by grind))
      · -- the columns of u⁻¹ T of sign - vanish
        exact fun _ j _ _ hj ↦ by simp [prod_eq_zero (i := j), hj]
    _ ≤ (2 * ‖g.val.val‖) ^ #(oppositePairs ε) := by
      -- a minor of size p of a product of q matrices of norm at most 2 ‖g‖
      grw [norm_principalMinor_le_pow, Fintype.card_subtype, norm_prod, ← two_mul, ← pow_mul]
      simp [oppositePairs, mul_comm]

/-- Let `n` be nonempty, let `l = 2λ` have a large gap for `A = 10 (card n)⁵`, and let
`K = U(diag ε) ∩ U(n)`. Let `d` be a continuous class function on `K` whose value at `diag(x)` is
`D(x)^N`, with `N = 4 (card n)² + 1` and `D(x) = ((-l).rootProd Ne)(x) = ∏ (x_a - x_b)` over the
pairs with `ε a ≠ ε b` and `l a < l b` (the noncompact roots positive for `-l`). Let
`ψ g k = l.dsCoeff (g⁻¹ k g)`, where `l.dsCoeff` is the function `c_λ`. Then `g ↦ d * ψ g` on
`U(diag ε)`, with values in the continuous functions on `K` with the supremum norm, is integrable.
In particular the orbital integral of `l.dsCoeff` converges absolutely at each point of the torus
with distinct entries, where `d` is not zero. -/
lemma New.Orbital.integrable_mul_dsCoeff_conj [Nonempty n] (hg : l.HasLargeGap (10 * card n ^ 5))
    {d : C(maxCompactU ε, ℂ)} (hd : ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)))
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :)) :
    Integrable fun g : USign ε ↦ d * ψ g := by
  -- |d(k) l.dsCoeff(x⁻¹ k x)| ≤ 4^(mN) (2 / ‖x‖)^(2N), m = `#(oppositePairs ε)`, integrable as
  -- 2N > 8 (card n)² (`integral_decay_le`). The bound combines `sq_norm_mul_norm_prod_sub_le` with
  -- the decay |l.dsCoeff g| ≤ (2 / ‖g‖)^(mN) of `norm_dsCoeff_le_pow`.
  set N : ℕ := 4 * card n ^ 2 + 1
  refine ((DiscreteSeries.integral_decay_le _ .monoidHom_id (c := 2 * N) (by omega) 1).1.const_mul
    (2 ^ (#(oppositePairs ε) * N * 2))).mono' (by fun_prop)
    (.of_forall fun x ↦ (norm_le_of_nonempty _).2 fun k ↦ ?_)
  obtain ⟨y, t, rfl⟩ := exists_conj_diagTorusK k
  let u : USign ε := y⁻¹ * x
  let g : USign ε := u⁻¹ * diagTorus ε t * u
  have gap : #(oppositePairs ε) * N ≤ gapThreshold n (10 * card n ^ 5) := by
    grw [card_le_univ]
    simp only [N, gapThreshold, Fintype.card_prod]
    have card_pow (k : ℕ) : 1 ≤ card n ^ k := Nat.one_le_pow k _ Fintype.card_pos
    nlinarith [card_pow 1, card_pow 2, card_pow 3, card_pow 4]
  have minor : ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ≤
      (2 * ‖g.val.val‖) ^ #(oppositePairs ε) / (‖u.val.val‖ / 2) ^ 2 :=
    (le_div_iff₀' (by simp)).2 (sq_norm_mul_norm_prod_sub_le u t)
  have norm_u : ‖u.val.val‖ = ‖x.val.val‖ := by
    simp [u, norm_mem_unitary_mul, Unitary.mem_iff, star, ← maxCompactU.coe_inv,
      conjTranspose_nonsing_inv]
  have g_eq : x.val.val⁻¹ * (y.val.val.val * (diagTorus ε t).val.val * y.val.val.val⁻¹) *
      x.val.val = g.val.val := by simp [g, u, mul_assoc]
  suffices key : ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ^ N * ‖l.dsCoeff g.val.val‖ ≤
      ((2 ^ #(oppositePairs ε)) ^ N) ^ 2 * ((2 / ‖x.val.val‖) ^ 2) ^ N by
    simpa [g_eq, hd, hψ, pow_mul, torusEval_rootProd_noncompact hg.neg.injective, -norm_prod,
      prod_ite] using key
  calc
    _ ≤ ((2 * ‖g.val.val‖) ^ #(oppositePairs ε) / (‖u.val.val‖ / 2) ^ 2) ^ N *
        (2 / ‖g.val.val‖) ^ (#(oppositePairs ε) * N) := by
      grw [minor, DiscreteSeries.norm_dsCoeff_le_pow hg gap]
    _ = _ := by simp [norm_u, div_pow, field, mul_pow, ← pow_mul, mul_comm]

/-- If all coefficients of a vector against an orthonormal family are integers, only finitely many
are not zero: they tend to zero by Bessel's inequality. -/
lemma New.Orbital.finite_support_inner_of_int {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) {x : H}
    (h_int : ∀ i : ι, ∃ z : ℤ, ⟪v i, x⟫_ℂ = z) :
    (Function.support fun i : ι ↦ ⟪v i, x⟫_ℂ).Finite := by
  have h_large : {i : ι | ¬‖⟪v i, x⟫_ℂ‖ ^ 2 < 1}.Finite :=
    (hv.inner_products_summable x).tendsto_cofinite_zero.eventually_lt_const one_pos
  refine h_large.subset fun i ↦ ?_
  obtain ⟨z, hz⟩ := h_int i
  simpa [hz] using mod_cast one_le_abs (z := z)

/-- The character `kTypeChar ν`, being a mean over conjugates, is a class function on K. -/
lemma New.Orbital.kTypeChar_mul_mul_inv (ν : n → ℤ) (y k : maxCompactU ε) :
    (toHCParam ε ν).kTypeChar (y * k * y⁻¹) = (toHCParam ε ν).kTypeChar k := by
  -- substitute `a ↦ y * a` in the mean over `a ∈ K` of `weightMinors ν (a⁻¹ * (y * k * y⁻¹) * a)`
  refine congrArg (fun I : ℂ ↦ I / _) ?_
  rw [← integral_mul_left_eq_self _ y]
  simp [mul_assoc]

/-- Weyl's formula for any exponent γ, for injective `l`. Let ν be dominant for K and let
δ = `l.lowerCount Eq`. If every function `t` antisymmetric under the Weyl group of K has
`t γ = s * t (ν + δ)`, then `s` times the character of ν is a Laurent polynomial `P` on the torus,
and the Weyl denominator `l.rootProd Eq` times `P` is the alternant of γ. -/
lemma New.Orbital.exists_alternant_eq_rootProd_mul {γ ν : n → ℤ} {s : ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν)
    (hs : ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq)) :
    ∃ P : ℂ[n → ℤ], (∀ (y : maxCompactU ε) (x : n → Circle),
        s * (toHCParam ε ν).kTypeChar (y * diagTorusK x * y⁻¹) = torusEval x P) ∧
      alternant ε γ = l.rootProd Eq * P := by
  obtain ⟨⟨P, hP⟩, formula⟩ := weyl_character_kTypeChar hl hν
  refine ⟨s * P, fun y x ↦ by simp [kTypeChar_mul_mul_inv, ← hP], eq_of_torusEval_eq fun x ↦ ?_⟩
  -- `γ ↦ torusEval x (alternant ε γ)` is antisymmetric, being a determinant
  have antisymm : IsWeylAntisymm ε fun γ ↦ torusEval x (alternant ε γ) := by
    simp +contextual [IsWeylAntisymm, torusEval_alternant, ← det_permute', submatrix, funext_iff]
  simp [hs _ antisymm, ← formula, hP, field]

/-- Let `h` be a continuous class function on K, and suppose that for each Laurent polynomial the
set `S` contains a class function equal on the torus to the mean of the polynomial over the Weyl
group W of K (the permutations that preserve `ε`). Then `h` is a uniform limit of functions
from `S`. -/
lemma New.Orbital.mem_closure_of_conj_eq {h : C(maxCompactU ε, ℂ)} {S : Set C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x))
    (hS : ∀ p : ℂ[n → ℤ], ∃ f ∈ S, ∀ (y : maxCompactU ε) (x : n → Circle),
      f (y * diagTorusK x * y⁻¹) = ∑ w : {w : Perm n // ε ∘ w = ε},
        (card {w : Perm n // ε ∘ w = ε} : ℝ)⁻¹ • torusEval (x ∘ w.val) p) :
    h ∈ closure S := by
  refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
  -- Approximate `h` on the torus by a Laurent polynomial (Weierstrass), then average over W.
  obtain ⟨p, hp⟩ := denseRange_torusEval.exists_dist_lt (h.comp (mk diagTorusK)) hr
  obtain ⟨f, hfS, hf⟩ := hS p
  refine ⟨f, hfS, (dist_lt_iff hr).mpr fun k ↦ ?_⟩
  obtain ⟨y, x, rfl⟩ := exists_conj_diagTorusK k
  have : Nonempty {w : Perm n // ε ∘ w = ε} := ⟨1, rfl⟩
  -- `h` is constant on the W-orbit of x, so each value of p there is close to `h (diagTorusK x)`.
  have h_close (w : {w : Perm n // ε ∘ w = ε}) :
      torusEval (x ∘ w.val) p ∈ ball (h (diagTorusK x)) r := by
    rw [mem_ball', ← apply_comp_perm_of_conj_invariant _ w.prop h_class]
    exact (dist_lt_iff hr).mp hp (x ∘ w.val)
  -- The ball is convex, so it contains the mean of these values.
  rw [hf, h_class, dist_comm]
  exact (convex_ball _ r).sum_mem (by simp) (by simp) fun w _ ↦ h_close w

/-- Weyl's formula for a family of class functions: `X γ` is a class function on K that equals the
Laurent polynomial `Y γ` on the torus, and the Weyl denominator `l.rootProd Eq` times `Y γ` is
the alternant of γ. -/
structure New.Orbital.IsWeylFamily (X : (n → ℤ) → C(maxCompactU ε, ℂ))
    (Y : (n → ℤ) → ℂ[n → ℤ]) : Prop where
  /-- `X γ` is a class function with restriction `Y γ` to the torus. -/
  apply_conj (γ : n → ℤ) (y : maxCompactU ε) (x : n → Circle) :
    X γ (y * diagTorusK x * y⁻¹) = torusEval x (Y γ)
  /-- The alternant of γ is the Weyl denominator times `Y γ`. -/
  alternant_eq (γ : n → ℤ) : alternant ε γ = l.rootProd Eq * Y γ

namespace New.Orbital.IsWeylFamily

variable {l : New.HCParam ε} {X : (n → ℤ) → C(maxCompactU ε, ℂ)} {Y : (n → ℤ) → ℂ[n → ℤ]}

/-- Let `X`, `Y` satisfy Weyl's formula (`IsWeylFamily`). Replacing each monomial `x ^ γ` of `p`
by `Y γ` and multiplying by the Weyl denominator antisymmetrises `p` over the Weyl group
of K. -/
lemma torusEval_rootProd_mul (hXY : IsWeylFamily l X Y) (p : ℂ[n → ℤ]) (x : n → Circle) :
    torusEval x (l.rootProd Eq * Finsupp.linearCombination ℂ Y p.coeff) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p := by
  have alternant_eval (γ : n → ℤ) : torusEval x (alternant ε γ) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, (w.val.sign : ℂ) * ∏ i, (x (w.val i) : ℂ) ^ γ i := by
    rw [← sum_subtype {w : Perm n | ε ∘ w = ε} (by simp)
      (fun w ↦ (w.sign : ℂ) * ∏ i, (x (w i) : ℂ) ^ γ i)]
    simp [torusEval_alternant, det_apply', Fintype.prod_ite_zero, ← sum_filter, funext_iff]
  calc
    _ = ∑ γ ∈ p.coeff.support, p.coeff γ * torusEval x (alternant ε γ) := by
      simp [Finsupp.linearCombination_apply, hXY.alternant_eq, Finsupp.sum, mul_sum]
    _ = _ := by
      simp_rw [alternant_eval, mul_sum]
      rw [sum_comm]
      simp [torusEval, lift_apply', Finsupp.sum, mul_sum, mul_left_comm]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. If the antisymmetrisation of
`p` over the Weyl group of K is the Weyl denominator times `q` on the torus, then the combination
of the `X γ` with the coefficients of `p` is `q` on the torus. -/
lemma linearCombination_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective) {p q : ℂ[n → ℤ]}
    (hpq : ∀ x : n → Circle, ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p =
      torusEval x (l.rootProd Eq * q))
    (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X p.coeff (y * diagTorusK x * y⁻¹) = torusEval x q := by
  have zero_dominant : IsKDominant ε (-l) 0 := fun _ _ _ _ ↦ le_rfl
  have denominator_ne : l.rootProd Eq ≠ 0 := fun h_zero ↦ by
    simpa [hXY.alternant_eq, h_zero] using
      alternant_coeff_of_isKDominant hl zero_dominant zero_dominant
  have q_eq : Finsupp.linearCombination ℂ Y p.coeff = q := mul_left_cancel₀ denominator_ne <|
    eq_of_torusEval_eq fun x ↦ (hXY.torusEval_rootProd_mul p x).trans (hpq x)
  simp [Finsupp.linearCombination_apply, hXY.apply_conj, ← q_eq, Finsupp.sum]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. The combination of the `X γ`
with the coefficients of `l.rootProd Eq * p` is, on the torus, the symmetrisation of `p` over the
Weyl group of K, because the Weyl denominator is antisymmetric. -/
lemma linearCombination_rootProd_mul_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective)
    (p : ℂ[n → ℤ]) (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X (l.rootProd Eq * p).coeff (y * diagTorusK x * y⁻¹) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, torusEval (x ∘ w.val) p := by
  simp_rw [torusEval_comp_perm, ← map_sum]
  refine hXY.linearCombination_apply_conj hl (fun x ↦ ?_) y x
  have denominator_comp (w : {w : Perm n // ε ∘ w = ε}) :
      torusEval (x ∘ w.val) (alternant ε (l.lowerCount Eq)) =
        w.val.sign * torusEval x (alternant ε (l.lowerCount Eq)) :=
    (torusEval_comp_eq_mul_iff _).2 (isWeylAntisymm_alternant _ w.2) x
  simp [weyl_denominator hl, ← torusEval_comp_perm, ← mul_assoc, ← cast_mul, denominator_comp,
    mul_sum]

/-- Let `X`, `Y` satisfy Weyl's formula and let `l` be injective. A Laurent polynomial `D` that
is symmetric under the Weyl group of K extends from the torus to a continuous class function
on K. -/
lemma exists_apply_conj_eq (hXY : IsWeylFamily l X Y) (hl : l.Injective) {D : ℂ[n → ℤ]}
    (hD : ∀ w : Perm n, ε ∘ w = ε → ∀ x : n → Circle, torusEval (x ∘ w) D = torusEval x D) :
    ∃ d : C(maxCompactU ε, ℂ), ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x D := by
  let W : Type := {w : Perm n // ε ∘ w = ε}
  have : Nonempty W := ⟨1, rfl⟩
  refine ⟨Finsupp.linearCombination ℂ X (l.rootProd Eq * (card W : ℂ)⁻¹ • D).coeff, fun y x ↦ ?_⟩
  simp [W, hXY.linearCombination_rootProd_mul_apply_conj hl, fun w : W ↦ hD w.val w.2 x]

/-- Brauer's rule. Let `l` be injective, and let `X`, `Y` be a Weyl family for `l`: each `X γ` is a
continuous class function on K = U(diag ε) ∩ U(n) that equals the Laurent polynomial `Y γ` on the
diagonal torus, and the Weyl denominator of `l` times `Y γ` is the alternant of `γ`. If a continuous
`d` on K satisfies `d (y diag(x) y⁻¹) = D(x)` for a Laurent polynomial `D = ∑ a_β x ^ β`, then
`⟪X γ, d f⟫ = ∑ a_β ⟪X (-β + γ), f⟫` in L²(K) for the Haar measure of mass one. -/
lemma inner_toLp_mul (hXY : IsWeylFamily l X Y) (hl : l.Injective) {d : C(maxCompactU ε, ℂ)}
    {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    (γ : n → ℤ) (f : C(maxCompactU ε, ℂ)) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X γ), toLp (E := ℂ) 2 (haarK ε) ℂ (d * f)⟫_ℂ =
      D.coeff.sum fun (β : n → ℤ) (a : ℂ) ↦
        a * ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X (-β + γ)), toLp (E := ℂ) 2 (haarK ε) ℂ f⟫_ℂ := by
  -- `S` is the conjugate of `D` on the torus, and `conj d * X γ` is the combination of the `X β`
  -- with the coefficients of `S * x ^ γ`.
  let S : ℂ[n → ℤ] := D.coeff.sum fun β a ↦ .single (-β) (star a)
  have hS (x : n → Circle) : torusEval x S = star (torusEval x D) := by
    simp [S, torusEval, lift_apply' _ D, ← Circle.coe_inv_eq_conj, Finsupp.sum]
  have alternant_sum (x : n → Circle) : torusEval x (l.rootProd Eq * Y γ) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) (.single γ 1) := by
    simpa using hXY.torusEval_rootProd_mul (.single γ 1) x
  have S_apply (y : maxCompactU ε) (x : n → Circle) :
      Finsupp.linearCombination ℂ X (S * .single γ 1).coeff (y * diagTorusK x * y⁻¹) =
        torusEval x (S * Y γ) := by
    refine hXY.linearCombination_apply_conj hl (fun x ↦ ?_) y x
    rw [mul_left_comm, map_mul _ S, alternant_sum, mul_sum]
    exact sum_congr rfl fun w _ ↦ by
      simp [hS, apply_comp_perm_of_conj_invariant _ w.2 hd, mul_left_comm]
  calc
    _ = ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (Finsupp.linearCombination ℂ X (S * .single γ 1).coeff),
          toLp (E := ℂ) 2 (haarK ε) ℂ f⟫_ℂ := by
      simp_rw [inner_toLp]
      congr with k
      obtain ⟨y, x, rfl⟩ := exists_conj_diagTorusK k
      rw [S_apply, ContinuousMap.mul_apply, hd, hXY.apply_conj]
      simp [hS, mul_left_comm, mul_assoc]
    _ = _ := by simp [S, sum_mul, sum_inner, Finsupp.sum, inner_smul_left]

/-- Completeness. Let `X`, `Y` satisfy Weyl's formula, let `l` be injective and let `e` be an
orthonormal family in L²(K) whose span contains every `X γ`. A continuous class function with
finitely many coefficients `a i` against `e` is `∑ a i • e i`. -/
lemma eq_linearCombination (hXY : IsWeylFamily l X Y) (hl : l.Injective) {ι : Type*}
    {e : ι → C(maxCompactU ε, ℂ)} (he : Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘ e))
    (hX : ∀ γ : n → ℤ, X γ ∈ Submodule.span ℂ (Set.range e)) {h : C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x)) {a : ι →₀ ℂ}
    (ha : ∀ i : ι, a i = ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (e i), toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ) :
    h = Finsupp.linearCombination ℂ e a := by
  -- The inner product `A` with r = h - ∑ a_i e_i kills every `X γ`, hence `h`, which is a uniform
  -- limit of combinations of the `X γ` (Weierstrass on the torus); so r = 0.
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  let r : C(maxCompactU ε, ℂ) := h - Finsupp.linearCombination ℂ e a
  let A : C(maxCompactU ε, ℂ) →L⋆[ℂ] ℂ := innerSLFlip ℂ (L r) ∘SL L
  have A_e (i : ι) : A (e i) = 0 := by
    have inner_sum_eq : ⟪L (e i), L (Finsupp.linearCombination ℂ e a)⟫_ℂ = a i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using he.inner_right_finsupp a i
    change ⟪L (e i), L r⟫_ℂ = 0
    rw [map_sub, inner_sub_right, inner_sum_eq, ha, sub_self]
  have A_X (γ : n → ℤ) : X γ ∈ A.ker := Submodule.span_le.2 (Set.range_subset_iff.2 A_e) (hX γ)
  have h_mem : h ∈ A.ker := by
    refine A.isClosed_ker.closure_subset (mem_closure_of_conj_eq h_class fun p ↦ ?_)
    -- the combination of the `X γ` that is the mean of p over W on the torus
    let q : ℂ[n → ℤ] := l.rootProd Eq * (card {w : Perm n // ε ∘ w = ε} : ℝ)⁻¹ • p
    refine ⟨Finsupp.linearCombination ℂ X q.coeff, ?_, fun y x ↦ ?_⟩
    · rw [Finsupp.linearCombination_apply]
      exact A.ker.sum_mem fun γ _ ↦ A.ker.smul_mem _ (A_X γ)
    · simp only [q, hXY.linearCombination_rootProd_mul_apply_conj hl, AlgHom.map_smul_of_tower]
  have A_r : A r = 0 := sub_mem h_mem (by simp [Finsupp.linearCombination_apply, A_e, Finsupp.sum])
  have L_r : L r = 0 := inner_self_eq_zero.1 A_r
  exact sub_eq_zero.1 ((map_eq_zero_iff L (toLp_injective _)).1 L_r)

/-- Let `X`, `Y` satisfy Weyl's formula. On the torus, a combination of alternants is the Weyl
denominator times the same combination of the class functions `X γ`. -/
lemma torusEval_linearCombination_alternant (hXY : IsWeylFamily l X Y) {ι : Type*}
    (μ : ι → n → ℤ) (a : ι →₀ ℂ) (y : maxCompactU ε) (x : n → Circle) :
    torusEval x (Finsupp.linearCombination ℂ (fun i : ι ↦ alternant ε (μ i)) a) =
      torusEval x (l.rootProd Eq) *
        Finsupp.linearCombination ℂ (fun i : ι ↦ X (μ i)) a (y * diagTorusK x * y⁻¹) := by
  simp [Finsupp.linearCombination_apply, hXY.alternant_eq, hXY.apply_conj, mul_left_comm,
    Finsupp.sum, mul_sum]

end New.Orbital.IsWeylFamily

/-- Straightening of exponents: every function `t` antisymmetric under the Weyl group of K has
`t γ = s γ * t (ν γ + δ)` with `ν γ` dominant, where δ = `l.lowerCount Eq`. -/
structure New.Orbital.IsStraightening (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) : Prop where
  /-- `ν γ` is dominant for K, so it is the highest weight of a K-type. -/
  isKDominant (γ : n → ℤ) : IsKDominant ε (-l) (ν γ)
  /-- The value of an antisymmetric function at γ is `s γ` times its value at `ν γ + δ`. -/
  apply_eq (γ : n → ℤ) (t : (n → ℤ) → ℂ) (ht : IsWeylAntisymm ε t) :
    t γ = s γ * t (ν γ + l.lowerCount Eq)

/-- The virtual character of K attached to the exponent γ: `s γ` times `kTypeChar (ν γ)`, which
is the character of the K-type with highest weight `ν γ` when this weight is dominant. -/
noncomputable def New.Orbital.virtualChar (ε : n → ℤˣ) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ)
    (γ : n → ℤ) : C(maxCompactU ε, ℂ) :=
  (s γ : ℂ) • (toHCParam ε (ν γ)).kTypeChar

namespace New.Orbital.IsStraightening

variable {l : New.HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

/-- For a straightening `s`, `ν`, injective `l` and dominant μ, the coefficient of `x ^ γ` in
the alternant of μ + δ, where δ = `l.lowerCount Eq`, is `s γ` if `ν γ = μ` and `0` otherwise. -/
lemma coeff_alternant (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (γ : n → ℤ) :
    (alternant ε (μ + l.lowerCount Eq)).coeff γ = s γ * if ν γ = μ then 1 else 0 := by
  rw [hs.apply_eq γ _ isWeylAntisymm_alternant,
    alternant_coeff_of_isKDominant hl hμ (hs.isKDominant γ)]

/-- For a straightening `s`, `ν` and injective `l`, an exponent `μ + δ` with μ dominant is
already straight: its weight is μ and its sign is `1`. Here δ = `l.lowerCount Eq`. -/
lemma apply_add_lowerCount (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) : ν (μ + l.lowerCount Eq) = μ ∧ s (μ + l.lowerCount Eq) = 1 := by
  simpa [hs.coeff_alternant hl hμ, ite_eq_iff] using
    alternant_coeff_of_isKDominant hl hμ hμ

/-- For a straightening `s`, `ν` of exponents and injective `l`, the virtual characters
`s γ • kTypeChar (ν γ)` satisfy Weyl's formula for suitable Laurent polynomials `Y γ`. -/
lemma exists_isWeylFamily (hs : IsStraightening l s ν) (hl : l.Injective) :
    ∃ Y : (n → ℤ) → ℂ[n → ℤ], IsWeylFamily l (virtualChar ε s ν) Y := by
  choose Y hY alt_eq using fun γ ↦ exists_alternant_eq_rootProd_mul l hl (hs.isKDominant γ)
    (hs.apply_eq γ)
  exact ⟨Y, by simpa [virtualChar] using hY, alt_eq⟩

/-- For a straightening `s`, `ν` of exponents and injective `l`, the inner product in L²(K) of
the virtual characters of γ and μ is the coefficient of `x ^ γ` in the alternant of μ. -/
lemma inner_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) (γ μ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν μ)⟫_ℂ = (alternant ε μ).coeff γ := by
  -- Brauer's rule with d the virtual character of μ and f = 1; by orthogonality to the trivial
  -- character, the coefficients of 1 are those of the Weyl denominator.
  have inner_one (β : n → ℤ) :
      ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν β), toLp (E := ℂ) 2 (haarK ε) ℂ 1⟫_ℂ =
        (alternant ε (l.lowerCount Eq)).coeff β := by
    rw [← zero_add (l.lowerCount Eq), hs.coeff_alternant hl (fun _ _ _ _ ↦ le_rfl),
      ← integral_conj_kTypeChar (ε := ε)]
    simp [virtualChar, inner_smul_left, inner_toLp]
  obtain ⟨Y, hY⟩ := hs.exists_isWeylFamily hl
  calc
    _ = (Y μ).coeff.sum fun (β : n → ℤ) (c : ℂ) ↦
        c * (alternant ε (l.lowerCount Eq)).coeff (-β + γ) := by
      rw [← mul_one (virtualChar ε s ν μ), hY.inner_toLp_mul hl (hY.apply_conj μ)]
      simp only [inner_one]
    _ = _ := by rw [hY.alternant_eq μ, weyl_denominator hl, mul_comm, coeff_mul_apply_left]

/-- For a straightening `s`, `ν` of exponents and injective `l`, the virtual characters of the
exponents μ + δ with μ dominant, that is, the characters of the K-types, are orthonormal
in L²(K). Here δ = `l.lowerCount Eq`. -/
lemma orthonormal_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) :
    Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘
      fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦ virtualChar ε s ν (μ + l.lowerCount Eq)) := by
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  simp [hs.inner_virtualChar hl, hs.apply_add_lowerCount hl i.2, hs.coeff_alternant hl j.2,
    Subtype.ext_iff]

/-- For a straightening `s`, `ν` of exponents and injective `l`, every virtual character is in
the span of the characters of the K-types. -/
lemma virtualChar_mem_span (hs : IsStraightening l s ν) (hl : l.Injective) (γ : n → ℤ) :
    virtualChar ε s ν γ ∈ Submodule.span ℂ (Set.range fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦
      virtualChar ε s ν (μ + l.lowerCount Eq)) := by
  rw [show virtualChar ε s ν γ = (s γ : ℂ) • virtualChar ε s ν (ν γ + l.lowerCount Eq) by
    simp [virtualChar, hs.apply_add_lowerCount hl (hs.isKDominant γ)]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ν γ, hs.isKDominant γ⟩, rfl⟩)

end New.Orbital.IsStraightening

/-- Let the class function `d` on K equal `D` on the torus, let `ψ g k = l.dsCoeff (g⁻¹ k g)` and
let `g ↦ d * ψ g` be integrable. Its integral over G is then a class function on K, equal on the
torus to `D` times the orbital integral of the discrete series coefficient `l.dsCoeff`. -/
lemma New.Orbital.integral_mul_dsCoeff_apply_conj {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) (y : maxCompactU ε) (x : n → Circle) :
    (∫ g : USign ε, d * ψ g) (y * diagTorusK x * y⁻¹) =
      torusEval x D * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) := by
  -- Evaluate under the integral, then substitute `g ↦ y g`.
  simp_rw [integral_apply h_int, ContinuousMap.mul_apply, hd, hψ]
  rw [integral_const_mul, ← integral_mul_left_eq_self _ y.val]
  simp [mul_assoc]

/-- Let `ψ g k = l.dsCoeff (g⁻¹ k g)`, let `d` be a class function on K that equals `D` on the
torus, with `g ↦ d * ψ g` integrable, and let `m γ` be the formal degree times the integral over G
of the coefficient of `ψ g` against the character of `ν γ`, assumed integrable. Let `l` be
injective and let the virtual characters of `s`, `ν` satisfy Weyl's formula. Then the inner product
in L²(K) of the virtual character of γ with `l.formalDegree • ∫ d * ψ g` is
`∑ D_β s (-β + γ) m (-β + γ)`, by Brauer's rule. -/
lemma New.Orbital.inner_virtualChar_formalDegree_smul_integral (hl : l.Injective)
    {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ} {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) {m : (n → ℤ) → ℕ}
    (int_m : ∀ γ : n → ℤ, Integrable fun g : USign ε ↦ ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε)
    (hm : ∀ γ : n → ℤ, l.formalDegree * ∫ g : USign ε, ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε = m γ)
    (γ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (l.formalDegree • ∫ g : USign ε, d * ψ g)⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ)) := by
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  have inner_ψ (β : n → ℤ) (g : USign ε) : ⟪L (virtualChar ε s ν β), L (ψ g)⟫_ℂ =
      s β * ∫ k, l.dsCoeff (g⁻¹ * k * g :) *
        starRingEnd ℂ ((toHCParam ε (ν β)).kTypeChar k) ∂haarK ε := by
    simp [L, virtualChar, hψ, inner_smul_left, inner_toLp, ← integral_const_mul]
  -- move the inner product under the integral, then integrate Brauer's rule term by term
  have swap : ⟪L (virtualChar ε s ν γ), L (∫ g, d * ψ g)⟫_ℂ =
      ∫ g, ⟪L (virtualChar ε s ν γ), L (d * ψ g)⟫_ℂ :=
    ((innerSL ℂ _ ∘L L).integral_comp_comm h_int).symm
  rw [L.map_smul_of_tower, inner_smul_right_eq_smul, swap]
  simp only [L, hXY.inner_toLp_mul hl hd, Finsupp.sum] at inner_ψ ⊢
  simp only [inner_ψ]
  rw [integral_finsetSum _ fun β _ ↦ ((int_m _).const_mul _).const_mul _]
  simp [← hm, integral_const_mul, mul_sum, mul_left_comm]

/-- The powers of `l.rootProd r` have integer coefficients. -/
lemma New.Orbital.exists_int_rootProd_pow (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (N : ℕ) :
    ∃ Z : ℤ[n → ℤ], mapRingHom (n → ℤ) (castRingHom ℂ) Z = l.rootProd r ^ N :=
  ⟨(∏ a, ∏ b with r (ε a) (ε b) ∧ l b < l a,
    (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)) ^ N, by simp [HCParam.rootProd]⟩

/-- The Laurent polynomial `P` is `Vc D Θ`. Here Θ(x) = deg ∫ ψ(g⁻¹ x g) dg is the normalised
orbital integral of ψ = `l.dsCoeff` on the diagonal torus, `Vc = l.rootProd Eq` is the Weyl
denominator of K, Λ = `l.lowestKType` and δ = `l.lowerCount Eq`. -/
structure New.Orbital.IsOrbitalLaurent (D P : ℂ[n → ℤ]) : Prop where
  /-- `P` is antisymmetric under the Weyl group of K. -/
  antisymm : IsWeylAntisymm ε P.coeff
  /-- On the torus, `P = Vc D Θ`. -/
  torusEval_eq (x : n → Circle) : torusEval x P = torusEval x (l.rootProd Eq * D) *
    (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))
  /-- `P` is `D` times a series with coefficient `1` at Λ + δ that lives in the Weyl translates
  of Λ + δ + `l.rootCone`. -/
  isConeSeriesMultiple : IsConeSeriesMultiple l (l.lowestKType + l.lowerCount Eq) D P

/-- Let `l` have a large gap and let the virtual characters of a straightening `s`, `ν` satisfy
Weyl's formula. With `D` the N-th power of the noncompact root product `(-l).rootProd Ne` and N = 4
(card n)² + 1, some continuous function `h` on K and multiplicities `m γ` of the K-types `ν γ`
satisfy: `h` is a class function equal to `D` times the normalised orbital integral on the torus;
its coefficient against the virtual character of γ is `∑ D_β s (-β + γ) m (-β + γ)`; `m γ = 1` at
the lowest K-type; and `m γ ≠ 0` only if `ν γ - l.lowestKType` lies in `l.rootCone`, the cone of
positive roots. -/
lemma New.Orbital.exists_classFun_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}
    (hs : IsStraightening l s ν) {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) :
    let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
    ∃ (h : C(maxCompactU ε, ℂ)) (m : (n → ℤ) → ℕ),
      (∀ (y : maxCompactU ε) (x : n → Circle), h (y * diagTorusK x * y⁻¹) = torusEval x D *
        (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))) ∧
      (∀ γ : n → ℤ, ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
          toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ))) ∧
      (∀ γ : n → ℤ, ν γ = l.lowestKType → m γ = 1) ∧
      ∀ γ : n → ℤ, m γ ≠ 0 → ν γ - l.lowestKType ∈ l.rootCone := by
  intro D
  let ψ : C(USign ε, C(maxCompactU ε, ℂ)) :=
    (mk fun p : USign ε × maxCompactU ε ↦ l.dsCoeffSmooth.val (p.1⁻¹ * p.2 * p.1)).curry
  have hψ (g : USign ε) (k : maxCompactU ε) : ψ g k = l.dsCoeff (g⁻¹ * k * g :) := rfl
  -- `D` is symmetric under the Weyl group, so it extends to a continuous class function d on K.
  obtain ⟨d, hd⟩ := hXY.exists_apply_conj_eq (D := D) hg.injective fun w hw x ↦ by
    simp [D, torusEval_rootProd_noncompact_comp hg.neg.injective hw]
  have integrable : Integrable fun g ↦ d * ψ g := integrable_mul_dsCoeff_conj l hg hd hψ
  -- The multiplicities are the formal degree times the integrals over g of ⟪χ, ψ g⟫, χ the
  -- character of `ν γ`.
  choose int_m m hm m_top m_cone using fun γ ↦ exists_kType_multiplicity (hs.isKDominant γ)
  refine ⟨l.formalDegree • ∫ g, d * ψ g, m, fun y x ↦ ?_,
    inner_virtualChar_formalDegree_smul_integral l hg.injective hXY hd hψ integrable int_m hm,
    m_top, m_cone⟩
  simp [integral_mul_dsCoeff_apply_conj l hd hψ integrable, mul_left_comm]

/-- The normalised orbital integral Θ(x) = deg ∫ ψ(g⁻¹ x g) dg, for ψ = `l.dsCoeff` and `l` with a
large gap, becomes a Laurent polynomial once its denominators are cleared; here `n` is nonempty, and
`HasLargeGap` with constant 10 (card n)⁵ means a gap of at least 500 (card n)³ + 10 (card n)⁵. Let
`D` be the N-th power of ∏ (x_a - x_b) over `ε a ≠ ε b`, `l a < l b`, with N = 4 (card n)² + 1 so
that the integral times `D` converges uniformly in x. Then `Vc D Θ`, with `Vc = l.rootProd Eq` the
Weyl denominator of K, is a Laurent polynomial `P` satisfying `New.Orbital.IsOrbitalLaurent`, namely
antisymmetry of `P` and conditions on the leading term and support of `P / D` stated via
Λ = `l.lowestKType` and δ = `l.lowerCount Eq`.

This is the first step to Harish-Chandra's formula for elliptic orbital integrals; the Laurent
polynomial `P` is computed in `Lib.DiscreteSeries.Character.FormalDegree`. -/
lemma New.Orbital.exists_laurent_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    ∃ P : ℂ[n → ℤ], IsOrbitalLaurent l ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)) P := by
  -- `D Θ` extends to a continuous class function `h` on K. Its coefficients against the characters
  -- of K are integers (Brauer's rule and `exists_kType_multiplicity`) and square-summable, so
  -- almost all vanish; by completeness `h` is a finite sum of characters, and Weyl's formula
  -- gives `P = Vc h`.
  let δ : n → ℤ := l.lowerCount Eq
  let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
  change ∃ P, IsOrbitalLaurent l D P
  have hl : l.Injective := hg.injective
  -- `X γ` is the virtual character of γ, `e i` is the character of the K-type i, and `L` maps
  -- continuous functions on K to L²(K).
  choose s ν hν apply_eq using exists_sign_isKDominant hl
  have hs : IsStraightening l s ν := ⟨hν, apply_eq⟩
  let X : (n → ℤ) → C(maxCompactU ε, ℂ) := virtualChar ε s ν
  obtain ⟨Y, hXY⟩ := hs.exists_isWeylFamily hl
  let e (i : {μ : n → ℤ // IsKDominant ε (-l) μ}) : C(maxCompactU ε, ℂ) := X (i + δ)
  let L : C(maxCompactU ε, ℂ) →L[ℂ] Lp ℂ 2 (haarK ε) := toLp 2 (haarK ε) ℂ
  obtain ⟨h, m, h_apply, coeff_eq, m_top, m_cone⟩ := exists_classFun_orbital_integral l hg hs hXY
  let t (γ : n → ℤ) : ℂ := s γ * m γ
  have coeff_h (γ : n → ℤ) : ⟪L (X γ), L h⟫_ℂ = D.coeff.sum fun β c ↦ c * t (-β + γ) := coeff_eq γ
  have h_class (y : maxCompactU ε) (x : n → Circle) :
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x) := by
    simpa using (h_apply y x).trans (h_apply 1 x).symm
  -- The coefficients of `h` against the `e i` are integers, as `D` has integer coefficients `Z`;
  -- so only finitely many are not zero.
  obtain ⟨Z, hZ : mapRingHom (n → ℤ) (castRingHom ℂ) Z = D⟩ := exists_int_rootProd_pow (-l) Ne _
  have orthonormal : Orthonormal ℂ (L ∘ e) := hs.orthonormal_virtualChar hl
  have finite : (Function.support fun i ↦ ⟪L (e i), L h⟫_ℂ).Finite :=
    finite_support_inner_of_int orthonormal fun i ↦
      ⟨∑ β ∈ D.coeff.support, Z.coeff β * (s (-β + (i + δ)) * m (-β + (i + δ))),
        by simp [e, coeff_h, ← hZ, t, Finsupp.sum]⟩
  -- By completeness `h = ∑ a_i e_i`.
  let a : {μ : n → ℤ // IsKDominant ε (-l) μ} →₀ ℂ :=
    Finsupp.ofSupportFinite (fun i ↦ ⟪L (e i), L h⟫_ℂ) finite
  have h_eq : h = Finsupp.linearCombination ℂ e a :=
    hXY.eq_linearCombination hl orthonormal (hs.virtualChar_mem_span hl) h_class fun _ ↦ rfl
  -- `P = ∑ a_i alternant ε (i + δ)`
  refine ⟨Finsupp.linearCombination ℂ (fun i ↦ alternant ε (i.val + δ)) a, ?_, fun x ↦ ?_, t, ?_,
    ?_, fun γ hγ ↦ ⟨ν γ + δ, ?_⟩⟩
  · -- alternants are antisymmetric
    simp +contextual [Finsupp.linearCombination_apply, IsWeylAntisymm, isWeylAntisymm_alternant _,
      mul_left_comm (a _), Finsupp.sum, mul_sum]
  · -- Weyl's formula for each character
    calc
      _ = torusEval x (l.rootProd Eq) * h (1 * diagTorusK x * 1⁻¹) := by
        rw [h_eq]
        exact hXY.torusEval_linearCombination_alternant _ a 1 x
      _ = _ := by rw [h_apply, map_mul, mul_assoc]
  · -- the coefficient of x^γ in `P` is ⟪L (X γ), L h⟫
    -- `coeff_h` must rewrite the sum before simp unfolds it
    simp [↓← coeff_h, h_eq, Finsupp.linearCombination_apply, e, X, L, hs.inner_virtualChar hl,
      Finsupp.sum, inner_sum, inner_smul_right]
  · -- the lowest K-type has multiplicity one
    simp [t, hs.apply_add_lowerCount hl hg.isKDominant_lowestKType, m_top]
  · -- the K-types that occur lie in the shifted cone
    have s_m_ne : s γ ≠ 0 ∧ m γ ≠ 0 := by simpa [t] using hγ
    simp [δ, hs.coeff_alternant hl (hν γ), m_cone, s_m_ne]

end OrbitalLaurent

end GrhPort9
