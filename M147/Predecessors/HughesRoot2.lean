module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoot1

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 ArithPathProof496
section
namespace ArithPathProof496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APInverse496

theorem arithPath (hAlt : AltPath) : ArithPath := by
  intro X k L A0 ν A B T R hν hA hB hR hband hk hbound
  rw [arithmetic_walks hAlt X k L A0 ν A B R,
    ← pair_sum_walks X k L A0 ν hν hk A B T hA hB hband R hR hbound,
    pair_sum_counts X k ν A B T R]

end ArithPathProof496
end


-- 原模块 RootPathClassMap479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen PathClassMap; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathClassMap : Prop :=
  (∀ (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R),
    Function.Injective (val (X := X)) → Coherent X R p →
    ∀ Q : Vec, LineCond X ν R p Q ↔
      ∀ q ∈ primesOf X R p, ellP q ν Q.1 (cOf Q) = lambdaOf X R p q) ∧
  (∀ (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R),
    ¬ Coherent X R p → Ncount X k ν A B R p = 0)

end RootDecomp479
end


-- 原模块 RootPathClassMapProof503
section
namespace RootPathClassMap503
open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479

/-- Membership records exactly one occurrence, without band separation. -/
theorem occurs_iff (X : Data) (R : ℕ) (p : PathV X R) (q : ℕ) :
    q ∈ primesOf X R p ↔
      ∃ j : Fin (2 * R + 1), ∃ t ∈ (p j).2, val t = q := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨t, ht, hv⟩
    rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
    exact ⟨j, t, hj, hv⟩
  · rintro ⟨j, t, ht, hv⟩
    exact Finset.mem_image.mpr
      ⟨t, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ht⟩, hv⟩

/-- The chosen line equals the line at any occurrence of that site. -/
theorem lambda_at (X : Data) (R : ℕ) (p : PathV X R)
    (hinj : Function.Injective (val (X := X))) (hc : Coherent X R p)
    (j : Fin (2 * R + 1)) (t : Site X) (ht : t ∈ (p j).2) :
    lambdaOf X R p (val t) = lineP (val t) (p j).1 := by
  classical
  have ho : ∃ i : Fin (2 * R + 1), ∃ s ∈ (p i).2, val s = val t :=
    ⟨j, t, ht, rfl⟩
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨s, hs, hv⟩ := Classical.choose_spec ho
  have heq : s = t := hinj hv
  subst s
  exact hc (Classical.choose ho) j t hs ht

/-- This direction has no coherence or injectivity premise. -/
theorem primewise_of_lineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R)
    (Q : Vec) (h : LineCond X ν R p Q) :
    ∀ q ∈ primesOf X R p, ellP q ν Q.1 (cOf Q) = lambdaOf X R p q := by
  classical
  intro q hq
  have ho := (occurs_iff X R p q).mp hq
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨t, ht, hv⟩ := Classical.choose_spec ho
  subst q
  exact h (Classical.choose ho) t ht

/-- One root satisfying every site equation forces site coherence. -/
theorem coherent_of_lineCond (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R)
    (Q : Vec) (h : LineCond X ν R p Q) : Coherent X R p := by
  intro j j' t ht ht'
  exact (h j t ht).symm.trans (h j' t ht')

/-- All frozen quantifiers, including R=0 and arbitrary real A,B, are retained. -/
theorem target : RootDecomp479.PathClassMap := by
  classical
  constructor
  · intro X ν R p hinj hc Q
    constructor
    · exact primewise_of_lineCond X ν R p Q
    · intro h j t ht
      have hmem : val t ∈ primesOf X R p :=
        (occurs_iff X R p (val t)).mpr ⟨j, t, ht, rfl⟩
      exact (h (val t) hmem).trans (lambda_at X R p hinj hc j t ht)
  · intro X k ν A B R p hnc
    unfold Ncount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    exact hnc (coherent_of_lineCond X ν R p Q (Finset.mem_filter.mp hQ).2.2)

end RootPathClassMap503
end


-- 原模块 RootVMeas479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen VMeas; source/hypothesis/edge map and proof price: REPORT479.md. -/
def VMeas : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R),
    MeasurableSet (Vset X k ν A B R p)

end RootDecomp479
end


-- 原模块 VMeasProof505
section
/-! Gate proof of n70 VMeas, taken from proof module VMeasCheck488.lean:
measurability atoms of `Vset` against the frozen definitions. -/

namespace VMeasProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

/-- `dZ` is measurable: `round x = ⌊x + 1/2⌋` (`round_eq`) and `Measurable.floor`. -/
theorem meas_dZ : Measurable dZ := by
  have h : dZ = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; simp only [dZ, round_eq]
  rw [h]
  have hf : Measurable (fun x : ℝ => ⌊x + 1 / 2⌋) := (measurable_id.add_const _).floor
  exact (measurable_id.sub ((Measurable.of_discrete).comp hf)).abs

/-- The root slope, with total division and no nonvanishing hypothesis. -/
theorem meas_rho (ν : ℤ) (z : Vec) : Measurable (fun q : ℝ × ℝ × ℝ => rhoR ν q.2.2 z) := by
  unfold rhoR tau
  fun_prop

/-- Both coordinates of `gEr`, with total division by `A * s`. -/
theorem meas_gEr (ν : ℤ) (A B : ℝ) (z : Vec) :
    Measurable (fun q : ℝ × ℝ × ℝ => gEr ν A B q.1 q.2.1 q.2.2 z) := by
  unfold gEr tau
  fun_prop

lemma ms_imp (p : Prop) {s : ℝ × ℝ × ℝ → Prop}
    (h : p → MeasurableSet {a | s a}) : MeasurableSet {a | p → s a} := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

theorem meas_test1 (X : Data) (k : Kern) (G : Finset (Site X)) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Measurable f) : MeasurableSet {q | Test1r X k G (f q)} := by
  have key : ∀ (c m : ℝ), MeasurableSet {q : ℝ × ℝ × ℝ | c < dZ (m * f q)} := fun c m =>
    measurableSet_lt measurable_const (meas_dZ.comp (measurable_const.mul hf))
  simp only [Test1r, Set.ofPred_forall]
  repeat' first
    | exact key _ _
    | refine MeasurableSet.iInter fun _ => ?_

theorem meas_test2 (X : Data) (G : Finset (Site X)) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : Measurable f) : MeasurableSet {q | Test2r X G (f q)} := by
  have key : ∀ (c m : ℝ), MeasurableSet {q : ℝ × ℝ × ℝ | c ≤ dZ (m * f q)} := fun c m =>
    measurableSet_le measurable_const (meas_dZ.comp (measurable_const.mul hf))
  simp only [Test2r, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  repeat' first
    | exact MeasurableSet.const _
    | exact key _ _
    | refine MeasurableSet.iInter fun _ => ?_
    | refine MeasurableSet.iUnion fun _ => ?_
    | refine MeasurableSet.inter ?_ ?_

/-- The frozen VMeas, as a local kernel check of the report's V1-V5 conclusion. -/
theorem vmeas : VMeas := by
  intro X k ν A B R p
  have hbox : MeasurableSet rootBox := by
    unfold rootBox
    exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)
  have : Vset X k ν A B R p = rootBox ∩ ⋂ j : Fin (2 * R + 1),
      ({q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 (p j).1)} ∩
        ({q | Test1r X k (p j).2 (rhoR ν q.2.2 (p j).1)} ∩
          {q | Test2r X (p j).2 (rhoR ν q.2.2 (p j).1)})) := by
    ext q; simp [Vset, Vcond]
  rw [this]
  refine hbox.inter (MeasurableSet.iInter fun j => ?_)
  refine MeasurableSet.inter ?_ ((meas_test1 _ _ _ (meas_rho _ _)).inter (meas_test2 _ _ (meas_rho _ _)))
  have hg := meas_gEr ν A B (p j).1
  simp only [InW, Set.ofPred_and]
  exact (measurableSet_le measurable_const hg.fst).inter ((measurableSet_le hg.fst measurable_const).inter
    ((measurableSet_le measurable_const hg.snd).inter (measurableSet_le hg.snd measurable_const)))

end VMeasProof505
end


-- 原模块 RootModelIntegral479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ModelIntegral; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ModelIntegral : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
    1 ≤ R →
    (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
      IsRootData X ν A B T s t0 r (Xf s t0 r)) →
    MeasureTheory.IntegrableOn (fun q : ℝ × ℝ × ℝ => sumG (Xf q.1 q.2.1 q.2.2) k R) rootBox ∧
      ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R =
        C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
          (pathW X k R p).re * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
            (MeasureTheory.volume (Vset X k ν A B R p)).toReal

end RootDecomp479
end


-- 原模块 MIRev498
section
/-! Reviewer's independent Lean check of the written argument in n125:
`ModelPath → VMeas → ModelIntegral`. Auxiliary definitions only; the frozen files are imported. -/

namespace RV498

open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479 MeasureTheory

/-- The real site density `∏_{q ∈ S(p)} (q+1)^{-1}`. -/
noncomputable def dd (X : Data) (R : ℕ) (p : PathV X R) : ℝ :=
  ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹

/-- The real coefficient `a_p = C^2 Re w(p) d_p`. -/
noncomputable def aa (X : Data) (k : Kern) (R : ℕ) (p : PathV X R) : ℝ :=
  C (setup X) ^ 2 * ((pathW X k R p).re * dd X R p)

open Classical in
/-- The finite indicator sum `F = ∑_{p coherent} a_p 1_{V(p)}`. -/
noncomputable def FF (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R), (Vset X k ν A B R p).indicator (fun _ => aa X k R p) q

lemma prod_cast (X : Data) (R : ℕ) (p : PathV X R) :
    (∏ q ∈ sitesOf X R p, (((val q : ℕ) : ℂ) + 1)⁻¹) = ((dd X R p : ℝ) : ℂ) := by
  unfold dd
  push_cast
  rfl

/-- Every closed path has an admissible initial list. -/
lemma init_isG (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) (p : PathV X R) (hp : p ∈ closedPaths X ν T R) :
    IsG (setup X) (p 0).2 := by
  classical
  unfold closedPaths at hp
  have h1 := (Finset.mem_filter.1 hp).1
  have h2 := Fintype.mem_piFinset.1 h1 0
  unfold nodeSet at h2
  exact (Finset.mem_filter.1 (Finset.mem_product.1 h2).2).2

open Classical in
/-- Step 4-5 of n125 for one list `G`: the real part of n59's right side. -/
lemma re_listG (hMP : ModelPath) (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) :
    (momentG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
        (AAAof (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
          (Good ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)
          (kPsi ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)) R G).re =
      ∑ p ∈ closedPaths X ν T R,
        if (p 0).2 = G then
          (if Coherent X R p then (if Vcond X k ν A B R p (s, t0, r) then aa X k R p else 0) else 0)
        else 0 := by
  rw [hMP X k ν A B T s t0 r Z W R G hR hZ]
  rw [Complex.re_ofReal_mul, Complex.re_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [prod_cast X R p]
  by_cases hg : (p 0).2 = G <;> by_cases hc : Coherent X R p <;>
    by_cases hv : Vcond X k ν A B R p (s, t0, r) <;> simp [hg, hc, hv, aa, Complex.mul_re]

/-- Finite reindexing (step 6 of n125): each path lies in exactly one fibre of its initial list. -/
lemma fiber_sum {α β : Type*} [DecidableEq β] (L : Finset β) (P0 : Finset α) (g : α → β) (v : α → ℝ)
    (hg : ∀ p ∈ P0, g p ∈ L) :
    ∑ G ∈ L, ∑ p ∈ P0, (if g p = G then v p else 0) = ∑ p ∈ P0, v p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.sum_ite_eq]; exact ite_eq_left (hg p hp)

/-- Steps 4-7 of n125: on `rootBox`, `sumG` of any root data equals the indicator sum. -/
lemma pointwise (hMP : ModelPath) (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z)
    (hZ : Z.points = Zset ν A B T s t0 r) (hq : (s, t0, r) ∈ rootBox) :
    sumG ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k R = FF X k ν A B T R (s, t0, r) := by
  classical
  unfold sumG FF
  refine (Finset.sum_congr rfl (fun G _ => re_listG hMP X k ν A B T R hR s t0 r Z W hZ G)).trans ?_
  refine (fiber_sum _ (closedPaths X ν T R) (fun p : PathV X R => (p 0).2) _ ?_).trans ?_
  · intro p hp
    have h := init_isG X ν T R p hp
    exact (Finset.mem_filter
      (s := (Finset.univ : Finset (Finset (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩).S)))
      (p := IsG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩))
      (a := ((p 0).2 : Finset (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩).S))).2
      ⟨Finset.mem_univ _, h⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hc : Coherent X R p
  · by_cases hv : Vcond X k ν A B R p (s, t0, r)
    · have hV : (s, t0, r) ∈ Vset X k ν A B R p := ⟨hq, hv⟩
      simp [hc, hv, hV]
    · have hV : (s, t0, r) ∉ Vset X k ν A B R p := fun h => hv h.2
      simp [hc, hv, hV]
  · simp [hc]

lemma rootBox_meas : MeasurableSet rootBox := by
  unfold rootBox
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

lemma rootBox_vol : volume rootBox = 15 := by
  unfold rootBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

open Classical in
theorem main (hMP : ModelPath) (hVM : VMeas) : ModelIntegral := by
  intro X k ν A B T R Xf hR hroot
  have hpt : ∀ q ∈ rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R = FF X k ν A B T R q := by
    rintro ⟨s, t0, r⟩ hq
    have hq' := hq
    simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hq'
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hq'
    obtain ⟨Z, W, hZ, hXf⟩ := hroot s t0 r h1 h2 h3 h4 h5 h6
    simp only
    rw [hXf]
    exact pointwise hMP X k ν A B T R hR s t0 r Z W hZ hq
  have hfin : volume rootBox ≠ ⊤ := by rw [rootBox_vol]; exact ENNReal.ofNat_ne_top
  have : IsFiniteMeasure (volume.restrict rootBox) := isFiniteMeasure_restrict.2 hfin
  have hVm : ∀ p, MeasurableSet (Vset X k ν A B R p) := fun p => hVM X k ν A B R p
  have hint : ∀ p ∈ (closedPaths X ν T R).filter (Coherent X R),
      Integrable (fun q => (Vset X k ν A B R p).indicator (fun _ => aa X k R p) q)
        (volume.restrict rootBox) :=
    fun p _ => (integrable_const (aa X k R p)).indicator (hVm p)
  have hFint : Integrable (FF X k ν A B T R) (volume.restrict rootBox) := by
    unfold FF
    exact integrable_finsetSum _ hint
  have hae : (fun q : ℝ × ℝ × ℝ => sumG (Xf q.1 q.2.1 q.2.2) k R)
      =ᵐ[volume.restrict rootBox] FF X k ν A B T R := by
    filter_upwards [ae_restrict_mem rootBox_meas] with q hq using hpt q hq
  refine ⟨hFint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  unfold FF
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_indicator (hVm p), setIntegral_const]
  have hsub : Vset X k ν A B R p ⊆ rootBox := fun q hq => hq.1
  rw [Measure.real, Measure.restrict_apply (hVm p), Set.inter_eq_left.2 hsub]
  unfold aa dd
  rw [smul_eq_mul]
  ring

end RV498
end


-- 原模块 RootClassAlgebra479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassAlgebra; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassAlgebra : Prop :=
  ∀ (ν : ℤ) (Sp : Finset ℕ) (lam : (p : ℕ) → Option (ZMod p)),
    (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    Squarefree (modulus Sp) ∧ (classes Sp ν lam).Finite ∧
    Nat.card (classes Sp ν lam) = ∏ p ∈ Sp, p * (p - 1) ∧
    (Nat.card (classes Sp ν lam) : ℝ) /
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) =
      ∏ p ∈ Sp, ((p : ℝ) + 1)⁻¹

end RootDecomp479
end


-- 原模块 RootcountDefs
section
open Matrix
noncomputable def Kl (m : ℕ) [NeZero m] (h k : ℤ) : ℂ := ∑ y : (ZMod m)ˣ, ZMod.stdAddChar ((h : ZMod m) * (y : ZMod m) + (k : ZMod m) * ((y⁻¹ : (ZMod m)ˣ) : ZMod m))
def tau3 (m : ℕ) : ℕ := ∑ d ∈ m.divisors, (m / d).divisors.card
def RootSet (A B : ℝ) (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ) : Set (ℤ × ℤ × ℤ × ℤ) := {q | 1 ≤ q.1 ∧ 1 ≤ q.2.2.1 ∧ 0 ≤ q.2.1 ∧ q.2.1 < q.1 ∧ q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 ∧ (q.1 : ℝ) / A ∈ I1 ∧ (q.2.2.1 : ℝ) / B ∈ I2 ∧ (q.2.1 : ℝ) / (q.1 : ℝ) ∈ I3 ∧ (q.1 : ZMod S) = g0 0 0 ∧ (q.2.1 : ZMod S) = g0 0 1 ∧ (q.2.2.1 : ZMod S) = g0 1 0 ∧ (q.2.2.2 : ZMod S) = g0 1 1}
namespace Rootcount
/-- Canonical integer representatives of the residue pairs in line 1139. -/
def Ru (u S : ℕ) (c0 v0 d0 : ℤ) : Set (ℤ × ℤ) :=
  {q | 0 ≤ q.1 ∧ q.1 < (u * S : ℕ) ∧ 0 ≤ q.2 ∧ q.2 < (u * S : ℕ) ∧
    Int.ModEq S q.1 c0 ∧ Int.ModEq S q.2 v0 ∧
    Int.ModEq (u * S) (q.1 * q.2) ((u : ℤ) * d0 - 1)}
noncomputable def primeWeight (u S : ℕ) : ℝ :=
  ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), (1 - 1 / (p : ℝ))
noncomputable def slFactor (S : ℕ) : ℝ :=
  ∏ p ∈ S.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)
noncomputable def Tm (m : ℕ) : ℕ :=
  Nat.card {q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1 : ZMod m) + (q.2.1 : ZMod m) = (q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m) ∧
    ((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) =
    ((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m)}
noncomputable def progressionSum (A : ℝ) (S : ℕ) (u0 : ZMod S) (I : Set ℝ) : ℝ := by
  classical
  exact ∑ u ∈ (Finset.Icc 1 ⌊16 * A⌋₊).filter
    (fun (u : ℕ) => (u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I), primeWeight u S
/-- A nontrivial residue class used by the S=2 RootSet pin. -/
def sampleG2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨!![0, 1; 1, 0], by decide⟩
def BindingPins : Prop :=
  (∀ h k : ℤ, Kl 1 h k = 1) ∧
  (∀ (m : ℕ) [NeZero m], Kl m 0 0 = (Nat.totient m : ℂ)) ∧
  Kl 3 1 1 = -1 ∧
  tau3 1 = 1 ∧ tau3 2 = 3 ∧ tau3 12 = 18 ∧
  (∀ (A B : ℝ) (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (I1 I2 I3 : Set ℝ) (q r : ℤ × ℤ × ℤ × ℤ),
    q ∈ RootSet A B S g0 I1 I2 I3 → r ∈ RootSet A B S g0 I1 I2 I3 →
    q.1 = r.1 → q.2.2.1 = r.2.2.1 → q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∧
  RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  RootSet 2 2 2 sampleG2 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  riemannZeta 2 = (Real.pi : ℂ)^2 / 6 ∧
  Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
  Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24

def EdgePins : Prop :=
  Ru 1 1 0 0 0 = {(0,0)} ∧ Ru 2 1 0 0 0 = {(1,1)} ∧
  Ru 2 2 1 1 1 = {(1,1),(3,3)} ∧
  primeWeight 1 1 = 1 ∧ primeWeight 2 1 = 1/2 ∧ primeWeight 2 2 = 1 ∧
  slFactor 1 = 1 ∧ slFactor 2 = 3/4 ∧ slFactor 3 = 8/9 ∧
  Tm 1 = 1 ∧ Tm 2 = 1 ∧ Tm 3 = 6 ∧
  Int.gcd 0 0 = 0 ∧ (∀ m : ℕ, Nat.gcd (Int.gcd 0 0) m = m) ∧
  (∀ m : ℕ, 1 ≤ m → m / Nat.gcd (Int.gcd 0 0) m = 1) ∧
  Nat.card (Set.univ : Set ℤ) = 0 ∧
  (0 : ℝ) / 0 = 0 ∧ (0 : ℝ)⁻¹ = 0 ∧
  (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 ∧ (1 : ℝ) ^ (-(1/100 : ℝ)) = 1
end Rootcount
end


-- 原模块 RootClassPartition479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassPartition; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassPartition : Prop :=
  ∀ (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ) (lam : (p : ℕ) → Option (ZMod p))
    (I1 I2 I3 : Set ℝ),
    0 < A → 0 < B → (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 2 → I3 ⊆ Set.Ico 0 1 →
    ∃ hc : (classes Sp ν lam).Finite,
      lineCount A B ν Sp lam I1 I2 I3 =
        ∑ g0 ∈ hc.toFinset, Nat.card (RootSet A B (modulus Sp) g0 I1 I2 I3)

end RootDecomp479
end


-- 原模块 ClassBase504
section
namespace ClassBase504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma modulus_pos (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) : 0 < modulus Sp :=
  Finset.prod_pos (fun p hp => (h p hp).pos)

lemma classes_finite (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p))
    (h : ∀ p ∈ Sp, p.Prime) : (classes Sp ν lam).Finite := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp h).ne'⟩
  exact Set.toFinite _

lemma ell_congr (p : ℕ) (ν u c u' c' : ℤ)
    (hu : (u : ZMod p) = u') (hc : (c : ZMod p) = c') :
    ellP p ν u c = ellP p ν u' c' := by
  simp only [ellP, lineP, Int.cast_mul, hu, hc]

lemma reduce_int (S p : ℕ) [NeZero S] (hp : p ∣ S) (u : ℤ) :
    (((u : ZMod S).val : ℕ) : ZMod p) = (u : ZMod p) := by
  simpa only [ZMod.cast_eq_val] using
    (ZMod.cast_intCast (R := ZMod p) hp u)


lemma box_mem (A B : ℝ) (Q : Vec) : Q ∈ boxPts A B ↔
    Primitive Q ∧ InW A B ((Q.1 : ℝ), (Q.2 : ℝ)) := by
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, InW]
  tauto

def dRoot (Q : Vec) : ℤ :=
  Int.gcdA Q.1 Q.2 - Q.2 * ((-Int.gcdB Q.1 Q.2) / Q.1)

lemma canonical (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) :
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ Q.1 * dRoot Q - cOf Q * Q.2 = 1 := by
  have hg := Int.gcd_eq_gcd_ab Q.1 Q.2
  rw [show Int.gcd Q.1 Q.2 = 1 from hQ] at hg
  norm_num only [Nat.cast_one] at hg
  have hd := Int.emod_add_ediv_mul (-Int.gcdB Q.1 Q.2) Q.1
  refine ⟨Int.emod_nonneg _ (ne_of_gt hu), Int.emod_lt_of_pos _ hu, ?_⟩
  dsimp [dRoot, cOf]
  linear_combination -hg - Q.2 * hd

lemma primitive_of_det (u c v d : ℤ) (h : u*d-c*v=1) : Primitive (u,v) := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨d,-c,by dsimp;linear_combination h⟩

lemma completion_unique (u c v d c' d' : ℤ) (hu : 0 < u)
    (hc : 0 ≤ c) (hcu : c < u) (hc' : 0 ≤ c') (hcu' : c' < u)
    (hd : u*d-c*v=1) (hd' : u*d'-c'*v=1) : c=c' ∧ d=d' := by
  have hv : v*(c-c')=u*(d-d') := by linear_combination hd'-hd
  have hz : u ∣ c-c' := by
    refine ⟨d*(c-c')-c*(d-d'), ?_⟩
    linear_combination -(c-c')*hd - c*hv
  obtain ⟨t,ht⟩ := hz
  have ht0 : t=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hx : 0 ≤ u * (-1-t) := mul_nonneg hu.le (by omega)
      nlinarith
    · have hx : 0 ≤ u * (t-1) := mul_nonneg hu.le (by omega)
      nlinarith
  have he : c=c' := by simpa [ht0,sub_eq_zero] using ht
  refine ⟨he, ?_⟩
  apply mul_left_cancel₀ hu.ne'
  linear_combination hd-hd' + v*he

end ClassBase504
end


-- 原模块 EnginePos
section
/-!
# Frozen target P of EngineDet: lem:positions (the paper lines 904-924)

Imports the frozen `EngineDefs` (n16) by name and defines nothing that it defines. Statements only.

`Hyp ν u c v d` : the hypotheses of the goal on `ν, u, c, v, d`: `ν ≠ 0`, `1 ≤ u`, `1 ≤ v`, `0 ≤ c < u` and
`u d - c v = 1` (line 904: `P = (u,v)` with coprime `u, v ≥ 1`, `g = (u c; v d) ∈ SL_2(ℤ)`, `0 ≤ c < u`).
`BodyI` … `BodyV` : parts (i)-(v) of lem:positions at fixed `ν, u, c, v, d`, as the goal states them;
`τ = Count.tau (ν c / u)`, the paper's `τ(z) = z_1 - ν r z_2` with `r = c/u`.
`PartI` … `PartIV` : `∀ ν u c v d, Hyp → Body`, frozen separately so that they can be proved in parallel.
`P1` : `∀ ν u c v d, Hyp → (i) ∧ (ii) ∧ (iii) ∧ (iv)`, the goal's P1 in its quantifier order.
`P2` : `∀ ν u c v d, Hyp → (v)`.
`PNonVac` : the goal's witness (`ν = 2`, `g = (3 1; 2 1)`, `z = e_1`, `z' = (1,1)`, `η = ψ_1 = 1`, `d_0 = Dd = 1`,
`a = 1`, `b = 2`) satisfies every hypothesis, and both kernels are nonzero there.
-/

namespace EnginePos

open Reg Count Dirty Matrix Engine

/-- The hypotheses on `ν, u, c, v, d` (line 904 and its completion). -/
def Hyp (ν u c v d : ℤ) : Prop := ν ≠ 0 ∧ 1 ≤ u ∧ 1 ≤ v ∧ 0 ≤ c ∧ c < u ∧ u * d - c * v = 1

/-- (i): `gE` maps `𝒞` into the primitive `Q` with `ν ∣ det(P,Q)`, is injective, is onto them, and
for `z ∈ 𝒞` and primitive `Q`, `ν ∣ det(gEz, Q)` iff `Q ∈ gE 𝒞`. -/
def BodyI (ν u c v d : ℤ) : Prop :=
  (∀ z : Vec, Cnu ν z → Primitive (gE ν u c v d z) ∧ ν ∣ det (u, v) (gE ν u c v d z)) ∧
  Function.Injective (gE ν u c v d) ∧
  (∀ Q : Vec, Primitive Q → ν ∣ det (u, v) Q → ∃ z : Vec, Cnu ν z ∧ gE ν u c v d z = Q) ∧
  (∀ z Q : Vec, Cnu ν z → Primitive Q →
    (ν ∣ det (gE ν u c v d z) Q ↔ ∃ z' : Vec, Cnu ν z' ∧ gE ν u c v d z' = Q))

/-- (ii): `det(gEz, gEz') = -ν det(z,z')`, and as reals `(gEz)_1 = u τ(z)`,
`(gEz)_2 = v τ(z) - ν z_2 / u`. -/
def BodyII (ν u c v d : ℤ) : Prop :=
  (∀ z z' : Vec, det (gE ν u c v d z) (gE ν u c v d z') = -ν * det z z') ∧
  (∀ z : Vec,
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z ∧
    ((gE ν u c v d z).2 : ℝ) = (v : ℝ) * tau ((ν : ℝ) * c / u) z - (ν : ℝ) * z.2 / u)

/-- (iii): for `z ∈ 𝒞` with `(gEz)_1 > 0` and `det(z,w) = 1`, every `c_Q, d_Q` with
`Q_1 d_Q - Q_2 c_Q = 1` (`Q = gEz`) has `-ν c_Q / Q_1 - τ(w)/τ(z) ∈ ℤ`; in particular (`z = e_1`,
`w = (0,1)`, `Q = P = (u,v)`) `r_P ≡ -ν c/u mod 1`. -/
def BodyIII (ν u c v d : ℤ) : Prop :=
  (∀ z w : Vec, Cnu ν z → 0 < (gE ν u c v d z).1 → det z w = 1 →
    ∀ cQ dQ : ℤ, (gE ν u c v d z).1 * dQ - (gE ν u c v d z).2 * cQ = 1 →
      ∃ m : ℤ, (-ν * cQ : ℝ) / (gE ν u c v d z).1 -
        tau ((ν : ℝ) * c / u) w / tau ((ν : ℝ) * c / u) z = m) ∧
  (∀ cQ dQ : ℤ, u * dQ - v * cQ = 1 → ∃ m : ℤ, (-ν * cQ : ℝ) / u - (-(ν : ℝ) * c / u) = m)

/-- (iv): for a prime `p ∤ ν` and primitive `z`, `p ∣ (gEz)_1` iff `[z]_p = ℓ_p(g)`; and every
`λ ∈ P^1(F_p)` is `ℓ_p(g_0)` for exactly `p(p-1)` matrices `g_0 ∈ SL_2(F_p)`.
(`Fact p.Prime` supplies `Fintype (ZMod p)`.) -/
def BodyIV (ν u c v d : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ ν →
    (∀ z : Vec, Primitive z → ((p : ℤ) ∣ (gE ν u c v d z).1 ↔ lineP p z = ellP p ν u c)) ∧
    (∀ lam : Option (ZMod p),
      (Finset.univ.filter (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        ellSL p ν g0 = lam)).card = p * (p - 1))

/-- (v), (eq:kernelnu): for `k` with the paper's comparison coefficient and `(Dd, ν) = 1`, the kernel
`Ψ_ν` and its two terms vanish at primitive `Q, Q'` unless `ν ∣ det(Q,Q')`; and at `gEz, gEz'` they are
the kernel `Ψ` and its two terms at `z, z'`. -/
def BodyV (ν u c v d : ℤ) : Prop :=
  ∀ (L A0 : ℝ) (k : Kern), k.cmp = cmpM1 L A0 k.Y →
  ∀ (Dd a b : ℕ), Int.gcd Dd ν = 1 →
    (∀ Q Q' : Vec, Primitive Q → Primitive Q' → ¬ ν ∣ det Q Q' →
      PsiRawNu k ν Q Q' Dd a b = 0 ∧ PsiCompNu k L A0 ν Q Q' Dd a b = 0 ∧
        PsiNu k L A0 ν Q Q' Dd a b = 0) ∧
    (∀ z z' : Vec, Primitive z → Primitive z' →
      Primitive (gE ν u c v d z) → Primitive (gE ν u c v d z') →
      PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = PsiRaw k z z' Dd a b ∧
      PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = PsiComp k z z' Dd a b ∧
      PsiNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = Psi k z z' Dd a b)

def PartI : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyI ν u c v d
def PartII : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyII ν u c v d
def PartIII : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyIII ν u c v d
def PartIV : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyIV ν u c v d

/-- P1 = lem:positions (i)-(iv). -/
def P1 : Prop :=
  ∀ ν u c v d : ℤ, Hyp ν u c v d →
    BodyI ν u c v d ∧ BodyII ν u c v d ∧ BodyIII ν u c v d ∧ BodyIV ν u c v d

/-- P2 = lem:positions (v). -/
def P2 : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyV ν u c v d

/-- Non-vacuity of P: data satisfying every hypothesis of (i)-(v) at which `PsiRaw ≠ 0` (and so, by (v),
`PsiRawNu` at the images is nonzero too, which is also asserted). -/
def PNonVac : Prop :=
  ∃ (ν u c v d : ℤ) (z z' : Vec) (k : Kern) (L A0 : ℝ) (Dd a b : ℕ),
    Hyp ν u c v d ∧ Cnu ν z ∧ Cnu ν z' ∧
    Primitive (gE ν u c v d z) ∧ Primitive (gE ν u c v d z') ∧
    0 < (gE ν u c v d z).1 ∧ det z (0, 1) = 1 ∧ (∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ ν) ∧
    k.cmp = cmpM1 L A0 k.Y ∧ Int.gcd Dd ν = 1 ∧
    PsiRaw k z z' Dd a b ≠ 0 ∧
    PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') Dd a b ≠ 0

end EnginePos
end


-- 原模块 EnginePosIVCount
section
namespace EnginePosIVCount
open Reg Count Dirty Matrix Engine EnginePos

variable (p : ℕ) [Fact p.Prime]

theorem det_entries (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

def atInfinity (t : {a : ZMod p // a ≠ 0} × ZMod p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![0, t.1.1; -t.1.1⁻¹, t.2], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ t.1.2]⟩

def infinity_equiv (ν : ℤ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // ellSL p ν g = none} ≃
      ({a : ZMod p // a ≠ 0} × ZMod p) := by
  refine {
    toFun := fun g => (⟨g.1 0 1, ?_⟩, g.1 1 1)
    invFun := fun t => ⟨atInfinity p t, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h0 : g.1 0 0 = 0 := by
      by_contra h
      simpa [ellSL, lineZ, h] using g.2
    have hd := det_entries p g.1
    intro he
    simp [h0, he] at hd
  · simp [atInfinity, ellSL, lineZ]
  · intro g
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have h0 : g.1 0 0 = 0 := by
      by_contra h
      simpa [ellSL, lineZ, h] using g.2
    have hd := det_entries p g.1
    have hb : g.1 0 1 ≠ 0 := by
      intro he
      simp [h0, he] at hd
    have hc : -(g.1 0 1)⁻¹ = g.1 1 0 := by
      apply (mul_left_cancel₀ hb)
      simp only [h0, zero_mul, zero_sub, neg_eq_iff_eq_neg] at hd
      rw [mul_neg, mul_inv_cancel₀ hb]
      exact hd.symm
    fin_cases i <;> fin_cases j <;> simp [atInfinity, h0, hc]
  · intro t
    rfl

def atSlope (ν : ℤ) (hn : (ν : ZMod p) ≠ 0) (x : ZMod p)
    (t : {a : ZMod p // a ≠ 0} × ZMod p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![t.1.1, (ν : ZMod p)⁻¹ * x * t.1.1;
      t.2, t.1.1⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2)], by
    rw [Matrix.det_fin_two]
    change t.1.1 * (t.1.1⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2)) -
      ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2 = 1
    rw [← mul_assoc, mul_inv_cancel₀ t.1.2, one_mul]
    ring⟩

def slope_equiv (ν : ℤ) (hn : (ν : ZMod p) ≠ 0) (x : ZMod p) :
    {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // ellSL p ν g = some x} ≃
      ({a : ZMod p // a ≠ 0} × ZMod p) := by
  refine {
    toFun := fun g => (⟨g.1 0 0, ?_⟩, g.1 1 0)
    invFun := fun t => ⟨atSlope p ν hn x t, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro h0
    simpa [ellSL, lineZ, h0] using g.2
  · simp [atSlope, ellSL, lineZ, t.1.2, hn]
    field_simp [t.1.2]
    <;> ring
  · intro g
    have ha : g.1 0 0 ≠ 0 := by
      intro he
      simpa [ellSL, lineZ, he] using g.2
    have hx : (ν : ZMod p) * g.1 0 1 * (g.1 0 0)⁻¹ = x := by
      simpa [ellSL, lineZ, ha] using g.2
    have hb : (ν : ZMod p)⁻¹ * x * g.1 0 0 = g.1 0 1 := by
      apply (mul_left_cancel₀ hn)
      simp only [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      exact ((mul_inv_eq_iff_eq_mul₀ ha).1 hx).symm
    have hd := det_entries p g.1
    have he : (g.1 0 0)⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * g.1 0 0) * g.1 1 0) = g.1 1 1 := by
      rw [hb]
      apply (mul_left_cancel₀ ha)
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      linear_combination -hd
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb
    · rfl
    · exact he
  · intro t
    rfl

theorem count (ν : ℤ) (hn : ¬ (p : ℤ) ∣ ν) (lam : Option (ZMod p)) :
    (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
      ellSL p ν g = lam)).card = p * (p - 1) := by
  have hν : (ν : ZMod p) ≠ 0 := fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd ν p).1 h)
  rw [← Fintype.card_subtype]
  have hcard : Fintype.card ({a : ZMod p // a ≠ 0} × ZMod p) = p * (p - 1) := by
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    exact Nat.mul_comm _ _
  cases lam with
  | none => exact (Fintype.card_congr (infinity_equiv p ν)).trans hcard
  | some x => exact (Fintype.card_congr (slope_equiv p ν hν x)).trans hcard
end EnginePosIVCount
end


-- 原模块 ClassSL504
section
open Matrix

namespace ClassSL504

/-- SL(2,-) transported along a ring isomorphism. -/
def slCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    SpecialLinearGroup (Fin 2) R ≃ SpecialLinearGroup (Fin 2) S where
  toFun A := SpecialLinearGroup.map e.toRingHom A
  invFun B := SpecialLinearGroup.map e.symm.toRingHom B
  left_inv A := by
    ext i j
    simp
  right_inv B := by
    ext i j
    simp

/-- The entrywise pairing of two determinant-one matrices has determinant one. -/
theorem det_pair {R S : Type*} [CommRing R] [CommRing S]
    (B : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S) :
    (Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j)).det = 1 := by
  have h1 := B.1.2
  have h2 := B.2.2
  rw [Matrix.det_fin_two] at h1 h2 ⊢
  ext
  · simpa using h1
  · simpa using h2

/-- SL(2, R × S) is SL(2,R) × SL(2,S) as a set. -/
def slProd (R S : Type*) [CommRing R] [CommRing S] :
    SpecialLinearGroup (Fin 2) (R × S) ≃
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S where
  toFun A := (SpecialLinearGroup.map (RingHom.fst R S) A,
    SpecialLinearGroup.map (RingHom.snd R S) A)
  invFun B := ⟨Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j), det_pair B⟩
  left_inv A := by
    ext i j <;> simp
  right_inv B := by
    rcases B with ⟨B1, B2⟩
    ext i j <;> rfl

/-- Multiplicativity of #SL(2, ZMod -) on coprime moduli (Chinese remainder theorem). -/
theorem card_sl_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  rw [Nat.card_congr (slCongr (ZMod.chineseRemainder h)), Nat.card_congr (slProd _ _),
    Nat.card_prod]

/-- #SL(2, F_p) = p (p^2 - 1). -/
theorem card_sl_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hp2 := hp.two_le
  have hp1 : 0 < p - 1 := by omega
  apply Nat.div_eq_of_eq_mul_left hp1
  have hsub : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  rw [hsub]
  ring

theorem card_sl_prime_real {p : ℕ} (hp : p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) =
      (p : ℝ) ^ 3 * (1 - ((p : ℝ) ^ 2)⁻¹) := by
  rw [card_sl_prime hp]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast [Nat.cast_sub h1]
  field_simp

theorem card_sl_one : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1)) = 1 := by
  let _ : Unique (SpecialLinearGroup (Fin 2) (ZMod 1)) :=
    { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  simp


end ClassSL504
end


-- 原模块 ClassCRT504
section
namespace ClassCRT504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma pairwise_coprime (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) :
    Pairwise (fun a b : Sp => Nat.Coprime a.val b.val) := by
  intro a b hab
  exact (h a.val a.property).coprime_iff_not_dvd.mpr (fun hd =>
    hab (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h a.val a.property) (h b.val b.property)).mp hd)))

noncomputable def crtRingOf {ι : Type} [Fintype ι] (a : ι → ℕ) (S : ℕ)
    (hS : S = ∏ i,a i) (h : Pairwise (fun i j => Nat.Coprime (a i) (a j))) :
    ZMod S ≃+* ((i : ι) → ZMod (a i)) := by
  subst S
  exact ZMod.prodEquivPi a h

lemma crtRingOf_apply {ι : Type} [Fintype ι] (a : ι → ℕ) (S : ℕ) [NeZero S]
    (hS : S = ∏ i,a i) (h : Pairwise (fun i j => Nat.Coprime (a i) (a j)))
    (x : ZMod S) (i : ι) : crtRingOf a S hS h x i = (x.val : ZMod (a i)) := by
  subst S
  simp only [crtRingOf,ZMod.prodEquivPi_apply,ZMod.castHom_apply,ZMod.cast_eq_val]

noncomputable def crtRing (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) :
    ZMod (modulus Sp) ≃+* ((p : Sp) → ZMod p.val) :=
  crtRingOf (fun p : Sp => p.val) (modulus Sp)
    (Finset.prod_coe_sort Sp (fun p : ℕ => p)).symm (pairwise_coprime Sp h)

lemma crtRing_apply (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime)
    (x : ZMod (modulus Sp)) (p : Sp) :
    crtRing Sp h x p = (x.val : ZMod p.val) := by
  letI : NeZero (modulus Sp) := ⟨(ClassBase504.modulus_pos Sp h).ne'⟩
  exact crtRingOf_apply _ _ _ _ x p

noncomputable def slPi {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)] :
    SpecialLinearGroup (Fin 2) (∀ i, R i) ≃ (∀ i, SpecialLinearGroup (Fin 2) (R i)) where
  toFun A i := ⟨Matrix.of (fun j k => (A.val j k) i), by
    rw [Matrix.det_fin_two]
    change (A.val 0 0 i)*(A.val 1 1 i)-(A.val 0 1 i)*(A.val 1 0 i)=1
    have h := congrFun A.property i
    simpa only [Matrix.det_fin_two,Pi.sub_apply,Pi.mul_apply,Pi.one_apply] using h⟩
  invFun A := ⟨Matrix.of (fun j k i => (A i).val j k), by
    rw [Matrix.det_fin_two]
    change (fun i => (A i).val 0 0*(A i).val 1 1-(A i).val 0 1*(A i).val 1 0) = (fun _ => 1)
    funext i
    simpa only [Matrix.det_fin_two] using (A i).property⟩
  left_inv A := by ext j k i; rfl
  right_inv A := by funext i; ext j k; rfl

noncomputable def crtSL (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) :
    SpecialLinearGroup (Fin 2) (ZMod (modulus Sp)) ≃
      (∀ p : Sp, SpecialLinearGroup (Fin 2) (ZMod p.val)) :=
  (ClassSL504.slCongr (crtRing Sp h)).trans (slPi _)

lemma crtSL_entry (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime)
    (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) (p : Sp) (i j : Fin 2) :
    crtSL Sp h g p i j = ((g i j).val : ZMod p.val) :=
  crtRing_apply Sp h _ p

lemma class_condition (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) (ν : ℤ)
    (lam : (p : ℕ) → Option (ZMod p))
    (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :
    g ∈ classes Sp ν lam ↔ ∀ p : Sp, ellSL p.val ν (crtSL Sp h g p) = lam p.val := by
  simp only [classes,Set.mem_setOf_eq,ellSL,lineZ,ellP,lineP,Int.cast_mul,Int.cast_natCast,
    crtSL_entry]
  exact ⟨fun hg p => hg p.val p.property,fun hg p hp => hg ⟨p,hp⟩⟩

noncomputable def crtClasses (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) (ν : ℤ)
    (lam : (p : ℕ) → Option (ZMod p)) :
    classes Sp ν lam ≃ (∀ p : Sp,
      {g : SpecialLinearGroup (Fin 2) (ZMod p.val) // ellSL p.val ν g = lam p.val}) :=
  (Equiv.subtypeEquiv (crtSL Sp h) (class_condition Sp h ν lam)).trans
    Equiv.subtypePiEquivPi

lemma classes_card (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p))
    (h : ∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) :
    Nat.card (classes Sp ν lam) = ∏ p ∈ Sp,p*(p-1) := by
  rw [Nat.card_congr (crtClasses Sp (fun p hp => (h p hp).1) ν lam),Nat.card_pi]
  trans ∏ p : Sp,p.val*(p.val-1)
  · apply Finset.prod_congr rfl
    intro p _
    letI : Fact p.val.Prime := ⟨(h p.val p.property).1⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact EnginePosIVCount.count p.val ν (h p.val p.property).2 (lam p.val)
  · exact Finset.prod_coe_sort Sp (fun p : ℕ => p*(p-1))

lemma group_card (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) =
      ∏ p ∈ Sp,p*(p^2-1) := by
  rw [Nat.card_congr (crtSL Sp h),Nat.card_pi]
  trans ∏ p : Sp,p.val*(p.val^2-1)
  · apply Finset.prod_congr rfl
    intro p _
    exact ClassSL504.card_sl_prime (h p.val p.property)
  · exact Finset.prod_coe_sort Sp (fun p : ℕ => p*(p^2-1))

end ClassCRT504
end


-- 原模块 ClassAlgebraProof504
section
namespace ClassAlgebraProof504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 ClassBase504 ClassCRT504 Matrix

lemma modulus_squarefree (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) : Squarefree (modulus Sp) := by
  induction Sp using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    rw [modulus,Finset.prod_insert hp]
    apply (Nat.squarefree_mul ?_).mpr
    · exact ⟨(h p (Finset.mem_insert_self _ _)).squarefree,
        ih (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (h p (Finset.mem_insert_self _ _)).coprime_iff_not_dvd.mpr
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq (h p (Finset.mem_insert_self _ _))
        (h q (Finset.mem_insert_of_mem hq))).mp hd
      exact hp (he ▸ hq)


 theorem algebra : RootDecomp479.ClassAlgebra := by
  intro ν Sp lam hp
  have hprime : ∀ p ∈ Sp,p.Prime := fun p h => (hp p h).1
  refine ⟨modulus_squarefree Sp hprime,classes_finite Sp ν lam hprime,
    classes_card Sp ν lam hp,?_⟩
  rw [classes_card Sp ν lam hp,group_card Sp hprime]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hmem
  have hp2 := (hprime p hmem).two_le
  have hp1 : (1 : ℕ) ≤ p := by omega
  have hp21 : 1 ≤ p^2 := Nat.one_le_pow _ _ (by omega : 0 < p)
  rw [Nat.cast_sub hp1,Nat.cast_sub hp21,Nat.cast_pow]
  norm_num only [Nat.cast_one]
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm : (p : ℝ)-1 ≠ 0 := by linarith
  have hpp : (p : ℝ)+1 ≠ 0 := by linarith
  have hf : (p : ℝ)^2-1=((p : ℝ)-1)*((p : ℝ)+1) := by ring
  rw [hf]
  field_simp
  <;> ring
end ClassAlgebraProof504
end


-- 原模块 ClassPartitionProof504
section
set_option maxHeartbeats 600000
namespace ClassPartitionProof504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 ClassBase504 Matrix

noncomputable def pts (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ) : Finset Vec :=
  (boxPts A B).filter (fun Q => (Q.1 : ℝ)/A ∈ I1 ∧ (Q.2 : ℝ)/B ∈ I2 ∧
    (cOf Q : ℝ)/Q.1 ∈ I3 ∧ ∀ p ∈ Sp, ellP p ν Q.1 (cOf Q) = lam p)

lemma modulus_dvd (Sp : Finset ℕ) (p : ℕ) (hp : p ∈ Sp) : p ∣ modulus Sp :=
  Finset.dvd_prod_of_mem (fun p : ℕ => p) hp

lemma root_to_pts (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ)
    (hA : 0 < A) (hB : 0 < B) (hSp : ∀ p ∈ Sp,p.Prime) (hI1 : I1 ⊆ Set.Icc 1 16) (hI2 : I2 ⊆ Set.Icc 1 2)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) (hg : g ∈ classes Sp ν lam)
    (q : ℤ × ℤ × ℤ × ℤ) (hq : q ∈ RootSet A B (modulus Sp) g I1 I2 I3) :
    (q.1,q.2.2.1) ∈ pts A B ν Sp lam I1 I2 I3 := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp hSp).ne'⟩
  rcases q with ⟨u,c,v,d⟩
  rcases hq with ⟨hu,hv,hc,hcu,hd,huI,hvI,hcI,hug,hcg,hvg,hdg⟩
  have hprim := primitive_of_det u c v d hd
  have hcan := canonical (u,v) hprim (by omega)
  have huniq := completion_unique u c v d (cOf (u,v)) (dRoot (u,v))
    (by omega) hc hcu hcan.1 hcan.2.1 hd hcan.2.2
  have hcval : c = cOf (u,v) := huniq.1
  apply Finset.mem_filter.mpr
  refine ⟨(box_mem A B (u,v)).mpr ⟨hprim, ?_⟩, ?_⟩
  · have h1 := hI1 huI
    have h2 := hI2 hvI
    exact ⟨by simpa using (le_div_iff₀ hA).mp h1.1,
      by simpa [mul_comm] using (div_le_iff₀ hA).mp h1.2,
      by simpa using (le_div_iff₀ hB).mp h2.1,
      by simpa [mul_comm] using (div_le_iff₀ hB).mp h2.2⟩
  · refine ⟨huI,hvI,by simpa [← hcval] using hcI,?_⟩
    intro p hp
    have huval : ((g 0 0).val : ZMod p) = (u : ZMod p) := by
      rw [← hug]
      exact reduce_int _ _ (modulus_dvd Sp p hp) u
    have hcval' : ((g 0 1).val : ZMod p) = (c : ZMod p) := by
      rw [← hcg]
      exact reduce_int _ _ (modulus_dvd Sp p hp) c
    rw [← hcval]
    exact (ell_congr p ν _ _ _ _ (by simpa using huval) (by simpa using hcval')).symm.trans
      (hg p hp)

lemma tuple_unique (A B : ℝ) (S : ℕ)
    (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ)
    (q r : ℤ × ℤ × ℤ × ℤ)
    (hq : q ∈ RootSet A B S g I1 I2 I3) (hr : r ∈ RootSet A B S h I1 I2 I3)
    (he : (q.1,q.2.2.1)=(r.1,r.2.2.1)) : q=r ∧ g=h := by
  rcases q with ⟨u,c,v,d⟩
  rcases r with ⟨u',c',v',d'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rcases hq with ⟨hu,hv,hc,hcu,hd,huI,hvI,hcI,hug,hcg,hvg,hdg⟩
  rcases hr with ⟨hu',hv',hc',hcu',hd',huI',hvI',hcI',huh,hch,hvh,hdh⟩
  obtain ⟨rfl,rfl⟩ := completion_unique u c v d c' d' (by omega)
    hc hcu hc' hcu' hd hd'
  refine ⟨rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact hug.symm.trans huh
  · exact hcg.symm.trans hch
  · exact hvg.symm.trans hvh
  · exact hdg.symm.trans hdh

noncomputable def rootMat (S : ℕ) (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod S) :=
  ⟨!![(Q.1 : ZMod S), (cOf Q : ZMod S); (Q.2 : ZMod S), (dRoot Q : ZMod S)], by
    rw [Matrix.det_fin_two]
    change (Q.1 : ZMod S)*(dRoot Q : ZMod S)-(cOf Q : ZMod S)*(Q.2 : ZMod S)=1
    have h := congrArg (fun z : ℤ => (z : ZMod S)) (canonical Q hQ hu).2.2
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one] using h⟩

lemma pts_to_root (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (I1 I2 I3 : Set ℝ)
    (hA : 0 < A) (hB : 0 < B) (hSp : ∀ p ∈ Sp,p.Prime) (Q : Vec) (hQ : Q ∈ pts A B ν Sp lam I1 I2 I3) :
    ∃ g : classes Sp ν lam, ∃ q : RootSet A B (modulus Sp) g.val I1 I2 I3,
      (q.val.1,q.val.2.2.1)=Q := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp hSp).ne'⟩
  rcases Finset.mem_filter.mp hQ with ⟨hbox,huI,hvI,hcI,hlines⟩
  have hb := (box_mem A B Q).mp hbox
  have hu : 0 < Q.1 := by
    have h : (0 : ℝ) < (Q.1 : ℝ) := lt_of_lt_of_le hA hb.2.1
    exact_mod_cast h
  have hv : 0 < Q.2 := by
    have h : (0 : ℝ) < (Q.2 : ℝ) := lt_of_lt_of_le hB hb.2.2.2.1
    exact_mod_cast h
  let g := rootMat (modulus Sp) Q hb.1 hu
  have hg : g ∈ classes Sp ν lam := by
    intro p hp
    apply (ell_congr p ν _ _ Q.1 (cOf Q) ?_ ?_).trans (hlines p hp)
    · simpa [g,rootMat] using reduce_int (modulus Sp) p (modulus_dvd Sp p hp) Q.1
    · simpa [g,rootMat] using reduce_int (modulus Sp) p (modulus_dvd Sp p hp) (cOf Q)
  refine ⟨⟨g,hg⟩, ⟨(Q.1,cOf Q,Q.2,dRoot Q),?_⟩,Prod.eta _⟩
  have hc := canonical Q hb.1 hu
  dsimp only [RootSet,Set.mem_setOf_eq]
  exact ⟨by change 1≤Q.1;omega,by change 1≤Q.2;omega,
    hc.1,hc.2.1,hc.2.2,huI,hvI,hcI,rfl,rfl,rfl,rfl⟩

 theorem partition : RootDecomp479.ClassPartition := by
  intro A B ν Sp lam I1 I2 I3 hA hB hp hI1 hI2 hI3
  have hc := classes_finite Sp ν lam (fun p h => (hp p h).1)
  letI : Fintype (classes Sp ν lam) := hc.fintype
  let E := pts A B ν Sp lam I1 I2 I3
  let F := (g : classes Sp ν lam) × RootSet A B (modulus Sp) g.val I1 I2 I3
  let f : F → E := fun z => ⟨(z.2.val.1,z.2.val.2.2.1),
    root_to_pts A B ν Sp lam I1 I2 I3 hA hB (fun p h => (hp p h).1) hI1 hI2 z.1.val z.1.property
      z.2.val z.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      have h := tuple_unique A B (modulus Sp) x.1.val y.1.val I1 I2 I3
        x.2.val y.2.val x.2.property y.2.property (congrArg Subtype.val he)
      have hg : x.1=y.1 := Subtype.ext h.2
      cases x with
      | mk gx qx =>
        cases y with
        | mk gy qy =>
          dsimp at hg
          subst gy
          exact congrArg (Sigma.mk gx) (Subtype.ext h.1)
    · intro Q
      obtain ⟨g,q,he⟩ := pts_to_root A B ν Sp lam I1 I2 I3 hA hB (fun p h => (hp p h).1) Q.val Q.property
      exact ⟨⟨g,q⟩,Subtype.ext he⟩
  letI : Finite F := Finite.of_injective f hf.1
  letI (g : classes Sp ν lam) : Finite (RootSet A B (modulus Sp) g.val I1 I2 I3) := by
    apply Finite.of_injective (fun q => (⟨g,q⟩ : F))
    intro a b he
    exact eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  have hE : Nat.card E = E.card := by simp [Nat.card_eq_fintype_card]
  refine ⟨hc,?_⟩
  change E.card = _
  rw [← hE, ← hcard, Nat.card_sigma]
  exact (Finset.sum_subtype hc.toFinset (fun g => hc.mem_toFinset)
    (fun g => Nat.card (RootSet A B (modulus Sp) g I1 I2 I3))).symm
end ClassPartitionProof504
end


-- 原模块 RootcountN
section
namespace Rootcount
def Na : Prop :=
  (∀ (u S : ℕ), 1 ≤ u → Squarefree S → ∀ u0 c0 v0 d0 : ℤ,
    Int.ModEq S (u : ℤ) u0 → Int.ModEq S (u0*d0-c0*v0) 1 →
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0) : ℝ) = (u : ℝ) * primeWeight u S) ∧
  (∀ (u S : ℕ), 1 ≤ u → Squarefree S → ∀ c0 v0 d0 c v : ℤ,
    (Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1)) ↔
    ((u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧ Int.ModEq S ((1+c*v)/(u : ℤ)) d0))
def Nb : Prop := ∃ C : ℝ, ∀ A : ℝ, 2 ≤ A →
  ∀ S : ℕ, Squarefree S → ∀ (u0 : ZMod S) (a b : ℝ),
    1 ≤ a → a ≤ b → b ≤ 16 → ∀ I : Set ℝ,
    Set.Ioo a b ⊆ I → I ⊆ Set.Icc a b →
    |progressionSum A S u0 I -
      A * (b-a) / ((S : ℝ) * (Real.pi ^ 2 / 6)) * (slFactor S)⁻¹| ≤
      C * Real.log (2*A)
def SLCard : Prop := ∀ S : ℕ, Squarefree S →
  (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) =
    (S : ℝ)^3 * slFactor S
def NNonvacuous : Prop :=
  Ru 2 1 0 0 0 = {(1,1)} ∧ (Nat.card (Ru 2 1 0 0 0) : ℝ) = 2 * primeWeight 2 1 ∧
  Ru 2 2 1 1 1 = {(1,1),(3,3)} ∧ (Nat.card (Ru 2 2 1 1 1) : ℝ) = 2 * primeWeight 2 2 ∧
  progressionSum 2 1 0 (Set.Icc 1 1) = 1/2 ∧
  slFactor 1 = 1 ∧ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 1)) = 1
end Rootcount
end


-- 原模块 RCCoreDefs
section
namespace RootcountCPlan
open scoped BigOperators

abbrev Quad := ℤ × ℤ × ℤ × ℤ

abbrev SL (S : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod S)

def Between (a b : ℝ) (I : Set ℝ) : Prop := Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b

def Interval (a b : ℝ) (J : Set ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ Set.Ioo a b ⊆ J ∧
    J ⊆ Set.Icc a b ∧ J ⊆ Set.Ico 0 1

structure Data where
  A : ℝ
  B : ℝ
  hA : 2 ≤ A
  hB : 2 ≤ B
  S : ℕ
  hS : Squarefree S
  g0 : SL S
  a1 : ℝ
  b1 : ℝ
  a2 : ℝ
  b2 : ℝ
  a3 : ℝ
  b3 : ℝ
  ha1 : 1 ≤ a1
  hab1 : a1 ≤ b1
  hb1 : b1 ≤ 16
  ha2 : 1 ≤ a2
  hab2 : a2 ≤ b2
  hb2 : b2 ≤ 16
  ha3 : 0 ≤ a3
  hab3 : a3 ≤ b3
  hb3 : b3 ≤ 1
  I1 : Set ℝ
  I2 : Set ℝ
  I3 : Set ℝ
  hI1 : Between a1 b1 I1
  hI2 : Between a2 b2 I2
  hI3 : Between a3 b3 I3
  hI3unit : I3 ⊆ Set.Ico 0 1

noncomputable def mainTerm (D : Data) : ℝ :=
  D.A*D.B*(D.b1-D.a1)*(D.b2-D.a2)*(D.b3-D.a3) /
    (Real.pi^2/6 * (Nat.card (SL D.S) : ℝ))

noncomputable def errorScale (D : Data) : ℝ :=
  D.A*D.B*(D.S : ℝ)^2*(min D.A D.B)^(-(1/100 : ℝ))

def roots (D : Data) : Set Quad := RootSet D.A D.B D.S D.g0 D.I1 D.I2 D.I3

def fiber (B : ℝ) (u S : ℕ) (g0 : SL S) (I2 I3 : Set ℝ) : Set (ℤ × ℤ × ℤ) :=
  {q | ((u : ℤ),q.1,q.2.1,q.2.2) ∈ RootSet 1 B S g0 Set.univ I2 I3}

noncomputable def uRange (D : Data) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊16*D.A⌋₊).filter
    (fun u => (u : ZMod D.S) = D.g0 0 0 ∧ (u : ℝ)/D.A ∈ D.I1)

noncomputable def sampleData : Data where
  A := 2
  B := 2
  hA := by norm_num
  hB := by norm_num
  S := 1
  hS := by simp
  g0 := 1
  a1 := 1
  b1 := 1
  a2 := 3/2
  b2 := 3/2
  a3 := 0
  b3 := 1
  ha1 := by norm_num
  hab1 := le_rfl
  hb1 := by norm_num
  ha2 := by norm_num
  hab2 := le_rfl
  hb2 := by norm_num
  ha3 := le_rfl
  hab3 := by norm_num
  hb3 := le_rfl
  I1 := Set.Icc 1 1
  I2 := Set.Icc (3/2) (3/2)
  I3 := Set.Ico 0 1
  hI1 := ⟨Set.Ioo_subset_Icc_self, Set.Subset.rfl⟩
  hI2 := ⟨Set.Ioo_subset_Icc_self, Set.Subset.rfl⟩
  hI3 := ⟨fun _ hx => ⟨hx.1.le,hx.2⟩, fun _ hx => ⟨hx.1,hx.2.le⟩⟩
  hI3unit := Set.Subset.rfl

def CorePins : Prop :=
  Nonempty Data ∧ (2,1,3,2) ∈ roots sampleData ∧
  (1,3,2) ∈ fiber 2 2 1 1 (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) ∧
  (0,2,1) ∈ fiber 2 1 1 1 (Set.Icc 1 1) (Set.Ico 0 1) ∧
  uRange sampleData = {2} ∧
  mainTerm sampleData = 0 ∧
  errorScale sampleData = 4 * (2 : ℝ)^(-(1/100 : ℝ)) ∧
  0 < errorScale sampleData ∧
  Between 1 1 (Set.Icc 1 1) ∧ Between 1 1 (Set.Ioo 1 1) ∧
  (1 : ℝ)^(-(1/100 : ℝ)) = 1 ∧ (0 : ℝ)^(-(1/100 : ℝ)) = 0


end RootcountCPlan
end


-- 原模块 RCSwapDefs
section
namespace RootcountCPlan
open scoped BigOperators

def swapTuple (q : Quad) : Quad := (q.2.2.1,q.2.2.1-q.2.2.2,q.1,q.1-q.2.1)

def SwappedClass {S : ℕ} (g0 g1 : SL S) : Prop :=
  g1 0 0 = g0 1 0 ∧ g1 0 1 = g0 1 0-g0 1 1 ∧
  g1 1 0 = g0 0 0 ∧ g1 1 1 = g0 0 0-g0 0 1

def innerLeft (_a b _δ : ℝ) : ℝ := 1-b

def innerRight (a b δ : ℝ) : ℝ := max (1-b) (1-a-δ)

def outerLeft (_a b δ : ℝ) : ℝ := max 0 (1-b-δ)

def outerRight (a _b _δ : ℝ) : ℝ := 1-a

def inner (a b δ : ℝ) : Set ℝ := Set.Ioo (innerLeft a b δ) (innerRight a b δ)

def outer (a b δ : ℝ) : Set ℝ := Set.Icc (outerLeft a b δ) (outerRight a b δ) ∩ Set.Ico 0 1

def SwapPins : Prop :=
  swapTuple (1,0,1,1) = (1,0,1,1) ∧
  swapTuple (2,1,3,2) = (3,1,2,1) ∧
  swapTuple (3,1,2,1) = (2,1,3,2) ∧
  SwappedClass (1 : SL 1) 1 ∧
  (∀ S : ℕ, SwappedClass (1 : SL S) (1 : SL S) → (1 : ZMod S) = 0) ∧
  innerLeft 0 1 0 = 0 ∧ innerRight 0 1 0 = 1 ∧
  outerLeft 0 1 0 = 0 ∧ outerRight 0 1 0 = 1 ∧
  inner (1/2) (1/2) (1/4) = ∅ ∧
  inner 0 1 2 = ∅ ∧ outerLeft 0 1 2 = 0 ∧
  outerRight 0 1 2 = 1 ∧
  (1-(1 : ℝ)/2-1/(2*3)) = (3-2)/3


end RootcountCPlan
end


-- 原模块 RCRuDefs
section
namespace RootcountCPlan
open scoped BigOperators

noncomputable def ruPairs (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Ico 0 (u*S : ℤ)) ×ˢ (Finset.Ico 0 (u*S : ℤ))).filter
    (fun q => q ∈ Rootcount.Ru u S c0 v0 d0)

noncomputable def ruExp (u S : ℕ) (c0 v0 d0 h k : ℤ) : ℂ :=
  ∑ q ∈ ruPairs u S c0 v0 d0, Complex.exp (2*(Real.pi : ℂ)*Complex.I*
    (((h : ℝ)*q.1+(k : ℝ)*q.2)/((u*S : ℕ) : ℝ) : ℂ))

noncomputable def ruModPairs (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ZMod (u*S) × ZMod (u*S)) := by
  classical
  exact (ruPairs u S c0 v0 d0).image (fun q => ((q.1 : ZMod (u*S)),(q.2 : ZMod (u*S))))

def RuPins : Prop :=
  ruPairs 1 1 0 0 0 = {(0,0)} ∧
  ruPairs 2 1 0 0 0 = {(1,1)} ∧
  ruPairs 2 2 1 1 1 = {(1,1),(3,3)} ∧
  ruModPairs 1 1 0 0 0 = {(0,0)} ∧
  (∀ h k : ℤ, ruExp 1 1 0 0 0 h k = 1) ∧
  Int.ModEq 1 ((1 : ℤ)*0-0*0) 1 ∧
  Int.ModEq 2 ((2 : ℤ)*1-1*1) 1 ∧
  Nat.gcd 1 1 = 1 ∧ (1 / Nat.gcd 1 1 : ℕ) = 1 ∧
  Nat.gcd (Int.gcd (1*2+1*2) (1*0*1)) (2*2) = 4 ∧
  (2*Nat.gcd (2 : ℤ).natAbs 2 : ℕ) = 4 ∧
  Nat.gcd (Int.gcd (1*2+1*2) (1*1*1)) (2*2) = 1 ∧
  (1 : ℝ)⁻¹ = 1 ∧ (1 : ℝ)^(13/16 : ℝ) = 1 ∧
  (1 : ℝ)^(1/4 : ℝ) = 1


end RootcountCPlan
end


-- 原模块 RCRuBridge
section
namespace RootcountCPlan
open scoped BigOperators

def RuBridge : Prop := ∀ u S : ℕ, ∀ c0 v0 d0 : ℤ,
  (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) = Rootcount.Ru u S c0 v0 d0

end RootcountCPlan
end


-- 原模块 RCCanonicalRu
section
namespace RootcountCPlan
open scoped BigOperators

def CanonicalRu : Prop := ∀ u S : ℕ, ∀ [NeZero (u*S)], 1 ≤ u → 1 ≤ S →
  ∀ c0 v0 d0 : ℤ,
  (ruPairs u S c0 v0 d0).card = Nat.card (Rootcount.Ru u S c0 v0 d0) ∧
  (ruModPairs u S c0 v0 d0).card = (ruPairs u S c0 v0 d0).card ∧
  ∀ h k : ℤ, ruExp u S c0 v0 d0 h k =
    ∑ q ∈ ruModPairs u S c0 v0 d0,
      ZMod.stdAddChar ((h : ZMod (u*S))*q.1 + (k : ZMod (u*S))*q.2)

end RootcountCPlan
end


-- 原模块 RootcountK
section
namespace Rootcount
def K : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ h k : ℤ,
  ‖Kl m h k‖ ^ 4 * (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) ≤
    2 * (m : ℝ) ^ 4 * tau3 m
def Orthogonality : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m →
  (∑ h : ZMod m, ∑ k : ZMod m, ‖Kl m (h.val : ℤ) (k.val : ℤ)‖ ^ 4) =
    (m : ℝ) ^ 2 * (Tm m : ℝ)
def UnitInvariance : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m →
  ∀ (h k : ℤ) (s : (ZMod m)ˣ),
    Kl m (h * ((s : ZMod m).val : ℤ)) (k * (((s⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℤ)) = Kl m h k
def TmBound : Prop := ∀ m : ℕ, 1 ≤ m → Tm m ≤ 2 * m ^ 2 * tau3 m
/-- m=4, h=k=1 gives Kl=-2, both sides 32 and 3072. -/
def KNonvacuous : Prop :=
  ¬ Nat.Prime 4 ∧ (1 : ZMod 4) * 1 ≠ 0 ∧ Kl 4 1 1 = -2 ∧
  ‖Kl 4 1 1‖ ^ 4 * (Nat.totient (4 / Nat.gcd (Int.gcd 1 1) 4) : ℝ) = 32 ∧
  2 * (4 : ℝ) ^ 4 * tau3 4 = 3072 ∧ (32 : ℝ) ≤ 3072
end Rootcount
end


-- 原模块 RootcountLean507_1
section
open scoped BigOperators

section CopiedSLCardProof

open Matrix

namespace RootcountSL

/-- SL(2,-) transported along a ring isomorphism. -/
def slCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    SpecialLinearGroup (Fin 2) R ≃ SpecialLinearGroup (Fin 2) S where
  toFun A := SpecialLinearGroup.map e.toRingHom A
  invFun B := SpecialLinearGroup.map e.symm.toRingHom B
  left_inv A := by
    ext i j
    simp
  right_inv B := by
    ext i j
    simp

/-- The entrywise pairing of two determinant-one matrices has determinant one. -/
theorem det_pair {R S : Type*} [CommRing R] [CommRing S]
    (B : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S) :
    (Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j)).det = 1 := by
  have h1 := B.1.2
  have h2 := B.2.2
  rw [Matrix.det_fin_two] at h1 h2 ⊢
  ext
  · simpa using h1
  · simpa using h2

/-- SL(2, R × S) is SL(2,R) × SL(2,S) as a set. -/
def slProd (R S : Type*) [CommRing R] [CommRing S] :
    SpecialLinearGroup (Fin 2) (R × S) ≃
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S where
  toFun A := (SpecialLinearGroup.map (RingHom.fst R S) A,
    SpecialLinearGroup.map (RingHom.snd R S) A)
  invFun B := ⟨Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j), det_pair B⟩
  left_inv A := by
    ext i j <;> simp
  right_inv B := by
    rcases B with ⟨B1, B2⟩
    ext i j <;> rfl

/-- Multiplicativity of #SL(2, ZMod -) on coprime moduli (Chinese remainder theorem). -/
theorem card_sl_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  rw [Nat.card_congr (slCongr (ZMod.chineseRemainder h)), Nat.card_congr (slProd _ _),
    Nat.card_prod]

/-- #SL(2, F_p) = p (p^2 - 1). -/
theorem card_sl_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hp2 := hp.two_le
  have hp1 : 0 < p - 1 := by omega
  apply Nat.div_eq_of_eq_mul_left hp1
  have hsub : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  rw [hsub]
  ring

theorem card_sl_prime_real {p : ℕ} (hp : p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) =
      (p : ℝ) ^ 3 * (1 - ((p : ℝ) ^ 2)⁻¹) := by
  rw [card_sl_prime hp]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast [Nat.cast_sub h1]
  field_simp

theorem card_sl_one : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1)) = 1 := by
  let _ : Unique (SpecialLinearGroup (Fin 2) (ZMod 1)) :=
    { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  simp

theorem slFactor_one : Rootcount.slFactor 1 = 1 := by
  simp [Rootcount.slFactor]

theorem slFactor_prime_mul {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hpa : ¬p ∣ a) :
    Rootcount.slFactor (p * a) = (1 - ((p : ℝ) ^ 2)⁻¹) * Rootcount.slFactor a := by
  unfold Rootcount.slFactor
  rw [Nat.primeFactors_mul hp.ne_zero ha, hp.primeFactors, Finset.prod_union, Finset.prod_singleton]
  rw [Finset.disjoint_singleton_left]
  intro hmem
  exact hpa (Nat.dvd_of_mem_primeFactors hmem)

theorem slCard_aux (S : ℕ) : Squarefree S →
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) = (S : ℝ) ^ 3 * Rootcount.slFactor S := by
  induction S using Nat.recOnPrimePow with
  | zero =>
    intro h
    exact absurd h not_squarefree_zero
  | one =>
    intro _
    rw [card_sl_one, slFactor_one]
    norm_num
  | prime_pow_mul a p n hp hpa hn ih =>
    intro hsq
    have hn1 : n = 1 := by
      by_contra hne
      have h2 : 2 ≤ n := by omega
      have hdvd : p * p ∣ p ^ n * a := by
        refine Dvd.dvd.mul_right ?_ a
        rw [← sq]
        exact pow_dvd_pow p h2
      exact hp.not_isUnit (hsq p hdvd)
    subst hn1
    rw [pow_one] at hsq ⊢
    have ha : Squarefree a := Squarefree.of_mul_right hsq
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact not_squarefree_zero ha
    have hcop : p.Coprime a := (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [card_sl_mul hcop, Nat.cast_mul, card_sl_prime_real hp, ih ha,
      slFactor_prime_mul hp ha0 hpa]
    push_cast
    ring

theorem slCard : Rootcount.SLCard := fun S hS => slCard_aux S hS

end RootcountSL

end CopiedSLCardProof

section CopiedFiniteRootsProof455

/-! unit : proof of n70 `(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)`.
Every root (u,c,v,d) lies in the box
 1 ≤ u ≤ ⌈16A⌉, 0 ≤ c ≤ ⌈16A⌉, 1 ≤ v ≤ ⌈16B⌉, 1 ≤ d ≤ ⌈16B⌉,
since u/A ≤ 16, v/B ≤ 16 (only the upper bounds of I1, I2 ⊆ [1,16] are used),
c < u, and u*d = 1 + c*v with 0 ≤ c ≤ u-1, v ≥ 1 gives 1 ≤ d ≤ v. -/

namespace RootcountCPlan

theorem finiteRoots_proof : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) := by
  intro A B hA hB S g0 I1 I2 I3 hI1 hI2
  have finiteBox :=
    (Set.finite_Icc (1 : ℤ) ⌈16 * A⌉).prod
      ((Set.finite_Icc (0 : ℤ) ⌈16 * A⌉).prod
        ((Set.finite_Icc (1 : ℤ) ⌈16 * B⌉).prod
          (Set.finite_Icc (1 : ℤ) ⌈16 * B⌉)))
  refine finiteBox.subset ?_
  rintro ⟨u, c, v, d⟩ hroot
  obtain ⟨hu, hv, hc, hcu, hdet, huI, hvI, -, -, -, -, -⟩ := hroot
  dsimp only at hu hv hc hcu hdet huI hvI
  -- real upper bounds from I1, I2 ⊆ [1,16]
  have huR : (u : ℝ) ≤ 16 * A := (div_le_iff₀ hA).mp (hI1 huI).2
  have hvR : (v : ℝ) ≤ 16 * B := (div_le_iff₀ hB).mp (hI2 hvI).2
  have huU : u ≤ ⌈16 * A⌉ := by
    have h : (u : ℝ) ≤ ((⌈16 * A⌉ : ℤ) : ℝ) := huR.trans (Int.le_ceil (16 * A))
    exact_mod_cast h
  have hvV : v ≤ ⌈16 * B⌉ := by
    have h : (v : ℝ) ≤ ((⌈16 * B⌉ : ℤ) : ℝ) := hvR.trans (Int.le_ceil (16 * B))
    exact_mod_cast h
  -- integer bounds on d from the determinant u*d - c*v = 1
  have hdet' : u * d = 1 + c * v := by linarith
  have hcv : 0 ≤ c * v := mul_nonneg hc (by omega)
  have hd1 : 1 ≤ d := by
    by_contra hnot
    have hd0 : d ≤ 0 := by omega
    have : u * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hd0
    linarith
  have hcv' : c * v ≤ (u - 1) * v := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hdv : d ≤ v := by
    by_contra hnot
    have hvd : v + 1 ≤ d := by omega
    have : u * (v + 1) ≤ u * d := mul_le_mul_of_nonneg_left hvd (by omega)
    nlinarith
  exact ⟨⟨hu, huU⟩, ⟨⟨hc, hcu.le.trans huU⟩, ⟨⟨hv, hvV⟩, ⟨hd1, hdv.trans hvV⟩⟩⟩⟩

end RootcountCPlan

end CopiedFiniteRootsProof455

section CopiedSwapCompletion456
namespace RootcountCPlan
lemma swapTuple_twice (q : Quad) : swapTuple (swapTuple q) = q := by
  rcases q with ⟨u,c,v,d⟩
  simp [swapTuple]

lemma root_forget_to_one {A B : ℝ} {S : ℕ} {g : SL S}
    {I1 I2 I3 : Set ℝ} {q : Quad}
    (h : q ∈ RootSet A B S g I1 I2 I3) :
    q ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
  rcases h with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,h00,h01,h10,h11⟩
  exact ⟨hu,hv,hc,hcu,hdet,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

theorem swapCompletionProof : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) := by
  intro q hq
  rcases q with ⟨u,c,v,d⟩
  rcases hq with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,h00,h01,h10,h11⟩
  dsimp only [Prod.fst,Prod.snd] at *
  have hu0 : (0 : ℤ) < u := by omega
  have hv0 : (0 : ℤ) < v := by omega
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d ≤ 0 := by omega
    have hp : u*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hd0
    have hcv : 0 ≤ c*v := mul_nonneg hc (le_of_lt hv0)
    nlinarith
  have hp : 1 ≤ (u-c)*v := by
    have hx : 0 ≤ (u-c-1)*v := mul_nonneg (by omega) (le_of_lt hv0)
    nlinarith
  have hdv : d ≤ v := by
    by_contra h
    have hneg : v-d < 0 := by omega
    have hm : u*(v-d) < 0 := mul_neg_of_pos_of_neg hu0 hneg
    nlinarith
  have hswap : swapTuple (u,c,v,d) ∈
      RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
    change (v,v-d,u,u-c) ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ
    dsimp only [RootSet,Set.mem_setOf_eq,Prod.fst,Prod.snd]
    refine ⟨hv,hu,by change 0 ≤ v-d; omega,by change v-d < v; omega,?_,Set.mem_univ _,Set.mem_univ _,
      Set.mem_univ _,Subsingleton.elim _ _,Subsingleton.elim _ _,
      Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    nlinarith
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu0)
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  have hdetR : (u : ℝ)*(d : ℝ)-(c : ℝ)*(v : ℝ) = 1 := by
    exact_mod_cast hdet
  have hr : (((v-d : ℤ) : ℝ)/(v : ℝ)) =
      1-(c : ℝ)/(u : ℝ)-1/((u : ℝ)*(v : ℝ)) := by
    push_cast
    field_simp [huR,hvR]
    nlinarith [hdetR]
  exact ⟨hswap,swapTuple_twice _,hd,hdv,hr⟩


end RootcountCPlan

end CopiedSwapCompletion456

section CopiedSwapResidue456
namespace RootcountCPlan
def swapSL (S : ℕ) (g : SL S) : SL S :=
  ⟨!![g 1 0,g 1 0-g 1 1; g 0 0,g 0 0-g 0 1], by
    have h := g.2
    rw [Matrix.det_fin_two] at h ⊢
    change g 1 0*(g 0 0-g 0 1)-(g 1 0-g 1 1)*g 0 0 = 1
    calc
      _ = g 0 0*g 1 1-g 0 1*g 1 0 := by ring
      _ = 1 := h⟩

lemma swapSL_twice (S : ℕ) (g : SL S) : swapSL S (swapSL S g) = g := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapSL] <;> ring

theorem swapResidueProof : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) := by
  intro S
  let e : SL S ≃ SL S :=
    { toFun := swapSL S
      invFun := swapSL S
      left_inv := swapSL_twice S
      right_inv := swapSL_twice S }
  refine ⟨e,?_,?_⟩
  · intro g
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro g
    exact swapSL_twice S g


end RootcountCPlan

end CopiedSwapResidue456

section CopiedSwapInterval456
namespace RootcountCPlan
theorem swapIntervalFactsProof : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) := by
  intro a b δ hδ J hJ
  rcases hJ with ⟨ha,hab,hb,hlo,hhi,hunit⟩
  have hi0 : 0 ≤ innerLeft a b δ := by dsimp [innerLeft]; linarith
  have hilr : innerLeft a b δ ≤ innerRight a b δ := le_max_left _ _
  have hir1 : innerRight a b δ ≤ 1 := by
    change max (1-b) (1-a-δ) ≤ 1
    exact max_le (by linarith) (by linarith)
  have ho0 : 0 ≤ outerLeft a b δ := le_max_left _ _
  have holr : outerLeft a b δ ≤ outerRight a b δ := by
    change max 0 (1-b-δ) ≤ 1-a
    exact max_le (by linarith) (by linarith)
  have hor1 : outerRight a b δ ≤ 1 := by dsimp [outerRight]; linarith
  have hi : Interval (innerLeft a b δ) (innerRight a b δ) (inner a b δ) := by
    refine ⟨hi0,hilr,hir1,?_,?_,?_⟩
    · exact Set.Subset.rfl
    · intro x hx
      exact ⟨hx.1.le,hx.2.le⟩
    · intro x hx
      exact ⟨le_trans hi0 hx.1.le,lt_of_lt_of_le hx.2 hir1⟩
  have ho : Interval (outerLeft a b δ) (outerRight a b δ) (outer a b δ) := by
    refine ⟨ho0,holr,hor1,?_,?_,?_⟩
    · intro x hx
      exact ⟨⟨hx.1.le,hx.2.le⟩,
        ⟨le_trans ho0 hx.1.le,lt_of_lt_of_le hx.2 hor1⟩⟩
    · intro x hx
      exact hx.1
    · intro x hx
      exact hx.2
  refine ⟨hi,ho,?_,?_⟩
  · dsimp [innerRight,innerLeft]
    by_cases h : b-a ≤ δ
    · have he : 1-a-δ ≤ 1-b := by linarith
      rw [max_eq_left he,sub_self,zero_sub,abs_neg,abs_of_nonneg (by linarith : 0 ≤ b-a)]
      exact h
    · have he : 1-b ≤ 1-a-δ := by linarith
      rw [max_eq_right he]
      have heq : 1-a-δ-(1-b)-(b-a) = -δ := by ring
      simpa only [heq,abs_neg,abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
  · dsimp [outerRight,outerLeft]
    by_cases h : δ ≤ 1-b
    · have he : 0 ≤ 1-b-δ := by linarith
      rw [max_eq_right he]
      have heq : 1-a-(1-b-δ)-(b-a) = δ := by ring
      simpa only [heq,abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
    · have he : 1-b-δ ≤ 0 := by linarith
      rw [max_eq_left he]
      have heq : 1-a-0-(b-a) = 1-b := by ring
      rw [heq,abs_of_nonneg (by linarith : 0 ≤ 1-b)]
      linarith


end RootcountCPlan

end CopiedSwapInterval456

section CopiedSwapSandwich456

namespace RootcountSwap456
open RootcountCPlan

lemma forget {A B : ℝ} {S : ℕ} {g : SL S} {I1 I2 I3 : Set ℝ} {q : Quad}
    (h : q ∈ RootSet A B S g I1 I2 I3) :
    q ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
  rcases h with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  exact ⟨hu,hv,hc,hcu,hdet,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

lemma reverse_class {S : ℕ} {g0 g1 : SL S} (h : SwappedClass g0 g1) :
    SwappedClass g1 g0 := by
  rcases h with ⟨h00,h01,h10,h11⟩
  dsimp [SwappedClass]
  refine ⟨h10.symm,?_,h00.symm,?_⟩
  · rw [h10,h11]; ring
  · rw [h00,h01]; ring

lemma transport (h77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) {A B : ℝ} {S : ℕ} {g0 g1 : SL S}
    {I1 I2 I3 : Set ℝ} {q : Quad}
    (hg : SwappedClass g0 g1) (hq : q ∈ RootSet A B S g0 I1 I2 I3) :
    swapTuple q ∈ RootSet B A S g1 I2 I1 Set.univ := by
  have ht := (h77 q (forget hq)).1
  rcases q with ⟨u,c,v,d⟩
  rcases ht with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  rcases hq with ⟨_,_,_,_,_,huI,hvI,_,h00,h01,h10,h11⟩
  rcases hg with ⟨g00,g01,g10,g11⟩
  dsimp only [Prod.fst,Prod.snd] at h00 h01 h10 h11 huI hvI
  refine ⟨hu,hv,hc,hcu,hdet,hvI,huI,Set.mem_univ _,?_,?_,?_,?_⟩
  · exact h10.trans g00.symm
  · change ((v-d : ℤ) : ZMod S) = g1 0 1
    rw [Int.cast_sub,h10,h11,g01]
  · exact h00.trans g10.symm
  · change ((u-c : ℤ) : ZMod S) = g1 1 1
    rw [Int.cast_sub,h00,h01,g11]

lemma reciprocal {A B U V : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hU : A ≤ U) (hV : B ≤ V) :
    0 < 1/(U*V) ∧ 1/(U*V) ≤ 1/(A*B) := by
  have hU0 := lt_of_lt_of_le hA hU
  have hV0 := lt_of_lt_of_le hB hV
  have hp : A*B ≤ U*V := mul_le_mul hU hV hB.le hU0.le
  refine ⟨div_pos zero_lt_one (mul_pos hU0 hV0),?_⟩
  apply (div_le_div_iff₀ (mul_pos hU0 hV0) (mul_pos hA hB)).2
  simpa using hp

theorem swapSandwich (h77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) := by
  intro D g1 hg
  have hA : 0 < D.A := by linarith [D.hA]
  have hB : 0 < D.B := by linarith [D.hB]
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    have ht := transport h77 (reverse_class hg) hq
    have hr := (h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu : D.B ≤ (u : ℝ) := by
      have hh : 1 ≤ (u : ℝ)/D.B := le_trans D.ha2 (D.hI2.2 huI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hv : D.A ≤ (v : ℝ) := by
      have hh : 1 ≤ (v : ℝ)/D.A := le_trans D.ha1 (D.hI1.2 hvI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hc := reciprocal hB hA hu hv
    rw [mul_comm D.B D.A] at hc
    have hlo : 1-D.b3 < (c : ℝ)/(u : ℝ) := hcI.1
    have hhi : (c : ℝ)/(u : ℝ) < 1-D.a3-1/(D.A*D.B) := by
      have hh := hcI.2
      change (c : ℝ)/(u : ℝ) < max (1-D.b3) (1-D.a3-1/(D.A*D.B)) at hh
      rcases lt_max_iff.mp hh with h | h
      · linarith
      · exact h
    have hratio : ((v-d : ℤ) : ℝ)/(v : ℝ) ∈ D.I3 := by
      apply D.hI3.1
      change D.a3 < ((v-d : ℤ) : ℝ)/(v : ℝ) ∧
        ((v-d : ℤ) : ℝ)/(v : ℝ) < D.b3
      dsimp only [Prod.fst,Prod.snd] at hr
      constructor <;> linarith [hc.1,hc.2]
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩
  · rintro _ ⟨q,hq,rfl⟩
    have ht := transport h77 hg hq
    have hr := (h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu : D.A ≤ (u : ℝ) := by
      have hh : 1 ≤ (u : ℝ)/D.A := le_trans D.ha1 (D.hI1.2 huI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hv : D.B ≤ (v : ℝ) := by
      have hh : 1 ≤ (v : ℝ)/D.B := le_trans D.ha2 (D.hI2.2 hvI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hc := reciprocal hA hB hu hv
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    change (0 : ℤ) ≤ v-d at c0
    change v-d < v at e
    have hv0 : (0 : ℝ) < v := lt_of_lt_of_le hB hv
    have hy0 : 0 ≤ ((v-d : ℤ) : ℝ)/(v : ℝ) := by
      apply div_nonneg _ hv0.le
      exact_mod_cast c0
    have hy1 : ((v-d : ℤ) : ℝ)/(v : ℝ) < 1 := by
      apply (div_lt_iff₀ hv0).2
      simpa using (show ((v-d : ℤ) : ℝ) < (v : ℝ) by exact_mod_cast e)
    have hratio : ((v-d : ℤ) : ℝ)/(v : ℝ) ∈ outer D.a3 D.b3 (1/(D.A*D.B)) := by
      have hx := D.hI3.2 hcI
      dsimp only [Prod.fst,Prod.snd] at hr
      refine ⟨⟨max_le hy0 ?_,?_⟩,hy0,hy1⟩
      · linarith [hx.2,hc.2]
      · change ((v-d : ℤ) : ℝ)/(v : ℝ) ≤ 1-D.a3
        linarith [hx.1,hc.1]
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩

end RootcountSwap456

end CopiedSwapSandwich456

section CopiedFiberDecompositionProof454

/-! unit : proof of n73 `(∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))`, assuming n70's
frozen `(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)` (gate: `--uses n70`).
The map q = (u,c,v,d) ↦ ⟨u.toNat, (c,v,d)⟩ is an equivalence
 roots D ≃ Σ n : uRange D, fiber D.B n D.S D.g0 D.I2 D.I3.
* Forward: u ≥ 1, so (u.toNat : ℤ) = u. u/A ∈ I1 ⊆ Icc a1 b1 with b1 ≤ 16 gives u ≤ 16A,
 hence u.toNat ≤ ⌊16A⌋₊; the residue and the I1 condition transfer through
 Int.cast_natCast. In the fibre the I1 condition is (u:ℝ)/1 ∈ univ (vacuous); every other
 condition of RootSet is literally the same.
* Backward: n ∈ uRange D supplies 1 ≤ n and (n:ℝ)/A ∈ I1; the fibre supplies the rest.
* roots D is finite by (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) (A, B > 0, I1, I2 ⊆ Icc 1 16), so the sigma type is
 finite and so is every fibre (Sigma.mk is injective). Nat.card_sigma and
 Finset.sum_coe_sort give the sum. -/

namespace RootcountCPlan

open scoped BigOperators

theorem mem_uRange_iff' (D : Data) (u : ℕ) : u ∈ uRange D ↔
    (1 ≤ u ∧ u ≤ ⌊16 * D.A⌋₊) ∧ ((u : ZMod D.S) = D.g0 0 0 ∧ (u : ℝ) / D.A ∈ D.I1) := by
  classical
  unfold uRange
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem root_fwd (D : Data) {q : Quad} (hq : q ∈ roots D) :
    q.1.toNat ∈ uRange D ∧
      (q.2.1, q.2.2.1, q.2.2.2) ∈ fiber D.B q.1.toNat D.S D.g0 D.I2 D.I3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hq
  have hn : ((q.1.toNat : ℕ) : ℤ) = q.1 := Int.toNat_of_nonneg (by omega)
  have hnR : ((q.1.toNat : ℕ) : ℝ) = (q.1 : ℝ) := by
    rw [← Int.cast_natCast, hn]
  have hnZ : ((q.1.toNat : ℕ) : ZMod D.S) = (q.1 : ZMod D.S) := by
    rw [← Int.cast_natCast, hn]
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  refine ⟨?_, ?_⟩
  · rw [mem_uRange_iff']
    refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
    · apply Nat.le_floor
      rw [hnR]
      have h16 := (D.hI1.2 h6).2
      rw [div_le_iff₀ hA] at h16
      have hb16 : D.b1 * D.A ≤ 16 * D.A := mul_le_mul_of_nonneg_right D.hb1 hA.le
      linarith
    · rw [hnZ]; exact h9
    · rw [hnR]; exact h6
  · show (((q.1.toNat : ℕ) : ℤ), q.2.1, q.2.2.1, q.2.2.2) ∈
      RootSet 1 D.B D.S D.g0 Set.univ D.I2 D.I3
    rw [hn]
    exact ⟨h1, h2, h3, h4, h5, Set.mem_univ _, h7, h8, h9, h10, h11, h12⟩

theorem root_bwd (D : Data) {u : ℕ} {r : ℤ × ℤ × ℤ} (hu : u ∈ uRange D)
    (hr : r ∈ fiber D.B u D.S D.g0 D.I2 D.I3) :
    ((u : ℤ), r.1, r.2.1, r.2.2) ∈ roots D := by
  rw [mem_uRange_iff'] at hu
  obtain ⟨-, -, hI1u⟩ := hu
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12⟩ := hr
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12⟩
  show (((u : ℕ) : ℤ) : ℝ) / D.A ∈ D.I1
  rw [Int.cast_natCast]
  exact hI1u

theorem fiberDecomposition_proof (h70 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) := by
  intro D
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  have hB : (0 : ℝ) < D.B := by linarith [D.hB]
  have hI1 : D.I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans D.ha1 (D.hI1.2 hx).1, le_trans (D.hI1.2 hx).2 D.hb1⟩
  have hI2 : D.I2 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans D.ha2 (D.hI2.2 hx).1, le_trans (D.hI2.2 hx).2 D.hb2⟩
  have hfin : (roots D).Finite := h70 D.A D.B hA hB D.S D.g0 D.I1 D.I2 D.I3 hI1 hI2
  let e : ↥(roots D) ≃ Σ n : ↥(uRange D), ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3) :=
    { toFun := fun q => ⟨⟨q.1.1.toNat, (root_fwd D q.2).1⟩,
                         ⟨(q.1.2.1, q.1.2.2.1, q.1.2.2.2), (root_fwd D q.2).2⟩⟩
      invFun := fun p => ⟨((p.1.1 : ℤ), p.2.1.1, p.2.1.2.1, p.2.1.2.2), root_bwd D p.1.2 p.2.2⟩
      left_inv := by
        rintro ⟨q, hq⟩
        apply Subtype.ext
        have h0 : (0 : ℤ) ≤ q.1 := by
          obtain ⟨h1, -⟩ := hq
          omega
        show (((q.1.toNat : ℕ) : ℤ), q.2.1, q.2.2.1, q.2.2.2) = q
        rw [Int.toNat_of_nonneg h0]
      right_inv := by
        rintro ⟨⟨n, hn⟩, ⟨r, hr⟩⟩
        apply Sigma.subtype_ext
        · apply Subtype.ext
          show ((n : ℤ)).toNat = n
          exact Int.toNat_natCast n
        · rfl }
  have : Finite ↥(roots D) := hfin.to_subtype
  have : Finite (Σ n : ↥(uRange D), ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3)) :=
    Finite.of_equiv _ e
  have : ∀ n : ↥(uRange D), Finite ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3) := fun n =>
    Finite.of_injective _
      (@sigma_mk_injective _ (fun m : ↥(uRange D) => ↥(fiber D.B (m : ℕ) D.S D.g0 D.I2 D.I3)) n)
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort (uRange D) (fun u => Nat.card ↥(fiber D.B u D.S D.g0 D.I2 D.I3))

end RootcountCPlan

end CopiedFiberDecompositionProof454

section CopiedRuBridgeProof

namespace RootcountCPlan

theorem ruBridge_proof : RuBridge := by
  intro u S c0 v0 d0
  ext q
  simp only [ruPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_Ico, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    simp only [Rootcount.Ru, Set.mem_ofPred_eq, Nat.cast_mul] at h'
    exact ⟨⟨⟨h'.1, h'.2.1⟩, ⟨h'.2.2.1, h'.2.2.2.1⟩⟩, h⟩

end RootcountCPlan

end CopiedRuBridgeProof

section CopiedCanonicalRuProof

namespace RootcountCPlan

theorem canonicalRu_proof (hRB : RuBridge) : CanonicalRu := by
  have hB : ∀ (u S : ℕ) (c0 v0 d0 : ℤ),
      (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) = Rootcount.Ru u S c0 v0 d0 := hRB
  intro u S hNZ hu hS c0 v0 d0
  -- reduction modulo u*S is injective on the box [0, u*S)^2, hence on ruPairs
  have hinj : Set.InjOn (fun q : ℤ × ℤ => ((q.1 : ZMod (u*S)), (q.2 : ZMod (u*S))))
      (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) := by
    intro a ha b hb hab
    rw [hB] at ha hb
    obtain ⟨ha1, ha2, ha3, ha4, -⟩ := ha
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    rw [ZMod.intCast_eq_intCast_iff'] at h1 h2
    rw [Int.emod_eq_of_lt ha1 ha2, Int.emod_eq_of_lt hb1 hb2] at h1
    rw [Int.emod_eq_of_lt ha3 ha4, Int.emod_eq_of_lt hb3 hb4] at h2
    exact Prod.ext h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hB, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  · exact Finset.card_image_of_injOn hinj
  · intro h k
    have key : ∀ x : ℤ, ZMod.stdAddChar (x : ZMod (u*S)) =
        Complex.exp (2 * Real.pi * Complex.I * x / ((u*S : ℕ) : ℂ)) := fun x => by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
    unfold ruModPairs
    rw [Finset.sum_image hinj]
    unfold ruExp
    refine Finset.sum_congr rfl (fun q _ => ?_)
    dsimp only
    have e : ((h : ZMod (u*S)) * (q.1 : ZMod (u*S)) + (k : ZMod (u*S)) * (q.2 : ZMod (u*S))) =
        ((h*q.1 + k*q.2 : ℤ) : ZMod (u*S)) := by push_cast; ring
    rw [e, key]
    congr 1
    push_cast
    ring

end RootcountCPlan

end CopiedCanonicalRuProof

section CopiedNaEquiv

/-! Second conjunct of `Rootcount.Na`: the congruence conditions defining `Ru` are equivalent to
the determinant-one integer matrix condition with `d = (1 + c*v)/u` (Int division).
Only `1 ≤ u` is used. -/

namespace Rootcount
namespace NaProof

theorem equiv_part (u S : ℕ) (hu : 1 ≤ u) (c0 v0 d0 c v : ℤ) :
    (Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1)) ↔
    ((u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧ Int.ModEq S ((1+c*v)/(u : ℤ)) d0) := by
  have hu0 : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  constructor
  · rintro ⟨hc, hv, h⟩
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
    have hd : (1 + c*v) / (u : ℤ) = d0 - (S : ℤ) * m := by
      have h1 : 1 + c*v = (u : ℤ) * (d0 - (S : ℤ) * m) := by linear_combination -hm
      rw [h1, Int.mul_ediv_cancel_left _ hu0]
    refine ⟨?_, hc, hv, ?_⟩
    · rw [hd]; linear_combination hm
    · rw [hd]; exact Int.modEq_iff_dvd.mpr ⟨m, by ring⟩
  · rintro ⟨hdet, hc, hv, hd⟩
    refine ⟨hc, hv, ?_⟩
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hd
    exact Int.modEq_iff_dvd.mpr ⟨m, by linear_combination (u : ℤ) * hm + hdet⟩

end NaProof
end Rootcount

end CopiedNaEquiv

section CopiedNaFiber

/-! Na1: `Ru` is a finset, and projecting to the first coordinate is a bijection onto the
`c ∈ [0, uS)` with `c ≡ c0 (mod S)` and `gcd(c, u) = 1`. -/

namespace Rootcount
namespace NaProof

open Finset

/-- `Ru` as an explicit finset. -/
def RuF (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ℤ × ℤ) :=
  (Ico (0:ℤ) ((u * S : ℕ) : ℤ) ×ˢ Ico (0:ℤ) ((u * S : ℕ) : ℤ)).filter
    (fun q => Int.ModEq S q.1 c0 ∧ Int.ModEq S q.2 v0 ∧
      Int.ModEq (u * S) (q.1 * q.2) ((u : ℤ) * d0 - 1))

/-- The first coordinates. -/
def GF (u S : ℕ) (c0 : ℤ) : Finset ℤ :=
  (Ico (0:ℤ) ((u * S : ℕ) : ℤ)).filter (fun c => Int.ModEq S c c0 ∧ Int.gcd c u = 1)

theorem Ru_eq_coe (u S : ℕ) (c0 v0 d0 : ℤ) :
    Ru u S c0 v0 d0 = ↑(RuF u S c0 v0 d0) := by
  ext q
  simp only [Ru, RuF, Set.mem_ofPred_eq, coe_filter, mem_product, mem_Ico]
  tauto

/-- If `c*v ≡ u*d0 - 1 (mod uS)` then `c` is coprime to `u`. -/
theorem isCoprime_of_mem (u S : ℕ) (d0 c v : ℤ)
    (h : Int.ModEq (u * S) (c * v) ((u : ℤ) * d0 - 1)) : IsCoprime c (u : ℤ) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨-v, d0 - (S : ℤ) * m, by linear_combination hm⟩

theorem fiber_card (u S : ℕ) (hu : 1 ≤ u) (hS : 1 ≤ S) (u0 c0 v0 d0 : ℤ)
    (huu0 : Int.ModEq S (u : ℤ) u0) (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    (RuF u S c0 v0 d0).card = (GF u S c0).card := by
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  have hupos : (0:ℤ) < u := by exact_mod_cast hu
  have hN : ((u * S : ℕ) : ℤ) = (u : ℤ) * (S : ℤ) := by push_cast; ring
  apply Finset.card_nbij Prod.fst
  · -- maps into GF
    intro q hq
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, -⟩, hc, -, hm⟩ := hq
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨h1, h2⟩, hc, Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_mem u S d0 _ _ hm)⟩
  · -- injective on RuF
    intro q hq q' hq' hqq
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨⟨-, ⟨hv1, hv2⟩⟩, -, hv, hm⟩ := hq
    obtain ⟨⟨-, ⟨hv1', hv2'⟩⟩, -, hv', hm'⟩ := hq'
    have hcop := isCoprime_of_mem u S d0 _ _ hm
    rw [← hqq] at hm'
    -- v - v' = S * t
    obtain ⟨t, ht⟩ : (S : ℤ) ∣ q.2 - q'.2 := by
      have := (Int.ModEq.trans hv hv'.symm)
      have := Int.modEq_iff_dvd.mp this.symm
      exact this
    -- u * S ∣ c * (v - v') = S * (c * t)
    have h2 : (u : ℤ) * S ∣ (S : ℤ) * (q.1 * t) := by
      have := Int.modEq_iff_dvd.mp (Int.ModEq.trans hm' hm.symm)
      have e : q.1 * q.2 - q.1 * q'.2 = (S : ℤ) * (q.1 * t) := by
        linear_combination q.1 * ht
      rw [← e]; exact this
    have h3 : (u : ℤ) ∣ q.1 * t := by
      rw [mul_comm (u : ℤ) (S : ℤ)] at h2
      exact (mul_dvd_mul_iff_left hSpos.ne').mp h2
    obtain ⟨s, hs⟩ := hcop.symm.dvd_of_dvd_mul_left h3
    have hmod : Int.ModEq ((u * S : ℕ) : ℤ) q.2 q'.2 := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-s, by rw [hN]; linear_combination -ht - (S : ℤ) * hs⟩
    unfold Int.ModEq at hmod
    rw [Int.emod_eq_of_lt hv1 hv2, Int.emod_eq_of_lt hv1' hv2'] at hmod
    exact Prod.ext hqq hmod
  · -- surjective onto GF
    intro c hc
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1, hc2⟩, hcc, hg⟩ := hc
    obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    set b : ℤ := v0 % (S : ℤ) with hb
    have hb0 : 0 ≤ b := Int.emod_nonneg _ hSpos.ne'
    have hbS : b < S := Int.emod_lt_of_pos _ hSpos
    have hb' : b = v0 - (S : ℤ) * (v0 / (S : ℤ)) := Int.emod_def _ _
    -- c*b - u*d0 + 1 = S * r
    obtain ⟨x1, h1⟩ := Int.modEq_iff_dvd.mp hcc
    obtain ⟨x3, h3⟩ := Int.modEq_iff_dvd.mp huu0
    obtain ⟨x4, h4⟩ := Int.modEq_iff_dvd.mp hdet
    set r : ℤ := x4 - c0 * (v0 / (S : ℤ)) - x1 * v0 + (S : ℤ) * x1 * (v0 / (S : ℤ)) + x3 * d0
      with hr_def
    have hr : c * b - (u : ℤ) * d0 + 1 = (S : ℤ) * r := by
      rw [hr_def]
      linear_combination (-b) * h1 + (c0 - (S : ℤ) * x1) * hb' + d0 * h3 + h4
    set t : ℤ := (-r * α) % (u : ℤ) with ht_def
    have ht0 : 0 ≤ t := Int.emod_nonneg _ hupos.ne'
    have htu : t < u := Int.emod_lt_of_pos _ hupos
    have ht : t = -r * α - (u : ℤ) * ((-r * α) / (u : ℤ)) := Int.emod_def _ _
    refine ⟨(c, b + (S : ℤ) * t), ?_, rfl⟩
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨⟨hc1, hc2⟩, ⟨by positivity, ?_⟩⟩, hcc, ?_, ?_⟩
    · rw [hN]
      have : (S : ℤ) * t ≤ (S : ℤ) * ((u : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hSpos.le
      nlinarith
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨(v0 / (S : ℤ)) - t, by rw [hb']; ring⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c * ((-r * α) / (u : ℤ)) - r * β, ?_⟩
      linear_combination (-1 : ℤ) * hr - (S : ℤ) * c * ht + (S : ℤ) * r * hαβ

end NaProof
end Rootcount

end CopiedNaFiber

section CopiedNaParam

/-! The `c ∈ [0, uS)` with `c ≡ c0 (mod S)` are `c = a + S*j`, `0 ≤ j < u`, with
`a = c0 mod S` (as a natural number). -/

namespace Rootcount
namespace NaProof

open Finset

theorem param_card (u S : ℕ) (hS : 1 ≤ S) (c0 : ℤ) :
    (GF u S c0).card =
      ((range u).filter (fun j => Nat.Coprime ((c0 % (S : ℤ)).toNat + S * j) u)).card := by
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  set a : ℕ := (c0 % (S : ℤ)).toNat with ha_def
  have ha : (a : ℤ) = c0 % (S : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have haS : a < S := by
    have := Int.emod_lt_of_pos c0 hSpos
    omega
  symm
  apply Finset.card_nbij (fun j : ℕ => ((a + S * j : ℕ) : ℤ))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨hju, hcop⟩ := hj
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
    · have : a + S * j < u * S := by
        have : S * (j + 1) ≤ S * u := Nat.mul_le_mul_left S hju
        nlinarith
      exact_mod_cast this
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c0 / (S : ℤ) - j, ?_⟩
      push_cast
      rw [ha, Int.emod_def]
      ring
    · rw [Int.gcd_natCast_natCast]
      exact hcop
  · intro j _ j' _ hjj
    simp only at hjj
    have : a + S * j = a + S * j' := by exact_mod_cast hjj
    have : S * j = S * j' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · intro c hc
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1, hc2⟩, hcc, hg⟩ := hc
    have hq0 : 0 ≤ c / (S : ℤ) := Int.ediv_nonneg hc1 hSpos.le
    have hcS : c % (S : ℤ) = c0 % (S : ℤ) := hcc
    have hdecomp : c = (S : ℤ) * (c / (S : ℤ)) + c % (S : ℤ) := (Int.mul_ediv_add_emod c _).symm
    have hcj : ((a + S * (c / (S : ℤ)).toNat : ℕ) : ℤ) = c := by
      push_cast
      rw [Int.toNat_of_nonneg hq0, ha, ← hcS]
      linarith
    refine ⟨(c / (S : ℤ)).toNat, ?_, hcj⟩
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [Int.toNat_lt hq0]
      rw [Int.ediv_lt_iff_lt_mul hSpos]
      have : ((u * S : ℕ) : ℤ) = (u : ℤ) * (S : ℤ) := by push_cast; ring
      linarith
    · rw [← hcj, Int.gcd_natCast_natCast] at hg
      exact hg

end NaProof
end Rootcount

end CopiedNaParam

section CopiedNaCount

/-! Na2: `#{j < u : gcd(a + S*j, u) = 1} = u * primeWeight u S` when no prime dividing both
`S` and `u` divides `a`. No CRT and no Möbius: with `w` the product of the primes of `u`
not dividing `S`, coprimality to `u` is coprimality to `w`; multiplying by `S⁻¹ mod w`
turns the condition into `gcd(e + j, w) = 1`; and `u/w` blocks of length `w` each contain
`φ(w)` such `j`. Euler's product for `φ(w)` gives `u * primeWeight u S`. -/

namespace Rootcount
namespace NaProof

open Finset

/-- The product of the primes of `u` that do not divide `S`. -/
def wOf (u S : ℕ) : ℕ := ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), p

theorem wOf_dvd (u S : ℕ) : wOf u S ∣ u :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd u)

theorem wOf_primeFactors (u S : ℕ) :
    (wOf u S).primeFactors = u.primeFactors.filter (fun p => ¬p ∣ S) :=
  Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1)

theorem wOf_coprime (u S : ℕ) : Nat.Coprime (wOf u S) S :=
  Nat.Coprime.prod_left (fun p hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.mem_primeFactors.mp hp1).1).mpr hp2)

theorem wOf_pos (u S : ℕ) : 0 < wOf u S :=
  Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos)

/-- Coprimality to `u` is coprimality to `w`, when no prime of `gcd(u, S)` divides `a`. -/
theorem coprime_u_iff_w (u S a : ℕ) (hu : 1 ≤ u)
    (hA : ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ a) (j : ℕ) :
    Nat.Coprime (a + S * j) u ↔ Nat.Coprime (a + S * j) (wOf u S) := by
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_right (wOf_dvd u S) h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpc hpu
    by_cases hpS : p ∣ S
    · exact hA p hp hpS hpu ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpS j)).mp hpc)
    · have hmem : p ∈ u.primeFactors.filter (fun p => ¬p ∣ S) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩, hpS⟩
      have hpw : p ∣ wOf u S := Finset.dvd_prod_of_mem (fun p => p) hmem
      have h1 : p ∣ Nat.gcd (a + S * j) (wOf u S) := Nat.dvd_gcd hpc hpw
      rw [Nat.Coprime.gcd_eq_one h] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- Multiplying by an inverse of `S` modulo `w` turns `a + S*j` into a shift `e + j`. -/
theorem coprime_shift (S w a : ℕ) (hw : 0 < w) (hcop : Nat.Coprime S w) :
    ∃ e : ℕ, ∀ j : ℕ, Nat.Coprime (a + S * j) w ↔ Nat.Coprime (e + j) w := by
  obtain ⟨T, -, hT⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop hw.ne'
  refine ⟨T * a, fun j => ?_⟩
  have h1 : S * T ≡ 1 [MOD w] := hT
  have h2 : S * T * a + S * j ≡ 1 * a + S * j [MOD w] := (h1.mul_right a).add_right (S * j)
  have e1 : S * T * a + S * j = S * (T * a + j) := by ring
  have e2 : 1 * a + S * j = a + S * j := by ring
  rw [e1, e2] at h2
  have hg : Nat.gcd (S * (T * a + j)) w = Nat.gcd (a + S * j) w := h2.gcd_eq
  constructor
  · intro h
    have h' : Nat.Coprime (S * (T * a + j)) w := by
      unfold Nat.Coprime; rw [hg]; exact h
    exact (Nat.coprime_mul_iff_left.mp h').2
  · intro h
    have h' : Nat.Coprime (S * (T * a + j)) w := Nat.coprime_mul_iff_left.mpr ⟨hcop, h⟩
    unfold Nat.Coprime at h' ⊢
    rw [← hg]; exact h'

theorem shift_card (w e u : ℕ) :
    ((range u).filter (fun j => Nat.Coprime (e + j) w)).card =
      ((Ico e (e + u)).filter (fun x => w.Coprime x)).card := by
  apply Finset.card_nbij (fun j => e + j)
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, by omega⟩, Nat.coprime_comm.mp hj.2⟩
  · intro j _ j' _ h
    simp only at h
    omega
  · intro x hx
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx
    refine ⟨x - e, ?_, by simp only; omega⟩
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    have : e + (x - e) = x := by omega
    rw [this]
    exact Nat.coprime_comm.mp hx.2

theorem block_card (w e : ℕ) : ∀ k : ℕ,
    ((Ico e (e + w * k)).filter (fun x => w.Coprime x)).card = k * Nat.totient w := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Ico e (e + w * (k + 1)) =
        Ico e (e + w * k) ∪ Ico (e + w * k) (e + w * k + w) := by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      congr 1
      ring
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

theorem count_w (u w e : ℕ) (hwu : w ∣ u) :
    ((range u).filter (fun j => Nat.Coprime (e + j) w)).card = (u / w) * Nat.totient w := by
  obtain ⟨k, rfl⟩ := hwu
  rw [shift_card w e (w * k)]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · rw [Nat.mul_div_cancel_left k hw]
    exact block_card w e k

theorem coprime_count (u S a : ℕ) (hu : 1 ≤ u)
    (hA : ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ a) :
    (((range u).filter (fun j => Nat.Coprime (a + S * j) u)).card : ℝ) =
      (u : ℝ) * primeWeight u S := by
  have hwpos : 0 < wOf u S := wOf_pos u S
  have hwu : wOf u S ∣ u := wOf_dvd u S
  obtain ⟨e, he⟩ := coprime_shift S (wOf u S) a hwpos (wOf_coprime u S).symm
  have h1 : ((range u).filter (fun j => Nat.Coprime (a + S * j) u)) =
      ((range u).filter (fun j => Nat.Coprime (e + j) (wOf u S))) := by
    apply Finset.filter_congr
    intro j _
    rw [coprime_u_iff_w u S a hu hA j, he j]
  rw [h1, count_w u (wOf u S) e hwu]
  have h3 : (Nat.totient (wOf u S) : ℝ) =
      (wOf u S : ℝ) * ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors (wOf u S))
    rw [wOf_primeFactors] at h
    push_cast at h
    exact h
  have hw0 : (wOf u S : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
  rw [Nat.cast_mul, Nat.cast_div hwu hw0, h3, ← mul_assoc, div_mul_cancel₀ _ hw0]
  unfold primeWeight
  simp only [one_div]

end NaProof
end Rootcount

end CopiedNaCount

section CopiedNaMain

/-! `Rootcount.Na` (node n18), from the equivalence (NaEquiv), the fiber bijection (NaFiber),
the parametrization (NaParam) and the coprime count (NaCount). -/

namespace Rootcount
namespace NaProof

/-- A prime dividing both `S` and `u` does not divide `c0`, by the determinant hypothesis. -/
theorem not_dvd_c0 (S u : ℕ) (u0 c0 v0 d0 : ℤ) (huu0 : Int.ModEq S (u : ℤ) u0)
    (hdet : Int.ModEq S (u0*d0-c0*v0) 1) (p : ℕ) (hp : p.Prime) (hpS : p ∣ S)
    (hpu : p ∣ u) : ¬ (p : ℤ) ∣ c0 := by
  intro hpc
  have hpS' : (p : ℤ) ∣ (S : ℤ) := Int.natCast_dvd_natCast.mpr hpS
  have hpu' : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
  have h1 : (p : ℤ) ∣ u0 - u := hpS'.trans (Int.modEq_iff_dvd.mp huu0)
  have h2 : (p : ℤ) ∣ u0 := by have := dvd_add h1 hpu'; simpa using this
  have h3 : (p : ℤ) ∣ 1 - (u0*d0 - c0*v0) := hpS'.trans (Int.modEq_iff_dvd.mp hdet)
  have h4 : (p : ℤ) ∣ u0*d0 - c0*v0 :=
    dvd_sub (dvd_mul_of_dvd_left h2 d0) (dvd_mul_of_dvd_left hpc v0)
  have h5 : (p : ℤ) ∣ 1 := by have := dvd_add h3 h4; simpa using this
  have h6 : p ∣ 1 := by exact_mod_cast h5
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)

theorem hA_of (S u : ℕ) (hS : 1 ≤ S) (u0 c0 v0 d0 : ℤ) (huu0 : Int.ModEq S (u : ℤ) u0)
    (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ (c0 % (S : ℤ)).toNat := by
  intro p hp hpS hpu hpa
  apply not_dvd_c0 S u u0 c0 v0 d0 huu0 hdet p hp hpS hpu
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  have ha : (((c0 % (S : ℤ)).toNat : ℕ) : ℤ) = c0 % (S : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have h1 : (p : ℤ) ∣ c0 % (S : ℤ) := by rw [← ha]; exact Int.natCast_dvd_natCast.mpr hpa
  have h2 : (p : ℤ) ∣ (S : ℤ) * (c0 / (S : ℤ)) :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpS) _
  have := dvd_add h2 h1
  rwa [Int.mul_ediv_add_emod] at this

theorem count_part (u S : ℕ) (hu : 1 ≤ u) (hSq : Squarefree S) (u0 c0 v0 d0 : ℤ)
    (huu0 : Int.ModEq S (u : ℤ) u0) (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0) : ℝ) = (u : ℝ) * primeWeight u S := by
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hSq.ne_zero
  rw [Ru_eq_coe]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
    fiber_card u S hu hS u0 c0 v0 d0 huu0 hdet, param_card u S hS c0]
  exact coprime_count u S _ hu (hA_of S u hS u0 c0 v0 d0 huu0 hdet)

theorem na : Na :=
  ⟨fun u S hu hSq u0 c0 v0 d0 huu0 hdet => count_part u S hu hSq u0 c0 v0 d0 huu0 hdet,
   fun u S hu _ c0 v0 d0 c v => equiv_part u S hu c0 v0 d0 c v⟩

end NaProof
end Rootcount

end CopiedNaMain

section CopiedTauCompareProof446

namespace RootcountCPlan

theorem tauCompare_proof : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2) := by
  intro m
  by_cases hm : m = 0
  · subst m
    simp [tau3]
  unfold tau3
  calc
    (∑ d ∈ m.divisors, (m / d).divisors.card) ≤ ∑ _d ∈ m.divisors, m.divisors.card := by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.card_le_card
        (Nat.divisors_subset_of_dvd hm (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
    _ = m.divisors.card ^ 2 := by simp [pow_two]

end RootcountCPlan

end CopiedTauCompareProof446

section CopiedOrdDivPowerProof446
/-
The factorization argument adapts Yuma Mizuno's Apache-2.0 licensed
LeanPool/MarkoffModP/BGS/NumberTheory/ExplicitDivisorBound.lean, lines 23-93
(revision b634835ce57618a1331f62c3dae458c88df868d8), as first ported in the
n32 scratch proof DivisorScratchProof.lean.
-/

namespace RootcountCPlan

theorem polynomial_bound446 (k : ℕ) (hk : 0 < k) (a : ℕ) :
    (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  let q := a / k
  have h1 : a + 1 ≤ k * (q + 1) := Nat.succ_le_of_lt (by
    simpa [q, Nat.mul_comm] using Nat.lt_mul_div_succ a hk)
  have h2 : q + 1 ≤ 2 ^ q := Nat.succ_le_of_lt q.lt_two_pow_self
  calc
    (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left h1 _
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = k ^ k * 2 ^ (q * k) := by rw [pow_mul]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self a k)

theorem ordinaryDivisorPower_proof : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m) := by
  intro k hk n hn
  let D := k ^ k
  have hD : 0 < D := pow_pos hk _
  have hfactor : ∀ p ∈ n.primeFactors,
      (n.factorization p + 1) ^ k ≤ (if p < 2 ^ k then D else 1) * p ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < 2 ^ k
    · rw [ite_eq_left hsmall]
      exact (polynomial_bound446 k hk (n.factorization p)).trans <|
        Nat.mul_le_mul_left D (Nat.pow_le_pow_left hp2 _)
    · rw [ite_eq_right hsmall, one_mul]
      have hsucc : n.factorization p + 1 ≤ 2 ^ n.factorization p :=
        Nat.succ_le_of_lt (n.factorization p).lt_two_pow_self
      calc
        (n.factorization p + 1) ^ k ≤ (2 ^ n.factorization p) ^ k := Nat.pow_le_pow_left hsucc k
        _ = (2 ^ k) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (le_of_not_gt hsmall) _
  have hsmallcard : (n.primeFactors.filter fun p => p < 2 ^ k).card ≤ 2 ^ k := by
    calc
      _ ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = 2 ^ k := Finset.card_range _
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k) ≤
        ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then D else 1) * p ^ n.factorization p) :=
      Finset.prod_le_prod hfactor
    _ = D ^ (n.primeFactors.filter fun p => p < 2 ^ k).card * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      simp [Finset.prod_ite]
    _ ≤ D ^ (2 ^ k) * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right hD hsmallcard)
    _ = (k ^ k) ^ (2 ^ k) * n := rfl

end RootcountCPlan

end CopiedOrdDivPowerProof446

section CopiedRCAssembleTauPower
namespace RootcountCAssembly
open RootcountCPlan
theorem tauPower_of (hc : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2)) (ho : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m)) : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) := by
  intro k hk m hm
  calc
    tau3 m^k ≤ (m.divisors.card^2)^k := Nat.pow_le_pow_left (hc m) k
    _ = m.divisors.card^(2*k) := by rw [pow_mul]
    _ ≤ ((2*k)^(2*k))^(2^(2*k))*m := ho (2*k) (by omega) m hm
end RootcountCAssembly

end CopiedRCAssembleTauPower

section CopiedRootcountOrthProof

open ComplexConjugate

namespace Rootcount
namespace OrthAux

variable (m : ℕ) [NeZero m]

/-- The Kloosterman sum with residue arguments (auxiliary; `Kl_val` links it to `Kl`). -/
noncomputable def KZ (a b : ZMod m) : ℂ :=
  ∑ y : (ZMod m)ˣ, ZMod.stdAddChar (a * (y : ZMod m) + b * ((y⁻¹ : (ZMod m)ˣ) : ZMod m))

theorem Kl_val (a b : ZMod m) : Kl m (a.val : ℤ) (b.val : ℤ) = KZ m a b := by
  simp only [Kl, KZ, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- One-variable orthogonality of the standard additive character. -/
theorem sum_char (X : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (a * X) = if X = 0 then (m : ℂ) else 0 := by
  rw [AddChar.sum_mulShift X (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  split_ifs <;> simp

/-- The two linear forms of a quadruple of units. -/
def Xq (q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ) : ZMod m :=
  ((q.1 : ZMod m) + (q.2.1 : ZMod m)) - ((q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m))

def Yq (q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ) : ZMod m :=
  (((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m)) -
    (((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m))

theorem norm_pow_four (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 4 = z * z * conj z * conj z := by
  have h := Complex.mul_conj' z
  calc ((‖z‖ : ℝ) : ℂ) ^ 4 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = (z * conj z) ^ 2 := by rw [h]
    _ = z * z * conj z * conj z := by ring

theorem mul4 (f g h k : (ZMod m)ˣ → ℂ) :
    (∑ y, f y) * (∑ y, g y) * (∑ y, h y) * (∑ y, k y) =
      ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        f q.1 * g q.2.1 * h q.2.2.1 * k q.2.2.2 := by
  simp only [Fintype.sum_prod_type]
  calc (∑ y, f y) * (∑ y, g y) * (∑ y, h y) * (∑ y, k y)
      = ((∑ y, f y) * (∑ y, g y)) * ((∑ y, h y) * (∑ y, k y)) := by ring
    _ = (∑ y1, ∑ y2, f y1 * g y2) * (∑ z1, ∑ z2, h z1 * k z2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    _ = ∑ y1, ∑ y2, ∑ z1, ∑ z2, f y1 * g y2 * h z1 * k z2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y1 _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y2 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z2 _ => ?_)
        ring

theorem expand4 (a b : ZMod m) :
    KZ m a b * KZ m a b * conj (KZ m a b) * conj (KZ m a b) =
      ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        ZMod.stdAddChar (a * Xq m q + b * Yq m q) := by
  have hconj : conj (KZ m a b) = ∑ z : (ZMod m)ˣ,
      ZMod.stdAddChar (-(a * (z : ZMod m) + b * ((z⁻¹ : (ZMod m)ˣ) : ZMod m))) := by
    rw [KZ, map_sum]
    simp only [AddChar.map_neg_eq_conj]
  rw [hconj, KZ, mul4]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Xq, Yq]
  ring

theorem card_eq_Tm :
    ((Finset.univ.filter (fun q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
        Xq m q = 0 ∧ Yq m q = 0)).card : ℂ) = (Tm m : ℂ) := by
  congr 1
  rw [Tm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr (fun q _ => ?_)
  simp only [Xq, Yq, sub_eq_zero]

theorem orth_complex :
    ∑ a : ZMod m, ∑ b : ZMod m, ((‖KZ m a b‖ : ℝ) : ℂ) ^ 4 = (m : ℂ) ^ 2 * (Tm m : ℂ) := by
  calc ∑ a : ZMod m, ∑ b : ZMod m, ((‖KZ m a b‖ : ℝ) : ℂ) ^ 4
      = ∑ a : ZMod m, ∑ b : ZMod m, ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) := by
        simp only [norm_pow_four, expand4]
    _ = ∑ a : ZMod m, ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ, ∑ b : ZMod m,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ, ∑ a : ZMod m, ∑ b : ZMod m,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) := Finset.sum_comm
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (∑ a : ZMod m, ZMod.stdAddChar (a * Xq m q)) *
            (∑ b : ZMod m, ZMod.stdAddChar (b * Yq m q)) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [AddChar.map_add_eq_mul]
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if Xq m q = 0 then (m : ℂ) else 0) * (if Yq m q = 0 then (m : ℂ) else 0) := by
        simp only [sum_char]
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if (Xq m q = 0 ∧ Yq m q = 0) then (m : ℂ) ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [ite_zero_mul_ite_zero, sq]
    _ = ((Finset.univ.filter (fun q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
          Xq m q = 0 ∧ Yq m q = 0)).card : ℂ) * (m : ℂ) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℂ) ^ 2 * (Tm m : ℂ) := by
        rw [card_eq_Tm, mul_comm]

end OrthAux

/-- n15: the fourth-moment orthogonality identity
`∑_{h,k mod m} ‖Kl m h k‖^4 = m^2 Tm m`. -/
theorem orthogonality_proof : Orthogonality := by
  intro m _ _
  simp only [OrthAux.Kl_val]
  apply Complex.ofReal_injective
  push_cast
  exact OrthAux.orth_complex m

end Rootcount

end CopiedRootcountOrthProof

section CopiedRootcountUnitInvProof

namespace Rootcount

/-- n16: unit invariance of the Kloosterman sum, `Kl m (h s) (k s⁻¹) = Kl m h k`. -/
theorem unitInvariance_proof : UnitInvariance := by
  intro m _ _ h k s
  unfold Kl
  have hs : ((((s : ZMod m).val : ℕ) : ℤ) : ZMod m) = (s : ZMod m) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hs' : (((((s⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod m) =
      ((s⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [Int.cast_mul, hs, hs']
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun y => ?_)
  congr 1
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv]
  ring

end Rootcount

end CopiedRootcountUnitInvProof

section CopiedTmAlgebra425
namespace Rootcount
abbrev Tquad (m : ℕ) := {q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1 : ZMod m) + (q.2.1 : ZMod m) = (q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m) ∧
    ((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) =
    ((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m)}
abbrev Ztriple (m : ℕ) := {q : ZMod m × ZMod m × ZMod m // q.1 * q.2.1 * q.2.2 = 0}

theorem elim_units425 {R : Type*} [CommRing R] (a b c d : Rˣ)
    (hs : (a : R) + b = (c : R) + d)
    (hi : (↑a⁻¹ : R) + ↑b⁻¹ = (↑c⁻¹ : R) + ↑d⁻¹) :
    ((a : R) + b) * ((c : R) - a) * ((c : R) - b) = 0 := by
  have ha : (a : R) * ↑a⁻¹ = 1 := by simp
  have hb : (b : R) * ↑b⁻¹ = 1 := by simp
  have hc : (c : R) * ↑c⁻¹ = 1 := by simp
  have hd : (d : R) * ↑d⁻¹ = 1 := by simp
  have he : ((a : R) + b) * c * d - ((c : R) + d) * a * b = 0 := by
    calc
      _ = (a : R) * b * c * d * (↑a⁻¹ + ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹) := by
        linear_combination -(b : R) * c * d * ha - (a : R) * c * d * hb +
          (a : R) * b * d * hc + (a : R) * b * c * hd
      _ = 0 := by rw [show (↑a⁻¹ : R) + ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹ = 0 by rw [hi]; ring]; ring
  linear_combination -he + ((a : R) * b - ((a : R) + b) * c) * hs

def triple425 {m : ℕ} (q : Tquad m) : Ztriple m :=
  ⟨(↑q.1.1 + ↑q.1.2.1, ↑q.1.2.2.1 - ↑q.1.1, ↑q.1.2.2.1 - ↑q.1.2.1),
    elim_units425 _ _ _ _ q.2.1 q.2.2⟩

theorem two_val425 {m : ℕ} [NeZero m] (x y : ZMod m)
    (he : 2*x = 2*y) (hq : (2*x.val)/m = (2*y.val)/m) : x = y := by
  have hm : (2*x.val)%m = (2*y.val)%m := by
    have h : ((2*x.val : ℕ) : ZMod m) = ((2*y.val : ℕ) : ZMod m) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using he
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  apply ZMod.val_injective m
  have hx := Nat.mod_add_div (2*x.val) m
  have hy := Nat.mod_add_div (2*y.val) m
  rw [hm, hq] at hx
  omega

theorem tm_le_twice425 (m : ℕ) [NeZero m] :
    Tm m ≤ 2 * Nat.card (Ztriple m) := by
  classical
  let f : Tquad m → Ztriple m × Fin 2 := fun q =>
    (triple425 q, ⟨(2*(q.1.1 : ZMod m).val)/m,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).2
        (by have := ZMod.val_lt (q.1.1 : ZMod m); omega)⟩)
  have hf : Function.Injective f := by
    intro q r h
    have ht := congrArg (fun t : Ztriple m × Fin 2 => t.1.1) h
    have hq := congrArg (fun t : Ztriple m × Fin 2 => t.2.val) h
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg (fun t => t.2.1) ht
    have h3 := congrArg (fun t => t.2.2) ht
    dsimp [f, triple425] at h1 h2 h3 hq
    have hy : (q.1.1 : ZMod m) = (r.1.1 : ZMod m) := by
      apply two_val425 _ _ _ hq
      linear_combination h1 - h2 + h3
    have hb : (q.1.2.1 : ZMod m) = (r.1.2.1 : ZMod m) := by linear_combination h1 - hy
    have hc : (q.1.2.2.1 : ZMod m) = (r.1.2.2.1 : ZMod m) := by linear_combination h2 + hy
    have hd : (q.1.2.2.2 : ZMod m) = (r.1.2.2.2 : ZMod m) := by
      linear_combination -q.2.1 + r.2.1 + hy + hb - hc
    apply Subtype.ext
    exact Prod.ext (Units.ext hy) (Prod.ext (Units.ext hb) (Prod.ext (Units.ext hc) (Units.ext hd)))
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Tm, Nat.card_prod, Nat.card_fin, Nat.mul_comm] using h
end Rootcount

end CopiedTmAlgebra425
end


-- 原模块 RCTotientRatio
section
namespace RootcountCPlan
open scoped BigOperators

def TotientRatio : Prop := ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n ∣ m →
  (n : ℝ) ≤ (Nat.totient n : ℝ)*(tau3 m : ℝ)

end RootcountCPlan
end


-- 原模块 RCPointwiseK
section
namespace RootcountCPlan
open scoped BigOperators

def PointwiseK : Prop := ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ h k : ℤ,
  ‖Kl m h k‖^4 ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(Nat.gcd (Int.gcd h k) m : ℝ)

end RootcountCPlan
end


-- 原模块 RCCRTReduction
section
namespace RootcountCPlan
open scoped BigOperators

def CRTReduction : Prop := ∀ u S : ℕ, 1 ≤ u → Squarefree S →
  ∀ [NeZero (u * Nat.gcd u S)], ∀ c0 v0 d0 : ℤ,
  Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 → ∃ γ : ℤ,
    Int.ModEq (u * Nat.gcd u S) (γ*(S / Nat.gcd u S : ℕ)) 1 ∧
    ∀ h k : ℤ, ‖ruExp u S c0 v0 d0 h k‖ ≤
      (Nat.gcd u S : ℝ)⁻¹ * ∑ j ∈ Finset.range (Nat.gcd u S),
        ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u) (γ*k*((u : ℤ)*d0-1))‖

end RootcountCPlan
end


-- 原模块 RCGcdBounds
section
namespace RootcountCPlan
open scoped BigOperators

def GcdBounds : Prop := ∀ u s : ℕ, 1 ≤ u → 1 ≤ s → ∀ γ q h k j : ℤ,
  Int.gcd γ (u*s : ℕ) = 1 → Int.gcd q (u*s : ℕ) = 1 →
  Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ≤
    if k = 0 then s*Nat.gcd h.natAbs u else Nat.gcd k.natAbs (u*s)

end RootcountCPlan
end


-- 原模块 RCFullRuBounds
section
namespace RootcountCPlan
open scoped BigOperators

def FullRuBounds : Prop := ∃ CK : ℝ, 0 ≤ CK ∧
  ∀ u S : ℕ, 1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
  Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
  (∀ h k : ℤ, k ≠ 0 → ‖ruExp u S c0 v0 d0 h k‖ ≤
    CK*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
      (Nat.gcd k.natAbs (u * Nat.gcd u S) : ℝ)^(1/4 : ℝ)) ∧
  (∀ h : ℤ, h ≠ 0 → ‖ruExp u S c0 v0 d0 h 0‖ ≤
    CK*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
      ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ))

end RootcountCPlan
end


-- 原模块 RCFourierDefs
section
namespace RootcountCPlan
open scoped BigOperators

noncomputable def cycInterval {m : ℕ} [NeZero m] (a : ZMod m) (L : ℕ) : Finset (ZMod m) := by
  classical
  exact (Finset.range L).image (fun j => a + (j : ZMod m))

noncomputable def cycIndicator {m : ℕ} [NeZero m] (s : Finset (ZMod m)) : ZMod m → ℂ :=
  fun x => if x ∈ s then 1 else 0

noncomputable def normalizedDFT {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (h : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ZMod.dft f h

noncomputable def cycExp {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (h k : ZMod m) : ℂ :=
  ∑ i, ZMod.stdAddChar (h*(p i).1 + k*(p i).2)

noncomputable def cycCount {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (s t : Finset (ZMod m)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => (p i).1 ∈ s ∧ (p i).2 ∈ t)).card

def FourierPins : Prop :=
  cycInterval (0 : ZMod 1) 0 = ∅ ∧
  cycInterval (0 : ZMod 1) 1 = {0} ∧
  cycInterval (0 : ZMod 1) 2 = {0} ∧
  normalizedDFT (cycIndicator (cycInterval (0 : ZMod 1) 0)) 0 = 0 ∧
  normalizedDFT (cycIndicator (cycInterval (0 : ZMod 1) 1)) 0 = 1 ∧
  cycInterval (0 : ZMod 2) 2 = Finset.univ ∧
  normalizedDFT (fun _ : ZMod 2 => (1 : ℂ)) 0 = 1 ∧
  normalizedDFT (fun _ : ZMod 2 => (1 : ℂ)) 1 = 0 ∧
  cycExp (fun _ : Fin 1 => ((0 : ZMod 1),0)) 0 0 = 1 ∧
  cycCount (fun _ : Fin 1 => ((0 : ZMod 2),0)) {0} {0} = 1 ∧
  cycCount (fun _ : Fin 1 => ((0 : ZMod 1),0)) ∅ {0} = 0 ∧
  (∀ h k : ℤ, 0 < max |h| |k| → max |h| |k| ≤ 0 → False) ∧
  |(1 : ℝ) - 1*(1/2)*(1/2)| = 3/4 ∧
  (1 : ℂ) ≠ (2 : ℂ)/(1 : ℂ)


end RootcountCPlan
end


-- 原模块 RCDFTBoxIdentity
section
namespace RootcountCPlan
open scoped BigOperators

def DFTBoxIdentity : Prop := ∀ (m : ℕ) [NeZero m], ∀ M : ℕ,
  ∀ p : Fin M → ZMod m × ZMod m, ∀ s t : Finset (ZMod m),
    (cycCount p s t : ℂ) = ∑ h : ZMod m, ∑ k : ZMod m,
      normalizedDFT (cycIndicator s) h * normalizedDFT (cycIndicator t) k * cycExp p h k

end RootcountCPlan
end


-- 原模块 RCIntervalDFTBound
section
namespace RootcountCPlan
open scoped BigOperators

def IntervalDFTBound : Prop := ∀ (m : ℕ) [NeZero m],
  ∀ a : ZMod m, ∀ L : ℕ, L ≤ m →
    normalizedDFT (cycIndicator (cycInterval a L)) 0 = (L : ℂ)/(m : ℂ) ∧
    ∀ h : ZMod m, h ≠ 0 →
      ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
        min ((L : ℝ)/m) (1/(2*(h.valMinAbs.natAbs : ℝ)))

end RootcountCPlan
end


-- 原模块 RCHarmonicGCD
section
namespace RootcountCPlan
open scoped BigOperators

def HarmonicGCD : Prop := ∀ m N : ℕ, 1 ≤ m →
  (∑ k ∈ Finset.Icc 1 N, (Nat.gcd k m : ℝ)/(k : ℝ)) ≤
    (m.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ)

end RootcountCPlan
end


-- 原模块 RootcountLean507_2
section
open scoped BigOperators

section CopiedTmCount425
namespace Rootcount
open Finset
noncomputable def mults425 (m d : ℕ) [NeZero m] : Finset (ZMod m) := by
  classical
  exact univ.filter (fun a => d ∣ a.val)

theorem card_mults425 (m d : ℕ) [NeZero m] (hd : d ∣ m) :
    (mults425 m d).card ≤ m / d := by
  classical
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne m))
  let f : {a : ZMod m // a ∈ mults425 m d} → Fin (m/d) := fun a =>
    ⟨a.1.val/d, (Nat.div_lt_iff_lt_mul hp).2 (by
      rw [Nat.div_mul_cancel hd]
      exact ZMod.val_lt a.1)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply ZMod.val_injective m
    have ha : d ∣ a.1.val := (mem_filter.mp a.2).2
    have hb : d ∣ b.1.val := (mem_filter.mp b.2).2
    have h := congrArg Fin.val hab
    dsimp [f] at h
    calc
      a.1.val = a.1.val/d*d := (Nat.div_mul_cancel ha).symm
      _ = b.1.val/d*d := by rw [h]
      _ = b.1.val := Nat.div_mul_cancel hb
  simpa using Fintype.card_le_of_injective f hf

theorem quotient_prod425 (a b c m : ℕ) (hm : 0 < m) (he : a*b*c=m) :
    (m/a)*(m/b)*(m/c) = m^2 := by
  have hp : 0 < a*b*c := by omega
  have hab : 0 < a*b := pos_of_mul_pos_left hp (Nat.zero_le _)
  have hc : 0 < c := pos_of_mul_pos_right hp (Nat.zero_le _)
  have ha : 0 < a := pos_of_mul_pos_left hab (Nat.zero_le _)
  have hb : 0 < b := pos_of_mul_pos_right hab (Nat.zero_le _)
  have h1 : m/a = b*c := by rw [← he, mul_assoc, Nat.mul_div_cancel_left _ ha]
  have h2 : m/b = a*c := by rw [← he, mul_right_comm, Nat.mul_div_cancel _ hb]
  have h3 : m/c = a*b := by rw [← he, Nat.mul_div_cancel _ hc]
  rw [h1, h2, h3, ← he]
  ring

theorem zero_triple_bound425 (m : ℕ) [NeZero m] :
    Nat.card (Ztriple m) ≤ m^2 * tau3 m := by
  classical
  let s : Finset (ZMod m × ZMod m × ZMod m) := univ.filter (fun q => q.1*q.2.1*q.2.2=0)
  let ds := m.divisors.sigma (fun d => (m/d).divisors)
  let box : (Σ _ : ℕ, ℕ) → Finset (ZMod m × ZMod m × ZMod m) := fun d =>
    (mults425 m d.1) ×ˢ ((mults425 m d.2) ×ˢ (mults425 m ((m/d.1)/d.2)))
  have hcover : s ⊆ ds.biUnion box := by
    intro q hq
    have hz : q.1*q.2.1*q.2.2=0 := (mem_filter.mp hq).2
    have hdiv : m ∣ q.1.val*q.2.1.val*q.2.2.val := by
      apply (ZMod.natCast_eq_zero_iff _ m).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
    obtain ⟨ab,c,hab,hc,he⟩ := Nat.dvd_mul.mp hdiv
    obtain ⟨a,b,ha,hb,heab⟩ := Nat.dvd_mul.mp hab
    have he' : a*b*c=m := by rw [heab,he]
    have hp : 0 < a*b*c := he'.symm ▸ Nat.pos_of_ne_zero (NeZero.ne m)
    have hab0 : 0 < a*b := pos_of_mul_pos_left hp (Nat.zero_le _)
    have hc0 : 0 < c := pos_of_mul_pos_right hp (Nat.zero_le _)
    have ha0 : 0 < a := pos_of_mul_pos_left hab0 (Nat.zero_le _)
    have hb0 : 0 < b := pos_of_mul_pos_right hab0 (Nat.zero_le _)
    have hma : m/a=b*c := by rw [← he', mul_assoc, Nat.mul_div_cancel_left _ ha0]
    have hmab : (m/a)/b=c := by rw [hma, Nat.mul_div_cancel_left _ hb0]
    apply mem_biUnion.mpr
    refine ⟨⟨a,b⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        exact ⟨⟨b*c, by simpa only [mul_assoc] using he'.symm⟩, NeZero.ne m⟩
      · apply Nat.mem_divisors.mpr
        rw [hma]
        exact ⟨dvd_mul_right b c, by positivity⟩
    · simp only [box, mem_product, mults425, mem_filter, mem_univ, true_and]
      exact ⟨ha, hb, hmab.symm ▸ hc⟩
  have hbox : ∀ d ∈ ds, (box d).card ≤ m^2 := by
    intro d hd
    have hd1 : d.1 ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp hd).1).1
    have hd2 : d.2 ∣ m/d.1 := (Nat.mem_divisors.mp (mem_sigma.mp hd).2).1
    have he : d.1*d.2*((m/d.1)/d.2) = m := by
      rw [mul_assoc, Nat.mul_div_cancel' hd2, Nat.mul_div_cancel' hd1]
    have hd2m : d.2 ∣ m := dvd_trans hd2 (Nat.div_dvd_of_dvd hd1)
    have hd3m : ((m/d.1)/d.2) ∣ m := by
      exact ⟨d.1*d.2, by simpa only [mul_comm] using he.symm⟩
    calc
      (box d).card = (mults425 m d.1).card *
          ((mults425 m d.2).card * (mults425 m ((m/d.1)/d.2)).card) := by
        simp only [box, card_product]
      _ ≤ (m/d.1)*((m/d.2)*(m/((m/d.1)/d.2))) :=
        Nat.mul_le_mul (card_mults425 m d.1 hd1)
          (Nat.mul_le_mul (card_mults425 m d.2 hd2m) (card_mults425 m _ hd3m))
      _ = m^2 := by
        rw [← mul_assoc]
        exact quotient_prod425 _ _ _ m (Nat.pos_of_ne_zero (NeZero.ne m)) he
  have hcard : Nat.card (Ztriple m) = s.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  calc
    Nat.card (Ztriple m) = s.card := hcard
    _ ≤ (ds.biUnion box).card := card_le_card hcover
    _ ≤ ∑ d ∈ ds, (box d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ ds, m^2 := sum_le_sum hbox
    _ = m^2 * tau3 m := by simp [ds, card_sigma, tau3, Nat.mul_comm]
end Rootcount

end CopiedTmCount425

section CopiedTmProof425
namespace Rootcount
theorem tmBound425 : TmBound := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  calc
    Tm m ≤ 2 * Nat.card (Ztriple m) := tm_le_twice425 m
    _ ≤ 2 * (m^2 * tau3 m) := Nat.mul_le_mul_left 2 (zero_triple_bound425 m)
    _ = 2 * m^2 * tau3 m := by ring
end Rootcount

end CopiedTmProof425

section CopiedKRoot428

/-!
Target K (node n14) from the frozen statements of n15 (Orthogonality),
n16 (UnitInvariance) and n17 (TmBound), in that order.

Put G = Int.gcd h k, g = Nat.gcd G m, m' = m / g (so g * m' = m, m' ≥ 1).
Lift every unit t of ZMod m' to a unit L t of ZMod m (ZMod.unitsMap_surjective).
The orbit map t ↦ (h·L t, k·(L t)⁻¹) into ZMod m × ZMod m is injective
(`orbit_dvd428`: equal images force m' ∣ (L t' - L t)), and Kl is constant on it
(n16 plus `kl_congr428`). Summing the nonnegative function ‖Kl‖⁴ over the
image and over all pairs gives φ(m')‖Kl m h k‖⁴ ≤ m² Tm m (n15) ≤ 2 m⁴ τ₃(m) (n17).
-/

namespace Rootcount

/-- `Kl m a b` depends on `a`, `b` only through their residues mod `m`. -/
lemma kl_congr428 (m : ℕ) [NeZero m] {a a' b b' : ℤ}
    (ha : (a : ZMod m) = (a' : ZMod m)) (hb : (b : ZMod m) = (b' : ZMod m)) :
    Kl m a b = Kl m a' b' := by
  unfold Kl
  rw [ha, hb]

/-- Casting the canonical representative back to `ZMod m` gives the residue. -/
lemma cast_val428 (m : ℕ) [NeZero m] (x : ZMod m) :
    (((x.val : ℕ) : ℤ) : ZMod m) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Orbit injectivity: if `h s = h s'` and `k s⁻¹ = k s'⁻¹` in `ZMod m`, then
`m / gcd(gcd(h,k), m)` divides the difference of the canonical representatives. -/
lemma orbit_dvd428 (m : ℕ) [NeZero m] (h k : ℤ) (s s' : (ZMod m)ˣ)
    (h1 : (h : ZMod m) * (s : ZMod m) = (h : ZMod m) * (s' : ZMod m))
    (h2 : (k : ZMod m) * ((s⁻¹ : (ZMod m)ˣ) : ZMod m) =
      (k : ZMod m) * ((s'⁻¹ : (ZMod m)ˣ) : ZMod m)) :
    ((m / Nat.gcd (Int.gcd h k) m : ℕ) : ℤ) ∣
      (((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) := by
  have hs : ((s⁻¹ : (ZMod m)ˣ) : ZMod m) * (s : ZMod m) = 1 := Units.inv_mul s
  have hs' : ((s'⁻¹ : (ZMod m)ˣ) : ZMod m) * (s' : ZMod m) = 1 := Units.inv_mul s'
  have hk0 : (k : ZMod m) * ((s' : ZMod m) - (s : ZMod m)) = 0 := by
    linear_combination ((s : ZMod m) * (s' : ZMod m)) * h2 - ((k : ZMod m) * (s' : ZMod m)) * hs
      + ((k : ZMod m) * (s : ZMod m)) * hs'
  have hh0 : (h : ZMod m) * ((s' : ZMod m) - (s : ZMod m)) = 0 := by
    rw [mul_sub, h1, sub_self]
  have hDcast : (((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) : ℤ) : ZMod m) =
      (s' : ZMod m) - (s : ZMod m) := by
    rw [Int.cast_sub, cast_val428, cast_val428]
  have dh : (m : ℤ) ∣ h * ((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hDcast, hh0]
  have dk : (m : ℤ) ∣ k * ((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hDcast, hk0]
  generalize (((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) = D at dh dk ⊢
  -- m ∣ gcd(h,k) * D, by Bezout for Int.gcd
  have dG : (m : ℤ) ∣ ((Int.gcd h k : ℕ) : ℤ) * D := by
    rw [Int.gcd_eq_gcd_ab]
    have e : (h * Int.gcdA h k + k * Int.gcdB h k) * D =
        (h * D) * Int.gcdA h k + (k * D) * Int.gcdB h k := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dh _) (dvd_mul_of_dvd_left dk _)
  generalize Int.gcd h k = G at dG ⊢
  -- m ∣ gcd(G, m) * D, by Bezout for Nat.gcd
  have dg : (m : ℤ) ∣ ((Nat.gcd G m : ℕ) : ℤ) * D := by
    rw [Nat.gcd_eq_gcd_ab]
    have e : ((G : ℤ) * Nat.gcdA G m + (m : ℤ) * Nat.gcdB G m) * D =
        ((G : ℤ) * D) * Nat.gcdA G m + (m : ℤ) * (D * Nat.gcdB G m) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dG _) (dvd_mul_right _ _)
  have gpos : 0 < Nat.gcd G m := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hmg : ((m : ℕ) : ℤ) = ((Nat.gcd G m : ℕ) : ℤ) * ((m / Nat.gcd G m : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right G m)]
  rw [hmg] at dg
  exact (mul_dvd_mul_iff_left (by exact_mod_cast gpos.ne')).mp dg

/-- Target K from n15, n16, n17. -/
theorem K_of_uses428 (hOrth : Orthogonality) (hUI : UnitInvariance) (hT : TmBound) : K := by
  intro m _ hm h k
  have mpos : 0 < m := hm
  have gpos : 0 < Nat.gcd (Int.gcd h k) m := Nat.gcd_pos_of_pos_right _ mpos
  have gdvd : Nat.gcd (Int.gcd h k) m ∣ m := Nat.gcd_dvd_right _ m
  have m'pos : 0 < m / Nat.gcd (Int.gcd h k) m := Nat.div_pos (Nat.le_of_dvd mpos gdvd) gpos
  have : NeZero (m / Nat.gcd (Int.gcd h k) m) := ⟨m'pos.ne'⟩
  have m'dvd : m / Nat.gcd (Int.gcd h k) m ∣ m := Nat.div_dvd_of_dvd gdvd
  have hsurj := ZMod.unitsMap_surjective (m := m) m'dvd
  -- a lift of each unit mod m' to a unit mod m
  set L : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ → (ZMod m)ˣ := Function.surjInv hsurj with hLdef
  have hL : ∀ t, ZMod.unitsMap m'dvd (L t) = t := Function.surjInv_eq hsurj
  -- the orbit map and the summand
  set φ : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ → ZMod m × ZMod m := fun t =>
    ((h : ZMod m) * ((L t : (ZMod m)ˣ) : ZMod m),
      (k : ZMod m) * (((L t)⁻¹ : (ZMod m)ˣ) : ZMod m)) with hφdef
  set F : ZMod m × ZMod m → ℝ := fun p => ‖Kl m (p.1.val : ℤ) (p.2.val : ℤ)‖ ^ 4 with hFdef
  -- Kl is constant on the orbit (n16 and dependence on residues only)
  have hF : ∀ t, F (φ t) = ‖Kl m h k‖ ^ 4 := by
    intro t
    have e : Kl m ((((h : ZMod m) * ((L t : (ZMod m)ˣ) : ZMod m)).val : ℕ) : ℤ)
        ((((k : ZMod m) * (((L t)⁻¹ : (ZMod m)ˣ) : ZMod m)).val : ℕ) : ℤ) = Kl m h k := by
      rw [← hUI m hm h k (L t)]
      apply kl_congr428
      · rw [cast_val428, Int.cast_mul, cast_val428]
      · rw [cast_val428, Int.cast_mul, cast_val428]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 4) e
  -- the orbit map is injective
  have hinj : Function.Injective φ := by
    intro t t' htt
    have hd := orbit_dvd428 m h k (L t) (L t') (congrArg Prod.fst htt) (congrArg Prod.snd htt)
    have key : (((((L t : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod (m / Nat.gcd (Int.gcd h k) m)) =
        (((((L t' : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod (m / Nat.gcd (Int.gcd h k) m)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
    rw [← hL t, ← hL t']
    apply Units.ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    simpa only [Int.cast_natCast] using key
  -- sum over the orbit ≤ sum over all pairs = m² Tm m
  have hsum : (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4 ≤
      (m : ℝ) ^ 2 * (Tm m : ℝ) := by
    calc (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4
          = ∑ t : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ, F (φ t) := by
            simp only [hF, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
              nsmul_eq_mul]
      _ = ∑ p ∈ Finset.univ.image φ, F p :=
            (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
      _ ≤ ∑ p, F p := Finset.sum_le_univ_sum_of_nonneg (fun p => pow_nonneg (norm_nonneg _) 4)
      _ = ∑ a : ZMod m, ∑ b : ZMod m, F (a, b) := Fintype.sum_prod_type _
      _ = (m : ℝ) ^ 2 * (Tm m : ℝ) := hOrth m hm
  have hTm : (Tm m : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (tau3 m : ℝ) := by
    exact_mod_cast hT m hm
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  calc ‖Kl m h k‖ ^ 4 * (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ)
        = (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4 := mul_comm _ _
    _ ≤ (m : ℝ) ^ 2 * (Tm m : ℝ) := hsum
    _ ≤ (m : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 * (tau3 m : ℝ)) := mul_le_mul_of_nonneg_left hTm hm2
    _ = 2 * (m : ℝ) ^ 4 * (tau3 m : ℝ) := by ring

end Rootcount

end CopiedKRoot428

section CopiedTotientRatioProof446

namespace RootcountCPlan

/-- `n = ∑_{d ∣ n} φ(d) ≤ τ(n) φ(n)`, because `φ(d) ∣ φ(n)` for `d ∣ n`. -/
theorem le_totient_mul_card_divisors446 (n : ℕ) (hn : 1 ≤ n) :
    n ≤ Nat.totient n * n.divisors.card := by
  calc n = ∑ d ∈ n.divisors, Nat.totient d := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, Nat.totient n := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = Nat.totient n * n.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `τ(m) ≤ τ₃(m)`: the `d = 1` term of `tau3 m` is `τ(m)`. -/
theorem card_divisors_le_tau3_446 (m : ℕ) (hm : m ≠ 0) : m.divisors.card ≤ tau3 m := by
  unfold tau3
  have h1 : (1 : ℕ) ∈ m.divisors := Nat.one_mem_divisors.mpr hm
  have h := Finset.single_le_sum (f := fun d => (m / d).divisors.card)
    (fun _ _ => Nat.zero_le _) h1
  simpa using h

theorem totientRatio_proof : TotientRatio := by
  intro m n hm hn hnm
  have hm0 : m ≠ 0 := by omega
  have h1 : n ≤ Nat.totient n * n.divisors.card := le_totient_mul_card_divisors446 n hn
  have h2 : n.divisors.card ≤ m.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hnm)
  have h3 : m.divisors.card ≤ tau3 m := card_divisors_le_tau3_446 m hm0
  have h4 : n ≤ Nat.totient n * tau3 m := h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  exact_mod_cast h4

end RootcountCPlan

end CopiedTotientRatioProof446

section CopiedN66Proof450

namespace RootcountJoins450
open RootcountCPlan

theorem pointwiseFromK : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK) := by
  intro hK hT m _ hm h k
  let d := Nat.gcd (Int.gcd h k) m
  let n := m / d
  have hm0 : 0 < m := hm
  have hdvd : d ∣ m := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hm0
  have hnd : n * d = m := Nat.div_mul_cancel hdvd
  have hn0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hnz
    have he := hnd
    rw [hnz, zero_mul] at he
    exact (Nat.ne_of_gt hm0) he.symm
  have hnm : n ∣ m := ⟨d, hnd.symm⟩
  have hratio := hT m n hm hn0 hnm
  have hmoment := hK m hm h k
  have hndR : (n : ℝ) * (d : ℝ) = (m : ℝ) := by exact_mod_cast hnd
  have h1 : ‖Kl m h k‖^4 * (n : ℝ) ≤
      2 * (m : ℝ)^4 * (tau3 m : ℝ)^2 := by
    calc
      _ ≤ ‖Kl m h k‖^4 * ((Nat.totient n : ℝ) * (tau3 m : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (‖Kl m h k‖^4 * (Nat.totient n : ℝ)) * (tau3 m : ℝ) := by ring
      _ ≤ (2 * (m : ℝ)^4 * (tau3 m : ℝ)) * (tau3 m : ℝ) :=
        mul_le_mul_of_nonneg_right hmoment (by positivity)
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ d by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  apply (mul_le_mul_iff_left₀ hmR).mp
  calc
    _ = (‖Kl m h k‖^4 * (n : ℝ)) * (d : ℝ) := by rw [mul_assoc, hndR]
    _ ≤ (2 * (m : ℝ)^4 * (tau3 m : ℝ)^2) * (d : ℝ) := h2
    _ = _ := by dsimp [d]; ring

end RootcountJoins450

end CopiedN66Proof450

section CopiedRCAssemblePointwiseK
namespace RootcountCAssembly
open RootcountCPlan
theorem pointwise_of (h1 : Rootcount.K) (h2 : TotientRatio)
    (h3 : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK)) : PointwiseK := h3 h1 h2
end RootcountCAssembly

end CopiedRCAssemblePointwiseK

section CopiedCRTReductionProof440

-- CRTArithmetic440
open scoped BigOperators
namespace CRT440
lemma split_coprime (u S : ℕ) (hu : 1 ≤ u) (hS : Squarefree S) :
    Nat.Coprime (S / Nat.gcd u S) (u * Nat.gcd u S) := by
  have h : Nat.Coprime (S / Nat.gcd u S) u := by
    rw [Nat.gcd_comm u S]
    exact Nat.coprime_div_gcd_of_squarefree hS
  exact h.mul_right (h.of_dvd_right (Nat.gcd_dvd_left u S))

lemma inverse_exists (u S : ℕ) (hu : 1 ≤ u) (hS : Squarefree S) :
    ∃ γ : ℤ, Int.ModEq (u * Nat.gcd u S) (γ * (S / Nat.gcd u S : ℕ)) 1 := by
  obtain ⟨γ, hγ⟩ := Int.mod_coprime (split_coprime u S hu hS)
  exact ⟨γ, by simpa [mul_comm] using hγ⟩

lemma q_isUnit (u s : ℕ) (hs : s ∣ u) (d : ℤ) :
    IsUnit ((u : ZMod (u*s)) * (d : ZMod (u*s)) - 1) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-1 - (u : ZMod (u*s)) * (d : ZMod (u*s)), ?_⟩
  have hz : (u : ZMod (u*s)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    simpa [pow_two] using Nat.mul_dvd_mul_left u hs
  calc
    _ = 1 - (u : ZMod (u*s))^2 * (d : ZMod (u*s))^2 := by ring
    _ = 1 := by rw [hz]; ring
end CRT440

-- CRTOrthogonality440
open scoped BigOperators
namespace CRT440

noncomputable def restrictedKl (u s : ℕ) [NeZero (u*s)]
    (c0 q a b : ℤ) : ℂ :=
  ∑ y : (ZMod (u*s))ˣ,
    if Int.ModEq s ((y : ZMod (u*s)).val : ℤ) c0 then
      ZMod.stdAddChar ((a : ZMod (u*s)) * (y : ZMod (u*s)) +
        (b*q : ZMod (u*s)) * ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) else 0

lemma sum_range_zmod (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    ∑ j ∈ Finset.range n, f j = ∑ j : ZMod n, f j := by
  classical
  apply Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod n)) (by simp)
  · intro a ha b hb hab
    have := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using this
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
  · simp

lemma char_scale (u s : ℕ) (hu : 1 ≤ u) [NeZero s] [NeZero (u*s)] (x : ℤ) :
    ZMod.stdAddChar ((↑u*x : ℤ) : ZMod (u*s)) =
      ZMod.stdAddChar (x : ZMod s) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  field_simp

lemma char_mask (u s : ℕ) (hu : 1 ≤ u) [NeZero s] [NeZero (u*s)]
    (c0 : ℤ) (y : ZMod (u*s)) :
    (∑ j ∈ Finset.range s,
      ZMod.stdAddChar ((j : ZMod (u*s)) * (u : ZMod (u*s)) * (y-(c0 : ZMod (u*s))))) =
      if Int.ModEq s (y.val : ℤ) c0 then (s : ℂ) else 0 := by
  classical
  have hc (j : ℕ) :
      ZMod.stdAddChar ((j : ZMod (u*s)) * (u : ZMod (u*s)) * (y-(c0 : ZMod (u*s)))) =
      ZMod.stdAddChar ((j : ZMod s) * ((y.val : ZMod s)-(c0 : ZMod s))) := by
    convert char_scale u s hu ((j : ℤ) * ((y.val : ℤ)-c0)) using 1 <;>
      push_cast <;> try rw [ZMod.natCast_zmod_val]
    all_goals congr 1 <;> ring
  simp_rw [hc]
  rw [sum_range_zmod s (fun j => ZMod.stdAddChar (j * ((y.val : ZMod s)-(c0 : ZMod s))))]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s)]
  simp only [ZMod.card, sub_eq_zero, ← Int.cast_natCast (R := ZMod s),
    ZMod.intCast_eq_intCast_iff, Nat.cast_ite, Nat.cast_zero]

lemma restricted_identity (u s : ℕ) (hu : 1 ≤ u) (hs : 1 ≤ s)
    [NeZero (u*s)] (c0 q a b : ℤ) :
    (s : ℂ) * restrictedKl u s c0 q a b =
      ∑ j ∈ Finset.range s,
        ZMod.stdAddChar (-(j : ZMod (u*s))*(u : ZMod (u*s))*(c0 : ZMod (u*s))) *
          Kl (u*s) (a+(j : ℤ)*u) (b*q) := by
  classical
  letI : NeZero s := ⟨by omega⟩
  unfold restrictedKl
  rw [Finset.mul_sum]
  calc
    _ = ∑ y : (ZMod (u*s))ˣ,
        (∑ j ∈ Finset.range s,
          ZMod.stdAddChar ((j : ZMod (u*s))*(u : ZMod (u*s))*((y : ZMod (u*s))-(c0 : ZMod (u*s))))) *
          ZMod.stdAddChar ((a : ZMod (u*s))*(y : ZMod (u*s))+
            (b*q : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [char_mask u s hu]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold Kl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring

lemma orthogonality_bound (u s : ℕ) (hu : 1 ≤ u) (hs : 1 ≤ s)
    [NeZero (u*s)] (c0 q a b : ℤ) :
    ‖restrictedKl u s c0 q a b‖ ≤
      (s : ℝ)⁻¹ * ∑ j ∈ Finset.range s, ‖Kl (u*s) (a+(j : ℤ)*u) (b*q)‖ := by
  classical
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have he := restricted_identity u s hu hs c0 q a b
  have hx : restrictedKl u s c0 q a b = (s : ℂ)⁻¹ *
      ∑ j ∈ Finset.range s,
        ZMod.stdAddChar (-(j : ZMod (u*s))*(u : ZMod (u*s))*(c0 : ZMod (u*s))) *
          Kl (u*s) (a+(j : ℤ)*u) (b*q) := by
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hx, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg s))
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
end CRT440

-- CRTBridge440
open scoped BigOperators
namespace CRT440

lemma integer_crt (m t : ℕ) [NeZero m] [NeZero t] (hmt : Nat.Coprime m t)
    (a b : ℤ) : ∃ c : ℤ, 0 ≤ c ∧ c < (m*t : ℕ) ∧
      Int.ModEq m c a ∧ Int.ModEq t c b := by
  letI : NeZero (m*t) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne t)⟩
  let e := ZMod.chineseRemainder hmt
  let x := e.symm ((a : ZMod m), (b : ZMod t))
  have hx : e x = ((a : ZMod m), (b : ZMod t)) := e.apply_symm_apply _
  refine ⟨x.val, by positivity, by exact_mod_cast x.val_lt, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg Prod.fst hx
    change (ZMod.cast x : ZMod m × ZMod t).1 = _ at this
    rw [Prod.fst_zmod_cast, ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this
  · rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg Prod.snd hx
    change (ZMod.cast x : ZMod m × ZMod t).2 = _ at this
    rw [Prod.snd_zmod_cast, ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this

lemma modEq_mul (m t : ℕ) (hmt : Nat.Coprime m t) (a b : ℤ) :
    Int.ModEq (m*t) a b ↔ Int.ModEq m a b ∧ Int.ModEq t a b := by
  simpa using (Int.modEq_and_modEq_iff_modEq_mul
    (m := (m : ℤ)) (n := (t : ℤ)) (a := a) (b := b) (by simpa using hmt)).symm

lemma repr_unique (n : ℕ) (a b : ℤ) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hab : Int.ModEq n a b) : a = b := by
  simpa [Int.ModEq, Int.emod_eq_of_lt ha0 han, Int.emod_eq_of_lt hb0 hbn] using hab

lemma mem_ruPairs (u S : ℕ) (c0 v0 d0 : ℤ) (q : ℤ × ℤ) :
    q ∈ RootcountCPlan.ruPairs u S c0 v0 d0 ↔ q ∈ Rootcount.Ru u S c0 v0 d0 := by
  classical
  simp only [RootcountCPlan.ruPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨⟨h.1, by simpa using h.2.1⟩, ⟨h.2.2.1, by simpa using h.2.2.2.1⟩⟩, h⟩

lemma exp_char (u S : ℕ) [NeZero (u*S)] (c v h k : ℤ) :
    Complex.exp (2*(Real.pi : ℂ)*Complex.I*
      (((h : ℝ)*c+(k : ℝ)*v)/((u*S : ℕ) : ℝ) : ℂ)) =
    ZMod.stdAddChar (((h*c+k*v : ℤ) : ZMod (u*S))) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring
end CRT440

-- CRTParam440
open scoped BigOperators
namespace CRT440

lemma pair_product (u s t : ℕ) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    (p.1 : ZMod (u*s)) * (p.2 : ZMod (u*s)) = (u : ZMod (u*s))*(d0 : ZMod (u*s))-1 := by
  have h := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hm : (u*s : ℕ) ∣ u*(s*t) := ⟨t, by ring⟩
  have he := Int.ModEq.of_dvd (show ((u*s : ℕ) : ℤ) ∣ ((u*(s*t) : ℕ) : ℤ) by exact_mod_cast hm)
    h.2.2.2.2.2.2
  have he' := (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mpr he
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one] using he'

lemma pair_unit (u s t : ℕ) (hs : s ∣ u) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    IsUnit (p.1 : ZMod (u*s)) := by
  have h : IsUnit ((p.1 : ZMod (u*s)) * (p.2 : ZMod (u*s))) := by
    rw [pair_product u s t c0 v0 d0 p hp]
    exact q_isUnit u s hs d0
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨(p.2 : ZMod (u*s))*r, by simpa [mul_assoc] using hr⟩

lemma pair_v (u s t : ℕ) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y : (ZMod (u*s))ˣ) (hy : (y : ZMod (u*s)) = (p.1 : ZMod (u*s))) :
    (p.2 : ZMod (u*s)) = ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
      ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s)) := by
  rw [← pair_product u s t c0 v0 d0 p hp, ← hy]
  calc
    _ = (p.2 : ZMod (u*s))*((y : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by simp
    _ = _ := by ring

lemma pair_injective (u s t : ℕ) [NeZero (u*s)] (hmt : Nat.Coprime (u*s) t)
    (c0 v0 d0 : ℤ) (p r : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (hr : r ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y : (ZMod (u*s))ˣ)
    (hy : (y : ZMod (u*s)) = (p.1 : ZMod (u*s)))
    (hyr : (y : ZMod (u*s)) = (r.1 : ZMod (u*s))) : p = r := by
  have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hr' := (mem_ruPairs _ _ _ _ _ _).mp hr
  have hc : Int.ModEq (u*s) p.1 r.1 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hy.symm.trans hyr)
  have hv : Int.ModEq (u*s) p.2 r.2 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp
      ((pair_v u s t c0 v0 d0 p hp y hy).trans (pair_v u s t c0 v0 d0 r hr y hyr).symm)
  have hst : (t : ℤ) ∣ (s*t : ℕ) := by exact_mod_cast dvd_mul_left t s
  have hct := (hp'.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.1.of_dvd hst).symm
  have hvt := (hp'.2.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.2.1.of_dvd hst).symm
  apply Prod.ext
  · apply repr_unique (u*(s*t)) p.1 r.1 hp'.1 hp'.2.1 hr'.1 hr'.2.1
    simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using (modEq_mul (u*s) t hmt p.1 r.1).mpr ⟨hc,hct⟩
  · apply repr_unique (u*(s*t)) p.2 r.2 hp'.2.2.1 hp'.2.2.2.1 hr'.2.2.1 hr'.2.2.2.1
    simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using (modEq_mul (u*s) t hmt p.2 r.2).mpr ⟨hv,hvt⟩

lemma pair_exists (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1)
    (y : (ZMod (u*s))ˣ) (hy : Int.ModEq s ((y : ZMod (u*s)).val : ℤ) c0) :
    ∃ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      (y : ZMod (u*s)) = (p.1 : ZMod (u*s)) := by
  let z : ZMod (u*s) := ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
      ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))
  obtain ⟨c,hc0,hcN,hcm,hct⟩ := integer_crt (u*s) t hmt ((y : ZMod (u*s)).val) c0
  obtain ⟨v,hv0,hvN,hvm,hvt⟩ := integer_crt (u*s) t hmt z.val v0
  have hcm' : (c : ZMod (u*s)) = (y : ZMod (u*s)) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
  have hvm' : (v : ZMod (u*s)) = z := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm
  have hsm : (s : ℤ) ∣ (u*s : ℕ) := by exact_mod_cast dvd_mul_left s u
  have hst : Nat.Coprime s t := hmt.of_dvd_left (dvd_mul_left s u)
  have hcs : Int.ModEq s c c0 := (hcm.of_dvd hsm).trans hy
  have hcv : Int.ModEq (u*s) (c*v) ((u : ℤ)*d0-1) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
    push_cast
    rw [hcm', hvm']
    dsimp [z]
    calc
      _ = ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
        ((y : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by ring
      _ = _ := by simp
  have hcvs : Int.ModEq s (c*v) ((u : ℤ)*d0-1) := hcv.of_dvd hsm
  have hdets : Int.ModEq s ((u : ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_right s t)
  have hcUnit : IsUnit (c0 : ZMod s) := by
    have hcast := (ZMod.castHom (dvd_mul_left s u) (ZMod s)).isUnit_map y.isUnit
    have hyy : (ZMod.castHom (dvd_mul_left s u) (ZMod s)) (y : ZMod (u*s)) = (c0 : ZMod s) := by
      rw [← hcm', map_intCast]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    rwa [hyy] at hcast
  have hvs : Int.ModEq s v v0 := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    apply hcUnit.mul_left_cancel
    have H := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcvs
    have D := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hdets
    have C := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    push_cast at H D
    rw [C] at H
    linear_combination H + D
  refine ⟨(c,v), (mem_ruPairs _ _ _ _ _ _).mpr ?_, hcm'.symm⟩
  refine ⟨hc0, by simpa [Nat.mul_assoc] using hcN, hv0, by simpa [Nat.mul_assoc] using hvN,
    (modEq_mul s t hst c c0).mpr ⟨hcs,hct⟩,
    (modEq_mul s t hst v v0).mpr ⟨hvs,hvt⟩, ?_⟩
  have hdett : Int.ModEq t ((u : ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_left t s)
  have hcvt : Int.ModEq t (c*v) ((u : ℤ)*d0-1) := by
    have H := hct.mul hvt
    rw [Int.modEq_iff_dvd] at H hdett ⊢
    convert dvd_sub H hdett using 1 <;> ring
  simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using
    (modEq_mul (u*s) t hmt (c*v) ((u : ℤ)*d0-1)).mpr ⟨hcv,hcvt⟩
end CRT440

-- CRTPhase440
open scoped BigOperators
namespace CRT440
lemma char_scale_right (m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero (m*t)] (x : ℤ) :
    ZMod.stdAddChar ((t*x : ℤ) : ZMod (m*t)) = ZMod.stdAddChar (x : ZMod m) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  field_simp

lemma char_crt_phase (m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero (m*t)]
    (γ x x0 : ℤ) (hγ : Int.ModEq m (γ*t) 1) (hx : Int.ModEq t x x0) :
    ZMod.stdAddChar (x : ZMod (m*t)) =
      ZMod.stdAddChar (((1-γ*t)*x0 : ℤ) : ZMod (m*t)) *
        ZMod.stdAddChar ((γ*x : ℤ) : ZMod m) := by
  rw [← char_scale_right m t ht (γ*x), ← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  norm_cast
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Int.modEq_iff_dvd] at hγ hx ⊢
  convert mul_dvd_mul hγ hx using 1 <;> push_cast <;> ring

lemma char_crt_phase_transport (N m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero N]
    (hN : m*t=N) (γ x x0 : ℤ) (hγ : Int.ModEq m (γ*t) 1) (hx : Int.ModEq t x x0) :
    ZMod.stdAddChar (x : ZMod N) =
      ZMod.stdAddChar (((1-γ*t)*x0 : ℤ) : ZMod N) *
        ZMod.stdAddChar ((γ*x : ℤ) : ZMod m) := by
  subst N
  exact char_crt_phase m t ht γ x x0 hγ hx

lemma ru_phase (u s t : ℕ) [NeZero (u*s)] [NeZero (u*(s*t))]
    (ht : 1 ≤ t) (c0 v0 d0 γ : ℤ)
    (hγ : Int.ModEq (u*s) (γ*t) 1) (h k : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    ZMod.stdAddChar (((h*p.1+k*p.2 : ℤ) : ZMod (u*(s*t)))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0) : ℤ) : ZMod (u*(s*t))) *
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2) : ℤ) : ZMod (u*s))) := by
  have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hd : (t : ℤ) ∣ (s*t : ℕ) := by exact_mod_cast dvd_mul_left t s
  have hx := ((hp'.2.2.2.2.1.of_dvd hd).mul_left h).add
    ((hp'.2.2.2.2.2.1.of_dvd hd).mul_left k)
  exact char_crt_phase_transport (u*(s*t)) (u*s) t ht (Nat.mul_assoc u s t) γ
    (h*p.1+k*p.2) (h*c0+k*v0) hγ hx
end CRT440

-- CRTSum440
open scoped BigOperators
namespace CRT440

lemma restricted_reindex (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    (hs : s ∣ u) (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1) (γ h k : ℤ) :
    (∑ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2) : ℤ) : ZMod (u*s)))) =
      restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k) := by
  classical
  unfold restrictedKl
  rw [← Finset.sum_filter]
  let U (p : ℤ × ℤ) (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :=
    (pair_unit u s t hs c0 v0 d0 p hp).unit
  have hU (p : ℤ × ℤ) (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
      (U p hp : ZMod (u*s)) = (p.1 : ZMod (u*s)) := IsUnit.unit_spec _
  apply Finset.sum_bij U
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm : Int.ModEq (u*s) ((U p hp : ZMod (u*s)).val : ℤ) p.1 := by
      apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hU p hp
    have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
    exact (hm.of_dvd (by exact_mod_cast dvd_mul_left s u)).trans
      (hp'.2.2.2.2.1.of_dvd (by exact_mod_cast dvd_mul_right s t))
  · intro p hp r hr he
    apply pair_injective u s t hmt c0 v0 d0 p r hp hr (U p hp) (hU p hp)
    rw [he]
    exact hU r hr
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨p,hp,hyp⟩ := pair_exists u s t hmt c0 v0 d0 hdet y hy'
    refine ⟨p,hp,?_⟩
    exact Units.ext ((hU p hp).trans hyp.symm)
  · intro p hp
    have hv := pair_v u s t c0 v0 d0 p hp (U p hp) (hU p hp)
    push_cast
    rw [← hU p hp, hv]
    congr 1
    ring

lemma crt_reindex_general (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    [NeZero (u*(s*t))] (ht : 1 ≤ t) (hs : s ∣ u)
    (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 γ : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1)
    (hγ : Int.ModEq (u*s) (γ*t) 1) (h k : ℤ) :
    ‖RootcountCPlan.ruExp u (s*t) c0 v0 d0 h k‖ =
      ‖restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k)‖ := by
  unfold RootcountCPlan.ruExp
  have he : (∑ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*
        (((h : ℝ)*p.1+(k : ℝ)*p.2)/((u*(s*t) : ℕ) : ℝ) : ℂ))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0) : ℤ) : ZMod (u*(s*t))) *
      restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k) := by
    rw [← restricted_reindex u s t hs hmt c0 v0 d0 hdet γ h k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [exp_char u (s*t)]
    exact ru_phase u s t ht c0 v0 d0 γ hγ h k p hp
  rw [he, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

 theorem main : RootcountCPlan.CRTReduction := by
  intro u S hu hS inst c0 v0 d0 hdet
  let s := Nat.gcd u S
  let t := S / s
  have hs : 1 ≤ s := Nat.gcd_pos_of_pos_left S hu
  have hsS : s ∣ S := Nat.gcd_dvd_right u S
  have hst : s*t = S := Nat.mul_div_cancel' hsS
  have ht : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hS.ne_zero) hsS) hs
  haveI : NeZero t := ⟨by omega⟩
  haveI : NeZero (u*(s*t)) := ⟨mul_ne_zero (by omega) (by rw [hst]; exact hS.ne_zero)⟩
  obtain ⟨γ,hγ⟩ := inverse_exists u S hu hS
  refine ⟨γ,hγ,?_⟩
  intro h k
  have hd : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1 := by
    rw [← Nat.cast_mul, hst]
    exact hdet
  have hcop : Nat.Coprime (u*s) t := (split_coprime u S hu hS).symm
  have H := crt_reindex_general u s t ht (Nat.gcd_dvd_left u S) hcop c0 v0 d0 γ hd hγ h k
  rw [hst] at H
  rw [H]
  exact orthogonality_bound u s hu hs c0 ((u : ℤ)*d0-1) (γ*h) (γ*k)
end CRT440

end CopiedCRTReductionProof440

section CopiedGcdBoundsProof

namespace RootcountCPlan

theorem gcdBounds_proof : GcdBounds := by
  intro u s hu hs γ q h k j hγ hq
  have cγ : Nat.Coprime γ.natAbs (u * s) := hγ
  have cq : Nat.Coprime q.natAbs (u * s) := hq
  have hNpos : 0 < u * s := Nat.mul_pos hu hs
  -- G divides u*s and both integer arguments
  have hGN : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ u * s := Nat.gcd_dvd_right _ _
  have hGA : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ (γ*h+j*(u : ℤ)).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hGB : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ (γ*k*q).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  generalize Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) = G at hGN hGA hGB ⊢
  split_ifs with hk
  · -- k = 0: G | gcd(G,u) * gcd(G,s), gcd(G,u) | gcd(|h|,u), gcd(G,s) | s
    have h1 : G ∣ Nat.gcd G u * Nat.gcd G s := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hGN
    have h2 : Nat.gcd G u ∣ Nat.gcd h.natAbs u := by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have heA : ((Nat.gcd G u : ℕ) : ℤ) ∣ γ*h+j*(u : ℤ) :=
        Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hGA)
      have heu : ((Nat.gcd G u : ℕ) : ℤ) ∣ (u : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have heγh : ((Nat.gcd G u : ℕ) : ℤ) ∣ γ*h := by
        have e : γ*h = (γ*h+j*(u : ℤ)) - j*(u : ℤ) := by ring
        rw [e]
        exact dvd_sub heA (Dvd.dvd.mul_left heu j)
      have hcop : Nat.Coprime (Nat.gcd G u) γ.natAbs :=
        (cγ.coprime_dvd_right ((Nat.gcd_dvd_right G u).trans (Nat.dvd_mul_right u s))).symm
      have hprod : Nat.gcd G u ∣ γ.natAbs * h.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp heγh
      exact hcop.dvd_of_dvd_mul_left hprod
    have h4 : G ∣ s * Nat.gcd h.natAbs u := by
      rw [mul_comm]
      exact h1.trans (Nat.mul_dvd_mul h2 (Nat.gcd_dvd_right _ _))
    exact Nat.le_of_dvd (Nat.mul_pos hs (Nat.gcd_pos_of_pos_right _ hu)) h4
  · -- k ≠ 0: G is coprime to γ and q, so G | |k|
    rw [Int.natAbs_mul, Int.natAbs_mul] at hGB
    have cGγ : Nat.Coprime G γ.natAbs := (cγ.coprime_dvd_right hGN).symm
    have cGq : Nat.Coprime G q.natAbs := (cq.coprime_dvd_right hGN).symm
    have hGk : G ∣ k.natAbs := cGγ.dvd_of_dvd_mul_left (cGq.dvd_of_dvd_mul_right hGB)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) (Nat.dvd_gcd hGk hGN)

end RootcountCPlan

end CopiedGcdBoundsProof

section CopiedN68Proof450

namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators

private theorem quarter_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem gcd_one_of_inverse (m : ℕ) (a b : ℤ)
    (h : Int.ModEq m (a*b) 1) : Int.gcd a m = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨b, z, by linear_combination hz⟩

private theorem gcd_ud_sub_one (u s : ℕ) (hs : s ∣ u) (d : ℤ) :
    Int.gcd ((u : ℤ)*d-1) (u*s : ℕ) = 1 := by
  obtain ⟨a, ha⟩ := hs
  have haZ : (u : ℤ) = (s : ℤ) * (a : ℤ) := by exact_mod_cast ha
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  refine ⟨-((u : ℤ)*d+1), (a : ℤ)*d^2, ?_⟩
  push_cast
  rw [haZ]
  ring

theorem allFromInputs : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds) := by
  intro hP hT hCRT hG
  let D : ℝ := ((16 : ℝ)^16)^(2^16 : ℕ)
  let C : ℝ := (2 * D^(1/4 : ℝ))^(1/4 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hC4 : C^4 = 2 * D^(1/4 : ℝ) := quarter_four _ (by positivity)
  have norm_bound : ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ a b : ℤ, ∀ G : ℕ,
      Nat.gcd (Int.gcd a b) m ≤ G →
      ‖Kl m a b‖ ≤ C*(m : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ) := by
    intro m _ hm a b G hgd
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have ht := hT 8 (by norm_num) m (by omega)
    change tau3 m ^ 8 ≤ ((16 : ℕ)^16)^(2^16 : ℕ)*m at ht
    have htR : (tau3 m : ℝ)^8 ≤ D * (m : ℝ) := by
      dsimp only [D]
      exact_mod_cast ht
    have ht2 : (tau3 m : ℝ)^2 ≤ D^(1/4 : ℝ) * (m : ℝ)^(1/4 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      rw [mul_pow, quarter_four D hD, quarter_four _ hm0.le]
      simpa only [← pow_mul] using htR
    have hpoint : ‖Kl m a b‖^4 ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(G : ℝ) := by
      exact (hP m hm a b).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hgd) (by positivity))
    have hmpow : ((m : ℝ)^(13/16 : ℝ))^(4 : ℕ) =
        (m : ℝ)^(1/4 : ℝ) * (m : ℝ)^3 := by
      rw [← Real.rpow_mul_natCast hm0.le]
      have he : (13/16 : ℝ)*(4 : ℕ) = 1/4 + (3 : ℕ) := by norm_num
      rw [he, Real.rpow_add hm0, Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    calc
      _ ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(G : ℝ) := hpoint
      _ ≤ 2*(D^(1/4 : ℝ)*(m : ℝ)^(1/4 : ℝ))*(m : ℝ)^3*(G : ℝ) := by
        gcongr
      _ = (C*(m : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ))^4 := by
        rw [mul_pow, mul_pow, hC4, hmpow, quarter_four _ (by positivity)]
        ring
  refine ⟨C, hC, ?_⟩
  intro u S hu hS c0 v0 d0 hdet
  have hs : 0 < Nat.gcd u S := Nat.gcd_pos_of_pos_left S hu
  have hm : 0 < u * Nat.gcd u S := Nat.mul_pos hu hs
  letI : NeZero (u * Nat.gcd u S) := ⟨by omega⟩
  obtain ⟨γ, hγ, hcrt⟩ := hCRT u S hu hS c0 v0 d0 hdet
  have hγg : Int.gcd γ (u * Nat.gcd u S : ℕ) = 1 := gcd_one_of_inverse _ _ _ hγ
  have hqg : Int.gcd ((u : ℤ)*d0-1) (u * Nat.gcd u S : ℕ) = 1 :=
    gcd_ud_sub_one u (Nat.gcd u S) (Nat.gcd_dvd_left u S) d0
  have havg : ∀ h k : ℤ,
      ‖ruExp u S c0 v0 d0 h k‖ ≤
      C*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
        ((if k = 0 then Nat.gcd u S * Nat.gcd h.natAbs u
          else Nat.gcd k.natAbs (u * Nat.gcd u S) : ℕ) : ℝ)^(1/4 : ℝ) := by
    intro h k
    let G := if k = 0 then Nat.gcd u S * Nat.gcd h.natAbs u
      else Nat.gcd k.natAbs (u * Nat.gcd u S)
    let B := C*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ)
    have hb : ∀ j : ℕ, ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u)
        (γ*k*((u : ℤ)*d0-1))‖ ≤ B := by
      intro j
      exact norm_bound _ hm _ _ G (hG u (Nat.gcd u S) hu hs γ _ h k j hγg hqg)
    calc
      _ ≤ (Nat.gcd u S : ℝ)⁻¹ * ∑ j ∈ Finset.range (Nat.gcd u S),
          ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u) (γ*k*((u : ℤ)*d0-1))‖ := hcrt h k
      _ ≤ (Nat.gcd u S : ℝ)⁻¹ * ∑ _j ∈ Finset.range (Nat.gcd u S), B := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun j _ => hb j)
      _ = B := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt hs)), one_mul]
  constructor
  · intro h k hk
    simpa only [ite_eq_right hk] using havg h k
  · intro h _hh
    simpa using havg h 0

end RootcountJoins450

end CopiedN68Proof450

section CopiedRCAssembleFullRuBounds
namespace RootcountCAssembly
open RootcountCPlan
theorem fullRu_of (h1 : PointwiseK) (h2 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (h3 : CRTReduction)
    (h4 : GcdBounds) (h5 : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds)) : FullRuBounds := h5 h1 h2 h3 h4
end RootcountCAssembly

end CopiedRCAssembleFullRuBounds

section CopiedRCDFTBoxProof445
namespace RootcountCPlan
open scoped BigOperators

theorem normalized_inversion445 {m : ℕ} [NeZero m]
    (f : ZMod m → ℂ) (x : ZMod m) :
    f x = ∑ h : ZMod m, normalizedDFT f h * ZMod.stdAddChar (h*x) := by
  have hi := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul] at hi
  calc
    f x = (m : ℂ)⁻¹ * ∑ h : ZMod m, ZMod.stdAddChar (h*x) * ZMod.dft f h := hi.symm
    _ = ∑ h : ZMod m, normalizedDFT f h * ZMod.stdAddChar (h*x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      simp only [normalizedDFT]
      ring

theorem dftBoxIdentity445 : DFTBoxIdentity := by
  intro m _inst M p s t
  have hc : (cycCount p s t : ℂ) =
      ∑ i : Fin M, cycIndicator s (p i).1 * cycIndicator t (p i).2 := by
    classical
    calc
      (cycCount p s t : ℂ) =
          ∑ _i ∈ Finset.univ.filter (fun i => (p i).1 ∈ s ∧ (p i).2 ∈ t), (1 : ℂ) := by
        simp [cycCount]
      _ = ∑ i : Fin M, if (p i).1 ∈ s ∧ (p i).2 ∈ t then (1 : ℂ) else 0 := by
        rw [Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp only [cycIndicator]
        split_ifs <;> simp_all
  rw [hc]
  calc
    (∑ i : Fin M, cycIndicator s (p i).1 * cycIndicator t (p i).2) =
        ∑ i : Fin M, ∑ h : ZMod m, ∑ k : ZMod m,
          normalizedDFT (cycIndicator s) h * normalizedDFT (cycIndicator t) k *
            ZMod.stdAddChar (h*(p i).1+k*(p i).2) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [normalized_inversion445 (cycIndicator s) (p i).1,
        normalized_inversion445 (cycIndicator t) (p i).2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _hk
      simp only [cycExp, Finset.mul_sum]

end RootcountCPlan

end CopiedRCDFTBoxProof445

section CopiedInterval443
namespace RootcountCPlan
open scoped BigOperators

-- This rewrite follows the independently audited ProbeB1 calculation (n56 audit evidence).
lemma interval_image {m : ℕ} [NeZero m] (a : ZMod m) (L : ℕ) :
    cycInterval a L = (Finset.range L).image (fun j : ℕ => a + (j : ZMod m)) := by
  classical
  ext x
  simp [cycInterval, eq_neg_add_iff_add_eq]

lemma interval_inj {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    Set.InjOn (fun j : ℕ => a + (j : ZMod m)) (Finset.range L) := by
  intro i hi j hj hij
  have hc : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
  have he := (ZMod.natCast_eq_natCast_iff' i j m).mp hc
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hL),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hL)] at he

lemma interval_card {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    (cycInterval a L).card = L := by
  classical
  rw [interval_image, Finset.card_image_of_injOn (interval_inj a hL), Finset.card_range]

lemma char_norm {m : ℕ} [NeZero m] (h : ZMod m) : ‖ZMod.stdAddChar h‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma interval_dft {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ} (hL : L ≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) h =
      (m : ℂ)⁻¹ * ZMod.stdAddChar (-(a*h)) *
        ∑ j ∈ Finset.range L, ZMod.stdAddChar (-h) ^ j := by
  classical
  have hs : ZMod.dft (cycIndicator (cycInterval a L)) h =
      ∑ x ∈ cycInterval a L, ZMod.stdAddChar (-(x*h)) := by
    simp only [ZMod.dft_apply, cycIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [normalizedDFT, hs, interval_image, Finset.sum_image (interval_inj a hL)]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show -((a + (j : ZMod m))*h) = -(a*h) + j • (-h) by simp [add_mul, nsmul_eq_mul]; ring]
  rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]

lemma interval_zero {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) 0 = (L : ℂ)/(m : ℂ) := by
  rw [interval_dft a 0 hL]
  simp [div_eq_mul_inv, mul_comm]

lemma interval_triangle {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ} (hL : L ≤ m) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤ (L : ℝ)/m := by
  rw [interval_dft a h hL, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    char_norm, mul_one]
  calc
    (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range L, ZMod.stdAddChar (-h)^j‖ ≤
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range L, ‖ZMod.stdAddChar (-h)^j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (L : ℝ)/m := by simp [norm_pow, char_norm, div_eq_mul_inv, mul_comm]

lemma char_gap {m : ℕ} [NeZero m] (h : ZMod m) :
    4*(h.valMinAbs.natAbs : ℝ)/(m : ℝ) ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmn : (m : ℝ) ≠ 0 := ne_of_gt hm
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  let x : ℝ := Real.pi * (h.valMinAbs : ℝ) / m
  have hab : |(h.valMinAbs : ℝ)| = (h.valMinAbs.natAbs : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs h.valMinAbs).symm
  have hx : |x| ≤ Real.pi / 2 := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, hab]
    rw [div_le_iff₀ hm]
    have hb : (h.valMinAbs.natAbs : ℝ) * 2 ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_right 2 (ZMod.natAbs_valMinAbs_le h))
        (Nat.div_mul_le_self m 2))
    nlinarith [Real.pi_pos]
  have hj := Real.mul_abs_le_abs_sin hx
  have hc : ZMod.stdAddChar h = Complex.exp (Complex.I * (2*x : ℝ)) := by
    rw [← ZMod.coe_valMinAbs h, ZMod.stdAddChar_coe]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hc, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*x)/2 = x by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hax : |x| = Real.pi * (h.valMinAbs.natAbs : ℝ) / m := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, hab]
  rw [hax] at hj
  have hi : 2/Real.pi*(Real.pi*(h.valMinAbs.natAbs : ℝ)/m) =
      2*(h.valMinAbs.natAbs : ℝ)/m := by field_simp
  rw [hi] at hj
  calc
    4*(h.valMinAbs.natAbs : ℝ)/m = 2*(2*(h.valMinAbs.natAbs : ℝ)/m) := by ring
    _ ≤ 2*|Real.sin x| := mul_le_mul_of_nonneg_left hj (by norm_num)

lemma interval_frequency {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ}
    (hL : L ≤ m) (hh : h ≠ 0) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
      1/(2*(h.valMinAbs.natAbs : ℝ)) := by
  classical
  let z : ℂ := ZMod.stdAddChar (-h)
  let G : ℂ := ∑ j ∈ Finset.range L, z^j
  have hz : ‖z‖ = 1 := char_norm (-h)
  have hA : (0 : ℝ) < h.valMinAbs.natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero h).not.mpr hh))
  have hg : G*(z-1) = z^L-1 := geom_sum_mul z L
  have hn : ‖G‖*‖z-1‖ ≤ 2 := by
    calc
      ‖G‖*‖z-1‖ = ‖G*(z-1)‖ := (norm_mul _ _).symm
      _ = ‖z^L-1‖ := congrArg norm hg
      _ ≤ ‖z^L‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  have hb : ‖G‖*(4*(h.valMinAbs.natAbs : ℝ)/m) ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show
      4*(h.valMinAbs.natAbs : ℝ)/m ≤ ‖z-1‖ from by
        simpa only [z, ZMod.natAbs_valMinAbs_neg] using char_gap (-h)) (norm_nonneg G)) hn
  rw [interval_dft a h hL, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    char_norm, mul_one]
  change (m : ℝ)⁻¹ * ‖G‖ ≤ 1/(2*(h.valMinAbs.natAbs : ℝ))
  apply (le_div_iff₀ (by positivity : 0 < 2*(h.valMinAbs.natAbs : ℝ))).mpr
  calc
    (m : ℝ)⁻¹*‖G‖*(2*(h.valMinAbs.natAbs : ℝ)) =
      (‖G‖*(4*(h.valMinAbs.natAbs : ℝ)/m))/2 := by ring
    _ ≤ 1 := by linarith

theorem intervalDFTBound443 : IntervalDFTBound := by
  intro m _inst a L hL
  refine ⟨interval_zero a hL, ?_⟩
  intro h hh
  exact le_min (interval_triangle a h hL) (interval_frequency a h hL hh)

end RootcountCPlan

end CopiedInterval443

section CopiedHarmonic443
namespace RootcountCPlan
open scoped BigOperators

lemma multiples_harmonic443 (d N : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.Icc 1 N, if d ∣ k then (d : ℝ)/(k : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
  classical
  let K := (Finset.Icc 1 N).filter (fun k : ℕ => d ∣ k)
  have hk (k : ℕ) (h : k ∈ K) : 1 ≤ k ∧ k ≤ N ∧ d ∣ k := by
    rcases Finset.mem_filter.mp h with ⟨h1,h2⟩
    exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2, h2⟩
  have hi : Set.InjOn (fun k : ℕ => k/d) K := by
    intro k hk1 l hl1 he
    calc
      k = d*(k/d) := (Nat.mul_div_cancel' (hk k hk1).2.2).symm
      _ = d*(l/d) := congrArg (fun q : ℕ => d*q) he
      _ = l := Nat.mul_div_cancel' (hk l hl1).2.2
  have hs : K.image (fun k : ℕ => k/d) ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k,hk1,rfl⟩
    have hk1' := hk k hk1
    have hn : k/d ≠ 0 := by
      intro he
      have heq := Nat.mul_div_cancel' hk1'.2.2
      rw [he, mul_zero] at heq
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
      le_trans (Nat.div_le_self k d) hk1'.2.1⟩
  calc
    (∑ k ∈ Finset.Icc 1 N, if d ∣ k then (d : ℝ)/(k : ℝ) else 0) =
        ∑ k ∈ K, (d : ℝ)/(k : ℝ) := (Finset.sum_filter _ _).symm
    _ = ∑ j ∈ K.image (fun k : ℕ => k/d), 1/(j : ℝ) := by
      rw [Finset.sum_image hi]
      apply Finset.sum_congr rfl
      intro k hk1
      have he : (k : ℝ) = (d : ℝ)*((k/d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hk k hk1).2.2).symm
      rw [he]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    _ ≤ ∑ j ∈ Finset.Icc 1 N, 1/(j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

theorem harmonicGCD443 : HarmonicGCD := by
  classical
  intro m N hm
  have hm0 : m ≠ 0 := by omega
  calc
    (∑ k ∈ Finset.Icc 1 N, (Nat.gcd k m : ℝ)/(k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
          if d ∣ k then (d : ℝ)/(k : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro k _hk
      have hg : Nat.gcd k m ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m, hm0⟩
      have ht := Finset.single_le_sum
        (f := fun d : ℕ => if d ∣ k then (d : ℝ)/(k : ℝ) else 0)
        (by intro d _hd; split_ifs <;> positivity) hg
      simpa only [ite_eq_left (Nat.gcd_dvd_left k m)] using ht
    _ = ∑ d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 N,
          if d ∣ k then (d : ℝ)/(k : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact multiples_harmonic443 d N (Nat.pos_of_mem_divisors hd)
    _ = (m.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]

end RootcountCPlan

end CopiedHarmonic443
end


-- 原模块 RCWeightedCyclicCounting
section
namespace RootcountCPlan
open scoped BigOperators

def WeightedCyclicCounting : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ u S : ℕ, ∀ [NeZero (u*S)], 1 ≤ u → 1 ≤ S → ∀ M : ℕ,
  ∀ p : Fin M → ZMod (u*S) × ZMod (u*S), ∀ K : ℝ, 0 ≤ K →
  (∀ h k : ℤ, 0 < max |h| |k| → max |h| |k| ≤ ((u*S/2 : ℕ) : ℤ) →
    ‖cycExp p (h : ZMod (u*S)) (k : ZMod (u*S))‖ ≤ K *
      (if k = 0 then ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ)
        else (Nat.gcd k.natAbs (u * Nat.gcd u S) : ℝ)^(1/4 : ℝ))) →
  ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C*K*(tau3 (u * Nat.gcd u S) : ℝ)*(Nat.gcd u S : ℝ)^(1/4 : ℝ)*
        (2+Real.log ((u*S : ℕ) : ℝ))^2

end RootcountCPlan
end


-- 原模块 RCLogAbsorption
section
namespace RootcountCPlan
open scoped BigOperators

def LogAbsorption : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
  (2+Real.log x)^2 ≤ C*x^(1/25 : ℝ)

end RootcountCPlan
end


-- 原模块 RCFiberEstimate
section
namespace RootcountCPlan
open scoped BigOperators

def FiberEstimate : Prop := ∃ CF : ℝ, 0 ≤ CF ∧
  ∀ B : ℝ, 2 ≤ B → ∀ u S : ℕ, 1 ≤ u → Squarefree S → ∀ g0 : SL S,
  (u : ZMod S) = g0 0 0 → ∀ a2 b2 a3 b3 : ℝ,
  1 ≤ a2 → a2 ≤ b2 → b2 ≤ 16 → 0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 →
  ∀ I2 I3 : Set ℝ, Between a2 b2 I2 → Between a3 b3 I3 → I3 ⊆ Set.Ico 0 1 →
    (fiber B u S g0 I2 I3).Finite ∧
    |(Nat.card (fiber B u S g0 I2 I3) : ℝ) -
      B*(b2-a2)*(b3-a3)/(S : ℝ)^2*Rootcount.primeWeight u S| ≤
      CF*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2

end RootcountCPlan
end
