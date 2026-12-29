module

public import Erdos332.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-! ## A　图样与平移 -/

noncomputable section PatternAppendix

open Finset Filter Topology
namespace Erdos332

theorem far_pair {A : Set ℕ} {d : ℤ} (hd : d ∈ D_A A) (B : ℕ) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d ∧ B < a ∧ B < b := by
  have hinf : Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = d} := hd
  let N := B + d.natAbs + 1
  obtain ⟨⟨a,b⟩,hp,hn⟩ := hinf.exists_notMem_finset (range N ×ˢ range N)
  obtain ⟨ha,hb,he⟩ := hp
  simp only [mem_product,mem_range,N] at hn
  dsimp at ha hb he
  exact ⟨a,b,ha,hb,he,by omega,by omega⟩

def problemSet (A : Set ℕ) : Set ℤ :=
  {d : ℤ | Set.Infinite {(a,b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d}}

def target (A : Set ℕ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ problemSet A, z ≤ s ∧ s < z + (M : ℤ)

theorem match_original (A : Set ℕ) : D_A A = problemSet A := by
  rfl

def widthAt (t : ℕ) : ℕ := t.unpair.1 + 1
def offset : ℕ → ℕ
  | 0 => 0
  | t+1 => offset t + widthAt t + t + 1

theorem offset_mono : StrictMono offset :=
  strictMono_nat_of_lt_succ (fun t => by rw [offset];omega)

theorem offset_ge (t : ℕ) : t ≤ offset t := by
  induction t with
  | zero => omega
  | succ t ih => rw [offset];omega

theorem tail_clique (A : Set ℕ) (S : Finset ℕ) :
    ∃ C : ℕ, ∀ u ≥ C, ∀ x ∈ S, ∀ y ∈ S, u+x ∈ A → u+y ∈ A → (x:ℤ)-y ∈ D_A A := by
  have aux (x y : ℕ) : ∃ C : ℕ, ∀ u ≥ C, u+x ∈ A → u+y ∈ A → (x:ℤ)-y ∈ D_A A := by
    by_cases hd : (x:ℤ)-y ∈ D_A A
    · exact ⟨0,fun _ _ _ _ => hd⟩
    have hf : Set.Finite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧
          (p.1:ℤ)-p.2 = (x:ℤ)-y} := Set.not_infinite.mp hd
    obtain ⟨B,hB⟩ := (hf.image Prod.snd).bddAbove
    refine ⟨B+1,fun u hu hx hy => ?_⟩
    have h : u+y ≤ B := hB ⟨(u+x,u+y),⟨hx,hy,by dsimp;omega⟩,rfl⟩
    omega
  choose c hc using aux
  refine ⟨S.sup (fun x => S.sup (c x)), fun u hu x hx y hy => hc x y u ?_⟩
  exact le_trans (le_sup (f:=c x) hy)
    (le_trans (le_sup (f:=fun x => S.sup (c x)) hx) hu)

def GapAtMost (D : Set ℤ) (M : ℕ) :=
  ∀ z : ℤ, ∃ s ∈ D, z ≤ s ∧ s < z + (M:ℤ)

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

/-- 一个图样可以在每个集合中移到任意远处。各集合的平移量可不同。
只规定被选中的点必须出现，未选中的位置不受约束。 -/
def Appears (A : ι → Set ℕ) (T : Finset ℕ) :=
  ∀ i : ι, ∀ C : ℕ, ∃ u ≥ C, ∀ x ∈ T, u+x ∈ A i

open Classical in
def masks (A : ι → Set ℕ) (F : Finset ℕ) : Finset (Finset ℕ) :=
  F.powerset.filter (fun T => T.Nonempty ∧ Appears A T)

def complexity (A : ι → Set ℕ) (F : Finset ℕ) := (masks A F).card
def commonD (A : ι → Set ℕ) : Set ℤ := {d | ∀ i : ι, d ∈ D_A (A i)}

theorem mask_mem {A : ι → Set ℕ} {F T : Finset ℕ} :
    T ∈ masks A F ↔ T ⊆ F ∧ T.Nonempty ∧ Appears A T := by
  classical
  simp only [masks,mem_filter,mem_powerset]

theorem mask_pair (A : ι → Set ℕ) (x y : ℕ) :
    Appears A {x,y} ↔ (x:ℤ)-y ∈ commonD A := by
  constructor
  · intro h i
    obtain ⟨C,hC⟩ := tail_clique (A i) {x,y}
    obtain ⟨u,hu,he⟩ := h i C
    exact hC u hu x (by simp) y (by simp) (he x (by simp)) (he y (by simp))
  · intro h i C
    obtain ⟨a,b,ha,hb,he,hu,_⟩ := far_pair (h i) (C+x)
    refine ⟨a-x,by omega,?_⟩
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · rwa [show a-w+w = a by omega]
    · rwa [show a-x+w = b by omega]

theorem mask_diff {A : ι → Set ℕ} {F T : Finset ℕ} (h : T ∈ masks A F)
    {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) : (x:ℤ)-y ∈ commonD A := by
  apply (mask_pair A _ _).mp
  intro i C
  obtain ⟨u,hu,he⟩ := (mask_mem.mp h).2.2 i C
  exact ⟨u,hu,fun w hw => he w ((insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩ :
    ({x,y} : Finset ℕ) ⊆ T) hw)⟩

theorem slab_card (L a : ℕ) : (slab L a).card = L := by
  simp [slab]

theorem sample_size {L : ℕ} {S : Finset ℕ} (hs : Apart L S) :
    (sample L S).card = S.card*L := by
  have hdis : (S:Set ℕ).PairwiseDisjoint (slab L) := by
    intro a ha b hb he
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hx,hx₁⟩ := mem_Ico.mp hx
    obtain ⟨hx',hx₂⟩ := mem_Ico.mp hx'
    rcases lt_or_gt_of_ne he with h|h
    · have := hs a ha b hb h;omega
    · have := hs b hb a ha h;omega
  simp [sample,card_biUnion hdis,slab_card]

def room (L : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.filter (fun x => slab L x ⊆ F)

theorem room_mem {x L : ℕ} {F : Finset ℕ} :
    x ∈ room L F ↔ x ∈ F ∧ slab L x ⊆ F := by
  simp only [room,mem_filter]

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

theorem sorted_doubleton {x y z w : ℕ} (h : ({x,y}:Finset ℕ) = {z,w})
    (h' : decide (x ≤ y) = decide (z ≤ w)) : x = z ∧ y = w := by
  have h₁ : x ∈ ({z,w} : Finset ℕ) := h ▸ mem_insert_self _ _
  have h₂ : y ∈ ({z,w} : Finset ℕ) := by rw [← h];simp
  have h₃ : z ∈ ({x,y} : Finset ℕ) := by rw [h];simp
  have h₄ : w ∈ ({x,y} : Finset ℕ) := by rw [h];simp
  have he : x ≤ y ↔ z ≤ w := by simpa using h'
  simp only [mem_insert,mem_singleton] at h₁ h₂ h₃ h₄
  omega

/-- 每个起点和每个能容纳 M 个连续位置的窗口确定一个图样。
一个图样至多有两种方向，每种方向至多对应 M 个窗口。 -/
theorem mask_quadratic {A : ι → Set ℕ} {M : ℕ} (h : GapAtMost (commonD A) M)
    (F : Finset ℕ) : F.card * (room M F).card ≤ complexity A F * (2*M) := by
  classical
  have aux (x y : ℕ) : ∃ z : ℕ, y ≤ z ∧ z < y+M ∧ Appears A {x,z} := by
    obtain ⟨d,hd,h₁,h₂⟩ := h ((x:ℤ)-y-M+1)
    refine ⟨((x:ℤ)-d).toNat,by omega,by omega,(mask_pair A _ _).mpr ?_⟩
    rwa [show (x:ℤ)-((x:ℤ)-d).toNat = d by omega]
  choose g hg using aux
  let code (a : ℕ × ℕ) : Finset ℕ × Bool × ℕ :=
    ({a.1,g a.1 a.2},decide (a.1 ≤ g a.1 a.2),g a.1 a.2-a.2)
  have hm : (F ×ˢ room M F).card ≤ (masks A F ×ˢ ((univ : Finset Bool) ×ˢ range M)).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨x,y⟩ ha
      obtain ⟨hx,hy⟩ := mem_product.mp ha
      obtain ⟨h₁,h₂,h₃⟩ := hg x y
      have hz := (room_mem.mp hy).2 (show g x y ∈ slab M y from mem_Ico.mpr ⟨h₁,h₂⟩)
      exact mem_product.mpr ⟨mask_mem.mpr ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hz⟩,
        insert_nonempty ..,h₃⟩,mem_product.mpr ⟨mem_univ _,mem_range.mpr (show g x y-y < M by omega)⟩⟩
    · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
      simp only [code,Prod.mk.injEq] at he
      obtain ⟨h₁,h₂,h₃⟩ := he
      obtain ⟨h₄,h₅⟩ := sorted_doubleton h₁ h₂
      have hy := (hg x y).1
      have hw := (hg v w).1
      exact Prod.ext h₄ (show y = w by omega)
  simpa [complexity,card_product] using hm

theorem room_in_sample {L m : ℕ} {S : Finset ℕ} (hs : Apart L S) (hm : 0 < m) (hle : m ≤ L) :
    S.card*(L-m+1) ≤ (room m (sample L S)).card := by
  have h : Apart (L-m+1) S := fun a ha b hb hab => by have := hs a ha b hb hab;omega
  rw [← sample_size h]
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,ht⟩ := mem_biUnion.mp hx
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp ht
  refine room_mem.mpr ⟨mem_biUnion.mpr ⟨a,ha,mem_Ico.mpr ⟨hx₁,by omega⟩⟩,?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
  exact mem_biUnion.mpr ⟨a,ha,mem_Ico.mpr ⟨by omega,by omega⟩⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

theorem distant_interval {A : ι → Set ℕ} (h : ¬ HasBoundedGaps (commonD A)) (R : ℕ) :
    ∃ b : ℕ, R < b ∧ ∀ z : ℤ, (b:ℤ)-R ≤ z → z ≤ b+R → z ∉ commonD A :=
  positive_hole (D:=commonD A) (fun _ hz i => neg_repeat (hz i)) h R

def Isolated (A : ι → Set ℕ) (L : ℕ) (S : Finset ℕ) :=
  Separated (commonD A) L S

theorem isolated_samples {A : ι → Set ℕ} (h : ¬ HasBoundedGaps (commonD A)) (L k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ Apart L S ∧ Isolated A L S :=
  separated_sample (D:=commonD A) (fun _ hz i => neg_repeat (hz i)) h L k

theorem isolated_masks {A : ι → Set ℕ} {L : ℕ} {S : Finset ℕ} (hi : Isolated A L S) :
    masks A (sample L S) = S.biUnion (fun a => masks A (slab L a)) := by
  ext T
  rw [mem_biUnion,mask_mem]
  constructor
  · rintro ⟨hsub,hn,ht⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨a,ha,hax⟩ := mem_biUnion.mp (hsub hx)
    refine ⟨a,ha,mask_mem.mpr ⟨?_,⟨x,hx⟩,ht⟩⟩
    intro y hy
    obtain ⟨b,hb,hby⟩ := mem_biUnion.mp (hsub hy)
    have hm := mask_mem.mpr ⟨hsub,⟨x,hx⟩,ht⟩
    rcases lt_trichotomy a b with h|h|h
    · exact (hi a ha b hb h x hax y hby (mask_diff hm hy hx)).elim
    · exact h.symm ▸ hby
    · exact (hi b hb a ha h y hby x hax (mask_diff hm hx hy)).elim
  · rintro ⟨a,ha,hT⟩
    obtain ⟨hs,hn,ht⟩ := mask_mem.mp hT
    exact ⟨fun x hx => mem_biUnion.mpr ⟨a,ha,hs hx⟩,hn,ht⟩

theorem mask_upper (A : ι → Set ℕ) (F : Finset ℕ) :
    complexity A F ≤ 2^F.card-1 := by
  have h : masks A F ⊆ F.powerset.erase ∅ := by
    intro T ht
    obtain ⟨hs,hn,_⟩ := mask_mem.mp ht
    exact mem_erase.mpr ⟨hn.ne_empty,mem_powerset.mpr hs⟩
  simpa [complexity,card_erase_of_mem (show (∅:Finset ℕ) ∈ F.powerset by simp)] using card_le_card h

theorem mask_linear {A : ι → Set ℕ} {L : ℕ} {S : Finset ℕ} (hi : Isolated A L S) :
    complexity A (sample L S) ≤ S.card*(2^L-1) := by
  unfold complexity
  rw [isolated_masks hi]
  apply card_biUnion_le_card_mul
  intro a _
  simpa [slab_card,complexity] using mask_upper A (slab L a)

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

/-- 对任意 k 个互不重叠的等长采样区间，非空图样数至少是 k²/2。 -/
theorem sample_quadratic {A : ι → Set ℕ} {M : ℕ} (hm : 0 < M)
    (h : GapAtMost (commonD A) M) (S : Finset ℕ) (hs : Apart M S) :
    S.card^2 ≤ 2*complexity A (sample M S) := by
  have hc := mask_quadratic h (sample M S)
  rw [sample_size hs] at hc
  have ht : S.card ≤ (room M (sample M S)).card := by
    simpa using room_in_sample hs hm le_rfl
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    M*S.card^2 = S.card*M*S.card := by ring
    _ ≤ S.card*M*(room M (sample M S)).card := Nat.mul_le_mul_left _ ht
    _ ≤ _ := hc.trans (by apply le_of_eq;ring)

/-- 只用集合上的有限图样总数定义候选条件，无需输入差集。 -/
def MaskTest (A : ι → Set ℕ) :=
  ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ S : Finset ℕ, S.card = k → Apart L S →
    k*(2^L-1) < complexity A (sample L S)

def QuadraticSamples (A : ι → Set ℕ) :=
  ∃ L : ℕ, 0 < L ∧ ∀ S : Finset ℕ, Apart L S →
    S.card^2 ≤ 2*complexity A (sample L S)

theorem quadratic_test {A : ι → Set ℕ} (hq : QuadraticSamples A) : MaskTest A := by
  obtain ⟨L,hl,h⟩ := hq
  let m := 2^L-1
  refine ⟨L,2*m+1,hl,by omega,fun S hs ha => ?_⟩
  have ht := h S ha
  rw [hs] at ht
  change (2*m+1)*m < _
  nlinarith

theorem test_implies_gaps {A : ι → Set ℕ} (ht : MaskTest A) : HasBoundedGaps (commonD A) := by
  obtain ⟨L,k,_,_,ht⟩ := ht
  by_contra h
  obtain ⟨S,hs,ha,hi⟩ := isolated_samples h L k
  have hu := mask_linear hi
  rw [hs] at hu
  exact (ht S hs ha).not_ge hu

theorem mask_equivalence (A : ι → Set ℕ) :
    (MaskTest A ↔ HasBoundedGaps (commonD A)) ∧
    (QuadraticSamples A ↔ HasBoundedGaps (commonD A)) := by
  have imp : HasBoundedGaps (commonD A) → QuadraticSamples A := by
    rintro ⟨M,hm,h⟩
    exact ⟨M,hm,sample_quadratic hm h⟩
  exact ⟨⟨test_implies_gaps,fun h => quadratic_test (imp h)⟩,
    ⟨fun h => test_implies_gaps (quadratic_test h),imp⟩⟩

/-- 只对单个 A 的非空图样总数作要求。 -/
def patternAnswer (A : Set ℕ) := MaskTest (fun _ : Unit => A)

theorem mask_332 (A : Set ℕ) : patternAnswer A ↔ target A := by
  have he : commonD (fun _ : Unit => A) = D_A A := by ext;simp [commonD]
  unfold patternAnswer
  rw [(mask_equivalence _).1,he]
  rfl

theorem mask_sufficient (A : Set ℕ) : patternAnswer A → HasBoundedGaps (D_A A) :=
  (mask_332 A).mp

/-! ## A　单集合的逆命题与增长分类 -/

theorem answer_as_family (A : Set ℕ) : erdos_332.answer A ↔ patternAnswer A := by
  have eq (F : Finset ℕ) : patterns A F = masks (fun _ : Unit => A) F := by
    classical
    ext T
    simp [patterns,masks,Recurs,Appears]
  simp only [erdos_332.answer,patternAnswer,MaskTest,complexity,eq]

theorem erdos_332_iff (A : Set ℕ) :
    erdos_332.answer A ↔ HasBoundedGaps (D_A A) :=
  ⟨erdos_332 A,fun h => (answer_as_family A).mpr ((mask_332 A).mpr h)⟩

/-- 在同一段长上，最小图样数除以段数所得比值无上界。
完全用自然数表述，避免对有限集合族作实数极限运算。 -/
def SuperlinearSamples (A : Set ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ c : ℕ, ∃ k : ℕ, 0 < k ∧
    ∀ S : Finset ℕ, S.card = k → Apart L S →
      k*c < complexity (fun _ : Unit => A) (sample L S)

theorem answer_iff_quadratic (A : Set ℕ) :
    erdos_332.answer A ↔ QuadraticSamples (fun _ : Unit => A) :=
  let h := mask_equivalence (fun _ : Unit => A)
  (answer_as_family A).trans (h.1.trans h.2.symm)

theorem answer_iff_superlinear (A : Set ℕ) :
    erdos_332.answer A ↔ SuperlinearSamples A := by
  constructor
  · intro h
    obtain ⟨L,hL,hq⟩ := (answer_iff_quadratic A).mp h
    refine ⟨L,hL,fun c => ⟨2*c+1,by omega,fun S hs ha => ?_⟩⟩
    have ht := hq S ha
    rw [hs] at ht
    nlinarith
  · rintro ⟨L,hL,h⟩
    obtain ⟨k,hk,hc⟩ := h (2^L-1)
    exact (answer_as_family A).mpr ⟨L,k,hL,hk,hc⟩

theorem failure_linear {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A)) (L k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ Apart L S ∧
      complexity (fun _ : Unit => A) (sample L S) ≤ k*(2^L-1) := by
  have he : commonD (fun _ : Unit => A) = D_A A := by ext;simp [commonD]
  rw [← he] at h
  obtain ⟨S,hs,ha,hi⟩ := isolated_samples h L k
  exact ⟨S,hs,ha,by simpa only [hs] using mask_linear hi⟩

theorem erdos_332_growth (A : Set ℕ) :
    SuperlinearSamples A ↔ HasBoundedGaps (D_A A) :=
  (answer_iff_superlinear A).symm.trans (erdos_332_iff A)

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

/-! ## B　固定参数的最优整数阈值 -/

/-- 彼此越来越远的长度为 L 的整段。 -/
def islands (L : ℕ) : Set ℕ := {x | ∃ n, offset n ≤ x ∧ x < offset n+L}

theorem islands_miss (L d : ℕ) (hd : L ≤ d) : (d:ℤ) ∉ D_A (islands L) := by
  intro h
  obtain ⟨a,b,⟨t,ha,ha'⟩,⟨v,hb,hb'⟩,he,_,hfar⟩ := far_pair h (offset (d+L)+L)
  have hlarge : d+L < v := by
    by_contra! hv
    have := offset_mono.monotone hv
    omega
  by_cases ht : t ≤ v
  · have := offset_mono.monotone ht
    omega
  · have hh := offset_mono.monotone (show v+1 ≤ t by omega)
    rw [offset] at hh
    omega

theorem islands_unbounded (L : ℕ) : ¬ target (islands L) := by
  rintro ⟨M,_,h⟩
  obtain ⟨z,hz,hl,_⟩ := h L
  apply islands_miss L z.toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ z)]

theorem islands_patterns {L : ℕ} {S : Finset ℕ} (hs : Apart L S) :
    S.card*(2^L-1) ≤ complexity (fun _ : Unit => islands L) (sample L S) := by
  let allT (a : ℕ) := (slab L a).powerset.erase ∅
  have sz (a : ℕ) : (allT a).card = 2^L-1 := by
    unfold allT
    rw [card_erase_of_mem (show (∅:Finset ℕ) ∈ (slab L a).powerset by simp),
      card_powerset,slab_card]
  have dis : (S : Set ℕ).PairwiseDisjoint allT := by
    intro a ha b hb he
    apply disjoint_left.mpr
    intro T h₁ h₂
    obtain ⟨hn,h₁⟩ := mem_erase.mp h₁
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨ha₁,ha₂⟩ := mem_Ico.mp (mem_powerset.mp h₁ hx)
    obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp (mem_powerset.mp (mem_erase.mp h₂).2 hx)
    rcases lt_or_gt_of_ne he with h|h
    · have := hs a ha b hb h;omega
    · have := hs b hb a ha h;omega
  have size : (S.biUnion allT).card = S.card*(2^L-1) := by
    rw [card_biUnion dis]
    simp [sz]
  rw [← size]
  apply card_le_card
  intro T ht
  obtain ⟨a,ha,hm⟩ := mem_biUnion.mp ht
  obtain ⟨hn,hp⟩ := mem_erase.mp hm
  have ht' := mem_powerset.mp hp
  refine mask_mem.mpr ⟨fun x hx => mem_biUnion.mpr ⟨a,ha,ht' hx⟩,
    nonempty_iff_ne_empty.mpr hn,?_⟩
  intro _ C
  have hv := offset_ge (C+a)
  refine ⟨offset (C+a)-a,by omega,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp (ht' hx)
  exact ⟨C+a,by omega,by omega⟩

def AtLeastPatterns (L k r : ℕ) (A : Set ℕ) :=
  ∀ S : Finset ℕ, S.card = k → Apart L S →
    r ≤ complexity (fun _ : Unit => A) (sample L S)

/-- 给定长度和段数，把保证有界间隙的图样数门槛降低一个单位就会失效。 -/
theorem sharp_number (L k r : ℕ) (hl : 0 < L) (hk : 0 < k) :
    (∀ A : Set ℕ, AtLeastPatterns L k r A → target A) ↔ k*(2^L-1) < r := by
  constructor
  · intro hall
    by_contra! he
    apply islands_unbounded L
    apply hall
    intro S hs ha
    exact he.trans (hs ▸ islands_patterns ha)
  · intro hr A ha
    exact (mask_332 A).mp ⟨L,k,hl,hk,fun S hs hp => hr.trans_le (ha S hs hp)⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

/-! ## C.1　任意采样集与连续段数 -/

/-- 与沿正方向平移一格有关的边界，基数等于有限集合的连续段数。 -/
def endsOf (F : Finset ℕ) := F.filter (fun x => x+1 ∉ F)

theorem room_boundary (F : Finset ℕ) (m : ℕ) :
    F.card ≤ (room m F).card + (endsOf F).card*m := by
  have hb : F ⊆ room m F ∪ ((endsOf F ×ˢ range m).image (fun p => p.1-p.2)) := by
    intro x hx
    by_cases he : slab m x ⊆ F
    · exact mem_union_left _ (room_mem.mpr ⟨hx,he⟩)
    apply mem_union_right
    obtain ⟨y,hy,hy'⟩ := not_subset.mp he
    obtain ⟨hl,hu⟩ := mem_Ico.mp hy
    have ih (z : ℕ) (hz : x ≤ z) (hn : z ∉ F) :
        ∃ t, x ≤ t ∧ t < z ∧ t ∈ F ∧ t+1 ∉ F := by
      induction z with
      | zero => exact (hn (by rwa [show x = 0 by omega] at hx)).elim
      | succ z ih =>
        have hz' : x ≤ z := by
          by_contra! hf
          exact hn ((show x = z+1 by omega) ▸ hx)
        by_cases hk : z ∈ F
        · exact ⟨z,hz',by omega,hk,hn⟩
        obtain ⟨t,h₁,h₂,h₃,h₄⟩ := ih hz' hk
        exact ⟨t,h₁,by omega,h₃,h₄⟩
    obtain ⟨t,ht,ht',h₁,h₂⟩ := ih y hl hy'
    exact mem_image.mpr ⟨(t,t-x),mem_product.mpr ⟨mem_filter.mpr ⟨h₁,h₂⟩,mem_range.mpr
      (by dsimp;omega)⟩,by dsimp;omega⟩
  apply (card_le_card hb).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add_left (by simpa only [card_product,card_range] using
    (card_image_le (s:=endsOf F ×ˢ range m) (f:=fun p => p.1-p.2))) _

theorem sample_boundary (L : ℕ) (S : Finset ℕ) :
    (endsOf (sample L S)).card ≤ S.card := by
  have hb : endsOf (sample L S) ⊆ S.image (fun x => x+L-1) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨a,ha,h₁⟩ := mem_biUnion.mp hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp h₁
    have ht : a+L ≤ i+1 := by
      by_contra! hh
      exact hn (mem_biUnion.mpr ⟨a,ha,mem_Ico.mpr ⟨by omega,hh⟩⟩)
    exact mem_image.mpr ⟨a,ha,by omega⟩
  exact (card_le_card hb).trans card_image_le

def QuadraticGrowth (A : ι → Set ℕ) :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ F : Finset ℕ,
    K*(endsOf F).card ≤ F.card → F.card^2 ≤ C * complexity A F

theorem global_growth {A : ι → Set ℕ} {M : ℕ} (_hm : 0 < M)
    (h : GapAtMost (commonD A) M) (F : Finset ℕ) (hf : 2*M*(endsOf F).card ≤ F.card) :
    F.card^2 ≤ 4*M * complexity A F := by
  have he := room_boundary F M
  have hle : F.card ≤ 2*(room M F).card := by nlinarith only [hf,he]
  have ht := mask_quadratic h F
  nlinarith only [ht,Nat.mul_le_mul_left F.card hle]

theorem slow_growth {A : ι → Set ℕ} (h : ¬ HasBoundedGaps (commonD A)) (K C N : ℕ) :
    ∃ F : Finset ℕ, N ≤ F.card ∧ K*(endsOf F).card ≤ F.card ∧
      C * complexity A F < F.card^2 := by
  let L := K+1
  let k := C*(2^L-1)+N+1
  obtain ⟨S,hs,ha,hi⟩ := isolated_samples h L k
  have hk : 0 < k := by unfold k;omega
  have hle : k ≤ (sample L S).card := by
    rw [sample_size ha,hs]
    exact Nat.le_mul_of_pos_right _ (by unfold L;omega)
  refine ⟨sample L S,le_trans (by unfold k;omega) hle,?_,?_⟩
  · rw [sample_size ha,mul_comm K]
    exact Nat.mul_le_mul (sample_boundary L S) (by unfold L;omega)
  · have ht := mask_linear hi
    rw [hs] at ht
    calc
      _ ≤ C*(k*(2^L-1)) := Nat.mul_le_mul_left _ ht
      _ = k*(C*(2^L-1)) := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_left (by unfold k;omega) hk
      _ ≤ _ := by rw [pow_two];exact Nat.mul_le_mul hle hle

theorem global_equivalence (A : ι → Set ℕ) :
    QuadraticGrowth A ↔ HasBoundedGaps (commonD A) := by
  constructor
  · rintro ⟨K,C,_,_,hf⟩
    by_contra h
    obtain ⟨F,_,hb,ht⟩ := slow_growth h K C 1
    exact ht.not_ge (hf F hb)
  · rintro ⟨M,hm,h⟩
    exact ⟨2*M,4*M,by omega,by omega,global_growth hm h⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332

variable {ι : Type*}

theorem full_complexity (F : Finset ℕ) :
    complexity (fun _ : Unit => (Set.univ : Set ℕ)) F = 2^F.card-1 := by
  have he : masks (fun _ : Unit => (Set.univ : Set ℕ)) F = F.powerset.erase ∅ := by
    ext T
    rw [mask_mem,mem_erase,mem_powerset]
    have ht : Appears (fun _ : Unit => (Set.univ : Set ℕ)) T :=
      fun _ C => ⟨C,le_rfl,fun _ _ => Set.mem_univ _⟩
    simp only [ht,true_and,nonempty_iff_ne_empty,and_comm]
  unfold complexity
  rw [he,card_erase_of_mem (show (∅:Finset ℕ) ∈ F.powerset by simp),card_powerset]

theorem strict_power (p k : ℕ) (hp : 1 < p) (hk : 2 ≤ k) : k*(p-1) < p^k-1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
    subst p
    have : 2*(2+q-1)+2 ≤ (2+q)^2 := by
      rw [show 2+q-1 = q+1 by omega]
      nlinarith
    omega
  | succ k hk ih =>
    have hpow : 1 ≤ p^k := Nat.one_le_pow _ _ (by omega)
    have ht := Nat.mul_le_mul_right (p-1) hpow
    rw [pow_succ,Nat.succ_mul]
    rw [one_mul] at ht
    have hx : p^k*p = p^k + p^k*(p-1) := by
      calc
        _ = p^k*(1+(p-1)) := by congr 1;omega
        _ = _ := by ring
    omega

/-- 至少取两段时，门槛可达到。 -/
theorem threshold_nonvacuous (L k : ℕ) (hl : 0 < L) (hk : 2 ≤ k) :
    AtLeastPatterns L k (k*(2^L-1)+1) Set.univ := by
  intro S hs ha
  rw [full_complexity,sample_size ha,hs,mul_comm k L,pow_mul]
  exact strict_power (2^L) k (one_lt_pow₀ (by decide) hl.ne') hk

/-- 当只有一个集合时，增长条件与原题结论等价。 -/
theorem growth_332 (A : Set ℕ) :
    (∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ F : Finset ℕ,
      K*(endsOf F).card ≤ F.card → F.card^2 ≤ C * complexity (fun _ : Unit => A) F) ↔
      HasBoundedGaps (D_A A) := by
  have he : commonD (fun _ : Unit => A) = D_A A := by ext;simp [commonD]
  rw [← he]
  exact global_equivalence _

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-! ## D　数位规则和加法进位 -/

/-- 低位先读。a 为第一层三进制数字，j 为同一位中允许的五进制数字。
状态可记录全部低位，分支选择不要求平稳或周期性。 -/
structure Rule (σ : Type*) where
  choices : σ → ℕ → Finset ℕ
  child : σ → ℕ → ℕ → σ
  small : ∀ s a, choices s a ⊆ range 5

inductive Word (q : ℕ) (P : Rule σ) : σ → ℕ → Prop where
  | nil (s) : Word q P s 0
  | cons {s a j n} (ha : a < 3) (hj : j ∈ P.choices s a)
      (ht : Word q P (P.child s a j) n) :
      Word q P s (q*a + 9*j + 45*n)

def RichDigits (P : Rule σ) (Q : Rule τ) :=
  ∀ s t a b, a < 3 → b < 3 → 5 < (P.choices s a).card + (Q.choices t b).card

def SharedDigit (P : Rule σ) (Q : Rule τ) :=
  ∀ s t, ∃ j : ℕ, j ∈ P.choices s 0 ∧ j ∈ Q.choices t 0 ∧ 0 < j

theorem digit_pigeonhole {U V : Finset ℕ} (hu : U ⊆ range 5) (hv : V ⊆ range 5)
    (hs : 5 < U.card + V.card) (r : ℕ) : ∃ j ∈ U, (r+j)%5 ∈ V := by
  let f (j : ℕ) := (r+j)%5
  have he : (U.image f).card = U.card := by
    apply card_image_iff.mpr
    intro i hi j hj hf
    have hi' := mem_range.mp (hu hi)
    have hj' := mem_range.mp (hu hj)
    unfold f at hf
    omega
  by_contra! h
  have hd : Disjoint (U.image f) V := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact h j hj
  have sub : U.image f ∪ V ⊆ range 5 := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · exact hv hx
  have := card_le_card sub
  rw [card_union_of_disjoint hd,he,card_range] at this
  omega

theorem common_tail {P : Rule σ} {Q : Rule τ} (hs : SharedDigit P Q) (C : ℕ) (s : σ) (t : τ) :
    ∃ x ≥ C, Word 1 P s x ∧ Word 3 Q t x := by
  induction C generalizing s t with
  | zero => exact ⟨0,le_rfl,.nil s,.nil t⟩
  | succ C ih =>
    obtain ⟨j,hj,hj',hp⟩ := hs s t
    obtain ⟨x,hx,h₁,h₂⟩ := ih (P.child s 0 j) (Q.child t 0 j)
    refine ⟨9*j+45*x,by omega,?_,?_⟩
    · simpa using Word.cons (q:=1) (a:=0) (by decide) hj h₁
    · simpa using Word.cons (q:=3) (a:=0) (by decide) hj' h₂

theorem word_translation {P : Rule σ} {Q : Rule τ} (hr : RichDigits P Q)
    (hs : SharedDigit P Q) (n C : ℕ) (s : σ) (t : τ) :
    ∃ x ≥ C, Word 1 P s x ∧ Word 3 Q t (x+n) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n; exact common_tail hs C s t
    let a := 2-(n+2)%3
    let b := ((n+2)%9)/3
    let r := (n+2)/9
    have ha : a < 3 := by unfold a;omega
    have hb : b < 3 := by unfold b;omega
    have he : n+a = 3*b+9*r := by unfold a b r;omega
    obtain ⟨j,hj,hk⟩ := digit_pigeonhole (P.small s a) (Q.small t b) (hr s t a b ha hb) r
    let k := (r+j)%5
    let m := (r+j)/5
    have hj' := mem_range.mp (P.small _ _ hj)
    have hm : m < n := by unfold m r;omega
    obtain ⟨x,hx,h₁,h₂⟩ := ih m hm (P.child s a j) (Q.child t b k)
    refine ⟨1*a+9*j+45*x,by omega,Word.cons ha hj h₁,?_⟩
    rw [show 1*a+9*j+45*x+n = 3*b+9*k+45*(x+m) by unfold k m;omega]
    exact Word.cons hb hk h₂

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-- 每个被数字规则选中的格子至少有一个点。未对其他点施加限制。 -/
def Fills (m : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (A : Set ℕ) :=
  ∀ x : ℕ, Word 1 P s x ∨ Word 3 Q t x → ∃ e < m, m*x+e ∈ A

/-- 从有限种位置的任意远实现中提取同一种反复出现的图样。 -/
theorem select_mask {F G : Finset ℕ} {A : Set ℕ}
    (h : ∀ C : ℕ, ∃ u ≥ C, ∃ a ∈ F, ∃ b ∈ G, u+a ∈ A ∧ u+b ∈ A) :
    ∃ a ∈ F, ∃ b ∈ G, Appears (fun _ : Unit => A) {a,b} := by
  by_contra! hn
  have ev (a b : ℕ) : ∃ C : ℕ, ∀ u ≥ C, a ∈ F → b ∈ G → u+a ∈ A → u+b ∉ A := by
    by_contra! he
    obtain ⟨_,_,ha,hb,_⟩ := he 0
    apply hn a ha b hb
    intro _ C
    obtain ⟨u,hu,_,_,h₁,h₂⟩ := he C
    refine ⟨u,hu,?_⟩
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  choose c hc using ev
  obtain ⟨u,hu,a,ha,b,hb,h₁,h₂⟩ := h (F.sup (fun a => G.sup (c a)))
  have ht : c a b ≤ u :=
    (le_sup (f:=c a) hb).trans ((le_sup (f:=fun a => G.sup (c a)) ha).trans hu)
  exact hc a b u ht ha hb h₁ h₂

theorem digit_mask {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m)
    (ha : Fills m P Q s t A) (v w : ℕ) (hvw : v ≤ w) :
    ∃ a ∈ slab (2*m) v, ∃ b ∈ slab (2*m) w, Appears (fun _ : Unit => A) {a,b} := by
  apply select_mask
  intro C
  let d := (w-v)/m
  let r := (w-v)%m
  obtain ⟨x,hx,h₁,h₂⟩ := word_translation hr hs d (C+w) s t
  obtain ⟨i,hi,hi'⟩ := ha x (Or.inl h₁)
  obtain ⟨j,hj,hj'⟩ := ha (x+d) (Or.inr h₂)
  have hd : m*d+r = w-v := Nat.div_add_mod _ _
  have hl : r < m := Nat.mod_lt _ hm
  have hb : x ≤ m*x := Nat.le_mul_of_pos_left _ hm
  refine ⟨m*x-(v+r),by omega, v+r+i,mem_Ico.mpr ⟨by omega,by omega⟩,
    w+j,mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩
  · rwa [show m*x-(v+r)+(v+r+i) = m*x+i by omega]
  · rwa [show m*x-(v+r)+(w+j) = m*(x+d)+j by rw [Nat.mul_add];omega]

theorem digit_pair {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m)
    (ha : Fills m P Q s t A) (v w : ℕ) :
    ∃ a ∈ slab (2*m) v, ∃ b ∈ slab (2*m) w, Appears (fun _ : Unit => A) {a,b} := by
  rcases le_total v w with h|h
  · exact digit_mask hr hs hm ha v w h
  obtain ⟨a,ha',b,hb',ht⟩ := digit_mask hr hs hm ha w v h
  exact ⟨b,hb',a,ha',by rwa [Finset.pair_comm]⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

theorem unique_slab {L : ℕ} {S : Finset ℕ} (hs : Apart L S)
    {x a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ slab L a) (hy : x ∈ slab L b) :
    a = b := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hy
  rcases lt_trichotomy a b with h|h|h
  · have := hs a ha b hb h;omega
  · exact h
  · have := hs b hb a ha h;omega

theorem count_codes {A : Set ℕ} {S U : Finset ℕ} {L : ℕ} (hs : Apart L S)
    (hu : U ⊆ S)
    (h : ∀ v ∈ U, ∀ w ∈ U, ∃ a ∈ slab L v, ∃ b ∈ slab L w,
      Appears (fun _ : Unit => A) {a,b}) :
    U.card^2 ≤ 2 * complexity (fun _ : Unit => A) (sample L S) := by
  classical
  have he (v w : ℕ) : ∃ a b : ℕ, v ∈ U → w ∈ U →
      a ∈ slab L v ∧ b ∈ slab L w ∧ Appears (fun _ : Unit => A) {a,b} := by
    by_cases ht : v ∈ U ∧ w ∈ U
    · obtain ⟨a,ha,b,hb,hc⟩ := h v ht.1 w ht.2
      exact ⟨a,b,fun _ _ => ⟨ha,hb,hc⟩⟩
    exact ⟨0,0,fun hv hw => (ht ⟨hv,hw⟩).elim⟩
  choose f g hg using he
  let code (z : ℕ × ℕ) : Bool × Finset ℕ :=
    (decide (f z.1 z.2 ≤ g z.1 z.2),{f z.1 z.2,g z.1 z.2})
  have ht : (U ×ˢ U).card ≤
      ((univ : Finset Bool) ×ˢ masks (fun _ : Unit => A) (sample L S)).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨v,w⟩ h₀
      obtain ⟨hv,hw⟩ := mem_product.mp h₀
      obtain ⟨ha,hb,hc⟩ := hg v w hv hw
      refine mem_product.mpr ⟨mem_univ _,mask_mem.mpr ⟨?_,insert_nonempty ..,hc⟩⟩
      exact insert_subset_iff.mpr ⟨mem_biUnion.mpr ⟨v,hu hv,ha⟩,
        singleton_subset_iff.mpr (mem_biUnion.mpr ⟨w,hu hw,hb⟩)⟩
    · rintro ⟨v,w⟩ h₁ ⟨x,y⟩ h₂ he
      obtain ⟨hv,hw⟩ := mem_product.mp h₁
      obtain ⟨hx,hy⟩ := mem_product.mp h₂
      obtain ⟨ha,hb,_⟩ := hg v w hv hw
      obtain ⟨ha',hb',_⟩ := hg x y hx hy
      simp only [code,Prod.mk.injEq] at he
      obtain ⟨hf,hg'⟩ := sorted_doubleton he.2 he.1
      rw [hf] at ha
      rw [hg'] at hb
      exact Prod.ext (unique_slab hs (hu hv) (hu hx) ha ha') (unique_slab hs (hu hw) (hu hy) hb hb')
  simpa [complexity,pow_two] using ht

theorem digit_lower_bound {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m)
    (ha : Fills m P Q s t A) (S : Finset ℕ) (hS : Apart (2*m) S) :
    S.card^2 ≤ 2 * complexity (fun _ : Unit => A) (sample (2*m) S) :=
  count_codes hS (Finset.Subset.refl S) (fun v _ w _ => digit_pair hr hs hm ha v w)

theorem digit_pattern {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m) (ha : Fills m P Q s t A) :
    patternAnswer A :=
  quadratic_test ⟨2*m,by omega,digit_lower_bound hr hs hm ha⟩

theorem digit_gaps {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m) (ha : Fills m P Q s t A) :
    HasBoundedGaps (D_A A) :=
  mask_sufficient _ (digit_pattern hr hs hm ha)

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

theorem word_top {q : ℕ} {P : Rule σ} {s : σ} {x : ℕ} (hq : q = 1 ∨ q = 3)
    (hx : Word q P s x) : ∃ a < 3, x%9 = q*a := by
  cases hx with
  | nil => exact ⟨0,by decide,by simp⟩
  | @cons s a j n ha _ _ =>
    refine ⟨a,ha,?_⟩
    rcases hq with rfl|rfl <;> omega

theorem word_cut {q : ℕ} {P : Rule σ} {s : σ} {x : ℕ} (hq : q = 1 ∨ q = 3)
    (hx : Word q P s x) (k : ℕ) : ∃ v, Word q P v (x/45^k) := by
  induction k generalizing s x with
  | zero => exact ⟨s,by simpa using hx⟩
  | succ k ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    cases hx with
    | nil s => exact ⟨s,by simp;exact Word.nil s⟩
    | @cons s a j n ha hj ht =>
      have hj' := mem_range.mp (P.small _ _ hj)
      have he : (q*a+9*j+45*n)/45 = n := by rcases hq with rfl|rfl <;> omega
      rw [he]
      exact ih ht

theorem no_same_band {q : ℕ} {P : Rule σ} {s t : σ} {x y : ℕ} (hq : q = 1 ∨ q = 3)
    (hx : Word q P s x) (hy : Word q P t y) (k : ℕ)
    (hl : x+4*45^k ≤ y) (hu : y < x+5*45^k) : False := by
  let d := 45^k
  have hd : 0 < d := by unfold d;positivity
  have hm (n : ℕ) : d*(n/d) ≤ n ∧ n < d*(n/d)+d := by
    have := Nat.div_add_mod n d
    have := Nat.mod_lt n hd
    omega
  have hb : x/d+4 ≤ y/d ∧ y/d ≤ x/d+5 := by
    change x+4*d ≤ y at hl
    change y < x+5*d at hu
    constructor
    · by_contra! h
      have h' := Nat.mul_le_mul_left d (show y/d+1 ≤ x/d+4 from h)
      nlinarith only [hl,h',(hm x).1,(hm y).2]
    · by_contra! h
      have h' := Nat.mul_le_mul_left d (show x/d+5+1 ≤ y/d from h)
      nlinarith only [hu,h',(hm x).2,(hm y).1]
  obtain ⟨u,hu'⟩ := word_cut hq hx k
  obtain ⟨v,hv'⟩ := word_cut hq hy k
  obtain ⟨a,ha,he⟩ := word_top hq hu'
  obtain ⟨b,hb',he'⟩ := word_top hq hv'
  change (x/d)%9 = q*a at he
  change (y/d)%9 = q*b at he'
  rcases hq with rfl|rfl <;> omega

/-- 两个数位集分别占据每格左右两半中的任意非空子集。 -/
def SplitCells (m : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (A : Set ℕ) :=
  Fills m P Q s t A ∧
  ∀ z ∈ A, (z%m < m/2 ∧ Word 1 P s (z/m)) ∨ (m/2 ≤ z%m ∧ Word 3 Q t (z/m))

theorem cut_separation {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) {u i j : ℕ} (hij : i < j)
    (hi : u + m*(5*45^i) ∈ A) (hj : u + m*(5*45^j) ∈ A) : False := by
  have hle : 5*45^i ≤ 45^j := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 45) hij)
    rw [pow_succ];omega
  have hp : 0 < 45^i := by positivity
  have hv := ha.2 _ hi
  have hw := ha.2 _ hj
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm] at hv hw
  rcases hv with ⟨hl,hu⟩|⟨hl,hu⟩ <;> rcases hw with ⟨hr,hv⟩|⟨hr,hv⟩
  · exact no_same_band (Or.inl rfl) hu hv j (by omega) (by omega)
  · omega
  · omega
  · exact no_same_band (Or.inr rfl) hu hv j (by omega) (by omega)

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

open Classical in
def bit (A : Set ℕ) (n : ℕ) := if n ∈ A then 1 else 0

def hits (A : Set ℕ) (u n : ℕ) := ∑ i ∈ range n, bit A (u+i)

theorem hits_add (A : Set ℕ) (u a b : ℕ) :
    hits A u (a+b) = hits A u a + hits A (u+a) b := by
  simp only [hits, sum_range_add, Nat.add_assoc]

theorem hits_le (A : Set ℕ) (u n : ℕ) : hits A u n ≤ n := by
  have h : hits A u n ≤ ∑ _i ∈ range n, 1 := by
    apply sum_le_sum
    intro i _
    unfold bit
    split <;> omega
  simpa using h

/-- 在所有足够远的平移位置，各偏移中至多一个命中 A。 -/
def SeparatedShifts (A : Set ℕ) (S : Finset ℕ) :=
  ∃ C : ℕ, ∀ u ≥ C, ∑ s ∈ S, bit A (u+s) ≤ 1

/-! ## C.3 与 D.3　有限平移、上 Banach 密度与分支门槛 -/

def PackingCondition (A : Set ℕ) :=
  ∃ k : ℕ, 0 < k ∧ ∀ S : Finset ℕ, S.card = k → ¬ SeparatedShifts A S

/-- 存在正的上 Banach 密度，直接用任意长区间的计数定义。 -/
def PositiveUB (A : Set ℕ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r * n ≤ (hits A u n:ℝ)

def DisjointTower (A : Set ℕ) :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ u i j : ℕ, i < j → u+f i ∈ A → u+f j ∉ A

theorem tower_split {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) : DisjointTower A := by
  refine ⟨fun i => m*(5*45^i),?_,fun _ _ _ h => cut_separation ha hm h⟩
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide : 1 < 45) hij) (by decide)) hm

theorem disjoint_finite {A : Set ℕ} (h : DisjointTower A) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ ∀ u, ∑ s ∈ S, bit A (u+s) ≤ 1 := by
  classical
  obtain ⟨f,hf,he⟩ := h
  refine ⟨(range k).image f,by rw [card_image_of_injective _ hf.injective,card_range],fun u => ?_⟩
  rw [sum_image hf.injective.injOn]
  simp only [bit,sum_boole,Nat.cast_id]
  by_contra! hh
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hh
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hne with h|h
  · exact he u i j h h₁ h₂
  · exact he u j i h h₂ h₁

theorem tower_no_packing {A : Set ℕ} (h : DisjointTower A) : ¬ PackingCondition A := by
  rintro ⟨k,_,hk⟩
  obtain ⟨S,hs,he⟩ := disjoint_finite h k
  exact hk S hs ⟨0,fun u _ => he u⟩

theorem tower_no_density {A : Set ℕ} (h : DisjointTower A) : ¬ PositiveUB A := by
  rintro ⟨r,hr,hg⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  have hp : 0 < (k:ℝ)*r-1 := sub_pos.mpr ((div_lt_iff₀ hr).mp hk)
  obtain ⟨S,hs,he⟩ := disjoint_finite h k
  let B := ∑ s ∈ S, s
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)/(k*r-1))
  obtain ⟨n,hn,u,hu⟩ := hg (N+1)
  have ht : ∑ s ∈ S, hits A (u+s) n ≤ n := by
    unfold hits
    rw [sum_comm]
    simpa using (sum_le_sum (s:=range n) (f:=fun j => ∑ s ∈ S, bit A (u+s+j))
      (g:=fun _ => 1) (fun j _ => by
        simp_rw [show ∀ s : ℕ, u+s+j = u+j+s by intro;omega]
        exact he _))
  have hl (s : ℕ) : hits A u n ≤ hits A (u+s) n + s := by
    have hv := hits_add A u s n
    rw [add_comm s n,hits_add] at hv
    have := hits_le A u s
    omega
  have hb := sum_le_sum (s:=S) (fun i _ => hl i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hs] at hb
  have hnat : k * hits A u n ≤ n + B := hb.trans (Nat.add_le_add_right ht _)
  have hreal : (k:ℝ)*hits A u n ≤ n + (B:ℝ) := by exact_mod_cast hnat
  have hlt := (div_lt_iff₀ hp).mp (hN.trans (show (N:ℝ) < n by exact_mod_cast
    (by omega : N < n)))
  nlinarith only [hlt,hreal,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ))]

theorem digit_application {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (hm : 0 < m) (ha : SplitCells m P Q s t A) :
    DisjointTower A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
    patternAnswer A ∧ HasBoundedGaps (D_A A) := by
  have hh := tower_split ha hm
  have hp := digit_pattern hr hs hm ha.1
  exact ⟨hh,tower_no_density hh,tower_no_packing hh,hp,mask_sufficient A hp⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

def planted (m : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (f g : ℕ → ℕ) : Set ℕ :=
  {z | (∃ x : ℕ, Word 1 P s x ∧ z = m*x+f x) ∨ (∃ x : ℕ, Word 3 Q t x ∧ z = m*x+g x)}

theorem split_planted {m : ℕ} (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ)
    {f g : ℕ → ℕ} (hf : ∀ x, f x < m/2) (hg : ∀ x, m/2 ≤ g x ∧ g x < m) :
    SplitCells m P Q s t (planted m P Q s t f g) := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (hg 0).2
  constructor
  · intro x hx
    rcases hx with h|h
    · exact ⟨f x,by have := hf x;omega, Or.inl ⟨x,h,rfl⟩⟩
    · exact ⟨g x,(hg x).2,Or.inr ⟨x,h,rfl⟩⟩
  · rintro z (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · have h := hf x
      have he : f x < m := by omega
      left
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm,
        Nat.mod_eq_of_lt he,Nat.div_eq_of_lt he,zero_add]
      exact ⟨h,hx⟩
    · obtain ⟨h,he⟩ := hg x
      right
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm,
        Nat.mod_eq_of_lt he,Nat.div_eq_of_lt he,zero_add]
      exact ⟨h,hx⟩

def BranchMin (P : Rule σ) (a : ℕ) :=
  ∀ s i, i < 3 → a ≤ (P.choices s i).card

theorem enough_choices {a b : ℕ} {P : Rule σ} {Q : Rule τ}
    (hp : BranchMin P a) (hq : BranchMin Q b) (h : 7 ≤ a+b) :
    RichDigits P Q ∧ SharedDigit P Q := by
  have lower (s : σ) (t : τ) (i j : ℕ) (hi : i < 3) (hj : j < 3) :=
    h.trans (Nat.add_le_add (hp s i hi) (hq t j hj))
  refine ⟨fun s t i j hi hj => by have := lower s t i j hi hj;omega,fun s t => ?_⟩
  let U := P.choices s 0
  let V := Q.choices t 0
  have hu : (U ∪ V).card ≤ 5 := by
    have sub : U ∪ V ⊆ range 5 := union_subset (P.small _ _) (Q.small _ _)
    simpa using card_le_card sub
  have hv : 7 ≤ U.card+V.card := lower s t 0 0 (by decide) (by decide)
  have he := card_union_add_card_inter U V
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (U ∩ V).card by omega)
  obtain ⟨hi₁,hi₂⟩ := mem_inter.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_inter.mp hj
  by_cases hz : i = 0
  · exact ⟨j,hj₁,hj₂,by omega⟩
  · exact ⟨i,hi₁,hi₂,by omega⟩

theorem flexible_examples {m a b : ℕ} {P : Rule σ} {Q : Rule τ} (s : σ) (t : τ)
    (hp : BranchMin P a) (hq : BranchMin Q b) (h : 7 ≤ a+b)
    {f g : ℕ → ℕ} (hf : ∀ x, f x < m/2) (hg : ∀ x, m/2 ≤ g x ∧ g x < m) :
    let A := planted m P Q s t f g
    DisjointTower A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
    patternAnswer A ∧ HasBoundedGaps (D_A A) := by
  obtain ⟨hr,hs⟩ := enough_choices hp hq h
  exact digit_application hr hs (by have := hf 0;omega) (split_planted P Q s t hf hg)

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-- 两个规则在低三进制部分取零时，不能共同选中任意非零高数位。 -/
def NoShared (P : Rule σ) (Q : Rule τ) :=
  ∀ s t j, j ∈ P.choices s 0 → j ∈ Q.choices t 0 → j = 0

theorem unique_overlap {P : Rule σ} {Q : Rule τ} (hd : NoShared P Q)
    {s : σ} {t : τ} {x y : ℕ} (hx : Word 1 P s x) (hy : Word 3 Q t y) (he : x = y) :
    x = 0 := by
  induction hx generalizing y t with
  | nil => rfl
  | @cons s a j n ha hj ht ih =>
    cases hy with
    | nil => exact he
    | @cons t b l r hb hl hr =>
      have hj' := mem_range.mp (P.small _ _ hj)
      have hl' := mem_range.mp (Q.small _ _ hl)
      have ha₀ : a = 0 := by omega
      have hb₀ : b = 0 := by omega
      have he' : l = j := by omega
      subst a b l
      have := hd s t j hj hl
      have := ih hr (by omega)
      omega

theorem close_digits {P : Rule σ} {Q : Rule τ} (hd : NoShared P Q)
    {s : σ} {t : τ} {x y : ℕ} (hx : Word 1 P s x) (hy : Word 3 Q t y)
    (h₁ : x ≤ y+1) (h₂ : y ≤ x+1) : x < 45 ∧ y < 45 := by
  cases hx with
  | nil => omega
  | @cons s a j n ha hj ht =>
    cases hy with
    | nil => omega
    | @cons t b l r hb hl hr =>
      have hj' := mem_range.mp (P.small _ _ hj)
      have hl' := mem_range.mp (Q.small _ _ hl)
      have he : n = r := by omega
      have := unique_overlap hd ht hr he
      omega

theorem cross_small {P : Rule σ} {Q : Rule τ} (hd : NoShared P Q)
    {s : σ} {t : τ} {x y : ℕ} (hx : Word 1 P s x) (hy : Word 3 Q t y)
    (k : ℕ) (h₁ : x ≤ y+45^k) (h₂ : y ≤ x+45^k) : x < 45^(k+1) ∧ y < 45^(k+1) := by
  obtain ⟨u,hu⟩ := word_cut (Or.inl rfl) hx k
  obtain ⟨v,hv⟩ := word_cut (Or.inr rfl) hy k
  have hp : 0 < 45^k := by positivity
  have hm (a b : ℕ) (h : a ≤ b+45^k) : a/45^k ≤ b/45^k+1 := by
    have : a/45^k ≤ (b+45^k)/45^k := Nat.div_le_div_right h
    rwa [Nat.add_div_right _ hp] at this
  have he := close_digits hd hu hv (hm x y h₁) (hm y x h₂)
  rw [pow_succ']
  exact ⟨(Nat.div_lt_iff_lt_mul hp).mp he.1,(Nat.div_lt_iff_lt_mul hp).mp he.2⟩

theorem no_shared_bands {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hd : NoShared P Q) (ha : SplitCells m P Q s t A) (hm : 0 < m)
    (k d : ℕ) (hl : 4*45^k+1 ≤ d/m) (hu : d/m+1 < 5*45^k) :
    (d:ℤ) ∉ D_A A := by
  intro h
  obtain ⟨b,a,hb,ha',he,hb',ha''⟩ := far_pair h (m*45^(k+2))
  have hbnd : a/m+4*45^k ≤ b/m ∧ b/m < a/m+5*45^k := by
    rw [show b = a+d by omega,Nat.add_div hm]
    split <;> omega
  have hfar : 45^(k+2) ≤ a/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm];omega)
  have h₁ : a/m ≤ b/m+45^(k+1) := by omega
  have h₂ : b/m ≤ a/m+45^(k+1) := by rw [pow_succ];omega
  rcases ha.2 a ha' with ⟨_,hx⟩|⟨_,hx⟩ <;> rcases ha.2 b hb with ⟨_,hy⟩|⟨_,hy⟩
  · exact no_same_band (Or.inl rfl) hx hy k hbnd.1 hbnd.2
  · exact (cross_small hd hx hy (k+1) h₁ h₂).1.not_ge hfar
  · exact (cross_small hd hy hx (k+1) h₂ h₁).2.not_ge hfar
  · exact no_same_band (Or.inr rfl) hx hy k hbnd.1 hbnd.2

theorem no_shared_failure {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (hd : NoShared P Q) (ha : SplitCells m P Q s t A) (hm : 0 < m) : ¬ target A := by
  rintro ⟨M,hM,h⟩
  let k := M+2
  have hp : M+2 < 45^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) k)
  let z := m*(4*45^k+1)
  obtain ⟨d,hd',hl,hu⟩ := h z
  have lo : 4*45^k+1 ≤ d.toNat/m := (Nat.le_div_iff_mul_le hm).mpr (by
    rw [mul_comm]; change z ≤ d.toNat;omega)
  have hi : d.toNat/m+1 < 5*45^k := by
    have he : d.toNat/m < 4*45^k+1+M := (Nat.div_lt_iff_lt_mul hm).mpr (by
      rw [mul_comm,Nat.mul_add m (4*45^k+1)]
      have hv : M ≤ m*M := Nat.le_mul_of_pos_left _ hm
      change d.toNat < z+m*M
      omega)
    omega
  apply no_shared_bands hd ha hm k d.toNat lo hi
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ d)]

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

def simpleRule (U : Finset ℕ) (hu : U ⊆ range 5) : Rule Unit where
  choices := fun _ _ => U
  child := fun _ _ _ => ()
  small := fun _ _ => hu

theorem cheap_choices {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (h : a+b ≤ 6) :
    ∃ P Q : Rule Unit, BranchMin P a ∧ BranchMin Q b ∧ NoShared P Q := by
  let U := range a
  let V := Ico (5-b) 5
  let W := V.image (fun j => (j+1)%5)
  have hu : U ⊆ range 5 := range_mono ha
  have hw : W ⊆ range 5 := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  refine ⟨simpleRule U hu,simpleRule W hw,?_,?_,?_⟩
  · intro _ _ _
    exact (card_range _).ge
  · intro _ _ _
    change b ≤ W.card
    have hc : W.card = V.card := by
      apply card_image_iff.mpr
      intro i hi j hj h'
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (show i ∈ V from hi)
      obtain ⟨h₃,h₄⟩ := mem_Ico.mp (show j ∈ V from hj)
      dsimp at h'
      omega
    rw [hc,Nat.card_Ico]
    omega
  · intro _ _ j hj hj'
    have ht : j < a := mem_range.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show j ∈ W from hj')
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hi
    omega

theorem counter_below {m a b : ℕ} (hm : 2 ≤ m) (ha : a ≤ 5) (hb : b ≤ 5) (h : a+b ≤ 6) :
    ∃ (P Q : Rule Unit) (A : Set ℕ), BranchMin P a ∧ BranchMin Q b ∧
      SplitCells m P Q () () A ∧ DisjointTower A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      ¬ patternAnswer A ∧ ¬ target A := by
  obtain ⟨P,Q,hp,hq,hd⟩ := cheap_choices ha hb h
  have hx := split_planted (m:=m) P Q () () (f:=fun _ => 0) (g:=fun _ => m-1)
    (fun _ => by omega) (fun _ => by omega)
  have ht := tower_split hx (by omega)
  have hn := no_shared_failure hd hx (by omega)
  exact ⟨P,Q,_,hp,hq,hx,ht,tower_no_density ht,tower_no_packing ht,
    fun x => hn ((mask_332 _).mp x),hn⟩

/-- 即使只考虑单状态数位规则，普遍门槛也不能低于 7。 -/
theorem branch_threshold (m a b : ℕ) (hm : 2 ≤ m) (ha : a ≤ 5) (hb : b ≤ 5) :
    (∀ (P Q : Rule Unit) (A : Set ℕ), BranchMin P a → BranchMin Q b →
       SplitCells m P Q () () A → HasBoundedGaps (D_A A)) ↔ 7 ≤ a+b := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨P,Q,A,hp,hq,hx,_,_,_,_,hn⟩ := counter_below hm ha hb (by omega)
    exact hn (h P Q A hp hq hx)
  · intro h P Q A hp hq hx
    obtain ⟨hr,hs⟩ := enough_choices hp hq h
    exact digit_gaps hr hs (by omega) hx.1

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

theorem missing_digits {m : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) {x : ℕ} (hx : x ∈ A) (k : ℕ) :
    (x/(m*45^k))%9 ≤ 6 := by
  rw [← Nat.div_div_eq_div_mul]
  rcases ha.2 x hx with ⟨_,h⟩|⟨_,h⟩
  · obtain ⟨_,he⟩ := word_cut (Or.inl rfl) h k
    obtain ⟨a,ha,he'⟩ := word_top (Or.inl rfl) he
    omega
  · obtain ⟨_,he⟩ := word_cut (Or.inr rfl) h k
    obtain ⟨a,ha,he'⟩ := word_top (Or.inr rfl) he
    omega

theorem scale_factor (g : ℕ) (hg : 0 < g) :
    ∃ k b : ℕ, Nat.Coprime 3 b ∧ g ∣ 45^k*b := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases h : 3 ∣ g
    · obtain ⟨r,rfl⟩ := h
      obtain ⟨k,b,hb,j,hj⟩ := ih r (by omega) (by omega)
      refine ⟨k+1,b,hb,15*j,?_⟩
      calc
        _ = 45*(45^k*b) := by ring
        _ = _ := by rw [hj];ring
    · exact ⟨0,g,(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h,by simp⟩

theorem missing_scale (m C g : ℕ) (hm : 0 < m) (hg : 0 < g) :
    ∃ k b r : ℕ, Nat.Coprime 3 b ∧ 2*C < m*45^k ∧ g*r = m*45^k*b := by
  obtain ⟨k,b,hb,r,hr⟩ := scale_factor g hg
  let N := 2*C
  refine ⟨k+N,b,r*(m*45^N),hb,?_,?_⟩
  · exact lt_of_lt_of_le (show N < 45^(k+N) from Nat.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 45) N).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))) (Nat.le_mul_of_pos_left _ hm)
  · rw [← Nat.mul_assoc,← hr,pow_add];ring

theorem hit_residue {p : ℕ} (hp : Nat.Coprime 3 p) (a : ℕ) :
    ∃ i < 9, (a+p*i)%9 = 8 := by
  have hh : Nat.Coprime p 9 := hp.symm.pow_right 2
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hh (by decide)
  let y := 8-a%9
  refine ⟨(b*y)%9,Nat.mod_lt _ (by decide),?_⟩
  have hf : p*((b*y)%9) ≡ y [MOD 9] := by
    have he : Nat.ModEq 9 (p*b) 1 := hb
    have hn : Nat.ModEq 9 ((b*y)%9) (b*y) := Nat.mod_mod _ _
    apply (hn.mul_left p).trans
    simpa [Nat.mul_assoc] using he.mul_right y
  have ht := (Nat.ModEq.refl a).add hf
  change (a+p*((b*y)%9))%9 = (a+y)%9 at ht
  rw [ht]
  unfold y;omega

def ApproxProgression (A : Set ℕ) (C a d H : ℕ) :=
  ∀ i ≤ H, ∃ z ∈ A, z ≤ a+d*i+C ∧ a+d*i ≤ z+C

theorem progression_limit {m : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) (C g : ℕ) (hg : 0 < g) :
    ∃ H : ℕ, ∀ a p : ℕ, Nat.Coprime 3 p → ¬ ApproxProgression A C a (g*p) H := by
  obtain ⟨k,b,r,hb,hk,hr⟩ := missing_scale m C g hm hg
  let D := m*45^k
  have hd : 0 < D := by unfold D;positivity
  refine ⟨r*9,fun a p hp h => ?_⟩
  obtain ⟨i,hi,he⟩ := hit_residue (hb.mul_right hp) ((a+C)/D)
  obtain ⟨z,hz,h₁,h₂⟩ := h (r*i) (Nat.mul_le_mul_left _ hi.le)
  let y := a+g*p*(r*i)+C
  have hy : y/D%9 = 8 := by
    have hw : y = a+C+D*(b*p*i) := by
      calc
        y = a+C+g*r*(p*i) := by unfold y;ring
        _ = _ := by rw [hr];unfold D;ring
    rw [hw,Nat.add_mul_div_left _ _ hd];exact he
  have hl : z/D ≤ y/D := Nat.div_le_div_right h₁
  have hu : y/D ≤ z/D+1 := by
    rw [← Nat.add_div_right z hd]
    apply Nat.div_le_div_right
    change 2*C < D at hk
    unfold y;omega
  have hz' : z/D%9 ≤ 6 := missing_digits ha hz k
  omega

theorem excludes_progression_pairs {m : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) (C g : ℕ) (hg : 0 < g) :
    ∃ H : ℕ, ∀ a b p q : ℕ, Nat.Coprime p q →
      ¬ (ApproxProgression A C a (g*p) H ∧ ApproxProgression A C b (g*q) H) := by
  obtain ⟨H,h⟩ := progression_limit ha hm C g hg
  refine ⟨H,?_⟩
  rintro a b p q hc ⟨hp,hq⟩
  have he (n : ℕ) : Nat.Coprime 3 n ↔ ¬ 3 ∣ n := Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)
  by_cases hd : 3 ∣ p
  · apply h b q _ hq
    apply (he q).mpr
    intro hf
    have := Nat.dvd_gcd hd hf
    rw [hc.gcd_eq_one] at this
    omega
  · exact h a p ((he p).mpr hd) hp

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-- 固定格宽和规则，只改变格内位移。对每个事先指定的正数 d，
都可以让整个集合连一次相距 d 的点对也没有。 -/
theorem avoid_one_distance (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ) (d : ℕ) (hd : 0 < d) :
    ∃ A : Set ℕ, SplitCells 4 P Q s t A ∧ ∀ u ∈ A, u+d ∉ A := by
  by_cases h₀ : d%4 = 0
  · let n := d/4
    have hn : 0 < n := by unfold n;omega
    have he : d = 4*n := by unfold n;omega
    let f (x : ℕ) := (x/n)%2
    let g (x : ℕ) := 2+f x
    let A := planted 4 P Q s t f g
    have hf (x) : f x < 4/2 := by unfold f;omega
    have hg (x) : 4/2 ≤ g x ∧ g x < 4 := by unfold g f;omega
    have col (u) (hu : u ∈ A) : u%2 = f (u/4) := by
      rcases hu with ⟨x,_,rfl⟩|⟨x,_,rfl⟩
      · have h := hf x
        rw [show (4*x+f x)/4 = x by omega];omega
      · have h := hg x
        rw [show (4*x+g x)/4 = x by omega]
        unfold g;have := hf x;omega
    refine ⟨A,split_planted P Q s t hf hg,?_⟩
    intro u hu hv
    have h₁ := col u hu
    have h₂ := col (u+d) hv
    unfold f at h₁ h₂
    rw [show (u+d)/4 = u/4+n by omega,Nat.add_div_right _ hn] at h₂
    omega
  · by_cases h₂ : d%4 = 2
    · refine ⟨_,split_planted (m:=4) P Q s t (f:=fun _ => 0) (g:=fun _ => 3)
        (fun _ => by decide) (fun _ => by decide),?_⟩
      rintro u (⟨x,_,he⟩|⟨x,_,he⟩) (⟨y,_,hy⟩|⟨y,_,hy⟩) <;>
        subst u <;> dsimp only at hy <;> have hx := congrArg (fun n : ℕ => n%4) hy <;>
        simp [Nat.add_mod] at hx <;> omega
    · refine ⟨_,split_planted (m:=4) P Q s t (f:=fun _ => 0) (g:=fun _ => 2)
        (fun _ => by decide) (fun _ => by decide),?_⟩
      rintro u (⟨x,_,he⟩|⟨x,_,he⟩) (⟨y,_,hy⟩|⟨y,_,hy⟩) <;>
        subst u <;> dsimp only at hy <;> have hx := congrArg (fun n : ℕ => n%4) hy <;>
        simp [Nat.add_mod] at hx <;> omega

/-- 所有正例满足相同的图样估计。没有任何正差事先对整类集合都有效。 -/
theorem no_prescribed_gap {P : Rule σ} {Q : Rule τ} (s : σ) (t : τ)
    (hr : RichDigits P Q) (hs : SharedDigit P Q) (d : ℕ) (hd : 0 < d) :
    ∃ A : Set ℕ, SplitCells 4 P Q s t A ∧ (∀ u ∈ A, u+d ∉ A) ∧
      (d:ℤ) ∉ D_A A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      (∀ S : Finset ℕ, Apart 8 S →
        S.card^2 ≤ 2 * complexity (fun _ : Unit => A) (sample 8 S)) ∧
      patternAnswer A ∧ HasBoundedGaps (D_A A) := by
  obtain ⟨A,ha,hn⟩ := avoid_one_distance P Q s t d hd
  obtain ⟨_,hu,hp,ht,hg⟩ := digit_application hr hs (by decide) ha
  refine ⟨A,ha,hn,?_,hu,hp,digit_lower_bound hr hs (by decide) ha.1,ht,hg⟩
  intro he
  obtain ⟨a,b,ha',hb,he',_⟩ := far_pair he 0
  exact hn b hb (by rwa [show b+d=a by omega])

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-! ## E　有限染色与三色例族 -/

/-- 任给一段染色、一个颜色和数位模板的有限前缀，只要求该颜色中被规则
选中的格子有点，其余全部允许删去。不同要求可以在不同位置满足。 -/
def ColoredRows (m q : ℕ) (P : Rule σ) (Q : Rule τ) (s : σ) (t : τ)
    (c : ℤ → ℕ) (A : Set ℕ) :=
  ∀ N C : ℕ, ∀ h : ℤ, ∀ r < q, ∃ b ≥ C, ∀ x ≤ N,
    (Word 1 P s x ∨ Word 3 Q t x) → c (h+x) = r → ∃ e < m, b+m*x+e ∈ A

theorem colored_mask {m q : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ}
    {c : ℤ → ℕ} {A : Set ℕ} (hm : 0 < m) (hc : ∀ x, c x < q)
    (hr : RichDigits P Q) (hs : SharedDigit P Q)
    (ha : ColoredRows m q P Q s t c A)
    (v w : ℕ) (hv : v ≤ w) (he : c ((v/m:ℕ):ℤ) = c ((w/m:ℕ):ℤ)) :
    ∃ a ∈ slab (2*m) v, ∃ b ∈ slab (2*m) w, Appears (fun _ : Unit => A) {a,b} := by
  let d := w/m-v/m
  obtain ⟨x,_,hx,hy⟩ := word_translation hr hs d 0 s t
  have hvw : v/m ≤ w/m := Nat.div_le_div_right hv
  have h₁ : m*(v/m)+v%m = v := Nat.div_add_mod _ _
  have h₂ : m*(w/m)+w%m = w := Nat.div_add_mod _ _
  have h₃ := Nat.mod_lt v hm
  have h₄ := Nat.mod_lt w hm
  have h₅ : m*(v/m)+m*d = m*(w/m) := by rw [← Nat.mul_add,Nat.add_sub_of_le hvw]
  apply select_mask
  intro C
  let h : ℤ := ((v/m:ℕ):ℤ)-x
  obtain ⟨b,hb,ht⟩ := ha (x+d) (C+v+m) h _ (hc ((v/m:ℕ):ℤ))
  obtain ⟨i,hi,hi'⟩ := ht x (by omega) (Or.inl hx) (by unfold h;rw [sub_add_cancel])
  obtain ⟨j,hj,hj'⟩ := ht (x+d) le_rfl (Or.inr hy) (by
    rw [show h+((x+d:ℕ):ℤ) = ((w/m:ℕ):ℤ) by unfold h d;omega,← he])
  let a₁ := m*(v/m)+m+i
  let a₂ := m*(w/m)+m+j
  refine ⟨b+m*x-(m*(v/m)+m),by omega,a₁,mem_Ico.mpr ⟨?_,?_⟩,a₂,mem_Ico.mpr ⟨?_,?_⟩,?_,?_⟩
  · unfold a₁;omega
  · unfold a₁;omega
  · unfold a₂;omega
  · unfold a₂;omega
  · rwa [show b+m*x-(m*(v/m)+m)+a₁ = b+m*x+i by unfold a₁;omega]
  · rwa [show b+m*x-(m*(v/m)+m)+a₂ = b+m*(x+d)+j by unfold a₂;rw [Nat.mul_add];omega]

theorem heavy_color (S : Finset ℕ) (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ) (hf : ∀ i, f i < q) :
    ∃ U ⊆ S, S.card ≤ q*U.card ∧ ∀ v ∈ U, ∀ w ∈ U, f v = f w := by
  let col (i) := S.filter (fun v => f v = i)
  obtain ⟨i,hi,he⟩ := exists_max_image (range q) (fun i => (col i).card)
    (nonempty_range_iff.mpr hq.ne')
  refine ⟨col i,filter_subset _ _,?_,fun _ hv _ hw => (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm⟩
  have hsub : S ⊆ (range q).biUnion col := by
    intro v hv
    exact mem_biUnion.mpr ⟨f v,mem_range.mpr (hf v),mem_filter.mpr ⟨hv,rfl⟩⟩
  have hh := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ he)
  rwa [card_range] at hh

theorem colored_count {m q : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ}
    {c : ℤ → ℕ} {A : Set ℕ} (hm : 0 < m) (hc : ∀ x, c x < q)
    (hr : RichDigits P Q) (hs : SharedDigit P Q)
    (ha : ColoredRows m q P Q s t c A) (S : Finset ℕ) (hS : Apart (2*m) S) :
    S.card^2 ≤ 2*q^2 * complexity (fun _ : Unit => A) (sample (2*m) S) := by
  obtain ⟨U,hu,hk,hcol⟩ := heavy_color S q (Nat.zero_lt_of_lt (hc 0))
    (fun v => c ((v/m:ℕ):ℤ)) (fun _ => hc _)
  have ht : U.card^2 ≤ 2 * complexity (fun _ : Unit => A) (sample (2*m) S) := by
    apply count_codes hS hu
    intro v hv w hw
    rcases le_total v w with h|h
    · exact colored_mask hm hc hr hs ha v w h (hcol v hv w hw)
    obtain ⟨a,ha',b,hb,hp⟩ := colored_mask hm hc hr hs ha w v h (hcol w hw v hv)
    exact ⟨b,hb,a,ha',by rwa [Finset.pair_comm]⟩
  calc
    _ ≤ (q*U.card)^2 := Nat.pow_le_pow_left hk _
    _ = q^2*U.card^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ht).trans (by apply le_of_eq;ring)

theorem colored_answer {m q : ℕ} {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ}
    {c : ℤ → ℕ} {A : Set ℕ} (hm : 0 < m) (hc : ∀ x, c x < q)
    (hr : RichDigits P Q) (hs : SharedDigit P Q)
    (ha : ColoredRows m q P Q s t c A) : patternAnswer A := by
  let L := 2*m
  let k := 2*q^2*(2^L-1)+1
  refine ⟨L,k,by unfold L;omega,by unfold k;omega,fun S he hS => ?_⟩
  have ht := colored_count hm hc hr hs ha S hS
  rw [he] at ht
  by_contra! h
  have hle := ht.trans (Nat.mul_le_mul_left (2*q^2) h)
  change k^2 ≤ 2*q^2*(k*(2^L-1)) at hle
  have heq : 2*q^2*(k*(2^L-1))+k = k^2 := by
    calc
      _ = (2*q^2*(2^L-1)+1)*k := by ring
      _ = _ := by change k*k = k^2;ring
  have hk : 0 < k := by unfold k;omega
  omega

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

def basic := simpleRule (range 5) (Finset.Subset.refl _)
theorem basic_min : BranchMin basic 5 := fun _ _ _ => (card_range 5).ge

theorem basic_rich : RichDigits basic basic ∧ SharedDigit basic basic :=
  enough_choices basic_min basic_min (by decide)

theorem marker_word (q n : ℕ) : Word q basic () (9*45^n) := by
  induction n with
  | zero =>
    have h := Word.cons (q:=q) (P:=basic) (s:=()) (a:=0) (j:=1) (n:=0) (by decide)
      (show 1 ∈ range 5 by decide) (Word.nil _)
    simpa using h
  | succ n ih =>
    have h := Word.cons (q:=q) (P:=basic) (s:=()) (a:=0) (j:=0) (n:=9*45^n) (by decide)
      (show 0 ∈ range 5 by decide) ih
    convert h using 1
    ring

theorem extend_word {q x : ℕ} (n : ℕ) (h : Word q basic () x) (hx : x < 45^n) :
    Word q basic () (9*45^n+x) := by
  induction n generalizing x with
  | zero =>
    rw [show x = 0 by simp at hx;exact hx]
    simpa using marker_word q 0
  | succ n ih =>
    cases h with
    | nil => simpa using marker_word q (n+1)
    | @cons _ a j l ha hj ht =>
      rw [pow_succ] at hx
      have hn := ih ht (by omega)
      have h' := Word.cons (q:=q) (P:=basic) (s:=()) ha hj hn
      convert h' using 1
      ring

def anchor (n : ℕ) : ℤ := (n.unpair.1.unpair.1:ℤ) - n.unpair.1.unpair.2
def ink (n : ℕ) := n.unpair.2.unpair.1

/-- 第 n 段放在第 9·45^n 格。每段只保留一个颜色。 -/
def mosaic (c : ℤ → ℕ) : Set ℕ :=
  {z | ∃ n x : ℕ, x < 45^n ∧ c (anchor n + x) = ink n ∧
    ((Word 1 basic () x ∧ z = 2*(9*45^n+x)) ∨ (Word 3 basic () x ∧ z = 2*(9*45^n+x)+1))}

theorem mosaic_rows (c : ℤ → ℕ) (q : ℕ) : ColoredRows 2 q basic basic () () c (mosaic c) := by
  intro N C h r _hr
  let n := Nat.pair (Nat.pair h.toNat (-h).toNat) (Nat.pair r (N+C))
  have he : anchor n = h := by simp [anchor,n]
  have hi : ink n = r := by simp [ink,n]
  have hn : N+C ≤ n := (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
  have hp : n < 45^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) n)
  refine ⟨2*(9*45^n),by omega,fun x hx hw hc => ?_⟩
  have hf : c (anchor n+x) = ink n := by rw [he,hi,hc]
  rcases hw with hw|hw
  · exact ⟨0,by decide,n,x,by omega,hf,Or.inl ⟨hw,by omega⟩⟩
  · exact ⟨1,by decide,n,x,by omega,hf,Or.inr ⟨hw,by omega⟩⟩

def host := planted 2 basic basic () () (fun _ => 0) (fun _ => 1)

theorem host_split : SplitCells 2 basic basic () () host :=
  split_planted _ _ _ _ (fun _ => by decide) (fun _ => by decide)

theorem mosaic_sub (c : ℤ → ℕ) : mosaic c ⊆ host := by
  rintro z ⟨n,x,hx,_,⟨hw,hz⟩|⟨hw,hz⟩⟩
  · exact Or.inl ⟨_,extend_word n hw hx,hz⟩
  · exact Or.inr ⟨_,extend_word n hw hx,hz⟩

theorem mosaic_sparse (c : ℤ → ℕ) : DisjointTower (mosaic c) := by
  obtain ⟨f,hf,he⟩ := tower_split host_split (by decide)
  exact ⟨f,hf,fun u i j hij hu hv => he u i j hij (mosaic_sub c hu) (mosaic_sub c hv)⟩

theorem mosaic_gaps {c : ℤ → ℕ} {q : ℕ} (hc : ∀ x, c x < q) :
    ¬ PositiveUB (mosaic c) ∧ ¬ PackingCondition (mosaic c) ∧
    patternAnswer (mosaic c) ∧ HasBoundedGaps (D_A (mosaic c)) := by
  have hp := colored_answer (by decide) hc basic_rich.1 basic_rich.2 (mosaic_rows c q)
  exact ⟨tower_no_density (mosaic_sparse c),tower_no_packing (mosaic_sparse c),
    hp,mask_sufficient _ hp⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

def tricolor (L : ℕ) (z : ℤ) := (z/(L:ℤ)%3).toNat

theorem tricolor_bounded (L : ℕ) (z : ℤ) : tricolor L z < 3 := by
  unfold tricolor;omega

theorem tricolor_hole {L : ℕ} (hL : 0 < L) {x y : ℤ}
    (hl : x+L ≤ y) (hu : y < x+2*L) : tricolor L x ≠ tricolor L y := by
  have hp : 0 < (L:ℤ) := by omega
  have hx := (Int.le_ediv_iff_mul_le hp).mp (le_refl (x/(L:ℤ)))
  have hx' := (Int.ediv_le_iff_le_mul hp).mp (le_refl (x/(L:ℤ)))
  have low : x/(L:ℤ)+1 ≤ y/(L:ℤ) := (Int.le_ediv_iff_mul_le hp).mpr (by
    rw [add_mul,one_mul];omega)
  have high : y/(L:ℤ) ≤ x/(L:ℤ)+2 := (Int.ediv_le_iff_le_mul hp).mpr (by
    rw [add_mul];omega)
  unfold tricolor
  omega

theorem panel_unique {a b d n k : ℕ} (hfar : 20*45^d < a)
    (ha : 18*45^n ≤ a) (ha' : a ≤ 20*45^n)
    (hb : 18*45^k ≤ b) (hb' : b ≤ 20*45^k) (he : a+d = b) : n = k := by
  have hn : d < n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 45) h
    omega
  rcases lt_trichotomy n k with h|h|h
  · have hp : d < 45^n := hn.trans_le ((Nat.lt_two_pow_self (n:=n)).le.trans
      (Nat.pow_le_pow_left (by decide) n))
    have := Nat.pow_le_pow_right (by decide : 0 < 45) h
    rw [pow_succ] at this
    omega
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 0 < 45) h
    rw [pow_succ] at this
    have : 0 < 45^k := by positivity
    omega

theorem mosaic_forbidden {L d : ℕ} (hl : 0 < L) (h₁ : 2*L+2 ≤ d) (h₂ : d+1 < 4*L) :
    (d:ℤ) ∉ D_A (mosaic (tricolor L)) := by
  intro hd
  obtain ⟨b,a,⟨k,y,hy,hc,hb⟩,⟨n,x,hx,hc',ha⟩,he,_,hfar⟩ := far_pair hd (20*45^d)
  have hv : 2*(9*45^n+x) ≤ a ∧ a ≤ 2*(9*45^n+x)+1 := by
    rcases ha with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have hw : 2*(9*45^k+y) ≤ b ∧ b ≤ 2*(9*45^k+y)+1 := by
    rcases hb with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have hk := panel_unique (b:=b) (n:=n) (k:=k) hfar (by omega) (by omega)
    (by omega) (by omega) (by omega)
  subst k
  exact (tricolor_hole hl (x:=anchor n+x) (y:=anchor n+y) (by omega) (by omega))
    (hc'.trans hc.symm)

/-- 每个三色实例都满足同一个图样二次下界。
即便固定数位模板、颜色数和格宽，也没有可从这些常量推出的统一间隙界。 -/
theorem three_colors_unbounded (M : ℕ) :
    ∃ A : Set ℕ, DisjointTower A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      (∀ S : Finset ℕ, Apart 4 S → S.card^2 ≤
        18 * complexity (fun _ : Unit => A) (sample 4 S)) ∧
      patternAnswer A ∧ target A ∧ ¬ GapAtMost (D_A A) M := by
  let L := M+3
  let c := tricolor L
  have hc : ∀ z, c z < 3 := tricolor_bounded L
  obtain ⟨hu,hp,ht,hg⟩ := mosaic_gaps hc
  refine ⟨mosaic c,mosaic_sparse c,hu,hp,
    colored_count (by decide) hc basic_rich.1 basic_rich.2 (mosaic_rows c 3),ht,hg,?_⟩
  intro h
  obtain ⟨z,hz,hl,hh⟩ := h (2*(L:ℤ)+2)
  apply mosaic_forbidden (L:=L) (d:=z.toNat) (by unfold L;omega) (by omega)
    (by unfold L at *;omega)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ z)]

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

/-- 在整个整数轴上平移，任意两份都不相交。 -/
def DisjointCopies (A : Set ℕ) :=
  ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ i j : ℕ, i < j → ∀ x ∈ A, ∀ y ∈ A, x + f j ≠ y + f i

theorem split_copies {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) : DisjointCopies A := by
  refine ⟨fun i => m*(5*45^i),?_,?_⟩
  · intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide : 1 < 45) hij) (by decide)) hm
  intro i j hij x hx y hy he
  have hle : 5*45^i ≤ 45^j := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 45) hij)
    rw [pow_succ];omega
  have hp : 0 < 45^i := by positivity
  have hu := congrArg (fun z => z%m) he
  have hv := congrArg (fun z => z/m) he
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm] at hu hv
  rcases ha.2 _ hx with ⟨hl,hx'⟩|⟨hl,hx'⟩ <;> rcases ha.2 _ hy with ⟨hr,hy'⟩|⟨hr,hy'⟩
  · exact no_same_band (Or.inl rfl) hx' hy' j (by omega) (by omega)
  · omega
  · omega
  · exact no_same_band (Or.inr rfl) hx' hy' j (by omega) (by omega)

theorem copies_sub {A B : Set ℕ} (h : DisjointCopies A) (hb : B ⊆ A) : DisjointCopies B := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun i j h x hx y hy => he i j h x (hb hx) y (hb hy)⟩

def LargeHoles (A : Set ℕ) :=
  ∃ N : ℕ, ∀ u n : ℕ, N ≤ n → ∃ v D : ℕ, u ≤ v ∧ v+D ≤ u+n ∧ n < 810*D ∧
    ∀ x : ℕ, v ≤ x → x < v+D → x ∉ A

theorem choose_block {n m : ℕ} (hm : 0 < m) (hn : 18*m ≤ n) :
    ∃ k : ℕ, 18*(m*45^k) ≤ n ∧ n < 810*(m*45^k) := by
  have hex : ∃ k : ℕ, n < 18*(m*45^k) := by
    refine ⟨n,?_⟩
    have he : n < 45^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) n)
    exact he.trans_le ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_left _ (by decide)))
  let k := Nat.find hex
  have he : n < 18*(m*45^k) := Nat.find_spec hex
  have hp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero,mul_one] at he
    omega
  have hmin := Nat.find_min hex (show k-1 < Nat.find hex by change k-1 < k;omega)
  refine ⟨k-1,le_of_not_gt hmin,?_⟩
  rwa [show 810*(m*45^(k-1)) = 18*(m*45^k) by
    calc
      _ = 18*(m*45^(k-1+1)) := by rw [pow_succ];ring
      _ = _ := by rw [Nat.sub_add_cancel hp]]

theorem split_holes {P : Rule σ} {Q : Rule τ} {s : σ} {t : τ} {m : ℕ} {A : Set ℕ}
    (ha : SplitCells m P Q s t A) (hm : 0 < m) : LargeHoles A := by
  refine ⟨18*m,fun u n hn => ?_⟩
  obtain ⟨k,h₁,h₂⟩ := choose_block hm hn
  let D := m*45^k
  have hp : 0 < D := by unfold D;positivity
  let b := u/D
  let a := b/9*9+16
  have hb : b*D ≤ u := by rw [mul_comm];exact Nat.mul_div_le _ _
  have hb' : u < (b+1)*D := (Nat.div_lt_iff_lt_mul hp).mp (by change b < b+1;omega)
  have ha' : b+1 ≤ a ∧ a ≤ b+16 := by unfold a;omega
  have hl := hb'.le.trans (Nat.mul_le_mul_right D ha'.1)
  have hu := Nat.mul_le_mul_right D ha'.2
  rw [Nat.add_mul b 16 D] at hu
  change 18*D ≤ n at h₁
  refine ⟨a*D,D,hl,by omega,h₂,?_⟩
  intro x hx hy hmem
  have hv : x/D = a := le_antisymm ((Nat.div_le_iff_le_mul hp).mpr (by omega))
    ((Nat.le_div_iff_mul_le hp).mpr hx)
  have hz : x/D%9 ≤ 6 := missing_digits ha hmem k
  rw [hv] at hz
  unfold a at hz;omega

theorem sparse_mosaics (c : ℤ → ℕ) :
    DisjointCopies (mosaic c) ∧ LargeHoles (mosaic c) ∧
    ∀ C g : ℕ, 0 < g → ∃ H : ℕ, ∀ a b p q : ℕ, Nat.Coprime p q →
      ¬ (ApproxProgression (mosaic c) C a (g*p) H ∧ ApproxProgression (mosaic c) C b (g*q) H) := by
  have h := mosaic_sub c
  refine ⟨copies_sub (split_copies host_split (by decide)) h,?_,?_⟩
  · obtain ⟨N,hN⟩ := split_holes host_split (by decide)
    refine ⟨N,fun u n hn => ?_⟩
    obtain ⟨v,D,hv,hd,he,hx⟩ := hN u n hn
    exact ⟨v,D,hv,hd,he,fun x h₁ h₂ hh => hx x h₁ h₂ (h hh)⟩
  · have mono {a d C H : ℕ} (hx : ApproxProgression (mosaic c) C a d H) :
        ApproxProgression host C a d H := by
      intro i hi
      obtain ⟨z,hz,he⟩ := hx i hi
      exact ⟨z,h hz,he⟩
    intro C g hg
    obtain ⟨H,hH⟩ := excludes_progression_pairs host_split (by decide) C g hg
    exact ⟨H,fun a b p q hpq hx => hH a b p q hpq ⟨mono hx.1,mono hx.2⟩⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

theorem packing_bound {A : Set ℕ} {S : Finset ℕ} (hs : SeparatedShifts A S) :
    ∃ C : ℕ, ∀ u ≥ C, ∀ n, S.card * hits A u n ≤ n + ∑ s ∈ S, s := by
  obtain ⟨C,h⟩ := hs
  refine ⟨C,fun u hu n => ?_⟩
  have hb : ∑ s ∈ S, hits A (u+s) n ≤ n := by
    unfold hits
    rw [sum_comm]
    simpa using (sum_le_sum (s:=range n) (f:=fun j => ∑ s ∈ S, bit A (u+s+j))
      (g:=fun _ => 1) (fun j _ => by
        simp_rw [show ∀ s : ℕ, u+s+j = u+j+s by intro;omega]
        exact h _ (by omega)))
  have hl (s : ℕ) : hits A u n ≤ hits A (u+s) n + s := by
    have ht := hits_add A u s n
    rw [add_comm s n,hits_add] at ht
    have := hits_le A u s
    omega
  have ht := sum_le_sum (s:=S) (fun i _ => hl i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at ht
  exact ht.trans (Nat.add_le_add_right hb _)

theorem density_packing {A : Set ℕ} (h : PositiveUB A) : PackingCondition A := by
  obtain ⟨r,hr,hg⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  have hp : 0 < (k:ℝ)*r-1 := sub_pos.mpr ((div_lt_iff₀ hr).mp hk)
  have hk0 : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hp
    norm_num at hp
  refine ⟨k,hk0,?_⟩
  intro S hs hsep
  obtain ⟨C,hC⟩ := packing_bound hsep
  let B := (∑ s ∈ S, s) + k*C
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)/(k*r-1))
  obtain ⟨n,hn,u,hu⟩ := hg (N+1)
  have hle : hits A u n ≤ hits A (u+C) n + C := by
    have hv := hits_add A u C n
    rw [add_comm C n,hits_add] at hv
    have := hits_le A u C
    omega
  have ht := hC (u+C) (by omega) n
  rw [hs] at ht
  have hb := Nat.mul_le_mul_left k hle
  rw [Nat.mul_add] at hb
  have hnat : k * hits A u n ≤ n + B := by unfold B;omega
  have hreal : (k:ℝ)*hits A u n ≤ n + (B:ℝ) := by exact_mod_cast hnat
  have hlt := (div_lt_iff₀ hp).mp (hN.trans (show (N:ℝ) < n by exact_mod_cast
    (by omega : N < n)))
  nlinarith only [hlt,hreal,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ))]

/-! ## C.2 与 E　有限扩宽及三色计数 -/

/-- 把集合向左扩展 L-1 格。 -/
def widen (A : Set ℕ) (L : ℕ) : Set ℕ :=
  {z | ∃ i < L, z+i ∈ A}

theorem gaps_widen {A : Set ℕ} (ht : target A) :
    ∃ L : ℕ, 0 < L ∧ PackingCondition (widen A L) := by
  classical
  obtain ⟨L,hL,h⟩ := ht
  refine ⟨L,hL,2,by decide,?_⟩
  rintro S hs ⟨C,hC⟩
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨d,hd,h₁,h₂⟩ := h ((y:ℤ)-x)
  obtain ⟨a,b,ha,hb,he,_,hb'⟩ := far_pair (A:=A) (d:=d) hd (C+x)
  let u := b-x
  have hp : u+x ∈ widen A L := ⟨0,hL,by rwa [show u+x+0 = b by unfold u;omega]⟩
  have hq : u+y ∈ widen A L :=
    ⟨a-(u+y),by unfold u;omega,by rwa [show u+y+(a-(u+y))=a by unfold u;omega]⟩
  have sub : ({x,y} : Finset ℕ) ⊆ S :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun i => bit (widen A L) (u+i))
    sub (by intros;omega)).trans (hC u (by unfold u;omega))
  rw [sum_insert (show x ∉ ({y} : Finset ℕ) by simpa using hne),sum_singleton] at hu
  simp [bit,hp,hq] at hu

theorem widen_gaps {A : Set ℕ} {L : ℕ} (hp : PackingCondition (widen A L)) : target A := by
  classical
  by_contra hn
  let B : Unit → Set ℕ := fun _ => A
  have he : commonD B = D_A A := by ext;simp [commonD,B]
  have h : ¬ HasBoundedGaps (commonD B) := by rw [he];exact hn
  obtain ⟨k,_,hk⟩ := hp
  obtain ⟨S,hs,_,hi⟩ := isolated_samples h L k
  obtain ⟨C,hC⟩ := tail_clique A (sample L S)
  apply hk S hs
  refine ⟨C,fun u hu => ?_⟩
  simp only [bit,sum_boole,Nat.cast_id]
  by_contra! hv
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hv
  obtain ⟨hx,i,hi',ha⟩ := mem_filter.mp hx
  obtain ⟨hy,j,hj,hb⟩ := mem_filter.mp hy
  rw [add_assoc] at ha hb
  have ht : x+i ∈ slab L x := mem_Ico.mpr ⟨by omega,by omega⟩
  have hw : y+j ∈ slab L y := mem_Ico.mpr ⟨by omega,by omega⟩
  have hx' : x+i ∈ sample L S := mem_biUnion.mpr ⟨x,hx,ht⟩
  have hy' : y+j ∈ sample L S := mem_biUnion.mpr ⟨y,hy,hw⟩
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact hi x hx y hy h' _ ht _ hw (fun _ => hC u hu _ hy' _ hx' hb ha)
  · exact hi y hy x hx h' _ hw _ ht (fun _ => hC u hu _ hx' _ hy' ha hb)

theorem packing_reappraisal (A : Set ℕ) :
    patternAnswer A ↔ ∃ L : ℕ, 0 < L ∧ PackingCondition (widen A L) := by
  rw [mask_332]
  exact ⟨gaps_widen,fun ⟨_,_,h⟩ => widen_gaps h⟩

theorem packing_implies_mask {A : Set ℕ} (hp : PackingCondition A) : patternAnswer A := by
  have he : widen A 1 = A := by
    ext x
    simp [widen]
  exact (packing_reappraisal A).mpr ⟨1,one_pos,by rwa [he]⟩

end Erdos332

open Finset Filter Topology
namespace Erdos332
variable {σ τ : Type*}

def NoLongPair (A : Set ℕ) :=
  ∀ C g : ℕ, 0 < g → ∃ H : ℕ, ∀ a b p q : ℕ, Nat.Coprime p q →
    ¬ (ApproxProgression A C a (g*p) H ∧ ApproxProgression A C b (g*q) H)

/-- 固定三个颜色、段长 4、段数 271。每段有 15 个非空子集，
门槛为 15·271+1，直接计数至少得到 4081。 -/
theorem tricolor_counts {c : ℤ → ℕ} (hc : ∀ x, c x < 3) :
    AtLeastPatterns 4 271 4081 (mosaic c) := by
  intro S hs ha
  have h := colored_count (by decide) hc basic_rich.1 basic_rich.2 (mosaic_rows c 3) S ha
  rw [hs] at h
  change (271:ℕ)^2 ≤ 18*complexity (fun _ : Unit => mosaic c) (sample 4 S) at h
  omega

theorem tricolor_certificate {c : ℤ → ℕ} (hc : ∀ x, c x < 3) :
    AtLeastPatterns 4 271 4066 (mosaic c) := by
  intro S hs ha
  exact (by decide : 4066 ≤ 4081).trans (tricolor_counts hc S hs ha)

theorem fixed_test_exact (r : ℕ) :
    (∀ A : Set ℕ, AtLeastPatterns 4 271 r A → HasBoundedGaps (D_A A)) ↔ 4066 ≤ r := by
  exact sharp_number 4 271 r (by decide) (by decide)

/-- 直接调用有限计数定理。这个推导不要求先构造出任何具体的重复差。 -/
theorem finite_certificate_332 {c : ℤ → ℕ} (hc : ∀ x, c x < 3) :
    HasBoundedGaps (D_A (mosaic c)) :=
  (fixed_test_exact 4066).mpr le_rfl _ (tricolor_certificate hc)

theorem unrestricted_examples {c : ℤ → ℕ} (hc : ∀ x, c x < 3) :
    let A := mosaic c
    DisjointCopies A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
    LargeHoles A ∧ NoLongPair A ∧ AtLeastPatterns 4 271 4081 A ∧
    patternAnswer A ∧ HasBoundedGaps (D_A A) := by
  obtain ⟨h₁,h₂,h₃⟩ := sparse_mosaics c
  have ht := mosaic_sparse c
  exact ⟨h₁,tower_no_density ht,tower_no_packing ht,h₂,h₃,tricolor_counts hc,
    colored_answer (by decide) hc basic_rich.1 basic_rich.2 (mosaic_rows c 3),finite_certificate_332 hc⟩

theorem arbitrary_hole (M : ℕ) :
    ∃ A : Set ℕ, DisjointCopies A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      LargeHoles A ∧ NoLongPair A ∧ AtLeastPatterns 4 271 4081 A ∧ patternAnswer A ∧
      HasBoundedGaps (D_A A) ∧ ¬ GapAtMost (D_A A) M := by
  let L := M+3
  let c := tricolor L
  obtain ⟨hd,hu,hp,hl,hf,hn,ht,hg⟩ := unrestricted_examples (tricolor_bounded L)
  refine ⟨mosaic c,hd,hu,hp,hl,hf,hn,ht,hg,?_⟩
  intro h
  obtain ⟨z,hz,hlo,hhi⟩ := h (2*(L:ℤ)+2)
  apply mosaic_forbidden (L:=L) (d:=z.toNat) (by unfold L;omega) (by omega)
    (by unfold L at *;omega)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ z)]

theorem final_scope :
    (∀ A : Set ℕ, PositiveUB A → PackingCondition A) ∧
    (∀ A : Set ℕ, PackingCondition A → patternAnswer A) ∧
    (∀ A : Set ℕ, patternAnswer A ↔ HasBoundedGaps (D_A A)) ∧
    (∀ M : ℕ, ∃ A : Set ℕ, DisjointCopies A ∧ ¬ PositiveUB A ∧ ¬ PackingCondition A ∧
      LargeHoles A ∧ NoLongPair A ∧ AtLeastPatterns 4 271 4081 A ∧ patternAnswer A ∧
      HasBoundedGaps (D_A A) ∧ ¬ GapAtMost (D_A A) M) :=
  ⟨fun _ h => density_packing h,fun _ h => packing_implies_mask h,mask_332,arbitrary_hole⟩

end Erdos332

/-! ## C.2 与 E.3　图样阶数、有限平移和三色短证明 -/

open Finset
namespace Erdos332

variable {ι : Type*}

/-! ## 删去高阶图样 -/

/-- 在图样总数中去掉所有包含三个及以上采样位置的子集。 -/
def shortMasks (A : ι → Set ℕ) (F : Finset ℕ) :=
  (masks A F).filter fun T => T.card ≤ 2

def shortCount (A : ι → Set ℕ) (F : Finset ℕ) := (shortMasks A F).card

def ShortTest (A : ι → Set ℕ) :=
  ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ S : Finset ℕ, S.card = k → Apart L S →
    k*(2^L-1) < shortCount A (sample L S)

theorem short_quadratic {A : ι → Set ℕ} {M : ℕ} (h : GapAtMost (commonD A) M)
    (F : Finset ℕ) : F.card * (room M F).card ≤ shortCount A F * (2*M) := by
  classical
  have aux (x y : ℕ) : ∃ z : ℕ, y ≤ z ∧ z < y+M ∧ Appears A {x,z} := by
    obtain ⟨d,hd,h₁,h₂⟩ := h ((x:ℤ)-y-M+1)
    refine ⟨((x:ℤ)-d).toNat,by omega,by omega,(mask_pair A _ _).mpr ?_⟩
    rwa [show (x:ℤ)-((x:ℤ)-d).toNat = d by omega]
  choose g hg using aux
  let code (a : ℕ × ℕ) : Finset ℕ × Bool × ℕ :=
    ({a.1,g a.1 a.2},decide (a.1 ≤ g a.1 a.2),g a.1 a.2-a.2)
  have hm : (F ×ˢ room M F).card ≤ (shortMasks A F ×ˢ ((univ : Finset Bool) ×ˢ range M)).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨x,y⟩ ha
      obtain ⟨hx,hy⟩ := mem_product.mp ha
      obtain ⟨h₁,h₂,h₃⟩ := hg x y
      have hz := (room_mem.mp hy).2 (show g x y ∈ slab M y from mem_Ico.mpr ⟨h₁,h₂⟩)
      have hc : ({x,g x y} : Finset ℕ).card ≤ 2 := (card_insert_le ..).trans (by simp)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mask_mem.mpr ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hz⟩,
        insert_nonempty ..,h₃⟩,hc⟩,mem_product.mpr ⟨mem_univ _,mem_range.mpr (show g x y-y < M by omega)⟩⟩
    · rintro ⟨x,y⟩ _ ⟨v,w⟩ _ he
      simp only [code,Prod.mk.injEq] at he
      obtain ⟨h₁,h₂,h₃⟩ := he
      obtain ⟨h₄,h₅⟩ := sorted_doubleton h₁ h₂
      have hy := (hg x y).1
      have hw := (hg v w).1
      exact Prod.ext h₄ (show y = w by omega)
  simpa [shortCount,card_product] using hm

theorem short_sample {A : ι → Set ℕ} {M : ℕ} (hm : 0 < M)
    (h : GapAtMost (commonD A) M) (S : Finset ℕ) (hs : Apart M S) :
    S.card^2 ≤ 2*shortCount A (sample M S) := by
  have hc := short_quadratic h (sample M S)
  rw [sample_size hs] at hc
  have ht : S.card ≤ (room M (sample M S)).card := by
    simpa using room_in_sample hs hm le_rfl
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    M*S.card^2 = S.card*M*S.card := by ring
    _ ≤ S.card*M*(room M (sample M S)).card := Nat.mul_le_mul_left _ ht
    _ ≤ _ := hc.trans (by apply le_of_eq;ring)

/-- 保留原来的门槛函数，只数单点和双点，允许重新选择见证参数。 -/
theorem short_iff (A : ι → Set ℕ) : ShortTest A ↔ MaskTest A := by
  constructor
  · rintro ⟨L,k,hl,hk,h⟩
    refine ⟨L,k,hl,hk,fun S hs ha => (h S hs ha).trans_le ?_⟩
    exact card_le_card (filter_subset _ _)
  · intro ht
    obtain ⟨L,hl,hL⟩ := test_implies_gaps ht
    let m := 2^L-1
    refine ⟨L,2*m+1,hl,by omega,fun S hs ha => ?_⟩
    have hu := short_sample hl hL S ha
    rw [hs] at hu
    change (2*m+1)*m < _
    nlinarith

theorem primary_pair_check (A : Set ℕ) :
    ShortTest (fun _ : Unit => A) ↔ HasBoundedGaps (D_A A) :=
  (short_iff _).trans (mask_332 A)

end Erdos332

open Finset
namespace Erdos332

/-- 任意两个不同的偏移，尾部不可能同时命中。 -/
theorem tail_at_most_one {B : Set ℕ} {S : Finset ℕ} {u : ℕ}
    (h : ∑ i ∈ S, bit B (u+i) ≤ 1)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (ha : u+x ∈ B) (hb : u+y ∈ B) : x = y := by
  by_contra hne
  have sub : ({x,y} : Finset ℕ) ⊆ S :=
    insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have hle := (sum_le_sum_of_subset_of_nonneg (f:=fun i => bit B (u+i)) sub (by intros;omega)).trans h
  rw [sum_insert (show x ∉ ({y} : Finset ℕ) by simpa using hne),sum_singleton] at hle
  simp [bit,ha,hb] at hle

theorem large_points {L k : ℕ} {A : Set ℕ} (hl : 0 < L)
    (h : AtLeastPatterns L k (k*(2^L-1)+1) A) (C : ℕ) : ∃ a ≥ C, a ∈ A := by
  let f (i : ℕ) := L*i
  have hf : StrictMono f := fun i j hij => Nat.mul_lt_mul_of_pos_left hij hl
  let S := (range k).image f
  have hs : S.card = k := (card_image_of_injective _ hf.injective).trans (card_range _)
  have ha : Apart L S := by
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have he : i+1 ≤ j := hf.lt_iff_lt.mp hxy
    change L*i+L ≤ L*j
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left L he
  obtain ⟨T,hT⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (h S hs ha))
  obtain ⟨_,⟨x,hx⟩,he⟩ := mask_mem.mp hT
  obtain ⟨u,hu,ht⟩ := he () C
  exact ⟨u+x,by omega,ht x hx⟩

/-- 直接从固定长度、固定段数的计数门槛推出同一组参数的有限平移条件。
此推导不借用原题有界间隙结论。 -/
theorem packing_at_same_scale {L k : ℕ} {A : Set ℕ} (hl : 0 < L)
    (h : AtLeastPatterns L k (k*(2^L-1)+1) A)
    (S : Finset ℕ) (hs : S.card = k) : ¬ SeparatedShifts (widen A L) S := by
  rintro ⟨C,hC⟩
  have ha : Apart L S := by
    intro x hx y hy hxy
    by_contra! hlt
    obtain ⟨a,ha,he⟩ := large_points hl h (C+y)
    have hu := hC (a-y) (by omega)
    have h₁ : a-y+x ∈ widen A L :=
      ⟨y-x,by omega,by rwa [show a-y+x+(y-x) = a by omega]⟩
    have h₂ : a-y+y ∈ widen A L :=
      ⟨0,hl,by rwa [show a-y+y+0 = a by omega]⟩
    exact hxy.ne (tail_at_most_one hu hx hy h₁ h₂)
  let B : Unit → Set ℕ := fun _ => A
  let W (v : ℕ) := (slab L v).powerset.erase ∅
  have sub : masks B (sample L S) ⊆ S.biUnion W := by
    intro T ht
    obtain ⟨ht',hn,he⟩ := mask_mem.mp ht
    obtain ⟨u,hu,hm⟩ := he () C
    have hit (a x : ℕ) (hx : x ∈ T) (hv : x ∈ slab L a) : u+a ∈ widen A L := by
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hv
      exact ⟨x-a,by omega,by rw [show u+a+(x-a) = u+x by omega];exact hm x hx⟩
    obtain ⟨x,hx⟩ := hn
    obtain ⟨v,hv,htv⟩ := mem_biUnion.mp (ht' hx)
    refine mem_biUnion.mpr ⟨v,hv,mem_erase.mpr ⟨(nonempty_iff_ne_empty.mp ⟨x,hx⟩),mem_powerset.mpr ?_⟩⟩
    intro y hy
    obtain ⟨w,hw,htw⟩ := mem_biUnion.mp (ht' hy)
    have eq := tail_at_most_one (hC u hu) hv hw (hit _ _ hx htv) (hit _ _ hy htw)
    rwa [eq]
  have hc (v : ℕ) (_ : v ∈ S) : (W v).card ≤ 2^L-1 := by
    unfold W
    rw [card_erase_of_mem (show (∅:Finset ℕ) ∈ (slab L v).powerset by simp),card_powerset,slab_card]
  have bound := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hc)
  rw [hs] at bound
  exact Nat.not_succ_le_self _ ((h S hs ha).trans bound)

theorem via_known_packing {L k : ℕ} {A : Set ℕ} (hl : 0 < L) (hk : 0 < k)
    (h : AtLeastPatterns L k (k*(2^L-1)+1) A) : target A :=
  widen_gaps (L:=L) ⟨k,hk,packing_at_same_scale hl h⟩

end Erdos332

open Finset
namespace Erdos332

/-- 同色的两个指标直接给出一个奇数重复差。此处不借用图样计数。 -/
theorem same_color_odd {c : ℤ → ℕ}
    (d : ℕ) (h : ℤ) (he : c h = c (h+d)) :
    ((2*d+1 : ℕ):ℤ) ∈ D_A (mosaic c) := by
  obtain ⟨x,_,hx,hy⟩ := word_translation basic_rich.1 basic_rich.2 d 0 () ()
  have rep (M : ℕ) : ∃ b ≥ M, b ∈ mosaic c ∧ b+(2*d+1) ∈ mosaic c := by
    let n := Nat.pair (Nat.pair (h-x).toNat (-(h-x)).toNat) (Nat.pair (c h) (x+d+M))
    have hn : x+d+M ≤ n := (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
    have ha : anchor n = h-x := by simp [anchor,n];omega
    have hi : ink n = c h := by simp [ink,n]
    have hp : n < 45^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) n)
    refine ⟨2*(9*45^n+x), by omega,?_,?_⟩
    · exact ⟨n,x,by omega,by rw [ha,hi,sub_add_cancel],Or.inl ⟨hx,rfl⟩⟩
    · refine ⟨n,x+d,by omega,?_,Or.inr ⟨hy,by omega⟩⟩
      rw [ha,hi,show h-x+((x+d:ℕ):ℤ) = h+d by omega,he]
  by_contra hn
  have hf : Set.Finite {p : ℕ × ℕ | p.1 ∈ mosaic c ∧ p.2 ∈ mosaic c ∧
      (p.1:ℤ) - p.2 = ((2*d+1:ℕ):ℤ)} := Set.not_infinite.mp hn
  obtain ⟨M,hM⟩ := (hf.image Prod.snd).bddAbove
  obtain ⟨b,hb,h₁,h₂⟩ := rep (M+1)
  have : b ≤ M := hM ⟨(b+(2*d+1),b),⟨h₂,h₁,by dsimp;omega⟩,rfl⟩
  omega

/-- 四个起点已足够得到矛盾，无须原来的 271 段总图样数估计。 -/
theorem color_without_count {c : ℤ → ℕ} (hc : ∀ x, c x < 3) :
    HasBoundedGaps (D_A (mosaic c)) := by
  let A : Unit → Set ℕ := fun _ => mosaic c
  have eq : commonD A = D_A (mosaic c) := by ext;simp [commonD,A]
  rw [←eq]
  by_contra hn
  obtain ⟨S,hs,_,hi⟩ := isolated_samples hn 3 4
  let f (x : ℕ) := c ((x/2:ℕ):ℤ)
  have inj : Set.InjOn f (S:Set ℕ) := by
    have kill (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (he : f x = f y) : False := by
      let d := y/2-x/2
      have hd : ((x/2:ℕ):ℤ)+d = ((y/2:ℕ):ℤ) := by unfold d;omega
      have h := same_color_odd (c:=c) d (x/2:ℕ) (by rw [hd];exact he)
      apply hi x hx y hy hxy (2*(x/2)+1) (mem_Ico.mpr ⟨by omega,by omega⟩)
        (2*(y/2)+2) (mem_Ico.mpr ⟨by omega,by omega⟩)
      intro _
      rw [show ((2*(y/2)+2:ℕ):ℤ) - ((2*(x/2)+1:ℕ):ℤ) = ((2*d+1:ℕ):ℤ) by unfold d;omega]
      exact h
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact (kill x y hx hy h he).elim
    · exact h
    · exact (kill y x hy hx h he.symm).elim
  have sub : S.image f ⊆ range 3 := by
    intro i h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hc _)
  have h := card_le_card sub
  rw [card_image_of_injOn inj,hs,card_range] at h
  omega

end Erdos332

open Finset
namespace Erdos332

/-! ## C.2　固定段长的双向归约 -/

/-- 一个图样占用的区间起点。 -/
def occupied (L : ℕ) (S T : Finset ℕ) := S.filter fun v => ∃ a ∈ T, a ∈ slab L v

theorem two_occupied {A : Set ℕ} {S P : Finset ℕ} {L : ℕ}
    (hs : Apart L S) (hu : P ⊆ S) (hn : ¬ SeparatedShifts (widen A L) P) :
    ∃ T ∈ shortMasks (fun _ : Unit => A) (sample L S),
      (occupied L S T).card = 2 ∧ occupied L S T ⊆ P := by
  classical
  have pair : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      ∀ C : ℕ, ∃ u ≥ C, u+x ∈ widen A L ∧ u+y ∈ widen A L := by
    by_contra! h
    have aux (x y : ℕ) : ∃ C : ℕ, ∀ u ≥ C, x ∈ P → y ∈ P → x ≠ y →
        u+x ∈ widen A L → u+y ∉ widen A L := by
      by_cases he : x ∈ P ∧ y ∈ P ∧ x ≠ y
      · obtain ⟨C,hC⟩ := h x he.1 y he.2.1 he.2.2
        exact ⟨C,fun u hu _ _ _ => hC u hu⟩
      exact ⟨0,fun _ _ hx hy hd => (he ⟨hx,hy,hd⟩).elim⟩
    choose f hf using aux
    apply hn
    refine ⟨P.sup (fun x => P.sup (f x)),fun u hu => ?_⟩
    simp only [bit,sum_boole,Nat.cast_id]
    by_contra! hv
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hv
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have hc : f x y ≤ u :=
      (le_sup (f:=f x) hy).trans ((le_sup (f:=fun x => P.sup (f x)) hx).trans hu)
    exact hf x y u hc hx hy hne h₁ h₂
  obtain ⟨x,hx,y,hy,hd,h⟩ := pair
  have ex : ∃ a ∈ slab L x, ∃ b ∈ slab L y, Appears (fun _ : Unit => A) {a,b} := by
    apply select_mask
    intro C
    obtain ⟨u,hu,⟨i,hi,h₁⟩,j,hj,h₂⟩ := h C
    exact ⟨u,hu,x+i,mem_Ico.mpr ⟨by omega,by omega⟩,y+j,mem_Ico.mpr ⟨by omega,by omega⟩,
      by rwa [←add_assoc],by rwa [←add_assoc]⟩
  obtain ⟨a,ha,b,hb,he⟩ := ex
  have eq : occupied L S {a,b} = {x,y} := by
    ext v
    simp only [occupied,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hv,z,hz,hz'⟩
      rcases hz with rfl|rfl
      · exact Or.inl (unique_slab hs hv (hu hx) hz' ha)
      · exact Or.inr (unique_slab hs hv (hu hy) hz' hb)
    rintro (rfl|rfl)
    · exact ⟨hu hx,a,Or.inl rfl,ha⟩
    · exact ⟨hu hy,b,Or.inr rfl,hb⟩
  refine ⟨{a,b},mem_filter.mpr ⟨mask_mem.mpr ⟨?_,insert_nonempty ..,he⟩,?_⟩,
    by rw [eq,card_pair hd],by rw [eq];exact insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩
  · exact insert_subset_iff.mpr ⟨mem_biUnion.mpr ⟨x,hu hx,ha⟩,
      singleton_subset_iff.mpr (mem_biUnion.mpr ⟨y,hu hy,hb⟩)⟩
  · exact (card_insert_le ..).trans (by simp)

/-- 仅计恰好跨两个不同区间的二点图样。 -/
def crossCount (A : Set ℕ) (L : ℕ) (S : Finset ℕ) :=
  ((shortMasks (fun _ : Unit => A) (sample L S)).filter fun T =>
    (occupied L S T).card = 2).card

/-- 固定区间长度。不求重复差集，直接按 p 个起点构成的子集作双计数。 -/
theorem packing_pairs_bound {A : Set ℕ} {L p : ℕ} (hp : 2 ≤ p)
    (h : ∀ P : Finset ℕ, P.card = p → ¬ SeparatedShifts (widen A L) P)
    {S : Finset ℕ} (hs : Apart L S) (hn : p ≤ S.card) :
    S.card.choose 2 ≤ crossCount A L S * p.choose 2 := by
  classical
  let X := shortMasks (fun _ : Unit => A) (sample L S)
  let V := X.filter fun T => (occupied L S T).card = 2
  let W (T : Finset ℕ) := ((S \ occupied L S T).powersetCard (p-2)).image
    (fun R => occupied L S T ∪ R)
  have sub : S.powersetCard p ⊆ V.biUnion W := by
    intro P hP
    obtain ⟨hu,he⟩ := mem_powersetCard.mp hP
    obtain ⟨T,hT,ht,hw⟩ := two_occupied hs hu (h P he)
    refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,ht⟩,mem_image.mpr
      ⟨P \ occupied L S T,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hw⟩⟩
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hu h₁,h₂⟩
    · rw [card_sdiff_of_subset hw,he,ht]
  have bound (T : Finset ℕ) (ht : T ∈ V) :
      (W T).card ≤ (S.card-2).choose (p-2) := by
    have hw : occupied L S T ⊆ S := filter_subset _ _
    apply card_image_le.trans
    rw [card_powersetCard,card_sdiff_of_subset hw,(mem_filter.mp ht).2]
  have hc := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ bound)
  rw [card_powersetCard] at hc
  have hx : V.card = crossCount A L S := rfl
  rw [hx] at hc
  have hpos : 0 < (S.card-2).choose (p-2) := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.choose_mul hp]
  exact (Nat.mul_le_mul_right _ hc).trans (le_of_eq (by ring))

/-- 固定任意正长度，段数可以变化。仅跨段二点已足以超过原门槛。 -/
theorem fixed_length_cross {A : Set ℕ} {L : ℕ} (h : PackingCondition (widen A L)) :
    ∃ k : ℕ, 0 < k ∧ ∀ S : Finset ℕ, S.card = k → Apart L S →
      k*(2^L-1) < crossCount A L S := by
  obtain ⟨p,hp,h⟩ := h
  have hp' : 2 ≤ p := by
    by_contra! ht
    apply h {0} (by rw [card_singleton];omega)
    refine ⟨0,fun u _ => ?_⟩
    rw [sum_singleton]
    unfold bit
    split <;> omega
  let m := 2^L-1
  let k := 2*(m*p.choose 2)+p
  have hk : 0 < k := by unfold k;omega
  refine ⟨k,hk,fun S hs ha => ?_⟩
  have hb := packing_pairs_bound hp' h ha (by rw [hs];unfold k;omega)
  rw [hs] at hb
  apply Nat.lt_of_mul_lt_mul_right (a:=p.choose 2)
  refine lt_of_lt_of_le ?_ hb
  rw [Nat.choose_two_right k]
  change k*m*p.choose 2 < k*(k-1)/2
  have ht : k*(2*(m*p.choose 2)+1) ≤ k*(k-1) :=
    Nat.mul_le_mul_left k (by unfold k;omega)
  rw [show k*(2*(m*p.choose 2)+1) = 2*(k*m*p.choose 2)+k by ring] at ht
  have htwo : 2 ≤ k := by unfold k;omega
  omega

/-- 三种条件互推，整个归约不经过重复差集、原题间隙结论或主充要定理。 -/
theorem fixed_length_audit (A : Set ℕ) {L : ℕ} (hl : 0 < L) :
    ((∃ k : ℕ, 0 < k ∧ AtLeastPatterns L k (k*(2^L-1)+1) A) ↔
        PackingCondition (widen A L)) ∧
    (PackingCondition (widen A L) ↔ ∃ k : ℕ, 0 < k ∧
      ∀ S : Finset ℕ, S.card = k → Apart L S → k*(2^L-1) < crossCount A L S) := by
  have step : (∃ k : ℕ, 0 < k ∧ AtLeastPatterns L k (k*(2^L-1)+1) A) →
      PackingCondition (widen A L) := by
    rintro ⟨k,hk,h⟩
    exact ⟨k,hk,packing_at_same_scale hl h⟩
  have back : (∃ k : ℕ, 0 < k ∧
       ∀ S : Finset ℕ, S.card = k → Apart L S → k*(2^L-1) < crossCount A L S) →
      ∃ k : ℕ, 0 < k ∧ AtLeastPatterns L k (k*(2^L-1)+1) A := by
    rintro ⟨k,hk,h⟩
    refine ⟨k,hk,fun S hs ha => (h S hs ha).trans_le ?_⟩
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  exact ⟨⟨step,back ∘ fixed_length_cross⟩,⟨fixed_length_cross,step ∘ back⟩⟩

end Erdos332

/-!
## F　保持重复差集的图样截断
对任意集合取子集，可完全保留不超过 r 个点的复现图样，并消除全部更大图样。
当 r≥2 时重复差集不变。在固定长度、段数下，总计数条件仍然可以区分这些子集。
-/

open Finset
namespace Erdos332

def recursAt (A : Set ℕ) (T : Finset ℕ) := Appears (fun _ : Unit => A) T

/-- 各段间距离随编号增长。任意远处出现的有界点集最终只能落在一个段内。 -/
theorem cluster_limit {P : ℕ → Finset ℕ} {b : ℕ → ℕ} {r : ℕ}
    (hc : ∀ i, (P i).card ≤ r)
    (hs : ∀ i, b i + (P i).sup id + i < b (i+1))
    {T : Finset ℕ}
    (h : recursAt {z | ∃ i, ∃ v ∈ P i, z = b i + v} T) : T.card ≤ r := by
  have hm : StrictMono b := strictMono_nat_of_lt_succ fun i => by have := hs i;omega
  let M := T.sup id
  obtain ⟨u,hu,ht⟩ := h () (b (M+1))
  have far (x y i j a : ℕ) (hy : y ∈ T) (ha : a ∈ P i)
      (he : u+x = b i + a) (hf : b j ≤ u+y) (hij : i < j) : False := by
    have he₁ : a ≤ (P i).sup id := le_sup (f:=id) ha
    have he₂ : y ≤ M := le_sup (f:=id) hy
    have hgap := hs i
    have hj := hm.monotone (show i+1 ≤ j by omega)
    have hi : M+1 < i+1 := hm.lt_iff_lt.mp (by omega)
    omega
  rcases T.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨i,a,ha,he⟩ := ht x hx
  have hall (y : ℕ) (hy : y ∈ T) : ∃ v ∈ P i, u+y = b i + v := by
    obtain ⟨j,c,ha',he'⟩ := ht y hy
    rcases lt_trichotomy i j with hi|hi|hi
    · exact (far x y i j a hy ha he (by omega) hi).elim
    · subst j;exact ⟨c,ha',he'⟩
    · exact (far y x j i c hx ha' he' (by omega) hi).elim
  apply le_trans _ (hc i)
  apply card_le_card_of_injOn (fun y => (u+y)-b i)
  · intro y hy
    obtain ⟨v,hv,eq⟩ := hall y hy
    change u+y-b i ∈ P i
    rwa [eq,Nat.add_sub_cancel_left]
  · intro y hy z hz eq
    obtain ⟨v,_,e⟩ := hall y hy
    obtain ⟨w,_,e'⟩ := hall z hz
    dsimp at eq
    omega

/-- 对任意 A，抽取子集，只保留至多 r 点的图样。 -/
theorem thin_patterns (A : Set ℕ) (r : ℕ) :
    ∃ B ⊆ A, ∀ T : Finset ℕ, recursAt B T ↔ recursAt A T ∧ T.card ≤ r := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (Finset ℕ)
  let P (i : ℕ) : Finset ℕ :=
    if recursAt A (f i.unpair.1) ∧ (f i.unpair.1).card ≤ r then f i.unpair.1 else ∅
  have ok (i : ℕ) : recursAt A (P i) ∧ (P i).card ≤ r := by
    unfold P
    split
    · assumption
    · exact ⟨fun _ C => ⟨C,le_rfl,by simp⟩,by simp⟩
  have rep (i C : ℕ) : ∃ u ≥ C, ∀ x ∈ P i, u+x ∈ A := (ok i).1 () C
  choose g hg using rep
  let b : ℕ → ℕ := Nat.rec (g 0 0) (fun i a => g (i+1) (a+(P i).sup id+i+1))
  have hs (i : ℕ) : b i + (P i).sup id + i < b (i+1) :=
    (hg (i+1) (b i+(P i).sup id+i+1)).1
  have hb (i : ℕ) : ∀ x ∈ P i, b i+x ∈ A := by
    cases i with
    | zero => exact (hg 0 0).2
    | succ i => exact (hg (i+1) (b i+(P i).sup id+i+1)).2
  have hge (i : ℕ) : i ≤ b i := by
    cases i with
    | zero => omega
    | succ i => have := hs i;omega
  let B : Set ℕ := {z | ∃ i, ∃ v ∈ P i, z = b i + v}
  have sub : B ⊆ A := by
    rintro z ⟨i,x,hx,rfl⟩
    exact hb i x hx
  refine ⟨B,sub,fun T => ⟨fun h => ⟨?_,cluster_limit (fun i => (ok i).2) hs h⟩,?_⟩⟩
  · intro j C
    obtain ⟨u,hu,ht⟩ := h j C
    exact ⟨u,hu,fun x hx => sub (ht x hx)⟩
  · intro he _ C
    obtain ⟨n,hn⟩ := hf T
    let i := Nat.pair n C
    have heq : P i = T := by simp [P,i,hn,he.1,he.2]
    exact ⟨b i,(Nat.right_le_pair n C).trans (hge i),
      fun x hx => ⟨i,x,by rwa [heq],rfl⟩⟩

theorem thin_preserve_D (A : Set ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∃ B ⊆ A, D_A B = D_A A ∧
      ∀ T : Finset ℕ, recursAt B T ↔ recursAt A T ∧ T.card ≤ r := by
  obtain ⟨B,hs,h⟩ := thin_patterns A r
  refine ⟨B,hs,?_,h⟩
  ext d
  have test (X : Set ℕ) (x y : ℕ) : recursAt X {x,y} ↔ (x:ℤ)-y ∈ D_A X := by
    unfold recursAt
    rw [mask_pair]
    exact ⟨fun h => h (),fun h _ => h⟩
  let x := d.toNat
  let y := (-d).toNat
  have he : (x:ℤ)-y = d := by unfold x y;omega
  have hc : ({x,y}:Finset ℕ).card ≤ r := (card_insert_le ..).trans (by simp;omega)
  rw [←he,←test,←test,h,and_iff_left hc]

/-- 从全体自然数中取子集，得到复现图样恰为所有不超过 r 点的图样。 -/
theorem sparse_profile {r : ℕ} (hr : 2 ≤ r) :
    ∃ A : Set ℕ, D_A A = Set.univ ∧ ∀ T, recursAt A T ↔ T.card ≤ r := by
  obtain ⟨A,_,hd,h⟩ := thin_preserve_D Set.univ hr
  refine ⟨A,hd.trans ?_,fun T => (h T).trans (and_iff_right ?_)⟩
  · apply Set.eq_univ_of_forall
    intro d
    have he : (d.toNat:ℤ)-(-d).toNat ∈ commonD (fun _ : Unit => Set.univ) :=
      (mask_pair _ _ _).mp (fun _ C => ⟨C,le_rfl,fun _ _ => Set.mem_univ _⟩)
    rw [show (d.toNat:ℤ)-(-d).toNat = d by omega] at he
    exact he ()
  · exact fun _ C => ⟨C,le_rfl,fun _ _ => Set.mem_univ _⟩

theorem profile_count {r : ℕ} {A : Set ℕ} (h : ∀ T, recursAt A T ↔ T.card ≤ r)
    (F : Finset ℕ) :
    complexity (fun _ : Unit => A) F = ∑ i ∈ range r, F.card.choose (i+1) := by
  let U (i : ℕ) := F.powersetCard (i+1)
  have eq : masks (fun _ : Unit => A) F = (range r).biUnion U := by
    ext T
    rw [mask_mem,mem_biUnion]
    constructor
    · rintro ⟨ht,hn,ha⟩
      have hc := (h T).mp ha
      have hpos := card_pos.mpr hn
      exact ⟨T.card-1,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨ht,by omega⟩⟩
    · rintro ⟨i,hi,hu⟩
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp hu
      have hi' := mem_range.mp hi
      exact ⟨ht,card_pos.mp (by omega),(h T).mpr (by omega)⟩
  have dis : (↑(range r) : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro T hi hj
    have h₁ := (mem_powersetCard.mp hi).2
    have h₂ := (mem_powersetCard.mp hj).2
    exact hij (by omega)
  unfold complexity
  rw [eq,card_biUnion dis]
  simp only [U,card_powersetCard]

/-- 两个集合的重复差集均为全体整数，但相同参数的图样总数落在门槛两侧。 -/
theorem fixed_test_separation :
    ∃ A B : Set ℕ, D_A A = Set.univ ∧ D_A B = Set.univ ∧
      (∀ F : Finset ℕ, F.card = 10 →
        complexity (fun _ : Unit => A) F = 55 ∧ complexity (fun _ : Unit => B) F = 175) ∧
      ¬ AtLeastPatterns 5 2 63 A ∧ AtLeastPatterns 5 2 63 B := by
  obtain ⟨A,ha,hA⟩ := sparse_profile (r:=2) le_rfl
  obtain ⟨B,hb,hB⟩ := sparse_profile (r:=3) (by decide)
  have counts (F : Finset ℕ) (hf : F.card = 10) :
      complexity (fun _ : Unit => A) F = 55 ∧ complexity (fun _ : Unit => B) F = 175 := by
    rw [profile_count hA,profile_count hB,hf]
    simp only [sum_range_succ,sum_range_zero]
    decide
  refine ⟨A,B,ha,hb,counts,?_,?_⟩
  · intro h
    have hs : ({0,5} : Finset ℕ).card = 2 := by decide
    have hp : Apart 5 {0,5} := by
      intro x hx y hy hxy
      simp only [mem_insert,mem_singleton] at hx hy
      omega
    have he := h {0,5} hs hp
    rw [(counts _ (by rw [sample_size hp,hs])).1] at he
    omega
  · intro S hs hp
    rw [(counts _ (by rw [sample_size hp,hs])).2]
    decide

theorem threshold_5_2 (r : ℕ) :
    (∀ A, AtLeastPatterns 5 2 r A → target A) ↔ 63 ≤ r :=
  sharp_number 5 2 r (by decide) (by decide)

end Erdos332

end PatternAppendix
