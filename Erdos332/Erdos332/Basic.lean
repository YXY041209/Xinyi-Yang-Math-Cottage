module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Erdős 第 332 题：复现图样与重复差集的有界间隙 -/

open Finset
noncomputable section
namespace Erdos332

def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

def slab (L a : ℕ) := Ico a (a+L)
def sample (L : ℕ) (S : Finset ℕ) := S.biUnion (slab L)
def Apart (L : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → a+L ≤ b

/-- 复现图样的所有选定位置在同一平移下落入 A。 -/
def Recurs (A : Set ℕ) (T : Finset ℕ) : Prop :=
  ∀ C : ℕ, ∃ u ≥ C, ∀ x ∈ T, u+x ∈ A

open Classical in
def patterns (A : Set ℕ) (F : Finset ℕ) : Finset (Finset ℕ) :=
  F.powerset.filter fun T => T.Nonempty ∧ Recurs A T

def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ S : Finset ℕ, S.card = k → Apart L S →
    k * (2^L - 1) < (patterns A (sample L S)).card

/-- 复现图样的任意两点之差均为重复差。 -/
theorem recurring_difference {A : Set ℕ} {T : Finset ℕ} (h : Recurs A T)
    {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) : (x:ℤ) - y ∈ D_A A := by
  by_contra hd
  have hf : Set.Finite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧
      (p.1:ℤ) - p.2 = (x:ℤ) - y} := Set.not_infinite.mp hd
  obtain ⟨B,hB⟩ := (hf.image Prod.snd).bddAbove
  obtain ⟨u,hu,ht⟩ := h (B+1)
  have : u+y ≤ B := hB ⟨(u+x,u+y), ⟨ht x hx,ht y hy,by dsimp;omega⟩,rfl⟩
  omega

theorem neg_repeat {A : Set ℕ} {z : ℤ} (hz : z ∈ D_A A) : -z ∈ D_A A := by
  have hi : Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = z} := hz
  apply (hi.image Prod.swap_injective.injOn).mono
  rintro _ ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
  exact ⟨hb,ha,by dsimp at he ⊢; omega⟩

/-- 若对称集的间隙无界，则正半轴上有任意给定半径的空区间。 -/
theorem positive_hole {D : Set ℤ} (sym : ∀ z ∈ D, -z ∈ D)
    (h : ¬ HasBoundedGaps D) (R : ℕ) :
    ∃ b : ℕ, R < b ∧ ∀ z : ℤ, (b:ℤ)-R ≤ z → z ≤ b+R → z ∉ D := by
  unfold HasBoundedGaps at h
  push Not at h
  obtain ⟨a,ha⟩ := h (4*R+4) (by omega)
  by_cases he : a ≤ -2*(R:ℤ)-2
  · refine ⟨(-a-R).toNat,by omega,fun z hl hu hz => ?_⟩
    have := ha _ (sym z hz)
    omega
  · refine ⟨(a+3*R+3).toNat,by omega,fun z hl hu hz => ?_⟩
    have := ha _ hz
    omega

def Separated (D : Set ℤ) (L : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ x ∈ slab L a, ∀ y ∈ slab L b, (y:ℤ)-x ∉ D

/-- 由空区间逐次选取采样段，使跨段的差都避开 D。 -/
theorem separated_sample {D : Set ℤ} (sym : ∀ z ∈ D, -z ∈ D)
    (h : ¬ HasBoundedGaps D) (L k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ Apart L S ∧ Separated D L S := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [Apart],by simp [Separated]⟩
  | succ k ih =>
    obtain ⟨S,hk,hs,hi⟩ := ih
    obtain ⟨b,hb,he⟩ := positive_hole sym h (S.sup id+L)
    have le (i) (hi : i ∈ S) : i ≤ S.sup id := le_sup (f:=id) hi
    have hn : b ∉ S := fun h => by have := le b h;omega
    refine ⟨insert b S,by rw [card_insert_of_notMem hn,hk],?_,?_⟩
    · intro u hu v hv hlt
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · omega
      · have := le v hv';omega
      · have := le u hu';omega
      · exact hs u hu' v hv' hlt
    · intro u hu v hv hlt x hx y hy
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · omega
      · have := le v hv';omega
      · have := le u hu'
        obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
        obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
        exact he _ (by omega) (by omega)
      · exact hi u hu' v hv' hlt x hx y hy

/-- 每个图样包含于唯一一段，因而总数不超过各段非空子集数之和。 -/
theorem pattern_bound {A : Set ℕ} {L : ℕ} {S : Finset ℕ}
    (h : Separated (D_A A) L S) :
    (patterns A (sample L S)).card ≤ S.card * (2^L - 1) := by
  classical
  let U (a : ℕ) := (slab L a).powerset.erase ∅
  have sub : patterns A (sample L S) ⊆ S.biUnion U := by
    intro T ht
    obtain ⟨hT,hn,hr⟩ := mem_filter.mp ht
    have inside := mem_powerset.mp hT
    obtain ⟨x,hx⟩ := hn
    obtain ⟨a,ha,hax⟩ := mem_biUnion.mp (inside hx)
    refine mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨nonempty_iff_ne_empty.mp ⟨x,hx⟩,mem_powerset.mpr ?_⟩⟩
    intro y hy
    obtain ⟨b,hb,hby⟩ := mem_biUnion.mp (inside hy)
    rcases lt_trichotomy a b with hab|hab|hab
    · exact (h a ha b hb hab x hax y hby (recurring_difference hr hy hx)).elim
    · exact hab.symm ▸ hby
    · exact (h b hb a ha hab y hby x hax (recurring_difference hr hx hy)).elim
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro a _
  unfold U
  rw [card_erase_of_mem (show (∅ : Finset ℕ) ∈ (slab L a).powerset by simp),card_powerset]
  simp [slab]

theorem erdos_332 (A : Set ℕ) :
    erdos_332.answer A → HasBoundedGaps (D_A A) := by
  rintro ⟨L,k,_,_,h⟩
  by_contra hn
  obtain ⟨S,hs,ha,hi⟩ := separated_sample (fun _ hd => neg_repeat hd) hn L k
  have bound := pattern_bound hi
  rw [hs] at bound
  exact (h S hs ha).not_ge bound

end Erdos332
