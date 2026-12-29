module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! 全频率上的对称对矩下界。保留两次选中同一对、两项方向相反的贡献。 -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ShortMoments
variable {p : ℕ} [NeZero p]
abbrev Plane (p : ℕ) := ZMod p × ZMod p
abbrev Fn (p : ℕ) := Plane p → ℂ
def wave (v : Plane p) : Fn p := fun t => ZMod.stdAddChar (t.1*v.1+t.2*v.2)
def mass (f : Fn p) : ℝ := (∑ a : ZMod p, ∑ b : ZMod p, f (a,b)).re

lemma wave_mul (x y : Plane p) : wave x * wave y = wave (x+y) := by
  ext1 t
  simp only [Pi.mul_apply,wave,Prod.fst_add,Prod.snd_add,← AddChar.map_add_eq_mul]
  congr 1
  ring
lemma wave_zero : wave (0 : Plane p) = 1 := by
  ext1 t
  simp [wave]
lemma wave_cancel (x : Plane p) : wave x * wave (-x) = 1 := by
  rw [wave_mul,add_neg_cancel,wave_zero]

lemma mass_add (u v : Fn p) : mass (u+v) = mass u + mass v := by
  simp [mass, sum_add_distrib]
lemma mass_sum {ι : Type} (s : Finset ι) (u : ι → Fn p) :
    mass (∑ i ∈ s, u i) = ∑ i ∈ s, mass (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,mass_add,ih]
lemma mass_nat (k : ℕ) (u : Fn p) : mass (u * (k : Fn p)) = (k:ℝ) * mass u := by
  induction k with
  | zero => simp [mass]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,mass_add,ih,Nat.cast_succ,add_mul,one_mul]
lemma mass_one : mass (1 : Fn p) = (p:ℝ)^2 := by
  simp [mass,ZMod.card,pow_two]
lemma mass_wave (v : Plane p) : 0 ≤ mass (wave v) := by
  simp only [mass,wave, AddChar.map_add_eq_mul,← mul_sum,← sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  split_ifs <;> simp; positivity

inductive Pos : Fn p → Prop
| atom (v : Plane p) : Pos (wave v)
| zero : Pos 0
| add {x y : Fn p} : Pos x → Pos y → Pos (x+y)

lemma Pos.mass_nonneg {f : Fn p} (hf : Pos f) : 0 ≤ mass f := by
  induction hf with
  | zero => simp [mass]
  | atom v => exact mass_wave v
  | add _ _ h k => rw [mass_add]; exact add_nonneg h k
lemma Pos.mul {f g : Fn p} (hf : Pos f) (hg : Pos g) : Pos (f*g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h k => rw [add_mul]; exact .add h k
  | atom v =>
    induction hg with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h k => rw [mul_add]; exact .add h k
    | atom w => rw [wave_mul]; exact .atom _
lemma Pos.pow {f : Fn p} (hf : Pos f) (k : ℕ) : Pos (f^k) := by
  induction k with
  | zero => rw [pow_zero,← wave_zero]; exact .atom _
  | succ n ih => rw [pow_succ]; exact ih.mul hf

def pair (x : Plane p) := wave x + wave (-x)
def table (v : ℕ → Plane p) (n : ℕ) := ∑ i ∈ range n, pair (v i)
lemma pair_pos (x : Plane p) : Pos (pair x) := .add (.atom _) (.atom _)
lemma table_pos (v : ℕ → Plane p) (n : ℕ) : Pos (table v n) := by
  induction n with
  | zero => simp [table]; exact .zero
  | succ n ih => unfold table; rw [sum_range_succ]; exact .add ih (pair_pos _)
lemma two_terms (x : Plane p) {f : Fn p} (hf : Pos f) :
    2 * mass f ≤ mass ((pair x)^2 * f) := by
  have h : pair x ^ 2 * f = wave x ^ 2 * f + wave (-x) ^ 2 * f + (f+f) := by
    unfold pair
    linear_combination 2 * f * wave_cancel x
  rw [h,mass_add,mass_add,mass_add]
  linarith only [(((Pos.atom x).pow 2).mul hf).mass_nonneg,
    (((Pos.atom (-x)).pow 2).mul hf).mass_nonneg]

lemma next_pair (v : ℕ → Plane p) (n k : ℕ) :
    mass (table v n ^ (k+2)) + ((k+2).choose 2 : ℝ) * (2 * mass (table v n ^ k))
       ≤ mass (table v (n+1) ^ (k+2)) := by
  let F := table v n
  let G := pair (v n)
  have hf : Pos F := table_pos _ _
  have hg : Pos G := pair_pos _
  have he : table v (n+1) = G + F := by simp [table,G,F,sum_range_succ,add_comm]
  rw [he,add_pow,mass_sum]
  let t := fun i => mass (G^i * F^(k+2-i) * ((k+2).choose i : Fn p))
  have hs : ({0,2} : Finset ℕ) ⊆ range (k+2+1) := by
    intro i hi
    simp at hi
    simp
    omega
  have hu : ∑ i ∈ ({0,2} : Finset ℕ), t i ≤ ∑ i ∈ range (k+2+1), t i := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro i _ _
    dsimp [t]
    rw [mass_nat]
    exact mul_nonneg (by positivity) (((hg.pow i).mul (hf.pow _)).mass_nonneg)
  apply le_trans _ hu
  rw [sum_insert (by simp : (0:ℕ) ∉ ({2} : Finset ℕ)),sum_singleton]
  simp only [t,pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,
    Nat.cast_one,mul_one,Nat.add_sub_cancel]
  rw [mass_nat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (two_terms _ (hf.pow _)) (by positivity))

def M (v : ℕ → Plane p) (n k : ℕ) := mass (table v n ^ k)
set_option maxHeartbeats 800000 in
theorem full_bounds (v : ℕ → Plane p) (n : ℕ) :
    let x := (n:ℝ)
    let q := (p:ℝ)^2
    2*x*q ≤ M v n 2 ∧
    12*x*(x-1)*q ≤ M v n 4 ∧
    120*x*(x-1)*(x-2)*q ≤ M v n 6 ∧
    1680*x*(x-1)*(x-2)*(x-3)*q ≤ M v n 8 := by
  dsimp only [M]
  induction n with
  | zero => simp [table,mass]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have h2 := next_pair v n 0
    have h4 := next_pair v n 2
    have h6 := next_pair v n 4
    have h8 := next_pair v n 6
    norm_num [Nat.choose,pow_zero,mass_one] at h2 h4 h6 h8
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [a,h2]
    · linarith only [a,b,h4]
    · linarith only [b,c,h6]
    · linarith only [c,d,h8]

end ShortMoments
