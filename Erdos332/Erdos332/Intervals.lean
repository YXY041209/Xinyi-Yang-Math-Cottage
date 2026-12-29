module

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

/-! ## G　区间计数下界的最优阈值 -/

noncomputable section IntervalAppendix

open Finset Filter Topology
namespace Intervals332

def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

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

open Classical in
def bit (A : Set ℕ) (n : ℕ) := if n ∈ A then 1 else 0

def hits (A : Set ℕ) (u n : ℕ) := ∑ i ∈ range n, bit A (u+i)

theorem avoid {A : Set ℕ} {d : ℕ} (h : (d : ℤ) ∉ D_A A) :
    ∃ C : ℕ, ∀ n ≥ C, bit A n + bit A (n+d) ≤ 1 := by
  have hf : Set.Finite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = d} :=
    Set.not_infinite.mp h
  obtain ⟨B,hB⟩ := (hf.image Prod.snd).bddAbove
  refine ⟨B+1, ?_⟩
  intro n hn
  have hna : ¬ (n ∈ A ∧ n+d ∈ A) := by
    intro hc
    have hb : n ≤ B := hB ⟨(n+d,n),⟨hc.2,hc.1,by dsimp; omega⟩,rfl⟩
    omega
  unfold bit
  split <;> split <;> simp_all

theorem neg_repeat {A : Set ℕ} {z : ℤ} (hz : z ∈ D_A A) : -z ∈ D_A A := by
  have hi : Set.Infinite {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ)-p.2 = z} := hz
  apply (hi.image Prod.swap_injective.injOn).mono
  rintro _ ⟨⟨a,b⟩,⟨ha,hb,he⟩,rfl⟩
  exact ⟨hb,ha,by dsimp at he ⊢; omega⟩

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

theorem tile_bound {A : Set ℕ} {L C H : ℕ} (hL : 0 < L)
    (h : ∀ u ≥ C, 2*hits A u L ≤ H) (u n : ℕ) :
    2*L*hits A u n ≤ H*n + 2*L*(C+L) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ C+L
    · exact (Nat.mul_le_mul_left (2*L) ((hits_le A u n).trans hn)).trans (Nat.le_add_left _ _)
    let p := n-L
    have hp : p < n := by dsimp [p];omega
    have hj := h (u+p) (by dsimp [p]; omega)
    have hs := ih p hp
    rw [show n = p+L by dsimp [p];omega,hits_add]
    have hmul := Nat.mul_le_mul_left L hj
    nlinarith only [hs,hmul]

end Intervals332

open Finset Filter Topology
namespace Intervals332

open Classical in
def positiveDiff (A : Set ℕ) : Set ℕ := {d | (d : ℤ) ∈ D_A A}

def Profile (h : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ hits A u n

def Sizes (h : ℕ → ℕ) : Prop := ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n

def ratios (h : ℕ → ℕ) (j : ℕ) : Set ℝ :=
  (fun n : ℕ => (h n : ℝ) / n) '' Set.Ici (2^j)

def rho (h : ℕ → ℕ) (j : ℕ) : ℝ := sSup (ratios h j)

def harmonic (S : Set ℕ) (d : ℕ) : ℝ := (bit S d : ℝ) / d

theorem harm_pos (S : Set ℕ) (d : ℕ) : 0 ≤ harmonic S d := by
  unfold harmonic; positivity

theorem ratios_ne (h : ℕ → ℕ) (j : ℕ) : (ratios h j).Nonempty :=
  ⟨_,2^j,Set.mem_Ici.mpr le_rfl,rfl⟩

theorem ratio_le {h : ℕ → ℕ} (hh : Sizes h) {j n : ℕ} (hn : 2^j ≤ n) :
    (h n : ℝ) / n ≤ rho h j := by
  have hb : BddAbove (ratios h j) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    have hp := lt_of_lt_of_le (show 0 < 2^j by positivity) (show 2^j ≤ a from ha)
    rw [div_le_iff₀ (by positivity : 0 < (a:ℝ)),one_mul]
    exact_mod_cast (hh a hp).2
  exact le_csSup hb ⟨n,hn,rfl⟩

theorem rho_pos {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) : 0 ≤ rho h j :=
  le_trans (by positivity) (ratio_le hh (j:=j) le_rfl)

theorem partial_summable {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) {C : ℝ}
    (hb : ∀ n : ℕ, ∑ i ∈ range (2^n), f i ≤ C) : Summable f := by
  apply summable_of_sum_le (show 0 ≤ f from hp) (c:=C)
  intro F
  let n := (F.sup id).log2 + 1
  have hsub : F ⊆ range (2^n) := by
    intro i hi
    have h : i ≤ F.sup id := le_sup (f:=id) hi
    exact mem_range.mpr (h.trans_lt Nat.lt_log2_self)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp i)).trans (hb n)

def mass (S : Set ℕ) (j : ℕ) : ℝ := (hits S 0 (2^j) : ℝ) / 2^j
def partialH (S : Set ℕ) (j : ℕ) : ℝ := ∑ i ∈ range (2^j), harmonic S i

theorem mass_pos (S : Set ℕ) (j : ℕ) : 0 ≤ mass S j := by unfold mass; positivity

theorem splitH (S : Set ℕ) (j : ℕ) : partialH S (j+1) =
    partialH S j + ∑ i ∈ range (2^j), harmonic S (2^j+i) := by
  unfold partialH
  rw [pow_succ,mul_two,sum_range_add]

theorem mass_step (S : Set ℕ) (j : ℕ) :
    2 * mass S (j+1) ≤ mass S j + 2*(partialH S (j+1)-partialH S j) := by
  rw [splitH,add_sub_cancel_left]
  have key : (hits S (2^j) (2^j) : ℝ) / 2^j ≤
      2 * ∑ i ∈ range (2^j), harmonic S (2^j+i) := by
    unfold hits
    rw [Nat.cast_sum,Finset.sum_div, Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hl : i < 2^j := mem_range.mp hi
    have hr : (i:ℝ) < 2^j := by exact_mod_cast hl
    unfold harmonic
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ)^j+i ≤ 2*2^j by linarith)
       (show (0:ℝ) ≤ bit S (2^j+i) by positivity)
    nlinarith only [h]
  unfold mass
  rw [pow_succ (2:ℕ),mul_two,hits_add,Nat.zero_add,Nat.cast_add,pow_succ (2:ℝ)]
  calc
    _ = (hits S 0 (2^j) : ℝ)/2^j + (hits S (2^j) (2^j) : ℝ)/2^j := by ring
    _ ≤ _ := add_le_add le_rfl key

theorem summable_mass {S : Set ℕ} (hh : Summable (harmonic S)) : Summable (mass S) := by
  have est (J : ℕ) : ∑ j ∈ range J, mass S j + 2*mass S J ≤
      2*mass S 0 + 2*partialH S J := by
    induction J with
    | zero => simp [partialH, harmonic]
    | succ j ih =>
      rw [sum_range_succ]
      linarith only [ih,mass_step S j]
  apply partial_summable (mass_pos S) (C:=2 * mass S 0 + 2 * ∑' i, harmonic S i)
  intro n
  have ub' : partialH S (2^n) ≤ ∑' i, harmonic S i :=
    hh.sum_le_tsum _ (fun i _ => harm_pos S i)
  linarith only [ub',est (2^n), mass_pos S (2^n)]
end Intervals332

open Finset Filter Topology
namespace Intervals332

open Classical in
theorem hits_count (A : Set ℕ) (u n : ℕ) :
    hits A u n = ((range n).filter (fun i => u+i ∈ A)).card := by
  simp only [hits, bit, sum_boole, Nat.cast_id]

theorem tail_le (A : Set ℕ) (L : ℕ) :
    ∃ C, ∀ u ≥ C, hits A u L ≤ hits (positiveDiff A) 0 L := by
  classical
  have ev (d : ℕ) : ∃ C : ℕ, ∀ n ≥ C, n ∈ A → n+d ∈ A → (d : ℤ) ∈ D_A A := by
    by_cases hd : (d : ℤ) ∈ D_A A
    · exact ⟨0,fun _ _ _ _ => hd⟩
    obtain ⟨c,hc⟩ := avoid hd
    refine ⟨c,?_⟩
    intro n hn h₁ h₂
    have := hc n hn
    simp [bit,h₁,h₂] at this
  choose c hc using ev
  refine ⟨(range L).sup c, ?_⟩
  intro u hu
  rw [hits_count,hits_count]
  let F := (range L).filter (fun i => u+i ∈ A)
  change F.card ≤ _
  by_cases hF : F.Nonempty
  · let a := F.min' hF
    have ha : u + a ∈ A := (mem_filter.mp (min'_mem F hF)).2
    have hm (i : ℕ) (hi : i ∈ F) : a ≤ i := min'_le F i hi
    apply card_le_card_of_injOn (fun i => i-a)
    · intro i hi
      have hi' := (mem_filter.mp (show i ∈ F from hi))
      have hil := mem_range.mp hi'.1
      have hia := hm i hi
      have hd := mem_range.mpr (show i-a < L by omega)
      have hle : c (i-a) ≤ u := (le_sup (f:=c) hd).trans hu
      refine mem_filter.mpr ⟨hd,?_⟩
      rw [Nat.zero_add]
      exact hc (i-a) (u+a) (by omega) ha (by rw [show u+a+(i-a) = u+i by omega];exact hi'.2)
    · intro i hi j hj he
      have := hm i hi
      have := hm j hj
      dsimp at he
      omega
  · simp [not_nonempty_iff_eq_empty.mp hF]

theorem tail_tile {A : Set ℕ} {L C H : ℕ} (hL : 0 < L)
    (h : ∀ u ≥ C, hits A u L ≤ H) (n : ℕ) :
    ∀ u ≥ C, L*hits A u n ≤ H*(n+L) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    by_cases hn : n ≤ L
    · have hm : hits A u n ≤ H := by
        apply le_trans _ (h u hu)
        rw [show L = n+(L-n) by omega,hits_add]
        omega
      exact (Nat.mul_le_mul_left L hm).trans (by nlinarith)
    · let p := n-L
      have hr := ih p (by unfold p; omega) u hu
      have hm := Nat.mul_le_mul_left L (h (u+p) (by omega))
      rw [show n = p+L by unfold p;omega, hits_add]
      nlinarith only [hr,hm]

theorem rho_mass {h : ℕ → ℕ} {A : Set ℕ} (hA : Profile h A) (j : ℕ) :
    rho h j ≤ 2 * mass (positiveDiff A) j := by
  obtain ⟨C,hC⟩ := tail_le A (2^j)
  apply csSup_le (ratios_ne h j)
  rintro _ ⟨n,hn,rfl⟩
  change 2^j ≤ n at hn
  have hp : 0 < n := (show 0 < 2^j by positivity).trans_le hn
  obtain ⟨u,hu,hh⟩ := hA n hp C
  have hm := (Nat.mul_le_mul_left (2^j) hh).trans (tail_tile (by positivity) hC n u hu)
  have hb := hm.trans (Nat.mul_le_mul_left _ (show n+2^j ≤ n+n by omega))
  unfold mass
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hf : (2:ℝ)^j * h n ≤ (hits (positiveDiff A) 0 (2^j) : ℝ) * (n+n : ℝ) := by
    exact_mod_cast hb
  nlinarith only [hf]

theorem forced_divergence {h : ℕ → ℕ} (hh : Sizes h) (hr : ¬ Summable (rho h))
    (A : Set ℕ) (hA : Profile h A) : ¬ Summable (harmonic (positiveDiff A)) := by
  intro hs
  apply hr
  have ht := summable_mass hs
  apply summable_of_sum_le (show 0 ≤ rho h from rho_pos hh)
    (c := 2 * ∑' j, mass (positiveDiff A) j)
  intro F
  apply (sum_le_sum (s := F) (fun i _ => rho_mass hA i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => mass_pos _ i)) (by norm_num)

end Intervals332

open Finset Filter Topology
namespace Intervals332

def lev (h : ℕ → ℕ) (n : ℕ) : ℕ := (n / h n).log2
def stepSize (h : ℕ → ℕ) (n : ℕ) : ℕ := 2 ^ lev h n

theorem step_pos (h : ℕ → ℕ) (n : ℕ) : 0 < stepSize h n := by
  unfold stepSize; positivity

theorem step_fits {h : ℕ → ℕ} (hh : Sizes h) {n : ℕ} (hn : 0 < n) :
    stepSize h n * h n ≤ n := by
  have hpos := Nat.div_pos (hh n hn).2 (hh n hn).1
  exact (Nat.mul_le_mul_right _ (Nat.log2_self_le hpos.ne')).trans (Nat.div_mul_le_self _ _)

theorem step_ratio {h : ℕ → ℕ} (hh : Sizes h) {j n : ℕ} (hn : 2^j ≤ n) :
    1 / (stepSize h n : ℝ) ≤ 2 * rho h j := by
  have hpos : 0 < n := (show 0 < 2^j by positivity).trans_le hn
  have hn' : n / h n < stepSize h n * 2 := by
    simpa only [stepSize,lev,pow_succ] using (Nat.lt_log2_self (n := n / h n))
  have hx := (Nat.div_lt_iff_lt_mul (hh n hpos).1).mp hn'
  have hy : (n : ℝ) < stepSize h n * 2 * (h n:ℝ) := by exact_mod_cast hx
  have hp := step_pos h n
  apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_le hh hn) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hy]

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

def sparse (h : ℕ → ℕ) : Set ℕ :=
  {x | ∃ t i : ℕ, i < h (widthAt t) ∧ x = offset t + stepSize h (widthAt t) * i}

theorem sparse_profile {h : ℕ → ℕ} (hh : Sizes h) : Profile h (sparse h) := by
  classical
  intro n hn C
  let t := Nat.pair (n-1) C
  have hw : widthAt t = n := by simp [widthAt,t];omega
  refine ⟨offset t,(Nat.right_le_pair (n-1) C).trans (offset_ge t),?_⟩
  rw [hits_count]
  have hp := step_pos h n
  conv_lhs => rw [← card_range (h n)]
  apply card_le_card_of_injOn (fun i => stepSize h n * i)
  · intro i hi
    have hlt := mem_range.mp (show i ∈ range (h n) from hi)
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left hlt hp).trans_le
      (step_fits hh hn)),?_⟩
    exact ⟨t,i,by rw [hw];exact hlt,by rw [hw]⟩
  · exact (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he)

theorem sparse_rep {h : ℕ → ℕ} (hh : Sizes h) {x : ℕ} (hx : x ∈ sparse h) :
    ∃ t : ℕ, offset t ≤ x ∧ x ≤ offset t + widthAt t ∧ stepSize h (widthAt t) ∣ x - offset t := by
  obtain ⟨t,i,hi,rfl⟩ := hx
  refine ⟨t,by omega,?_,by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _⟩
  have hl := (Nat.mul_le_mul_left _ hi.le).trans (step_fits hh (show 0 < widthAt t by unfold widthAt;omega))
  omega

theorem sparse_witness {h : ℕ → ℕ} (hh : Sizes h) {d : ℕ}
    (hd : d ∈ positiveDiff (sparse h)) (hpos : 0 < d) :
    ∃ n ≥ d, stepSize h n ∣ d := by
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ :=
    far_pair (d := (d:ℤ)) (A := sparse h) hd (offset (d+1))
  obtain ⟨t,ht,hT,hdiv⟩ := sparse_rep hh ha
  obtain ⟨u,hu,hU,hdiv'⟩ := sparse_rep hh hb
  have hu' : d < u := by
    by_contra! hh'
    have hl := offset_mono.monotone (Nat.succ_le_succ hh')
    change offset u + widthAt u + u + 1 ≤ offset (d+1) at hl
    omega
  have same : t = u := by
    rcases lt_trichotomy t u with htu|htu|htu
    · have hl := offset_mono.monotone (Nat.succ_le_of_lt htu)
      rw [offset] at hl
      omega
    · exact htu
    · have hl := offset_mono.monotone (Nat.succ_le_of_lt htu)
      rw [offset] at hl
      omega
  subst u
  refine ⟨widthAt t,by omega,?_⟩
  have hdv := Nat.dvd_sub hdiv hdiv'
  rwa [show a - offset t - (b-offset t) = d by omega] at hdv
end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem tail_divisor {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) :
    ∃ q : ℕ, 0 < q ∧ 1 / (q : ℝ) ≤ 2 * rho h j ∧
      ∀ d ∈ positiveDiff (sparse h), 2^j ≤ d → q ∣ d := by
  classical
  let P (a : ℕ) := ∃ n ≥ 2^j, lev h n = a
  have hex : ∃ a, P a := ⟨_, 2^j, le_rfl, rfl⟩
  obtain ⟨n,hn,he⟩ := Nat.find_spec hex
  refine ⟨stepSize h n,step_pos h n,step_ratio hh hn,?_⟩
  intro d hd hl
  obtain ⟨k,hk,hdiv⟩ := sparse_witness hh hd (lt_of_lt_of_le (by positivity) hl)
  apply dvd_trans _ hdiv
  apply Nat.pow_dvd_pow
  rw [he]
  exact Nat.find_min' hex ⟨k,hl.trans hk,rfl⟩

theorem sparse_slice {h : ℕ → ℕ} (hh : Sizes h) (j : ℕ) :
    (∑ i ∈ range (2^j), harmonic (positiveDiff (sparse h)) (2^j+i)) ≤ 4 * rho h j := by
  classical
  let S := positiveDiff (sparse h)
  let L : ℕ := 2^j
  let F := (range L).filter (fun i => L+i ∈ S)
  have hl : 0 < L := by unfold L;positivity
  obtain ⟨q,hq,he,hd⟩ := tail_divisor hh j
  have fd (i : ℕ) (hi : i ∈ F) : q ∣ L+i :=
    hd _ (mem_filter.mp hi).2 (Nat.le_add_right _ _)
  have hcount : F.card ≤ (2*L)/q := by
    conv_rhs => rw [← card_range (2*L/q)]
    apply card_le_card_of_injOn (fun i => (L+i)/q - 1)
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp (show i ∈ F from hi)).1
      have hle := Nat.div_le_div_right (c:=q) (show L+i ≤ 2*L by omega)
      have hp := Nat.div_pos (Nat.le_of_dvd (show 0 < L+i by omega) (fd i hi)) hq
      exact mem_range.mpr (by dsimp;omega)
    · intro i hi k hk hik
      have h₁ := Nat.div_pos (Nat.le_of_dvd (show 0 < L+i by omega) (fd i hi)) hq
      have h₂ := Nat.div_pos (Nat.le_of_dvd (show 0 < L+k by omega) (fd k hk)) hq
      dsimp at hik
      have hh' : (L+i)/q = (L+k)/q := by omega
      have hmul := congrArg (fun a => q*a) hh'
      rw [Nat.mul_div_cancel' (fd _ hi),Nat.mul_div_cancel' (fd _ hk)] at hmul
      omega
  have hcard : (F.card : ℝ) * q ≤ 2 * (L : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right q hcount).trans (Nat.div_mul_le_self (2*L) q)
  have hsum : (∑ i ∈ range L, harmonic S (L+i)) ≤ (F.card:ℝ)/L := by
    calc
      _ ≤ ∑ i ∈ range L, (bit S (L+i):ℝ)/L := by
        apply sum_le_sum
        intro i _
        unfold harmonic
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.le_add_right L i)
      _ = _ := by
        rw [← sum_div, ← Nat.cast_sum]
        have eq : ∑ i ∈ range L, bit S (L+i) = F.card := hits_count S L L
        rw [eq]
  apply hsum.trans
  have hmid : (F.card:ℝ)/L ≤ 2 * (1/(q:ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hcard
  linarith only [hmid,he]

theorem sparse_sum {h : ℕ → ℕ} (hh : Sizes h) (hs : Summable (rho h)) :
    Summable (harmonic (positiveDiff (sparse h))) := by
  have est (N : ℕ) : partialH (positiveDiff (sparse h)) N ≤ 4 * ∑ j ∈ range N, rho h j := by
    induction N with
    | zero => simp [partialH,harmonic]
    | succ N ih =>
      rw [splitH,sum_range_succ]
      linarith only [ih,sparse_slice hh N]
  apply partial_summable (harm_pos _) (C:=4 * ∑' j, rho h j)
  intro n
  exact (est n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun j _ => rho_pos hh j)) (by norm_num))

/-- 任意指定的整数局部计数下界，强制所有集合的重复正差值倒数和发散的充要条件。 -/
theorem reciprocal_criterion (h : ℕ → ℕ) (hh : Sizes h) :
    (∀ A : Set ℕ, Profile h A → ¬ Summable (harmonic (positiveDiff A))) ↔
    ¬ Summable (rho h) := by
  constructor
  · intro hall hs
    exact hall (sparse h) (sparse_profile hh) (sparse_sum hh hs)
  · exact forced_divergence hh

end Intervals332

open Finset Filter Topology
namespace Intervals332

def realRho (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))

def rounded (h : ℕ → ℝ) (n : ℕ) : ℕ := ⌈h n⌉₊

def RealSizes (h : ℕ → ℝ) := ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n

theorem size_ceil {h : ℕ → ℝ} (hh : RealSizes h) : Sizes (rounded h) := by
  intro n hn
  have hb := hh n hn
  unfold rounded
  exact ⟨Nat.ceil_pos.mpr (by linarith [hb.1]), Nat.ceil_le.mpr hb.2⟩

theorem real_compare {h : ℕ → ℝ} (hh : RealSizes h) (j : ℕ) :
    0 ≤ realRho h j ∧ realRho h j ≤ rho (rounded h) j ∧
    rho (rounded h) j ≤ 2 * realRho h j := by
  have H := size_ceil hh
  let S := (fun n : ℕ => h n / n) '' Set.Ici (2^j)
  have ub : ∀ x ∈ S, x ≤ rho (rounded h) j := by
    rintro _ ⟨n,hn,rfl⟩
    exact le_trans (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)) (ratio_le H hn)
  have hp : 0 < (2 : ℕ)^j := by positivity
  have ne : S.Nonempty := ⟨_,2^j,Set.mem_Ici.mpr le_rfl,rfl⟩
  have bdd : BddAbove S := ⟨_,ub⟩
  refine ⟨?_,csSup_le ne ub,csSup_le (ratios_ne _ _) ?_⟩
  · have hl : 0 ≤ h (2^j) := le_trans zero_le_one (hh _ hp).1
    exact le_trans (div_nonneg hl (by positivity : 0 ≤ ((2^j : ℕ):ℝ)))
      (le_csSup bdd ⟨2^j,Set.mem_Ici.mpr le_rfl,rfl⟩)
  · rintro _ ⟨n,hn,rfl⟩
    have hpos := hp.trans_le (show 2^j ≤ n from hn)
    have hl := (hh n hpos).1
    have hceil : (rounded h n : ℝ) ≤ 2 * h n := by
      unfold rounded
      linarith [Nat.ceil_lt_add_one (show 0 ≤ h n by linarith)]
    have hs : h n / n ≤ realRho h j := le_csSup bdd ⟨n,hn,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hceil (by positivity)

theorem sum_comparison {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hc : ∀ j, f j ≤ 2 * g j) (hs : Summable g) : Summable f := by
  apply summable_of_sum_le (show 0 ≤ f from hf) (c:=2 * ∑' j, g j)
  intro F
  apply (sum_le_sum (s:=F) (fun i _ => hc i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hg i)) (by norm_num)

open Classical in
theorem reciprocal_exact (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    (∀ A : Set ℕ, (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n : ℝ)) →
      ¬ Summable (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0)) ↔
    ¬ Summable (fun j : ℕ => sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j))) := by
  have hc := real_compare (h:=h) hh
  have hs : Summable (rho (rounded h)) ↔ Summable (realRho h) := by
    have p := rho_pos (size_ceil (h:=h) hh)
    have q := fun j => (hc j).1
    exact ⟨sum_comparison q p (fun j => by linarith [(hc j).2.1,p j]),
      sum_comparison p q (fun j => (hc j).2.2)⟩
  have he (A : Set ℕ) :
      (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0) = harmonic (positiveDiff A) := by
    funext d
    by_cases hz : (d:ℤ) ∈ D_A A <;> simp [harmonic,bit,positiveDiff,hz]
  have he' (A : Set ℕ) :
      (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n : ℝ)) ↔ Profile (rounded h) A := by
    simp only [Profile, rounded, Nat.ceil_le]
  simp_rw [he, he']
  exact (reciprocal_criterion _ (size_ceil hh)).trans (not_congr hs)

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 在所有足够远的平移位置，各偏移中至多一个命中 A。 -/
def SeparatedShifts (A : Set ℕ) (S : Finset ℕ) :=
  ∃ C : ℕ, ∀ u ≥ C, ∑ s ∈ S, bit A (u+s) ≤ 1

theorem far_hole {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A)) (R : ℕ) :
    ∃ a : ℕ, R < a ∧ ∀ i ≤ R, ((a-i:ℕ):ℤ) ∉ D_A A := by
  unfold HasBoundedGaps at h
  push Not at h
  obtain ⟨z,hz⟩ := h (4*R+4) (by omega)
  by_cases he : z ≤ -2*(R:ℤ)-2
  · refine ⟨(-z).toNat,by omega,?_⟩
    intro i hi hd
    have := hz _ (neg_repeat hd)
    omega
  · refine ⟨(z+4*R+3).toNat,by omega,?_⟩
    intro i hi hd
    have := hz _ hd
    omega

theorem many_shifts {A : Set ℕ} (h : ¬ HasBoundedGaps (D_A A)) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ SeparatedShifts A S := by
  induction k with
  | zero => exact ⟨∅,rfl,0,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,C,hc⟩ := ih
    obtain ⟨a,ha,hd⟩ := far_hole h (S.sup id)
    have le (i) (hi : i ∈ S) : i ≤ S.sup id := le_sup (f:=id) hi
    have hn : a ∉ S := fun hh => ha.not_ge (le a hh)
    have he (i) : ∃ B : ℕ, ∀ u ≥ B, i ∈ S → bit A (u+i) + bit A (u+a) ≤ 1 := by
      by_cases hi : i ∈ S
      · obtain ⟨B,hB⟩ := avoid (hd i (le i hi))
        refine ⟨B,fun u hu _ => ?_⟩
        have ht := hB (u+i) (by omega)
        have := le i hi
        rwa [show u+i+(a-i) = u+a by omega] at ht
      · exact ⟨0,fun _ _ hh => (hi hh).elim⟩
    choose B hB using he
    refine ⟨insert a S,by rw [card_insert_of_notMem hn,hS],max C (S.sup B),?_⟩
    intro u hu
    rw [sum_insert hn]
    by_cases hh : bit A (u+a) = 0
    · rw [hh,zero_add];exact hc u (by omega)
    have hz : ∑ s ∈ S, bit A (u+s) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hl : B i ≤ S.sup B := le_sup hi
      have := hB i u (by omega) hi
      omega
    rw [hz,add_zero]
    unfold bit;split <;> omega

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

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 每个长度的下界都能在任意远处达到，不要求同一个起点。 -/
def LocalFloor (h : ℕ → ℝ) (A : Set ℕ) :=
  ∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n:ℝ)

def upperRate (h : ℕ → ℝ) := limsup (fun n : ℕ => h n / n) atTop

theorem rate_below {h : ℕ → ℝ} (hh : RealSizes h) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => h n / n) := by
  refine isCoboundedUnder_le_of_le atTop (x:=0) ?_
  intro i
  rcases Nat.eq_zero_or_pos i with h0|h0
  · simp [h0]
  · exact div_nonneg (zero_le_one.trans (hh i h0).1) (by positivity)

theorem rate_above {h : ℕ → ℝ} (hh : RealSizes h) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => h n / n) := by
  refine ⟨1,?_⟩
  change ∀ᶠ n : ℕ in atTop, h n / n ≤ 1
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by simpa using (hh n hn).2)

theorem floor_ceil (h : ℕ → ℝ) (A : Set ℕ) :
    LocalFloor h A ↔ Profile (rounded h) A := by
  simp only [LocalFloor,Profile,rounded,Nat.ceil_le]

theorem no_large_packing {h : ℕ → ℝ} (hh : RealSizes h) (hr : 0 < upperRate h) :
    ∃ k : ℕ, ∀ A : Set ℕ, LocalFloor h A → ∀ S : Finset ℕ,
      S.card = k → ¬ SeparatedShifts A S := by
  obtain ⟨r,h0,hr'⟩ := exists_between hr
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  have hp : 0 < (k:ℝ)*r-1 := sub_pos.mpr ((div_lt_iff₀ h0).mp hk)
  refine ⟨k,fun A hA S hs hsep => ?_⟩
  obtain ⟨C,hC⟩ := packing_bound hsep
  let M : ℕ := ∑ s ∈ S, s
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)/(k*r-1))
  obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup (rate_below hh) hr') (N+1)
  have hn0 : 0 < n := by omega
  obtain ⟨u,hu,hhit⟩ := hA n hn0 C
  have hle : (k:ℝ)*hits A u n ≤ n + (M:ℝ) := by
    have := hC u hu n
    rw [hs] at this
    exact_mod_cast this
  have hrn := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn'
  have hlt := (div_lt_iff₀ hp).mp (hN.trans (show (N:ℝ) < n by exact_mod_cast (by omega : N < n)))
  have hcmp := mul_le_mul_of_nonneg_left (hrn.le.trans hhit) (by positivity : 0 ≤ (k:ℝ))
  nlinarith only [hle,hlt,hcmp]

theorem positive_forces_gaps {h : ℕ → ℝ} (hh : RealSizes h) (hr : 0 < upperRate h)
    {A : Set ℕ} (hA : LocalFloor h A) : HasBoundedGaps (D_A A) := by
  obtain ⟨k,hk⟩ := no_large_packing hh hr
  by_contra hn
  obtain ⟨S,hs,hsep⟩ := many_shifts hn k
  exact hk A hA S hs hsep

theorem rho_small {h : ℕ → ℝ} (hh : RealSizes h) (hr : upperRate h ≤ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ j : ℕ, rho (rounded h) j ≤ 2*ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((limsup_le_iff (rate_below hh) (rate_above hh)).mp hr ε hε)
  refine ⟨N, (real_compare hh N).2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hne : ((fun n : ℕ => h n / n) '' Set.Ici (2^N)).Nonempty :=
    ⟨_,2^N,Set.mem_Ici.mpr le_rfl,rfl⟩
  apply csSup_le hne
  rintro _ ⟨n,hn,rfl⟩
  exact (hN n (Nat.lt_two_pow_self.le.trans hn)).le

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 反例中的重复正差从任意远处开始均有任意长的空档。 -/
def LongHoles (A : Set ℕ) := ∀ M B : ℕ, ∃ z : ℕ, B ≤ z ∧
  ∀ d : ℕ, z ≤ d → d < z + M → (d:ℤ) ∉ D_A A

theorem holes_exclude_gaps {A : Set ℕ} (h : LongHoles A) : ¬ HasBoundedGaps (D_A A) := by
  rintro ⟨M,_,hM⟩
  obtain ⟨z,_,hz⟩ := h M 1
  obtain ⟨s,hs,hz',hs'⟩ := hM z
  apply hz s.toNat (by omega) (by omega)
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ s)]

theorem sparse_holes {h : ℕ → ℝ} (hh : RealSizes h) (hr : upperRate h ≤ 0) :
    LongHoles (sparse (rounded h)) := by
  intro M B
  let ε : ℝ := 1/(4*((M:ℝ)+1))
  obtain ⟨j,hj⟩ := rho_small hh hr (show 0 < ε by unfold ε;positivity)
  obtain ⟨q,hq,hq',hd⟩ := tail_divisor (size_ceil hh) j
  have hlt : M < q := by
    have ht := hq'.trans (mul_le_mul_of_nonneg_left hj (by norm_num))
    unfold ε at ht
    have hq0 : 0 < (q:ℝ) := by positivity
    field_simp at ht
    exact_mod_cast (show (M:ℝ) < q by linarith)
  let a := (B+2^j)*q
  have ha : B+2^j ≤ a := Nat.le_mul_of_pos_right _ hq
  have hj' : 2^j ≤ a := (Nat.le_add_left ..).trans ha
  refine ⟨a+1,(Nat.le_add_right ..).trans (ha.trans (Nat.le_succ _)),fun d hlo hhi hmem => ?_⟩
  have hv : q ∣ d := hd d hmem (by omega)
  have hw : q ∣ a := dvd_mul_left _ _
  have hh' := Nat.le_of_dvd (show 0 < d-a by omega) (Nat.dvd_sub hv hw)
  omega

theorem sublinear_counterexample {h : ℕ → ℝ} (hh : RealSizes h) (hr : upperRate h ≤ 0) :
    ∃ A : Set ℕ, LocalFloor h A ∧ LongHoles A ∧ ¬ HasBoundedGaps (D_A A) := by
  have hl := sparse_holes hh hr
  exact ⟨sparse (rounded h), (floor_ceil ..).mpr (sparse_profile (size_ceil hh)), hl,
    holes_exclude_gaps hl⟩

/-- 以任意远处的局部计数下界为唯一输入时，保证有界间隙的精确阈值。 -/
theorem gaps_threshold (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    (∀ A : Set ℕ, (∀ n : ℕ, 0 < n → ∀ C : ℕ, ∃ u ≥ C, h n ≤ (hits A u n:ℝ)) →
      HasBoundedGaps (D_A A)) ↔ 0 < limsup (fun n : ℕ => h n / n) atTop := by
  constructor
  · intro hall
    by_contra! hr
    obtain ⟨A,hA,_,hn⟩ := sublinear_counterexample hh hr
    exact hn (hall A hA)
  · exact fun hr _ hA => positive_forces_gaps hh hr hA

end Intervals332

open Finset Filter Topology
namespace Intervals332

open Classical in
def ReciprocalDiverges (A : Set ℕ) := ¬ Summable
  (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0)

theorem reciprocal_rate (h : ℕ → ℝ) (hh : RealSizes h) :
    (∀ A, LocalFloor h A → ReciprocalDiverges A) ↔ ¬ Summable (realRho h) := by
  classical
  unfold ReciprocalDiverges LocalFloor realRho
  have he (A : Set ℕ) :
      (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0) =
      (fun d : ℕ => if (d:ℤ) ∈ D_A A then 1/(d:ℝ) else 0) := by
    funext d
    rcases Nat.eq_zero_or_pos d with h0|h0
    · subst d;simp
    · simp [h0,match_original]
  simp_rw [he]
  exact reciprocal_exact h hh

/- 两个问题统一使用实值下界和相同的全称量词。 -/
open Classical in
theorem two_thresholds (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 < n → 1 ≤ h n ∧ h n ≤ n) :
    ((∀ A : Set ℕ, LocalFloor h A → target A) ↔
      0 < limsup (fun n : ℕ => h n / n) atTop) ∧
    ((∀ A : Set ℕ, LocalFloor h A →
      ¬ Summable (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0)) ↔
      ¬ Summable (fun j : ℕ => sSup ((fun n : ℕ => h n / n) '' Set.Ici (2^j)))) :=
  ⟨gaps_threshold h hh,reciprocal_rate h hh⟩

/-- 当两个阈值分离时，构造单个集合同时满足倒数和发散及任意长空档。 -/
theorem thresholds_separated {h : ℕ → ℝ} (hh : RealSizes h)
    (hr : upperRate h ≤ 0) (hs : ¬ Summable (realRho h)) :
    ∃ A : Set ℕ, LocalFloor h A ∧ ReciprocalDiverges A ∧ LongHoles A ∧ ¬ target A := by
  obtain ⟨A,hA,hl,hn⟩ := sublinear_counterexample hh hr
  exact ⟨A,hA,(reciprocal_rate h hh).mpr hs A hA,hl,hn⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 彼此逐渐远离的双点组，允许任意预先指定的正距离集合。 -/
def twins (S : Set ℕ) : Set ℕ :=
  {x | ∃ t, widthAt t ∈ S ∧ (x = offset t ∨ x = offset t + widthAt t)}

theorem twins_many {S : Set ℕ} {d : ℕ} (hd : d ∈ S) (hp : 0 < d) (C : ℕ) :
    ∃ u ≥ C, u ∈ twins S ∧ u+d ∈ twins S := by
  let t := Nat.pair (d-1) C
  have hw : widthAt t = d := by simp [widthAt,t];omega
  exact ⟨offset t,(Nat.right_le_pair _ _).trans (offset_ge _),
    ⟨t,hw.symm ▸ hd,Or.inl rfl⟩,⟨t,hw.symm ▸ hd,Or.inr (by rw [hw])⟩⟩

theorem same_pair {L t v a b : ℕ} (h : offset (L+1) ≤ a)
    (ha : a = offset t ∨ a = offset t + widthAt t)
    (hb : b = offset v ∨ b = offset v + widthAt v)
    (ha' : a ≤ b+L) (hb' : b ≤ a+L) : t = v := by
  have ht : L < t := by
    by_contra! hle
    have hh := offset_mono.monotone (Nat.succ_le_succ hle)
    change offset t + widthAt t + t + 1 ≤ offset (L+1) at hh
    omega
  rcases lt_trichotomy t v with hh|hh|hh
  · have he := offset_mono.monotone (Nat.succ_le_of_lt hh)
    rw [offset] at he;omega
  · exact hh
  · by_cases hv : L ≤ v
    · have he := offset_mono.monotone (Nat.succ_le_of_lt hh)
      rw [offset] at he;omega
    · have he := offset_mono.monotone (show v+1 ≤ L by omega)
      have he' : offset (L+1) = offset L + widthAt L + L + 1 := rfl
      rw [offset] at he;omega

theorem prescribed_diffs (S : Set ℕ) (d : ℕ) (hp : 0 < d) :
    (d:ℤ) ∈ D_A (twins S) ↔ d ∈ S := by
  constructor
  · intro hd
    obtain ⟨a,b,⟨t,hs,ha⟩,⟨v,_,hb⟩,he,h₁,_⟩ := far_pair hd (offset (d+1))
    have eq := same_pair h₁.le ha hb (by omega) (by omega)
    subst v
    rwa [show d = widthAt t by omega]
  · intro hd
    by_contra hh
    obtain ⟨C,hC⟩ := avoid (A:=twins S) (d:=d) hh
    obtain ⟨u,hu,h₁,h₂⟩ := twins_many hd hp C
    have := hC u hu
    simp [bit,h₁,h₂] at this

theorem twins_cap (S : Set ℕ) (n u : ℕ) (hu : offset (n+1) ≤ u) :
    hits (twins S) u n ≤ 2 := by
  classical
  rw [hits_count]
  let F := (range n).filter (fun i => u+i ∈ twins S)
  change F.card ≤ 2
  by_cases hh : F.Nonempty
  · obtain ⟨a,ha⟩ := hh
    obtain ⟨ha, t,_,hta⟩ := mem_filter.mp ha
    have ha' := mem_range.mp ha
    have hsub : F ⊆ {offset t - u,offset t + widthAt t - u} := by
      intro b hb
      obtain ⟨hb,v,_,hvb⟩ := mem_filter.mp hb
      have hb' := mem_range.mp hb
      have he := same_pair (le_trans hu (Nat.le_add_right u a)) hta hvb (by omega) (by omega)
      subst v
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp hh]

/-- 仅规定距离 1 必须出现，其余正差可自由选择。所有这些例子的局部上限完全一样。 -/
theorem twins_profile {S : Set ℕ} (hs : 1 ∈ S) (h : ℕ → ℝ) :
    LocalFloor h (twins S) ↔ ∀ n : ℕ, 0 < n → h n ≤ ↑(min n 2) := by
  constructor
  · intro hf n hn
    obtain ⟨u,hu,h'⟩ := hf n hn (offset (n+1))
    exact h'.trans (by exact_mod_cast le_min (hits_le ..) (twins_cap S n u hu))
  · intro hf n hn C
    classical
    obtain ⟨u,hu,h₁,h₂⟩ := twins_many hs one_pos C
    refine ⟨u,hu,(hf n hn).trans ?_⟩
    suffices min n 2 ≤ hits (twins S) u n by exact_mod_cast this
    rw [hits_count,← card_range (min n 2)]
    apply card_le_card
    intro i hi
    have hm := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · simpa using h₁
    · exact h₂

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem twins_zero {S : Set ℕ} (hs : 1 ∈ S) : (0:ℤ) ∈ D_A (twins S) := by
  by_contra hn
  obtain ⟨C,h⟩ := avoid (A:=twins S) (d:=0) (by simpa using hn)
  obtain ⟨u,hu,h₁,_⟩ := twins_many hs one_pos C
  have := h u hu
  simp [bit,h₁] at this

theorem twins_full : D_A (twins Set.univ) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have he : (z.natAbs:ℤ) ∈ D_A (twins Set.univ) := by
    by_cases hz : z = 0
    · simpa [hz] using twins_zero (S:=Set.univ) (Set.mem_univ 1)
    · exact (prescribed_diffs _ _ (by omega)).mpr (Set.mem_univ _)
  rcases le_total 0 z with h|h
  · rwa [show (z.natAbs:ℤ) = z by omega] at he
  · have ht := neg_repeat he
    rwa [show -(z.natAbs:ℤ) = z by omega] at ht

theorem full_diverges {A : Set ℕ} (ha : D_A A = Set.univ) : ReciprocalDiverges A := by
  classical
  have hfull : positiveDiff A = Set.univ := by ext n; simp [positiveDiff,ha]
  have he : problemSet A = Set.univ := (match_original _).symm.trans ha
  intro hs
  have eq : (fun d : ℕ => if 0 < d ∧ (d:ℤ) ∈ problemSet A then 1/(d:ℝ) else 0) =
      harmonic (positiveDiff A) := by
    funext d
    rcases Nat.eq_zero_or_pos d with h0|h0 <;> simp [h0,he,hfull,harmonic,bit]
  have hsum : Summable (harmonic (positiveDiff A)) := by rw [← eq];exact hs
  have ht := (summable_mass hsum).tendsto_atTop_zero
  have hmass : mass (positiveDiff A) = fun _ => 1 := by
    funext j
    simp [mass,hfull,hits,bit]
  rw [hmass] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem single_finite :
    LongHoles (twins {1}) ∧ ¬ ReciprocalDiverges (twins {1}) := by
  classical
  constructor
  · intro M B
    refine ⟨B+2,by omega,fun d hd _ hh => ?_⟩
    have he : d = 1 := (prescribed_diffs _ d (by omega)).mp hh
    omega
  · apply not_not.mpr
    apply summable_of_ne_finset_zero (s:={1})
    intro d hd
    have hn : ¬ (0 < d ∧ (d:ℤ) ∈ problemSet (twins {1})) :=
      fun hx => hd (mem_singleton.mpr ((prescribed_diffs {1} d hx.1).mp hx.2))
    exact ite_eq_right hn

/-- 即使知道对每个函数 h 成立与否，仍不能决定任一单个集合的结论。 -/
theorem identical_counts_opposite_results :
    ∃ A B : Set ℕ, (∀ h : ℕ → ℝ, LocalFloor h A ↔ LocalFloor h B) ∧
      (D_A A = Set.univ ∧ target A ∧ ReciprocalDiverges A) ∧
      (LongHoles B ∧ ¬ target B ∧ ¬ ReciprocalDiverges B) := by
  refine ⟨twins Set.univ,twins {1},?_,⟨twins_full,?_,full_diverges twins_full⟩,
    single_finite.1,holes_exclude_gaps single_finite.1,single_finite.2⟩
  · intro h
    exact (twins_profile (Set.mem_univ 1) h).trans
      (twins_profile (Set.mem_singleton 1) h).symm
  · change HasBoundedGaps (D_A (twins Set.univ))
    rw [twins_full]
    exact ⟨1,by decide,fun z => ⟨z,Set.mem_univ _,le_rfl,by omega⟩⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 任意远处的 n 点区间所能达到的最大计数。 -/
def OftenHits (A : Set ℕ) (n k : ℕ) := ∀ C : ℕ, ∃ u ≥ C, k ≤ hits A u n

open Classical in
def ceilingCount (A : Set ℕ) (n : ℕ) := Nat.findGreatest (OftenHits A n) n

def countRate (A : Set ℕ) (n : ℕ) : ℝ := ceilingCount A n

theorem peak_attained (A : Set ℕ) (n : ℕ) : OftenHits A n (ceilingCount A n) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le n) (show OftenHits A n 0 from
    fun C => ⟨C,le_rfl,Nat.zero_le _⟩)

theorem peak_le {A : Set ℕ} {n k : ℕ} (h : OftenHits A n k) : k ≤ ceilingCount A n := by
  classical
  obtain ⟨_,_,he⟩ := h 0
  exact Nat.le_findGreatest (he.trans (hits_le ..)) h

theorem count_sizes {A : Set ℕ} (ha : A.Infinite) : RealSizes (countRate A) := by
  classical
  intro n hn
  have h : OftenHits A n 1 := by
    intro C
    obtain ⟨u,hu,hu'⟩ := ha.exists_gt C
    refine ⟨u,hu'.le,?_⟩
    rw [hits_count]
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,by simpa using hu⟩⟩
  have hi : ceilingCount A n ≤ n := Nat.findGreatest_le n
  unfold countRate
  exact ⟨by exact_mod_cast peak_le h,by exact_mod_cast hi⟩

theorem count_self (A : Set ℕ) : LocalFloor (countRate A) A := by
  intro n _ C
  obtain ⟨u,hu,h⟩ := peak_attained A n C
  exact ⟨u,hu,by unfold countRate; exact_mod_cast h⟩

theorem count_comparison (A B : Set ℕ) :
    LocalFloor (countRate A) B ↔ ∀ n, ceilingCount A n ≤ ceilingCount B n := by
  classical
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n; have ht : ceilingCount A 0 ≤ 0 := Nat.findGreatest_le _
      exact ht.trans (Nat.zero_le _)
    apply peak_le
    intro C
    obtain ⟨u,hu,he⟩ := h n hn C
    unfold countRate at he
    exact ⟨u,hu,by exact_mod_cast he⟩
  · intro h n _ C
    obtain ⟨u,hu,he⟩ := peak_attained B n C
    exact ⟨u,hu,by unfold countRate;exact_mod_cast (h n).trans he⟩

/-- P 可以综合所有长度的最大计数，只要求增加任意计数不会破坏 P。 -/
def CountMonotone (P : Set ℕ → Prop) :=
  ∀ A B : Set ℕ, P A → (∀ n, ceilingCount A n ≤ ceilingCount B n) → P B

theorem gap_infinite {A : Set ℕ} (ha : target A) : A.Infinite := by
  obtain ⟨_,_,h⟩ := ha
  obtain ⟨d,hd,_⟩ := h 0
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨a,_,h₁,_,_,h₂,_⟩ := far_pair (A:=A) (d:=d) hd B
  exact ⟨a,h₁,h₂⟩

theorem reciprocal_infinite {A : Set ℕ} (ha : ReciprocalDiverges A) : A.Infinite := by
  classical
  by_contra hf
  apply ha
  apply summable_of_ne_finset_zero (s:=∅)
  intro d _
  have hn : (d:ℤ) ∉ problemSet A := by
    intro hd
    obtain ⟨B,hB⟩ := (Set.not_infinite.mp hf).bddAbove
    obtain ⟨a,_,hh,_,_,ht,_⟩ := far_pair (A:=A) (d:=d) hd B
    exact ht.not_ge (hB hh)
  simp [hn]

/-- 同时分类所有随局部最大计数单调的假设，不限于单个给定下界。 -/
theorem optimal_monotone_conditions (P : Set ℕ → Prop) (hp : CountMonotone P) :
    ((∀ A, P A → target A) ↔
      (∀ A, P A → A.Infinite ∧ 0 < upperRate (countRate A))) ∧
    ((∀ A, P A → ReciprocalDiverges A) ↔
      (∀ A, P A → A.Infinite ∧ ¬ Summable (realRho (countRate A)))) := by
  constructor
  · constructor
    · intro h A ha
      have hi := gap_infinite (h A ha)
      refine ⟨hi,(gaps_threshold _ (count_sizes hi)).mp ?_⟩
      exact fun B hb => h B (hp A B ha ((count_comparison A B).mp hb))
    · intro h A ha
      obtain ⟨hi,hr⟩ := h A ha
      exact positive_forces_gaps (count_sizes hi) hr (count_self A)
  · constructor
    · intro h A ha
      have hi := reciprocal_infinite (h A ha)
      refine ⟨hi,(reciprocal_rate _ (count_sizes hi)).mp ?_⟩
      exact fun B hb => h B (hp A B ha ((count_comparison A B).mp hb))
    · intro h A ha
      obtain ⟨hi,hr⟩ := h A ha
      exact (reciprocal_rate _ (count_sizes hi)).mpr hr A (count_self A)

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 每个有限整数图形都能保留给定比例的点，其两两差同时属于 D。 -/
def RichShapes (D : Set ℤ) (r : ℝ) :=
  ∀ S : Finset ℕ, ∃ T ⊆ S, r * S.card ≤ (T.card : ℝ) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x:ℤ) - y ∈ D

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

theorem dense_translate {h : ℕ → ℝ} (hh : RealSizes h) {r : ℝ} (hr : r < upperRate h)
    {A : Set ℕ} (hA : LocalFloor h A) (S : Finset ℕ) (C : ℕ) :
    ∃ u ≥ C, r * S.card ≤ (∑ s ∈ S, bit A (u+s) : ℕ) := by
  by_cases hz : S.card = 0
  · exact ⟨C,le_rfl,by simp [card_eq_zero.mp hz]⟩
  by_contra! hn
  obtain ⟨t,hrt,ht⟩ := exists_between hr
  have hp : 0 < (S.card:ℝ)*(t-r) := mul_pos (by positivity) (sub_pos.mpr hrt)
  let M := ∑ s ∈ S, s
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)/(S.card*(t-r)))
  obtain ⟨n,hn',he⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup (rate_below hh) ht) (N+1)
  have hn0 : 0 < n := by omega
  obtain ⟨u,hu,hhit⟩ := hA n hn0 C
  have hl (s : ℕ) : hits A u n ≤ hits A (u+s) n + s := by
    have hc := hits_add A u s n
    rw [add_comm s n,hits_add] at hc
    have := hits_le A u s
    omega
  have htotal := sum_le_sum (s:=S) (fun i _ => hl i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at htotal
  have hupp : ((∑ s ∈ S, hits A (u+s) n : ℕ):ℝ) ≤ n * (r * S.card) := by
    unfold hits
    rw [sum_comm,Nat.cast_sum]
    have ht' := sum_le_sum (s:=range n) (fun i _ => (hn (u+i) (by omega)).le)
    rw [sum_const,card_range,nsmul_eq_mul] at ht'
    simp_rw [show ∀ s i : ℕ, u+s+i = u+i+s by intro x y; omega]
    exact ht'
  have hl' : (S.card:ℝ)*hits A u n ≤ ↑(∑ s ∈ S, hits A (u+s) n : ℕ) + (M:ℝ) := by
    exact_mod_cast htotal
  have hlt := (div_lt_iff₀ hp).mp (hN.trans (show (N:ℝ) < n by exact_mod_cast (by omega : N<n)))
  have hge := mul_le_mul_of_nonneg_left
    (((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp he).le.trans hhit)
    (show 0 ≤ (S.card:ℝ) by positivity)
  nlinarith only [hl',hupp,hlt,hge]

theorem rich_floor {h : ℕ → ℝ} (hh : RealSizes h) {r : ℝ} (hr : r < upperRate h)
    {A : Set ℕ} (hA : LocalFloor h A) : RichShapes (D_A A) r := by
  classical
  intro S
  obtain ⟨C,hC⟩ := tail_clique A S
  obtain ⟨u,hu,he⟩ := dense_translate hh hr hA S C
  refine ⟨S.filter (fun x => u+x ∈ A),filter_subset ..,?_,?_⟩
  · simpa only [bit,sum_boole,Nat.cast_id] using he
  · intro x hx y hy _
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact hC u hu x hx y hy hx' hy'

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem rich_inter {D E : Set ℤ} {r s : ℝ} (hd : RichShapes D r) (he : RichShapes E s)
    (hr : 0 ≤ r) : RichShapes (D ∩ E) (r*s) := by
  intro S
  obtain ⟨T,ht,hn,hh⟩ := he S
  obtain ⟨F,hf,hf',he'⟩ := hd T
  refine ⟨F,hf.trans ht,?_,fun x hx y hy hxy =>
    ⟨he' x hx y hy hxy,hh x (hf hx) y (hf hy) hxy⟩⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hn hr).trans hf'

theorem rich_joint {ι : Type*} (D : ι → Set ℤ) (S : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, RichShapes (D i) (r i)) :
    RichShapes {d | ∀ i ∈ S, d ∈ D i} (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro F; exact ⟨F,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    have he : {d | ∀ j ∈ insert i S, d ∈ D j} = D i ∩ {d | ∀ j ∈ S, d ∈ D j} := by
      ext; simp
    rw [he,prod_insert hi]
    exact rich_inter (hd i (mem_insert_self ..))
      (ih (fun j hj => hr j (mem_insert_of_mem hj)) (fun j hj => hd j (mem_insert_of_mem hj)))
      (hr i (mem_insert_self ..)).le

theorem rich_gaps {D : Set ℤ} {r : ℝ} (hs : ∀ d ∈ D, -d ∈ D)
    (hr : 0 < r) (hd : RichShapes D r) : HasBoundedGaps D := by
  by_contra hn
  have bad (R : ℕ) : ∃ a : ℕ, R < a ∧ ∀ i ≤ R, (a:ℤ)-i ∉ D := by
    unfold HasBoundedGaps at hn
    push Not at hn
    obtain ⟨z,hz⟩ := hn (4*R+4) (by omega)
    by_cases he : z ≤ -2*(R:ℤ)-2
    · refine ⟨(-z).toNat,by omega,fun i hi hm => ?_⟩
      have := hz _ (hs _ hm); omega
    · refine ⟨(z+4*R+3).toNat,by omega,fun i hi hm => ?_⟩
      have := hz _ hm; omega
  have gen (k : ℕ) : ∃ F : Finset ℕ, F.card = k ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a:ℤ)-b ∉ D := by
    induction k with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨F,hf,h⟩ := ih
      obtain ⟨z,hz,hz'⟩ := bad (F.sup id)
      have hl (x) (hx : x ∈ F) : x ≤ F.sup id := le_sup (f:=id) hx
      have hm : z ∉ F := fun ht => hz.not_ge (hl _ ht)
      refine ⟨insert z F,by rw [card_insert_of_notMem hm,hf],?_⟩
      intro a ha b hb hne hab
      rcases mem_insert.mp ha with rfl|haF
      · exact hz' _ (hl _ ((mem_insert.mp hb).resolve_left (Ne.symm hne))) hab
      rcases mem_insert.mp hb with rfl|hbF
      · apply hz' _ (hl _ haF);simpa using hs _ hab
      · exact h _ haF _ hbF hne hab
  obtain ⟨k,hk⟩ := exists_nat_gt (1/r)
  obtain ⟨F,hf,h⟩ := gen k
  obtain ⟨T,ht,hn',hh⟩ := hd F
  have h1 : T.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    by_contra hne
    exact h a (ht ha) b (ht hb) hne (hh a ha b hb hne))
  rw [hf,mul_comm] at hn'
  exact ((div_lt_iff₀ hr).mp hk).not_ge (hn'.trans (by exact_mod_cast h1))

theorem positive_joint {ι : Type*} (A : ι → Set ℕ) (h : ι → ℕ → ℝ) (S : Finset ι)
    (hh : ∀ i ∈ S, RealSizes (h i)) (ha : ∀ i ∈ S, LocalFloor (h i) (A i))
    (hr : ∀ i ∈ S, 0 < upperRate (h i)) :
    HasBoundedGaps {d | ∀ i ∈ S, d ∈ D_A (A i)} := by
  let r (i : ι) := upperRate (h i) / 2
  have hp : ∀ i ∈ S, 0 < r i := fun i hi => half_pos (hr i hi)
  have ht := rich_joint (fun i => D_A (A i)) S r hp
    (fun i hi => rich_floor (hh i hi) (half_lt_self (hr i hi)) (ha i hi))
  exact rich_gaps (fun d hd i hi => neg_repeat (hd i hi)) (prod_pos hp) ht

/-- 在任意有限族中，每个下界都具有正的上相对增长率，恰好强制交集有界间隙。 -/
theorem joint_threshold {ι : Type*} (h : ι → ℕ → ℝ) (S : Finset ι)
    (hh : ∀ i ∈ S, RealSizes (h i)) :
    (∀ A : ι → Set ℕ, (∀ i ∈ S, LocalFloor (h i) (A i)) →
      HasBoundedGaps {d | ∀ i ∈ S, d ∈ D_A (A i)}) ↔
    (∀ i ∈ S, 0 < upperRate (h i)) := by
  refine ⟨?_,fun hr A ha => positive_joint A h S hh ha hr⟩
  intro hall i hi
  apply (gaps_threshold _ (hh i hi)).mp
  intro B hb
  classical
  let A (j : ι) := if j = i then B else Set.univ
  have ha : ∀ j ∈ S, LocalFloor (h j) (A j) := by
    intro j hj
    by_cases he : j = i
    · subst j; simpa [A] using (show LocalFloor (h i) B from hb)
    intro n hn C
    exact ⟨C,le_rfl,by simpa [A,he,hits,bit] using (hh j hj n hn).2⟩
  obtain ⟨M,hM,he⟩ := hall A ha
  refine ⟨M,hM,fun z => ?_⟩
  obtain ⟨d,hd,hlo,hhi⟩ := he z
  exact ⟨d,by simpa [A] using hd i hi,hlo,hhi⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- g(k) 是对任意 k 个指定位置的平移所要求的最低命中数。 -/
def ShapeFloor (g : ℕ → ℕ) (A : Set ℕ) :=
  ∀ S : Finset ℕ, S.Nonempty → ∀ C : ℕ, ∃ u ≥ C, g S.card ≤ ∑ s ∈ S, bit A (u+s)

def PackingCondition (A : Set ℕ) :=
  ∃ k : ℕ, 0 < k ∧ ∀ S : Finset ℕ, S.card = k → ¬ SeparatedShifts A S

theorem packing_sufficient {A : Set ℕ} (ha : PackingCondition A) : target A := by
  obtain ⟨k,_,he⟩ := ha
  change HasBoundedGaps (D_A A)
  by_contra h
  obtain ⟨F,hf,hs⟩ := many_shifts h k
  exact he F hf hs

theorem positive_packing {A : Set ℕ} {h : ℕ → ℝ} (hh : RealSizes h)
    (hr : 0 < upperRate h) (ha : LocalFloor h A) : PackingCondition A := by
  obtain ⟨k,hk⟩ := no_large_packing hh hr
  refine ⟨k,?_,hk A ha⟩
  by_contra! hn
  exact hk A ha ∅ (by simp;omega) ⟨0,by simp⟩

theorem packing_from_shape {g : ℕ → ℕ} {A : Set ℕ} (ha : ShapeFloor g A)
    (hg : ∃ k, 0 < k ∧ 2 ≤ g k) : PackingCondition A := by
  obtain ⟨k,hk,hg⟩ := hg
  refine ⟨k,hk,?_⟩
  rintro S hs ⟨C,hC⟩
  obtain ⟨u,hu,he⟩ := ha S (card_pos.mp (hs.symm ▸ hk)) C
  rw [hs] at he
  have := hC u hu
  omega

theorem small_shape {g : ℕ → ℕ} (hg : ¬ ∃ k, 0 < k ∧ 2 ≤ g k) :
    ShapeFloor g (twins {1}) := by
  classical
  intro S hS C
  obtain ⟨s,hs⟩ := hS
  obtain ⟨u,hu,ha,_⟩ := twins_many (Set.mem_singleton 1) one_pos (C+s)
  have h1 : g S.card ≤ 1 := by
    by_contra! hn; exact hg ⟨_,card_pos.mpr ⟨s,hs⟩,hn⟩
  refine ⟨u-s,by omega,h1.trans ?_⟩
  apply le_trans _ (single_le_sum (f:=fun i => bit (twins {1}) (u-s+i))
    (fun _ _ => Nat.zero_le _) hs)
  simp [show u-s+s = u by omega,bit,ha]

/-- 对任意可行的图形下界，某个大小上至少两点命中是精确阈值。 -/
theorem shape_threshold (g : ℕ → ℕ) (_hg : Sizes g) :
    (∀ A : Set ℕ, ShapeFloor g A → target A) ↔ ∃ k, 0 < k ∧ 2 ≤ g k := by
  constructor
  · intro h
    by_contra hn
    exact holes_exclude_gaps single_finite.1 (h _ (small_shape hn))
  · exact fun h _ ha => packing_sufficient (packing_from_shape ha h)

theorem twins_packing : PackingCondition (twins Set.univ) := by
  classical
  refine ⟨3,by decide,?_⟩
  rintro S hcard ⟨C,hC⟩
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let a := min x y
  let b := max x y
  have ha : a ∈ S := by unfold a;rcases le_total x y with h|h <;> simp [h,hx,hy]
  have hb : b ∈ S := by unfold b;rcases le_total x y with h|h <;> simp [h,hx,hy]
  have hab : a < b := by unfold a b;omega
  obtain ⟨u,hu,h₁,h₂⟩ := twins_many (Set.mem_univ (b-a)) (by omega) (C+a)
  have sub : ({a,b} : Finset ℕ) ⊆ S := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun i => bit (twins Set.univ) (u-a+i))
    sub (by intros;omega)).trans (hC (u-a) (by omega))
  have hba : u-a+b = u+(b-a) := by omega
  rw [sum_insert (show a ∉ ({b} : Finset ℕ) by simpa using hab.ne),sum_singleton] at ht
  simp [show u-a+a = u by omega,hba,bit,h₁,h₂] at ht

theorem twins_sublinear : upperRate (countRate (twins Set.univ)) ≤ 0 := by
  by_contra! hr
  have hzero : ¬ target (twins {1}) := holes_exclude_gaps single_finite.1
  have hi : (twins Set.univ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro C
    obtain ⟨u,hu,h₁,_⟩ := twins_many (Set.mem_univ 1) one_pos (C+1)
    exact ⟨u,h₁,by omega⟩
  have ht := (twins_profile (Set.mem_univ 1) _).mp (count_self (twins Set.univ))
  exact hzero (positive_forces_gaps (count_sizes hi) hr ((twins_profile (Set.mem_singleton 1) _).mpr ht))

theorem packing_strict :
    ∃ A : Set ℕ, PackingCondition A ∧ target A ∧
      upperRate (countRate A) ≤ 0 ∧ ∀ n u : ℕ, offset (n+1) ≤ u → hits A u n ≤ 2 :=
  ⟨twins Set.univ,twins_packing,packing_sufficient twins_packing,twins_sublinear,
    fun n u => twins_cap _ n u⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 甚至允许使用任意非单调判别函数，完整的局部计数上限仍然不够。 -/
theorem no_count_classifier :
    (¬ ∃ R : (ℕ → ℕ) → Prop, ∀ A : Set ℕ, target A ↔ R (ceilingCount A)) ∧
    (¬ ∃ R : (ℕ → ℕ) → Prop, ∀ A : Set ℕ, ReciprocalDiverges A ↔ R (ceilingCount A)) := by
  obtain ⟨A,B,he,⟨_,ha,ha'⟩,_,hb,hb'⟩ := identical_counts_opposite_results
  have h1 := (count_comparison A B).mp ((he _).mp (count_self A))
  have h2 := (count_comparison B A).mp ((he _).mpr (count_self B))
  have eq : ceilingCount A = ceilingCount B := funext (fun n => le_antisymm (h1 n) (h2 n))
  constructor
  · rintro ⟨R,hR⟩
    exact hb ((hR B).mpr (eq ▸ (hR A).mp ha))
  · rintro ⟨R,hR⟩
    exact hb' ((hR B).mpr (eq ▸ (hR A).mp ha'))

/-- 存在正的上 Banach 密度，直接用任意长区间的计数定义。 -/
def PositiveUB (A : Set ℕ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r * n ≤ (hits A u n:ℝ)

theorem rate_ub (A : Set ℕ) :
    PositiveUB A ↔ A.Infinite ∧ 0 < upperRate (countRate A) := by
  constructor
  · rintro ⟨r,hr,h⟩
    have lower (L : ℕ) (hL : 0 < L) : r*L ≤ countRate A L := by
      let H := ceilingCount A L
      have hex : ∃ C, ∀ u ≥ C, hits A u L ≤ H := by
        by_contra! hn
        have ge : H+1 ≤ H := peak_le (show OftenHits A L (H+1) from hn)
        omega
      obtain ⟨C,hC⟩ := hex
      by_contra! he
      have hpos : 0 < r*L - (H:ℝ) := sub_pos.mpr he
      obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)*(C+L) / (r*L-H))
      obtain ⟨n,hn,u,hu⟩ := h (N+1)
      have hlt := (div_lt_iff₀ hpos).mp
        (hN.trans (show (N:ℝ) < n by exact_mod_cast (by omega : N < n)))
      have ht := tile_bound (C:=C) (H:=2*H) hL
        (fun v hv => Nat.mul_le_mul_left 2 (hC v hv)) u n
      have ht' : 2*(L:ℝ)*hits A u n ≤ 2*(H:ℝ)*n + 2*(L:ℝ)*(C+L) := by exact_mod_cast ht
      have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (L:ℝ))
      nlinarith only [hlt,hu',ht']
    have hi : A.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro C
      obtain ⟨u,hu,hu'⟩ := peak_attained A 1 (C+1)
      have hp : (0:ℝ) < (ceilingCount A 1:ℝ) :=
        lt_of_lt_of_le (by positivity) (lower 1 one_pos)
      have hp' : 0 < hits A u 1 := lt_of_lt_of_le (by exact_mod_cast hp) hu'
      refine ⟨u,?_,by omega⟩
      by_contra he
      rw [hits,sum_range_one,Nat.add_zero] at hp'
      simp [bit,he] at hp'
    refine ⟨hi,?_⟩
    by_contra! hz
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((limsup_le_iff (rate_below (count_sizes hi)) (rate_above (count_sizes hi))).mp hz r hr)
    exact (not_lt.mpr ((le_div_iff₀ (by positivity : 0 < ((N+1:ℕ):ℝ))).mpr
      (lower (N+1) (by omega)))) (hN _ (Nat.le_succ _))
  · rintro ⟨hi,hr⟩
    obtain ⟨r,hp,ht⟩ := exists_between hr
    refine ⟨r,hp,fun N => ?_⟩
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (rate_below (count_sizes hi)) ht) (N+1)
    obtain ⟨u,_,hu⟩ := count_self A n (by omega) 0
    have hn' : 0 < n := by omega
    exact ⟨n,by omega,u,((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp he).le.trans hu⟩

theorem all_monotone_gap_conditions (P : Set ℕ → Prop) (hp : CountMonotone P) :
    (∀ A, P A → target A) ↔ (∀ A, P A → PositiveUB A) := by
  simp_rw [rate_ub]
  exact (optimal_monotone_conditions P hp).1

theorem positive_ub_packing {A : Set ℕ} (ha : PositiveUB A) : PackingCondition A := by
  obtain ⟨hi,hr⟩ := (rate_ub A).mp ha
  exact positive_packing (count_sizes hi) hr (count_self A)

theorem strict_weakening :
    (∀ A : Set ℕ, PositiveUB A → PackingCondition A) ∧
    (∀ A : Set ℕ, PackingCondition A → target A) ∧
    (∃ A : Set ℕ, PackingCondition A ∧ ¬ PositiveUB A) := by
  refine ⟨fun _ h => positive_ub_packing h, fun _ h => packing_sufficient h,?_⟩
  exact ⟨twins Set.univ,twins_packing,fun h => twins_sublinear.not_gt ((rate_ub _).mp h).2⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 补充问题中的非空性采用非零重复差，防止对角点造成平凡结论。 -/
def RepeatsPositive (A : Set ℕ) := ∃ d : ℕ, 0 < d ∧ (d:ℤ) ∈ D_A A

theorem nonzero_threshold (h : ℕ → ℝ) (_hh : RealSizes h) :
    (∀ A, LocalFloor h A → RepeatsPositive A) ↔ ∃ n : ℕ, 0 < n ∧ 1 < h n := by
  classical
  constructor
  · intro hall
    by_contra! hle
    let A := Set.range offset
    have ha : LocalFloor h A := by
      intro n hn C
      refine ⟨offset C,offset_ge _,(hle n hn).trans ?_⟩
      have hc : 1 ≤ hits A (offset C) n := by
        rw [hits_count]
        exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr hn,by
          rw [Nat.add_zero];exact ⟨C,rfl⟩⟩⟩
      exact_mod_cast hc
    obtain ⟨d,hp,hd⟩ := hall A ha
    obtain ⟨a,b,⟨t,ht⟩,⟨v,hv⟩,he,hl,_⟩ := far_pair hd (offset (d+1))
    have eq := same_pair (t:=t) (v:=v) (b:=b) hl.le
      (Or.inl ht.symm) (Or.inl hv.symm) (by omega) (by omega)
    subst v;omega
  · rintro ⟨n,hn,hg⟩ A ha
    obtain ⟨C,hC⟩ := tail_le A n
    obtain ⟨u,hu,hk⟩ := ha n hn C
    have hm : (1:ℝ) < hits (positiveDiff A) 0 n :=
      (hg.trans_le hk).trans_le (by exact_mod_cast hC u hu)
    have ht : 1 < hits (positiveDiff A) 0 n := by exact_mod_cast hm
    rw [hits_count] at ht
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp ht
    rcases Nat.eq_zero_or_pos a with h0|h0
    · exact ⟨b,by omega,by simpa [positiveDiff] using (mem_filter.mp hb).2⟩
    · exact ⟨a,h0,by simpa [positiveDiff] using (mem_filter.mp ha).2⟩

theorem gap_positive {A : Set ℕ} (ha : target A) : PositiveUB (positiveDiff A) := by
  classical
  obtain ⟨M,hM,h⟩ := ha
  have hc (u : ℕ) : 1 ≤ hits (positiveDiff A) u M := by
    obtain ⟨d,hd,hd₁,hd₂⟩ := h u
    rw [hits_count]
    refine card_pos.mpr ⟨d.toNat-u,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    change ((u+(d.toNat-u):ℕ):ℤ) ∈ D_A A
    rw [show ((u+(d.toNat-u):ℕ):ℤ) = d by omega];exact hd
  have hcnt (k : ℕ) : k ≤ hits (positiveDiff A) 0 (k*M) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Nat.succ_mul,hits_add]
      exact Nat.add_le_add ih (hc _)
  refine ⟨1/(M:ℝ),by positivity,fun N => ⟨N*M,Nat.le_mul_of_pos_right N hM,0,?_⟩⟩
  rw [Nat.cast_mul,← mul_assoc,mul_comm (1/(M:ℝ)),mul_assoc,
    div_mul_cancel₀ _ (by positivity : (M:ℝ) ≠ 0),mul_one]
  exact_mod_cast hcnt N

theorem sparse_no_density {h : ℕ → ℝ} (hh : RealSizes h) (hr : upperRate h ≤ 0) :
    ¬ PositiveUB (positiveDiff (sparse (rounded h))) := by
  intro ha
  obtain ⟨M,_,hM⟩ := packing_sufficient (positive_ub_packing ha)
  obtain ⟨d,hd,hd₁,hd₂⟩ := hM 1
  let ε : ℝ := 1/(4*((M:ℝ)+1))
  obtain ⟨j,hj⟩ := rho_small hh hr (show 0 < ε by unfold ε; positivity)
  obtain ⟨q,hq,hq',hdiv⟩ := tail_divisor (size_ceil hh) j
  have hg : M < q := by
    have ht := hq'.trans (mul_le_mul_of_nonneg_left hj (by norm_num))
    unfold ε at ht
    have hq0 : 0 < (q:ℝ) := by positivity
    field_simp at ht
    exact_mod_cast (show (M:ℝ) < q by linarith)
  obtain ⟨a,b,h₁,h₂,he,h₃,h₄⟩ :=
    far_pair (A:=positiveDiff (sparse (rounded h))) (d:=d) hd (2^j)
  have hv := Nat.le_of_dvd (show 0 < a-b by omega)
    (Nat.dvd_sub (hdiv a h₁ h₃.le) (hdiv b h₂ h₄.le))
  omega

theorem positive_diff_threshold (h : ℕ → ℝ) (hh : RealSizes h) :
    (∀ A, LocalFloor h A → PositiveUB (positiveDiff A)) ↔ 0 < upperRate h := by
  constructor
  · intro hall
    by_contra! hr
    apply sparse_no_density hh hr
    exact hall _ ((floor_ceil ..).mpr (sparse_profile (size_ceil hh)))
  · intro hr A ha
    exact gap_positive (positive_forces_gaps hh hr ha)

theorem interval_classification (h : ℕ → ℝ) (hh : RealSizes h) :
    ((∀ A, LocalFloor h A → target A) ↔ 0 < upperRate h) ∧
    ((∀ A, LocalFloor h A → PositiveUB (positiveDiff A)) ↔ 0 < upperRate h) ∧
    ((∀ A, LocalFloor h A → ReciprocalDiverges A) ↔ ¬ Summable (realRho h)) ∧
    ((∀ A, LocalFloor h A → RepeatsPositive A) ↔ ∃ n : ℕ, 0 < n ∧ 1 < h n) :=
  ⟨gaps_threshold h hh,positive_diff_threshold h hh,reciprocal_rate h hh,nonzero_threshold h hh⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 每种长度的窗口都能在任意远处达到一半。 -/
def Half (A : Set ℕ) : Prop :=
  ∀ L C : ℕ, 0 < L → ∃ u ≥ C, L ≤ 2 * hits A u L

def OverHalf (A : Set ℕ) : Prop :=
  ∀ L C : ℕ, 0 < L → ∃ u ≥ C, L < 2 * hits A u L

def edges (A : Set ℕ) (u a b : ℕ) :=
  ∑ i ∈ range b, (bit A (u+i) + bit A (u+i+a))

theorem edges_double (A : Set ℕ) (u a b : ℕ) :
    edges A u a b + edges A u b a = 2 * hits A u (a+b) := by
  have e (i j : ℕ) : edges A u i j = hits A u j + hits A (u+i) j := by
    simp only [edges,hits,sum_add_distrib,show ∀ k, u + k + i = u + i + k from
      fun k => by omega]
  rw [e,e]
  have h₁ := hits_add A u a b
  have h₂ := hits_add A u b a
  rw [Nat.add_comm b a] at h₂
  omega

theorem edges_le {A : Set ℕ} {u a : ℕ}
    (h : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1) (b : ℕ) :
    edges A u a b ≤ b := by
  have H : edges A u a b ≤ ∑ _i ∈ range b, 1 :=
    sum_le_sum (fun i _ => h (u+i) (by omega))
  simpa using H

theorem edges_sat {A : Set ℕ} {u a b : ℕ}
    (h : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1) (he : edges A u a b = b) :
    ∀ i < b, bit A (u+i) + bit A (u+i+a) = 1 := by
  have hle : ∀ i ∈ range b, bit A (u+i) + bit A (u+i+a) ≤ 1 :=
    fun i _ => h (u+i) (by omega)
  have heq : edges A u a b = ∑ _i ∈ range b, 1 := by simpa using he
  intro i hi
  exact (sum_eq_sum_iff_of_le hle).mp heq i (mem_range.mpr hi)

theorem no_odd_cycle (f : ℕ → ℕ) (a L n : ℕ) (hL : 0 < L)
    (hmod : ((2*n+1)*a) % L = 0)
    (h : ∀ i < L, f i + f ((i+a)%L) = 1) : False := by
  have step (j : ℕ) : f ((j*a)%L) + f (((j+1)*a)%L) = 1 := by
    have ht := h ((j*a)%L) (Nat.mod_lt _ hL)
    rw [Nat.mod_add_mod] at ht
    rwa [Nat.add_mul, one_mul]
  have even (k : ℕ) : f ((2*k*a)%L) = f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      have := step (2*k)
      have := step (2*k+1)
      omega
  have hfinal := step (2*n)
  rw [hmod, even] at hfinal
  omega

theorem incompatible {A : Set ℕ} (hA : Half A) (q r s : ℕ)
    (hq : 0 < q) (ho : Odd r) (he : Even s)
    (ha : ((q*r : ℕ) : ℤ) ∉ D_A A) (hb : ((q*s : ℕ) : ℤ) ∉ D_A A) : False := by
  obtain ⟨x,hx⟩ := ho
  obtain ⟨y,hy⟩ := he
  let a := q*r
  let b := q*s
  have hL : 0 < a+b := Nat.add_pos_left (Nat.mul_pos hq (by omega)) _
  obtain ⟨C,hC⟩ := avoid ha
  obtain ⟨B,hB⟩ := avoid hb
  obtain ⟨u,hu,hs⟩ := hA (a+b) (C+B) hL
  have h₁ : ∀ n ≥ u, bit A n + bit A (n+a) ≤ 1 := fun n hn => hC n (by omega)
  have h₂ : ∀ n ≥ u, bit A n + bit A (n+b) ≤ 1 := fun n hn => hB n (by omega)
  have ha' := edges_le h₁ b
  have hb' := edges_le h₂ a
  have hsum := edges_double A u a b
  have fa := edges_sat h₁ (b := b) (by omega)
  have fb := edges_sat h₂ (b := a) (by omega)
  apply no_odd_cycle (fun i => bit A (u+i)) a (a+b) (x+y) hL
  · rw [show 2*(x+y)+1 = r+s by omega]
    have hc : (r+s)*a = (a+b)*r := by unfold a b; ring
    rw [hc,Nat.mul_mod_right]
  · intro i hi
    by_cases hi' : i < b
    · rw [Nat.mod_eq_of_lt (show i+a < a+b by omega), ← Nat.add_assoc]
      exact fa i hi'
    · have hr : (i+a)%(a+b) = i-b := by
        rw [show i+a = (i-b)+(a+b) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hr, Nat.add_comm (bit A (u+i))]
      have hb'' := fb (i-b) (by omega)
      rwa [show u+(i-b)+b = u+i by omega] at hb''

theorem over_all {A : Set ℕ} (hA : OverHalf A) (z : ℤ) : z ∈ D_A A := by
  have hnat (n : ℕ) : (n : ℤ) ∈ D_A A := by
    by_contra h
    obtain ⟨B,hB⟩ := avoid h
    by_cases hn : n = 0
    · subst n
      obtain ⟨u,hu,hs⟩ := hA 1 B (by decide)
      simp [hits] at hs
      have := hB u hu
      simp only [Nat.add_zero] at this
      omega
    · obtain ⟨u,hu,hs⟩ := hA (n+n) B (by omega)
      have h1 := edges_le (A := A) (a := n) (u := u)
        (fun j hj => hB j (by omega)) n
      have h2 := edges_double A u n n
      omega
  rcases le_or_gt 0 z with hz|hz
  · simpa [Int.toNat_of_nonneg hz] using hnat z.toNat
  · simpa [Int.toNat_of_nonneg (show 0 ≤ -z by omega)] using neg_repeat (hnat (-z).toNat)

theorem half_zero {A : Set ℕ} (h : Half A) : 0 ∈ D_A A := by
  by_contra hn
  have hz : ((0:ℕ):ℤ) ∉ D_A A := by simpa using hn
  obtain ⟨B,hB⟩ := avoid hz
  obtain ⟨u,hu,hs⟩ := h 1 B (by decide)
  have h₁ := hB u hu
  simp [hits] at hs
  rw [Nat.add_zero] at h₁
  omega

theorem scaled {ι : Type*} (A : ι → Set ℕ) (S : Finset ι) (hA : ∀ i ∈ S, Half (A i))
    (q : ℕ) (hq : 0 < q) (z : ℕ) :
    ∃ n : ℕ, z ≤ n ∧ n < z + 2^S.card ∧ ∀ i ∈ S, ((q*n : ℕ) : ℤ) ∈ D_A (A i) := by
  classical
  induction S using Finset.strongInductionOn generalizing q z with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      exact ⟨z,le_rfl,by simp,by simp⟩
    have hs : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hpow : 2 ≤ 2^S.card := by
      calc
        2 = 2^1 := by simp
        _ ≤ 2^S.card := Nat.pow_le_pow_right (by decide) hs
    by_cases hm : ∀ i ∈ S, ∀ a : ℕ, ((q*(2*a+1) : ℕ) : ℤ) ∈ D_A (A i)
    · exact ⟨2*(z/2)+1,by omega,by omega,fun i hi => hm i hi (z/2)⟩
    push Not at hm
    obtain ⟨i,hi,a,ha⟩ := hm
    obtain ⟨m,hm,hm',hr⟩ := ih (S.erase i) (erase_ssubset hi)
      (fun j hj => hA j (mem_of_mem_erase hj)) (q*2) (by omega) ((z+1)/2)
    have hcard : S.card = (S.erase i).card + 1 := by rw [card_erase_of_mem hi];omega
    refine ⟨2*m,by omega,?_,?_⟩
    · rw [hcard,pow_succ]
      omega
    · intro j hj
      by_cases hji : j = i
      · subst j
        by_contra hbad
        exact incompatible (hA i hi) q (2*a+1) (2*m) hq ⟨a,rfl⟩ ⟨m, by omega⟩ ha hbad
      · rw [← mul_assoc]
        exact hr j (mem_erase.mpr ⟨hji,hj⟩)

def GapAtMost (D : Set ℤ) (M : ℕ) :=
  ∀ z : ℤ, ∃ s ∈ D, z ≤ s ∧ s < z + (M:ℤ)

theorem half_joint {ι : Type*} (A : ι → Set ℕ) (S : Finset ι) (hA : ∀ i ∈ S, Half (A i)) :
    GapAtMost {d | ∀ i ∈ S, d ∈ D_A (A i)} (2^S.card) := by
  intro z
  have hn (n : ℕ) := scaled A S hA 1 (by decide) n
  simp only [one_mul] at hn
  by_cases hz : 0 ≤ z
  · obtain ⟨m,hm,hu,hr⟩ := hn z.toNat
    exact ⟨m, hr, by omega, by omega⟩
  by_cases hu : 0 < z + ((2^S.card : ℕ):ℤ)
  · exact ⟨0, fun i hi => half_zero (hA i hi),by omega,hu⟩
  obtain ⟨m,hm,hm',hr⟩ := hn (1-z-((2^S.card : ℕ):ℤ)).toNat
  exact ⟨-(m:ℤ),fun i hi => neg_repeat (hr i hi),by omega,by omega⟩

theorem half_single {A : Set ℕ} (hA : Half A) : GapAtMost (D_A A) 2 := by
  have h := half_joint (fun _ : Unit => A) {()} (by intro _ _;exact hA)
  simpa using h

def stripe (w p : ℕ) : Set ℕ := { n | n % p < w }

theorem stripe_period (w p u : ℕ) : bit (stripe w p) (p+u) = bit (stripe w p) u := by
  have he : p + u ∈ stripe w p ↔ u ∈ stripe w p := by
    change (p + u) % p < w ↔ u % p < w
    rw [Nat.add_mod_left]
  by_cases h : u ∈ stripe w p
  · simp only [bit, ite_eq_left h, ite_eq_left (he.mpr h)]
  · simp only [bit, ite_eq_right h, ite_eq_right (mt he.mp h)]

theorem stripe_block (w p : ℕ) (hw : w ≤ p) :
    hits (stripe w p) 0 p = w := by
  have eq : hits (stripe w p) 0 p = ∑ i ∈ range p, if i < w then 1 else 0 := by
    apply sum_congr rfl
    intro i hi
    simp [bit,stripe,Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq, ← sum_filter]
  have he : (range p).filter (fun i => i < w) = range w := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [he]

theorem stripe_many (w p : ℕ) (hw : w ≤ p) (k : ℕ) :
    hits (stripe w p) 0 (p*k) = w*k := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (p*k),hits_add,stripe_block w p hw, Nat.zero_add]
    have h : hits (stripe w p) p (p*k) = hits (stripe w p) 0 (p*k) := by
      simp only [hits, Nat.zero_add, stripe_period]
    rw [h,ih,Nat.mul_succ, Nat.add_comm]

theorem stripe_miss {w p d : ℕ} (h₁ : w ≤ d % p) (h₂ : d % p + w ≤ p) (_hp : 0 < p) :
    (d : ℤ) ∉ D_A (stripe w p) := by
  intro h
  have hi : Set.Infinite {x : ℕ × ℕ | x.1 ∈ stripe w p ∧ x.2 ∈ stripe w p ∧
      (x.1 : ℤ)-x.2 = d} := h
  obtain ⟨⟨a,b⟩,ha,hb,hd⟩ := hi.nonempty
  change a % p < w at ha
  change b % p < w at hb
  dsimp only at hd
  have he : a = b+d := by omega
  rw [he,Nat.add_mod,Nat.mod_eq_of_lt (show b%p + d%p < p by omega)] at ha
  omega

def stripes (i : ℕ) := stripe (2^i) (2*(2^i))

theorem stripe_dvd (t n : ℕ) (h : ∀ i < t, (n : ℤ) ∈ D_A (stripes i)) :
    2^t ∣ n := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨r,hr⟩ := ih (fun i hi => h i (by omega))
    have ht := h t (by omega)
    by_cases he : Even r
    · obtain ⟨b,hb⟩ := he
      exact ⟨b,by rw [hr,hb,pow_succ];ring⟩
    · have hr' : r = 2*(r/2)+1 := by
        by_contra hn
        exact he ⟨r/2,by omega⟩
      have hp : 0 < 2^t := by positivity
      have hm : n % (2*(2^t)) = 2^t := by
        have hh : n = 2^t + (2*(2^t))*(r/2) := by
          calc
            n = 2^t * (2*(r/2)+1) := by rw [← hr',hr]
            _ = _ := by ring
        rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
      exact False.elim (stripe_miss (w := 2^t) (p := 2*(2^t)) (d := n)
        (by omega) (by omega) (by omega) ht)

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- [d,d+t] 整段都没有重复差。 -/
def MissingRun (A : Set ℕ) (d t : ℕ) :=
  ∀ j : ℕ, d ≤ j → j ≤ d+t → (j:ℤ) ∉ D_A A

/-- 长度 2d+t 的区间中，按最小点为原点，将高段平移 d+t 后与低段互斥。 -/
theorem interval_cap {A : Set ℕ} {d t : ℕ} (h : MissingRun A d t) :
    ∃ C : ℕ, ∀ u ≥ C, hits A u (2*d+t) ≤ d := by
  classical
  obtain ⟨C,hC⟩ := tail_clique A (range (2*d+t))
  refine ⟨C,fun u hu => ?_⟩
  rw [hits_count]
  let F := (range (2*d+t)).filter (fun i => u+i ∈ A)
  change F.card ≤ d
  by_cases hF : F.Nonempty
  · let a := F.min' hF
    have ha : a ∈ F := min'_mem _ hF
    have lo (i : ℕ) (hi : i ∈ F) : a ≤ i := min'_le _ i hi
    have up (i : ℕ) (hi : i ∈ F) : i < 2*d+t := mem_range.mp (mem_filter.mp hi).1
    have sep (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) : i < j+d ∨ j+d+t < i := by
      by_contra! hr
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      apply h (i-j) (by omega) (by omega)
      rw [show ((i-j:ℕ):ℤ) = (i:ℤ)-j by omega]
      exact hC u hu i hi j hj hi' hj'
    rw [← card_range d]
    apply card_le_card_of_injOn (fun i => if i < a+d then i-a else i-a-(d+t))
    · intro i hi
      have hia := sep i a hi ha
      have hui := up i hi
      have hlo := lo i hi
      apply mem_range.mpr
      change (if i < a+d then i-a else i-a-(d+t)) < d
      split <;> omega
    · intro i hi j hj he
      have hia := sep i a hi ha
      have hja := sep j a hj ha
      have hij := sep i j hi hj
      have hji := sep j i hj hi
      have hli := lo i hi
      have hlj := lo j hj
      dsimp only at he
      split at he <;> split at he <;> omega
  · simp [not_nonempty_iff_eq_empty.mp hF]

theorem cap_multiple {A : Set ℕ} {C d p : ℕ}
    (hc : ∀ u ≥ C, hits A u p ≤ d) (k u : ℕ) (hu : C ≤ u) : hits A u (p*k) ≤ d*k := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [Nat.mul_succ,hits_add,Nat.mul_succ]
    exact Nat.add_le_add ih (hc _ (by omega))

/-- 精确上界，整周期部分和尾段分别计算。 -/
def blockCap (d t n : ℕ) := d*(n/(2*d+t)) + min (n%(2*d+t)) d

theorem missing_bound {A : Set ℕ} {d t : ℕ} (hd : 0 < d) (h : MissingRun A d t) :
    ∀ n : ℕ, ceilingCount A n ≤ blockCap d t n := by
  obtain ⟨C,hC⟩ := interval_cap h
  intro n
  obtain ⟨u,hu,hk⟩ := peak_attained A n C
  let p := 2*d+t
  have ht : hits A (u+p*(n/p)) (n%p) ≤ d := by
    have hle := hC (u+p*(n/p)) (by omega)
    change hits A _ p ≤ d at hle
    have := Nat.mod_lt n (show 0 < p by unfold p;omega)
    have hx := hits_add A (u+p*(n/p)) (n%p) (p-n%p)
    rw [Nat.add_sub_of_le this.le] at hx
    omega
  conv_rhs at hk => rw [← Nat.div_add_mod n p,hits_add]
  exact hk.trans (Nat.add_le_add (cap_multiple hC (n/p) u hu) (le_min (hits_le ..) ht))

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem stripe_shift (d p k n : ℕ) :
    hits (stripe d p) (p*k) n = hits (stripe d p) 0 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (p*k)]
    conv_rhs => rw [← ih]
    simp only [hits,add_assoc,stripe_period]

theorem stripe_short (d p r : ℕ) (hr : r < p) :
    hits (stripe d p) 0 r = min r d := by
  classical
  rw [hits_count]
  have he : (range r).filter (fun i => 0+i ∈ stripe d p) = range (min r d) := by
    ext i
    simp only [mem_filter, mem_range,Nat.zero_add, stripe,Set.mem_ofPred_eq]
    by_cases hi : i < r
    · rw [Nat.mod_eq_of_lt (hi.trans hr)]
      omega
    · omega
  rw [he,card_range]

theorem stripe_exact (d t n : ℕ) (hd : 0 < d) :
    hits (stripe d (2*d+t)) 0 n = blockCap d t n := by
  let p := 2*d+t
  have hp : 0 < p := by unfold p;omega
  conv_lhs => rw [← Nat.div_add_mod n p,hits_add]
  change hits (stripe d p) 0 (p*(n/p)) + hits (stripe d p) (0+p*(n/p)) (n%p) = _
  rw [stripe_many _ _ (by unfold p;omega),zero_add,stripe_shift,stripe_short _ _ _ (Nat.mod_lt _ hp)]
  rfl

theorem stripe_run (d t : ℕ) (hd : 0 < d) : MissingRun (stripe d (2*d+t)) d t := by
  intro j hj hj'
  have hmod : j % (2*d+t) = j := Nat.mod_eq_of_lt (by omega)
  exact stripe_miss (by omega) (by omega) (by omega)

theorem stripe_profile (d t n : ℕ) (hd : 0 < d) :
    ceilingCount (stripe d (2*d+t)) n = blockCap d t n := by
  apply le_antisymm (missing_bound hd (stripe_run d t hd) n)
  apply peak_le
  intro C
  exact ⟨(2*d+t)*C,Nat.le_mul_of_pos_left _ (by omega),by rw [stripe_shift,stripe_exact _ _ _ hd]⟩

/-- 对任意给定的候选空档，所有长度的局部计数上界可由一个周期集合同时达到。 -/
theorem run_feasible (h : ℕ → ℝ) {d t : ℕ} (hd : 0 < d) :
    (∃ A : Set ℕ, LocalFloor h A ∧ MissingRun A d t) ↔
    ∀ n : ℕ, 0 < n → h n ≤ (blockCap d t n:ℝ) := by
  constructor
  · rintro ⟨A,ha,hm⟩ n hn
    by_contra! hh
    have hl : OftenHits A n (blockCap d t n+1) := by
      intro C
      obtain ⟨u,hu,hv⟩ := ha n hn C
      have : blockCap d t n < hits A u n := by exact_mod_cast hh.trans_le hv
      exact ⟨u,hu,this⟩
    exact (Nat.not_succ_le_self _) ((peak_le hl).trans (missing_bound hd hm n))
  · intro hf
    refine ⟨stripe d (2*d+t), ?_, stripe_run d t hd⟩
    intro n hn C
    exact ⟨(2*d+t)*C,Nat.le_mul_of_pos_left _ (by omega), by
      rw [stripe_shift,stripe_exact _ _ _ hd]; exact hf n hn⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem bound_iff_run (A : Set ℕ) (t : ℕ) :
    GapAtMost (D_A A) (t+1) ↔ ∀ d : ℕ, 0 < d → ¬ MissingRun A d t := by
  constructor
  · intro ha d hd hr
    obtain ⟨z,hz,hz₁,hz₂⟩ := ha d
    apply hr z.toNat (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  · intro h z
    have ex (d : ℕ) (hd : 0 < d) : ∃ j : ℕ, d ≤ j ∧ j ≤ d+t ∧ (j:ℤ) ∈ D_A A := by
      by_contra! hn
      exact h d hd hn
    by_cases h₁ : 0 < z
    · obtain ⟨j,hj,hj',he⟩ := ex z.toNat (by omega)
      exact ⟨j,he,by omega,by omega⟩
    by_cases h₂ : z+t < 0
    · obtain ⟨j,hj,hj',he⟩ := ex (-z-t).toNat (by omega)
      exact ⟨-(j:ℤ),neg_repeat he,by omega,by omega⟩
    have hz : (0:ℤ) ∈ D_A A := by
      by_contra hn
      obtain ⟨C,hC⟩ := avoid (A:=A) (d:=0) (by simpa using hn)
      obtain ⟨j,_,_,he⟩ := ex 1 one_pos
      obtain ⟨a,b,ha,_,_,ha',_⟩ := far_pair he C
      have ht := hC a ha'.le
      simp [bit,ha] at ht
    exact ⟨0,hz,by omega,by omega⟩

/-- 对任意按区间最大点数单调的条件，全部极值检验只需考察一族显式周期集合。 -/
theorem periodic_obstructions (P : Set ℕ → Prop) (hp : CountMonotone P) (t : ℕ) :
    (∀ A : Set ℕ, P A → GapAtMost (D_A A) (t+1)) ↔
      (∀ d : ℕ, 0 < d → ¬ P (stripe d (2*d+t))) := by
  constructor
  · intro h d hd he
    exact (bound_iff_run _ _).mp (h _ he) d hd (stripe_run d t hd)
  · intro h A ha
    apply (bound_iff_run _ _).mpr
    intro d hd hr
    apply h d hd
    apply hp A _ ha
    intro n
    rw [stripe_profile d t n hd]
    exact missing_bound hd hr n

/-- 最小一致间隙界的精确算术判据，无需对集合进行搜索。 -/
theorem uniform_bound_exact (h : ℕ → ℝ) (t : ℕ) :
    (∀ A : Set ℕ, LocalFloor h A → GapAtMost (D_A A) (t+1)) ↔
      ∀ d : ℕ, 0 < d → ∃ n : ℕ, 0 < n ∧ (blockCap d t n:ℝ) < h n := by
  constructor
  · intro hall d hd
    by_contra! he
    obtain ⟨A,hA,hr⟩ := (run_feasible h (t:=t) hd).mpr he
    exact (bound_iff_run _ _).mp (hall A hA) d hd hr
  · intro hf A ha
    apply (bound_iff_run _ _).mpr
    intro d hd hr
    obtain ⟨n,hn,ht⟩ := hf d hd
    exact ht.not_ge ((run_feasible h hd).mp ⟨A,ha,hr⟩ n hn)

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem cap_estimates (d t n : ℕ) (hd : 0 < d) :
    d*n ≤ (2*d+t)*blockCap d t n ∧ (2*d+t)*blockCap d t n ≤ d*n + (2*d+t)*d := by
  let p := 2*d+t
  let r := n%p
  have hr : r < p := Nat.mod_lt _ (by unfold p;omega)
  have hd' : d ≤ p := by unfold p;omega
  have hlo : d*r ≤ p*min r d := by
    rcases le_total r d with h|h
    · rw [min_eq_left h];exact Nat.mul_le_mul_right _ hd'
    · rw [min_eq_right h,mul_comm p d]; exact Nat.mul_le_mul_left _ hr.le
  have hup : p*min r d ≤ p*d := Nat.mul_le_mul_left _ (min_le_right ..)
  have he : d*n = p*(d*(n/p)) + d*r := by
    calc
      _ = d*(p*(n/p)+r) := by rw [show p*(n/p)+r = n from Nat.div_add_mod n p]
      _ = _ := by ring
  change d*n ≤ p*(d*(n/p)+min r d) ∧ p*(d*(n/p)+min r d) ≤ d*n + p*d
  rw [he,Nat.mul_add]
  omega

theorem above_period_ratio {h : ℕ → ℝ} (hh : RealSizes h) (d t : ℕ)
    (hd : 0 < d) (hr : (d:ℝ) / (2*d+t) < upperRate h) :
    ∃ n : ℕ, 0 < n ∧ (blockCap d t n:ℝ) < h n := by
  obtain ⟨r,hl,hu⟩ := exists_between hr
  have hp : 0 < (2:ℝ)*d+t := by positivity
  have he : 0 < r*(2*d+t)-d := sub_pos.mpr ((div_lt_iff₀ hp).mp hl)
  obtain ⟨N,hN⟩ := exists_nat_gt (((2:ℝ)*d+t)*d/(r*(2*d+t)-d))
  obtain ⟨n,hn,hrn⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup (rate_below hh) hu) (N+1)
  have hn0 : 0 < n := by omega
  have hm := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hrn
  have hlt := (div_lt_iff₀ he).mp (hN.trans (show (N:ℝ) < n by exact_mod_cast (by omega : N < n)))
  have hb : ((2:ℝ)*d+t)*blockCap d t n ≤ (d:ℝ)*n + (2*d+t)*d := by
    exact_mod_cast (cap_estimates d t n hd).2
  refine ⟨n,hn0,lt_of_mul_lt_mul_left ?_ hp.le⟩
  nlinarith only [hb,hlt,mul_lt_mul_of_pos_left hm hp]

theorem below_half_stripe {h : ℕ → ℝ} (hh : RealSizes h) (hr : upperRate h < 1/2) (t : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → h n ≤ (blockCap d t n:ℝ) := by
  obtain ⟨r,hl,hu⟩ := exists_between hr
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((limsup_le_iff (rate_below hh) (rate_above hh)).mp (le_refl (upperRate h)) r hl)
  have he : 0 < 1-2*r := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (r*t/(1-2*r))
  let d := N+k+1
  have hd : 0 < d := by unfold d; omega
  have hlt := (div_lt_iff₀ he).mp (hk.trans (show (k:ℝ) < d by exact_mod_cast
    (show k < d by unfold d;omega)))
  refine ⟨d,hd,fun n hn => ?_⟩
  by_cases hs : n ≤ d
  · have ht : n < 2*d+t := by omega
    simpa [blockCap,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,min_eq_left hs] using (hh n hn).2
  have hm := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp (hN n (by unfold d at hs;omega))
  have hb : (d:ℝ)*n ≤ ((2:ℝ)*d+t)*blockCap d t n := by exact_mod_cast (cap_estimates d t n hd).1
  have hp : 0 < (2:ℝ)*d+t := by positivity
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hb,mul_lt_mul_of_pos_right hlt (by positivity : 0 < (n:ℝ)),mul_lt_mul_of_pos_left hm hp]

end Intervals332

open Finset Filter Topology
namespace Intervals332

def UniformBound (P : Set ℕ → Prop) :=
  ∃ M : ℕ, 0 < M ∧ ∀ A : Set ℕ, P A → GapAtMost (D_A A) M

theorem half_rate_two {h : ℕ → ℝ} (hh : RealSizes h) (hr : 1/2 ≤ upperRate h) :
    ∀ A : Set ℕ, LocalFloor h A → GapAtMost (D_A A) 2 := by
  apply (uniform_bound_exact h 1).mpr
  intro d hd
  apply above_period_ratio hh d 1 hd
  refine lt_of_lt_of_le ?_ hr
  rw [Nat.cast_one]
  apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)*d+1)).mpr
  linarith

/-- 存在统一间隙界比每个集合各自有界更强，临界值为二分之一。 -/
theorem uniform_threshold (h : ℕ → ℝ) (hh : RealSizes h) :
    UniformBound (LocalFloor h) ↔ 1/2 ≤ upperRate h := by
  constructor
  · rintro ⟨M,hM,hb⟩
    by_contra! hr
    obtain ⟨d,hd,hs⟩ := below_half_stripe hh hr (M-1)
    rw [← Nat.sub_add_cancel hM] at hb
    obtain ⟨n,hn,he⟩ := (uniform_bound_exact h _).mp hb d hd
    exact he.not_ge (hs n hn)
  · exact fun hr => ⟨2,by decide,half_rate_two hh hr⟩

theorem strict_half_one {h : ℕ → ℝ} (hh : RealSizes h) (hr : 1/2 < upperRate h) :
    ∀ A : Set ℕ, LocalFloor h A → GapAtMost (D_A A) 1 := by
  apply (uniform_bound_exact h 0).mpr
  intro d hd
  apply above_period_ratio hh d 0 hd
  refine lt_of_le_of_lt ?_ hr
  rw [Nat.cast_zero,add_zero]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*d)).mpr
  linarith

/-- 所有局部最大计数单调条件的统一界均可降至 2。 -/
theorem uniform_monotone (P : Set ℕ → Prop) (hp : CountMonotone P) :
    (UniformBound P ↔ ∀ A : Set ℕ, P A → A.Infinite ∧ 1/2 ≤ upperRate (countRate A)) ∧
    (UniformBound P ↔ ∀ A : Set ℕ, P A → GapAtMost (D_A A) 2) := by
  have f : UniformBound P → ∀ A : Set ℕ, P A → A.Infinite ∧ 1/2 ≤ upperRate (countRate A) := by
    rintro ⟨M,hM,hb⟩ A ha
    have hi := gap_infinite (A:=A) ⟨M,hM,hb A ha⟩
    refine ⟨hi,(uniform_threshold _ (count_sizes hi)).mp ⟨M,hM,fun B hB => ?_⟩⟩
    exact hb B (hp A B ha ((count_comparison A B).mp hB))
  have g : (∀ A : Set ℕ, P A → A.Infinite ∧ 1/2 ≤ upperRate (countRate A)) →
      ∀ A : Set ℕ, P A → GapAtMost (D_A A) 2 := by
    intro hall A ha
    obtain ⟨hi,hr⟩ := hall A ha
    exact half_rate_two (count_sizes hi) hr A (count_self A)
  exact ⟨⟨f,fun h => ⟨2,by decide,g h⟩⟩, ⟨fun h => g (f h),fun h => ⟨2,by decide,h⟩⟩⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

def PrefixAtLeast (δ : ℝ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, δ*n ≤ (hits A 0 n:ℝ)

def BanachAtLeast (δ : ℝ) (A : Set ℕ) : Prop :=
  ∀ r : ℝ, r < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r*n ≤ (hits A u n:ℝ)

/-- 可使用下密度、上密度或上 Banach 密度等下界。 -/
def DensityClass (P : Set ℕ → Prop) (δ : ℝ) : Prop :=
  (∀ A, PrefixAtLeast δ A → P A) ∧ (∀ A, P A → BanachAtLeast δ A)

theorem count_lower_rate {A : Set ℕ} {r : ℝ}
    (h : ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℕ, r*n ≤ (hits A u n:ℝ)) (L : ℕ) (hL : 0 < L) :
    r*L ≤ countRate A L := by
  let H := ceilingCount A L
  have hex : ∃ C, ∀ u ≥ C, hits A u L ≤ H := by
    by_contra! hn
    have ge : H+1 ≤ H := peak_le (show OftenHits A L (H+1) from hn)
    omega
  obtain ⟨C,hC⟩ := hex
  by_contra! he
  have hpos : 0 < r*L - (H:ℝ) := sub_pos.mpr he
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)*(C+L) / (r*L-H))
  obtain ⟨n,hn,u,hu⟩ := h (N+1)
  have hlt := (div_lt_iff₀ hpos).mp
    (hN.trans (show (N:ℝ) < n by exact_mod_cast (by omega : N < n)))
  have ht := tile_bound (C:=C) (H:=2*H) hL
    (fun v hv => Nat.mul_le_mul_left 2 (hC v hv)) u n
  have ht' : 2*(L:ℝ)*hits A u n ≤ 2*(H:ℝ)*n + 2*(L:ℝ)*(C+L) := by exact_mod_cast ht
  have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (L:ℝ))
  nlinarith only [hlt,hu',ht']

theorem banach_floor {A : Set ℕ} {δ : ℝ} (ha : BanachAtLeast δ A) :
    LocalFloor (fun n => δ*n) A := by
  intro n hn C
  obtain ⟨u,hu,he⟩ := peak_attained A n C
  refine ⟨u,hu,le_trans (b:=countRate A n) ?_ (by unfold countRate;exact_mod_cast he)⟩
  have hp : 0 < (n:ℝ) := by positivity
  by_contra! h
  obtain ⟨r,hl,hr⟩ := exists_between ((div_lt_iff₀ hp).mpr h)
  exact ((div_lt_iff₀ hp).mp hl).not_ge (count_lower_rate (ha r hr) n hn)

theorem banach_half {δ : ℝ} {A : Set ℕ} (hd : 1/2 ≤ δ) (ha : BanachAtLeast δ A) :
    Half A := by
  intro n C hn
  obtain ⟨u,hu,h⟩ := banach_floor ha n hn C
  refine ⟨u,hu,?_⟩
  have he := (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (n:ℝ))).trans h
  exact_mod_cast (show (n:ℝ) ≤ 2*hits A u n by linarith)

theorem banach_over {δ : ℝ} {A : Set ℕ} (hd : 1/2 < δ) (ha : BanachAtLeast δ A) :
    OverHalf A := by
  intro n C hn
  obtain ⟨u,hu,h⟩ := banach_floor ha n hn C
  refine ⟨u,hu,?_⟩
  have he := (mul_lt_mul_of_pos_right hd (by positivity : 0 < (n:ℝ))).trans_le h
  exact_mod_cast (show (n:ℝ) < 2*hits A u n by linarith)

/-- 周期反例满足从第一个点开始的每个前缀下界。 -/
theorem stripe_prefix {δ : ℝ} {d t : ℕ} (hd : 0 < d)
    (hr : δ*((2:ℝ)*d+t) ≤ d) : PrefixAtLeast δ (stripe d (2*d+t)) := by
  intro n
  rw [stripe_exact _ _ _ hd]
  have h : (d:ℝ)*n ≤ (2*d+t)*blockCap d t n := by exact_mod_cast (cap_estimates d t n hd).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)*d+t)
  nlinarith only [h,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (n:ℝ))]

theorem below_density_stripe {δ : ℝ} (hr : δ < 1/2) (t : ℕ) :
    ∃ A : Set ℕ, PrefixAtLeast δ A ∧ ¬ GapAtMost (D_A A) (t+1) := by
  have he : 0 < 1-2*δ := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (δ*t/(1-2*δ))
  have ht := (div_lt_iff₀ he).mp (hk.trans (show (k:ℝ) < ((k+1:ℕ):ℝ) by norm_num))
  have hd : 0 < k+1 := by omega
  refine ⟨stripe (k+1) (2*(k+1)+t),stripe_prefix hd (by nlinarith),fun h => ?_⟩
  exact (bound_iff_run _ _).mp h _ hd (stripe_run _ _ hd)

end Intervals332

open Finset Filter Topology
namespace Intervals332

theorem full_prefix {δ : ℝ} (h : δ ≤ 1) : PrefixAtLeast δ Set.univ := by
  intro n
  simpa [hits,bit] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ))

theorem banach_class (δ : ℝ) : DensityClass (BanachAtLeast δ) δ := by
  refine ⟨fun A h r hr N => ⟨N,le_rfl,0,?_⟩, fun _ h => h⟩
  exact (mul_le_mul_of_nonneg_right hr.le (by positivity : 0 ≤ (N:ℝ))).trans (h N)

def LowerAtLeast (δ : ℝ) (A : Set ℕ) :=
  ∀ r : ℝ, r < δ → ∀ᶠ n : ℕ in atTop, r*n ≤ (hits A 0 n:ℝ)
def UpperAtLeast (δ : ℝ) (A : Set ℕ) :=
  ∀ r : ℝ, r < δ → ∃ᶠ n : ℕ in atTop, r*n ≤ (hits A 0 n:ℝ)

theorem lower_class (δ : ℝ) : DensityClass (LowerAtLeast δ) δ := by
  refine ⟨fun A h r hr => Eventually.of_forall fun n => ?_, fun A h r hr N => ?_⟩
  · exact (mul_le_mul_of_nonneg_right hr.le (by positivity : 0 ≤ (n:ℝ))).trans (h n)
  · obtain ⟨n,hn,he⟩ := frequently_atTop.mp (h r hr).frequently N
    exact ⟨n,hn,0,he⟩

theorem upper_class (δ : ℝ) : DensityClass (UpperAtLeast δ) δ := by
  refine ⟨fun A h r hr => ((lower_class δ).1 A h r hr).frequently, fun A h r hr N => ?_⟩
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp (h r hr) N
  exact ⟨n,hn,0,he⟩

theorem equal_half_stripe {δ : ℝ} (hd : δ = 1/2) (i : ℕ) : PrefixAtLeast δ (stripes i) := by
  unfold stripes
  apply stripe_prefix (t:=0) (by positivity)
  rw [hd]
  push_cast
  linarith

theorem density_gap_single {δ : ℝ} {P : Set ℕ → Prop} (hc : DensityClass P δ) (t : ℕ) :
    (∀ A : Set ℕ, P A → GapAtMost (D_A A) (t+1)) ↔
      1/2 < δ ∨ (δ = 1/2 ∧ 0 < t) := by
  constructor
  · intro hall
    rcases lt_trichotomy δ (1/2) with h|h|h
    · obtain ⟨A,ha,hn⟩ := below_density_stripe h t
      exact (hn (hall A (hc.1 A ha))).elim
    · refine Or.inr ⟨h,?_⟩
      by_contra! h0
      have hb := hall _ (hc.1 _ (equal_half_stripe h 0))
      rw [show t = 0 by omega] at hb
      exact (bound_iff_run _ _).mp hb 1 one_pos (stripe_run 1 0 one_pos)
    · exact Or.inl h
  · rintro (h|⟨h,ht⟩) A ha z
    · exact ⟨z,over_all (banach_over h (hc.2 A ha)) z,le_rfl,by omega⟩
    · obtain ⟨s,hs,hl,hu⟩ := half_single (banach_half h.ge (hc.2 A ha)) z
      exact ⟨s,hs,hl,by omega⟩

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- S 恰为给定下界等于一半的指标。任何一项低于一半时不存在有限统一界。
其余情形的最优值是 2 的 S 基数次方。允许各指标采用不同类型的密度下界。 -/
theorem density_gap_joint {ι : Type*} (I S : Finset ι) (δ : ι → ℝ)
    (P : ι → Set ℕ → Prop) (hc : ∀ i ∈ I, DensityClass (P i) (δ i))
    (hδ : ∀ i ∈ I, δ i ≤ 1) (hS : ∀ i, i ∈ S ↔ i ∈ I ∧ δ i = 1/2) (t : ℕ) :
    (∀ A : ι → Set ℕ, (∀ i ∈ I, P i (A i)) →
      GapAtMost {d | ∀ i ∈ I, d ∈ D_A (A i)} (t+1)) ↔
    (∀ i ∈ I, 1/2 ≤ δ i) ∧ 2^S.card ≤ t+1 := by
  classical
  constructor
  · intro hall
    constructor
    · intro i hi
      by_contra! hl
      obtain ⟨B,hB,hn⟩ := below_density_stripe hl t
      let A (j : ι) := if j = i then B else (Set.univ : Set ℕ)
      have ha : ∀ j ∈ I, P j (A j) := by
        intro j hj
        apply (hc j hj).1
        by_cases he : j = i
        · subst j;simpa [A] using hB
        simpa [A,he] using full_prefix (hδ j hj)
      apply hn
      intro z
      obtain ⟨s,hs,ha',hb'⟩ := hall A ha z
      exact ⟨s, by simpa [A] using hs i hi,ha',hb'⟩
    · let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let A (j : ι) := if hj : j ∈ S then stripes (e ⟨j,hj⟩).val else (Set.univ : Set ℕ)
      have ha : ∀ j ∈ I, P j (A j) := by
        intro j hj
        apply (hc j hj).1
        by_cases he : j ∈ S
        · simpa [A,he] using equal_half_stripe ((hS j).mp he).2 (e ⟨j,he⟩).val
        simpa [A,he] using full_prefix (hδ j hj)
      obtain ⟨z,hz,hlo,hhi⟩ := hall A ha 1
      have hv : 2^S.card ∣ z.toNat := by
        apply stripe_dvd
        intro k hk
        obtain ⟨⟨j,hj⟩,he⟩ := e.surjective ⟨k,hk⟩
        rw [Int.toNat_of_nonneg (by omega)]
        have ht : (e ⟨j,hj⟩).val = k := congrArg Fin.val he
        simpa [A,hj,ht] using hz j ((hS j).mp hj).1
      exact (Nat.le_of_dvd (by omega : 0 < z.toNat) hv).trans (by omega)
  · rintro ⟨hl,ht⟩ A ha z
    have hb : ∀ i ∈ I, BanachAtLeast (δ i) (A i) := fun i hi => (hc i hi).2 _ (ha i hi)
    have hh : ∀ i ∈ S, Half (A i) := by
      intro i hi
      obtain ⟨hi',he⟩ := (hS i).mp hi
      exact banach_half he.ge (hb i hi')
    obtain ⟨s,hs,hs₁,hs₂⟩ := half_joint A S hh z
    refine ⟨s,?_,hs₁,by omega⟩
    intro i hi
    rcases (hl i hi).eq_or_lt with he|he
    · exact hs i ((hS i).mpr ⟨hi,he.symm⟩)
    · exact over_all (banach_over he (hb i hi)) s

end Intervals332

open Finset Filter Topology
namespace Intervals332

/-- 奇数距离反例用于区分有限平移条件与原题结论。 -/
def oddPairs := twins {d | d%2 = 1}

theorem odd_pairs_gap : GapAtMost (D_A oddPairs) 2 := by
  apply (bound_iff_run oddPairs 1).mpr
  intro d hd hr
  by_cases he : d%2 = 1
  · exact hr d le_rfl (by omega) ((prescribed_diffs _ d hd).mpr he)
  · exact hr (d+1) (by omega) le_rfl
      ((prescribed_diffs {n | n%2 = 1} _ (by omega)).mpr (show (d+1)%2 = 1 by omega))

theorem odd_pairs_separated (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k ∧ SeparatedShifts oddPairs S := by
  classical
  let S := (range k).image (fun i => 2*i)
  obtain ⟨C,hC⟩ := tail_clique oddPairs S
  have hcard : S.card = k := by
    unfold S
    rw [card_image_of_injective _ (by intro a b he;dsimp at he;omega),card_range]
  have even (i : ℕ) (hi : i ∈ S) : i%2 = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    omega
  refine ⟨S,hcard,C,fun u hu => ?_⟩
  have no (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (ha : u+i ∈ oddPairs)
      (hb : u+j ∈ oddPairs) (hij : j < i) : False := by
    have he := hC u hu i hi j hj ha hb
    rw [show (i:ℤ)-j = ((i-j:ℕ):ℤ) by omega] at he
    have hx : (i-j)%2 = 1 := (prescribed_diffs _ (i-j) (by omega)).mp he
    have ei := even i hi
    have ej := even j hj
    omega
  simp only [bit,sum_boole,Nat.cast_id]
  by_contra! hg
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hg
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  exact (lt_or_gt_of_ne hne).elim (no j i hj hi hb ha) (no i j hi hj ha hb)

theorem packing_not_necessary : ∃ A : Set ℕ, target A ∧ ¬ PackingCondition A := by
  refine ⟨oddPairs,⟨2,by decide,odd_pairs_gap⟩,?_⟩
  rintro ⟨k,_,hk⟩
  obtain ⟨S,hs,he⟩ := odd_pairs_separated k
  exact hk S hs he

end Intervals332

end IntervalAppendix
