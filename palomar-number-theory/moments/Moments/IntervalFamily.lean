module

public import Moments.PairMoment
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! 在素数模、完全位于 1 至 p-1 的对称区间上，实际扣掉 b=0。 -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ShortMoments
variable {p : ℕ} [Fact p.Prime]
def interval (c n : ℕ) := Ico (c-n) (c+n)
def expSum (I : Finset ℕ) (a b : ZMod p) : ℂ :=
  ∑ j ∈ I, ZMod.stdAddChar (a*(j : ZMod p)+b*(j : ZMod p)⁻¹)
def joint (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ a : ZMod p, ∑ b ∈ (univ : Finset (ZMod p)).erase 0, ‖expSum I a b‖^k) /
    ((p:ℝ)*((p:ℝ)-1))

def vec (p : ℕ) (c i : ℕ) : Plane p :=
  ((↑(c+i) : ZMod p), (↑(c+i) : ZMod p)⁻¹)

lemma interval_table (n c : ℕ) (hc : c+c=p+1) (hn : n < c) (a b : ZMod p) :
    expSum (interval c n) a b = table (vec p c) n (a,b) := by
  induction n with
  | zero => simp [expSum,interval,table]
  | succ n ih =>
    have h : interval c (n+1) = insert (c+n) (insert (c-(n+1)) (interval c n)) := by
      ext x
      simp only [interval,mem_insert,mem_Ico]
      omega
    have hl : c-(n+1) ∉ interval c n := by simp only [interval,mem_Ico]; omega
    have hu : c+n ∉ insert (c-(n+1)) (interval c n) := by
      simp only [mem_insert,interval,mem_Ico]; omega
    have hneg : ((↑(c-(n+1))):ZMod p) = -((↑(c+n)):ZMod p) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,show c-(n+1)+(c+n)=p by omega,
        ZMod.natCast_self]
    have hi := ih (by omega)
    unfold expSum at hi ⊢
    unfold table at hi ⊢
    rw [h,sum_insert hu,sum_insert hl,hi,sum_range_succ,Pi.add_apply,hneg,inv_neg]
    simp only [pair,Pi.add_apply,wave,Prod.fst_neg,Prod.snd_neg,vec]
    ring

lemma real_table (v : ℕ → Plane p) (n : ℕ) (t : Plane p) :
    conj (table v n t) = table v n t := by
  unfold table
  simp only [Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  have he (w : Plane p) : conj (wave w t) = wave (-w) t := by
    simp only [wave,Prod.fst_neg,Prod.snd_neg,← AddChar.map_neg_eq_conj,mul_neg,neg_add]
  simp only [pair,Pi.add_apply,map_add,he,neg_neg,add_comm]

lemma full_real (v : ℕ → Plane p) (n k : ℕ) :
    M v n (2*k) = ∑ a : ZMod p, ∑ b : ZMod p, ‖table v n (a,b)‖^(2*k) := by
  have he (x : Plane p) : (table v n x)^(2*k) = ((‖table v n x‖^(2*k) : ℝ) : ℂ) := by
    rw [pow_mul,pow_mul,Complex.ofReal_pow,Complex.ofReal_pow,← Complex.mul_conj',real_table,sq]
  simp only [M,mass,Pi.pow_apply,he,Complex.re_sum,Complex.ofReal_re]

lemma lower_all (n c k : ℕ) (hc : c+c=p+1) (hn : n < c) :
    M (vec p c) n (2*k) - (p:ℝ)*((2*n:ℕ):ℝ)^(2*k) ≤
      (∑ a : ZMod p, ∑ b ∈ (univ : Finset (ZMod p)).erase 0,
        ‖expSum (interval c n) a b‖^(2*k)) := by
  have hcard : (interval c n).card = 2*n := by rw [interval,Nat.card_Ico]; omega
  have hle (a : ZMod p) : ‖expSum (interval c n) a 0‖ ≤ ((2*n:ℕ):ℝ) := by
    unfold expSum
    exact (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply,hcard])
  rw [full_real]
  simp_rw [← interval_table n c hc hn]
  rw [sub_le_iff_le_add]
  have hconst : (p:ℝ)*((2*n:ℕ):ℝ)^(2*k) = ∑ _a : ZMod p, ((2*n:ℕ):ℝ)^(2*k) := by
    simp [ZMod.card]
  rw [hconst,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  refine le_trans (le_of_eq (sum_erase_add _ (fun b => ‖expSum (interval c n) a b‖^(2*k))
    (mem_univ 0)).symm) ?_
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hle a) _)

set_option maxHeartbeats 500000 in
theorem large_prime_failure (hp : 16777216 ≤ p) (c : ℕ) (hc : c+c=p+1) :
    (2*(128:ℝ)^2-128+128^2/((p:ℝ)-1) < joint p (interval c 64) 4) ∧
    13*(128:ℝ)^3 < joint p (interval c 64) 6 ∧
    48*(128:ℝ)^4 < joint p (interval c 64) 8 := by
  have hn : 64 < c := by omega
  obtain ⟨_,h4,h6,h8⟩ := full_bounds (vec p c) 64
  have hpr : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < (p:ℝ) := by linarith
  have hsq : 16777216*(p:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have hden : 0 < (p:ℝ)*(p-1:ℝ) := mul_pos h0 (by linarith)
  unfold joint
  refine ⟨?_, ?_, ?_⟩
  · have hfrac : (128:ℝ)^2/(p-1:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
    refine lt_of_le_of_lt (add_le_add (le_refl _) hfrac) ?_
    rw [lt_div_iff₀ hden]
    refine lt_of_lt_of_le ?_ (lower_all 64 c 2 hc hn)
    push_cast at h4 ⊢
    linarith only [h4,hsq,h0]
  · rw [lt_div_iff₀ hden]
    refine lt_of_lt_of_le ?_ (lower_all 64 c 3 hc hn)
    push_cast at h6 ⊢
    linarith only [h6,hsq,h0]
  · rw [lt_div_iff₀ hden]
    refine lt_of_lt_of_le ?_ (lower_all 64 c 4 hc hn)
    push_cast at h8 ⊢
    linarith only [h8,hsq,h0]

/-- 任意大素数都有一个长度为 128 的连续单位区间，同时违反三个显式上界。 -/
theorem arbitrarily_large (B : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, ∃ N : ℕ, B ≤ p ∧ 128^2 ≤ p ∧ 8*128 ≤ p-1 ∧
    (∀ n ∈ Icc (N+1) (N+128), n.Coprime p) ∧
    (2*(128:ℝ)^2-128+128^2/((p:ℝ)-1) < @joint p hp (Icc (N+1) (N+128)) 4) ∧
    13*(128:ℝ)^3 < @joint p hp (Icc (N+1) (N+128)) 6 ∧
    48*(128:ℝ)^4 < @joint p hp (Icc (N+1) (N+128)) 8 := by
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes (max B 16777216)
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd
  let c := (p+1)/2
  have hc : c+c=p+1 := by dsimp [c]; omega
  have h : Icc (c-65+1) (c-65+128) = interval c 64 := by
    ext j
    simp only [interval,mem_Icc,mem_Ico]
    omega
  refine ⟨p,inferInstance,c-65,by omega,by omega,by omega,?_,?_⟩
  · intro n hn
    rw [mem_Icc] at hn
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  · rw [h]
    exact large_prime_failure (by omega) c hc

end ShortMoments
