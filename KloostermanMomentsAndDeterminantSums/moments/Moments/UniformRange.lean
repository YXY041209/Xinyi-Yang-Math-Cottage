module

public import Moments.GrowingIntervals

@[expose] public section

/- 对每个满足 H² ≤ p 的素数，直接证明三项联合矩的严格下界。 -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ShortMoments
variable {p : ℕ} [Fact p.Prime]

lemma cross_sum (x y b : ZMod p) :
    (∑ a : ZMod p, ZMod.stdAddChar (a*x+b*x⁻¹) *
       conj (ZMod.stdAddChar (a*y+b*y⁻¹))) = if x=y then (p:ℂ) else 0 := by
  have h (a : ZMod p) :
      ZMod.stdAddChar (a*x+b*x⁻¹) * conj (ZMod.stdAddChar (a*y+b*y⁻¹)) =
        ZMod.stdAddChar (a*(x-y)) * ZMod.stdAddChar (b*(x⁻¹-y⁻¹)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h, ← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, sub_eq_zero]
  by_cases he : x=y
  · subst y
    simp
  · simp [he]


lemma norm_expand (I : Finset ℕ) (f : ℕ → ℂ) :
    ((‖∑ i ∈ I, f i‖^2 : ℝ):ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, f i * conj (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
  exact sum_congr rfl (fun i _ => mul_sum _ _ _)

lemma char_diag (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) (i : ℕ) (h : i ∈ I) :
    (∑ j ∈ I, if (i:ZMod p)=(j:ZMod p) then (p:ℂ) else 0) = (p:ℂ) := by
  rw [sum_eq_single_of_mem i h]
  · simp
  · intro j hj hne
    apply ite_eq_right
    intro hij
    apply hne
    simpa only [ZMod.val_natCast_of_lt (hi i h), ZMod.val_natCast_of_lt (hi j hj)] using
      congrArg ZMod.val hij.symm

lemma char_column (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) (b : ZMod p) (i : ℕ) (h : i ∈ I) :
    (∑ a : ZMod p, ∑ j ∈ I, ZMod.stdAddChar (a*(i:ZMod p)+b*(i:ZMod p)⁻¹) *
         conj (ZMod.stdAddChar (a*(j:ZMod p)+b*(j:ZMod p)⁻¹))) = (p:ℂ) := by
  rw [sum_comm]
  exact (sum_congr rfl (fun (j : ℕ) _ => cross_sum (i:ZMod p) (j:ZMod p) b)).trans (char_diag I hi i h)

set_option maxHeartbeats 1000000 in
lemma parseval_line (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) (b : ZMod p) :
    (∑ a : ZMod p, ‖expSum I a b‖^2) = (I.card:ℝ)*p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  unfold expSum
  simp_rw [norm_expand]
  rw [sum_comm]
  exact (sum_congr rfl (char_column I hi b)).trans (by rw [sum_const, nsmul_eq_mul])

def raw {p : ℕ} [Fact p.Prime] (I : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ a : ZMod p, ∑ b ∈ (univ : Finset (ZMod p)).erase 0, ‖expSum I a b‖^k

lemma raw_two (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) :
    raw (p:=p) I 2 = ((p:ℝ)-1)*((I.card:ℝ)*p) := by
  have hp := (Fact.out : p.Prime).one_lt
  unfold raw
  rw [sum_comm]
  simp only [parseval_line I hi, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, Nat.cast_sub hp.le, Nat.cast_one]

lemma zero_line (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) (k : ℕ) :
    (∑ a : ZMod p, ‖expSum I a 0‖^(k+2)) ≤ (I.card:ℝ)^k * ((I.card:ℝ)*p) := by
  rw [← parseval_line I hi (0:ZMod p), mul_sum]
  refine sum_le_sum fun a _ => ?_
  have ht : ‖expSum I a 0‖ ≤ (I.card:ℝ) := by
    unfold expSum
    exact (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply])
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht k) (sq_nonneg _)


lemma raw_lower (n c k : ℕ) (hc : c+c=p+1) (hn : n<c) :
    M (vec p c) n (k+2) - (2*(n:ℝ))^k * (2*(n:ℝ)*p)
      ≤ raw (p:=p) (interval c n) (k+2) := by
  have hi : ∀ j ∈ interval c n, j < p := by
    intro j hj
    simp only [interval, mem_Ico] at hj
    omega
  have hcard : (interval c n).card = 2*n := by rw [interval,Nat.card_Ico]; omega
  have hz := zero_line (interval c n) hi k
  rw [hcard] at hz
  push_cast at hz
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add le_rfl hz)
  unfold raw
  rw [← sum_add_distrib]
  simp_rw [sum_erase_add _ _ (mem_univ (0:ZMod p)), interval_table n c hc hn]
  unfold M mass
  simp only [Complex.re_sum,Pi.pow_apply]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  rw [← norm_pow]
  exact Complex.re_le_norm _

lemma pos_poly (s H : ℝ) (hH : 0 ≤ H) :
    27 * H * s^6 - (2916/25) * H^3 * s^2 ≤ 5 * s^8 := by
  have h : 0 ≤ s^2*(s^2-18/5*H)^2*(s^2+9/5*H) := by positivity
  linarith only [h]

lemma raw_poly {p : ℕ} [Fact p.Prime] (I : Finset ℕ) (H : ℝ) (hH : 0 ≤ H) :
    27*H*raw (p:=p) I 6 - (2916/25)*H^3*raw (p:=p) I 2 ≤ 5*raw (p:=p) I 8 := by
  unfold raw
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact pos_poly _ H hH


lemma stable_lower (n c k : ℕ) (hc : c+c=p+1) (hn : n<c)
    (hp : (2*n)^2 ≤ p) {B A : ℝ} (hb : 0 ≤ B)
    (ha : B+(2*(n:ℝ))^(k+1) < A)
    (hm : A*(p:ℝ)^2 ≤ M (vec p c) n (k+4)) :
    B * ((p:ℝ)*((p:ℝ)-1)) < raw (p:=p) (interval c n) (k+4) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2 : (2*(n:ℝ))^2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hs := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hp0)
  have hh := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (p:ℝ)*(2*(n:ℝ))^(k+1) by positivity)
  apply lt_of_lt_of_le _ (raw_lower n c (k+2) hc hn)
  rw [pow_add _ k 2]
  rw [pow_succ _ k] at hs hh
  linarith only [hs,hh,hm,mul_nonneg hb hp0.le]

set_option maxHeartbeats 700000 in
theorem uniform_range (n c : ℕ) (hn : 64 ≤ n) (hc : c+c=p+1) (hp : (2*n)^2 ≤ p) :
    let H := 2*(n:ℝ)
    8*(2*n) ≤ p-1 ∧ (interval c n).card=2*n ∧
    (∀ j ∈ interval c n, j.Coprime p) ∧
    2*H^2 < joint p (interval c n) 4 ∧
    133/10*H^3 < joint p (interval c n) 6 ∧
    12123/250*H^4 < joint p (interval c n) 8 := by
  have hsize : 16*n+1 ≤ p := by nlinarith
  have hnc : n<c := by omega
  have hcard : (interval c n).card = 2*n := by rw [interval,Nat.card_Ico]; omega
  have hi (j : ℕ) (hj : j ∈ interval c n) : 0 < j ∧ j < p := by
    simp only [interval, mem_Ico] at hj
    omega
  dsimp only
  refine ⟨by omega,hcard,?_,?_⟩
  · intro j hj
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hi j hj).1 (hi j hj).2)).symm
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hden : 0 < (p:ℝ)*((p:ℝ)-1) := by exact mul_pos (by linarith) (by linarith)
  obtain ⟨_,h4,h6,_⟩ := full_bounds (vec p c) n
  have hx : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ (n:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hx (sq_nonneg (n:ℝ))
  have h3 := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg ((n:ℝ)-64))
  have h4' := stable_lower (A:=12*(n:ℝ)*(n-1)) n c 0 hc hnc hp
    (show 0 ≤ 2*(2*(n:ℝ))^2 by positivity) (by norm_num; linarith only [hx,h1]) h4
  have h6' := stable_lower (A:=120*(n:ℝ)*(n-1)*(n-2)) n c 2 hc hnc hp
    (show 0 ≤ 133/10*(2*(n:ℝ))^3 by positivity) (by norm_num; linarith only [hx,h1,h2,h3,sq_nonneg ((n:ℝ)-64)]) h6
  have ht := raw_two (interval c n) (fun j hj => (hi j hj).2)
  rw [hcard] at ht
  push_cast at ht
  have he := raw_poly (p:=p) (interval c n) (2*(n:ℝ)) (by positivity)
  rw [ht] at he
  unfold joint
  refine ⟨(lt_div_iff₀ hden).mpr h4', (lt_div_iff₀ hden).mpr h6', (lt_div_iff₀ hden).mpr ?_⟩
  change _ < raw (p:=p) (interval c n) 8
  linarith only [he,mul_lt_mul_of_pos_left h6' (show 0 < (n:ℝ) by linarith)]


theorem simultaneous (n : ℕ) (hn : 64 ≤ n) (hp : (2*n)^2 ≤ p) :
    let H := 2*(n:ℝ)
    let c := (p+1)/2
    let I := interval c n
    c+c=p+1 ∧ 8*(2*n) ≤ p-1 ∧ I.card=2*n ∧
    (∀ j ∈ I, j.Coprime p) ∧
    2*H^2-H+H^2/((p:ℝ)-1) < joint p I 4 ∧
    13*H^3 < joint p I 6 ∧ 48*H^4 < joint p I 8 := by
  have hsize : 16*n+1 ≤ p := by nlinarith
  have hodd := (Fact.out : p.Prime).eq_two_or_odd
  have hc : (p+1)/2+(p+1)/2=p+1 := by omega
  obtain ⟨hs,hl,hu,h4,h6,h8⟩ := uniform_range n ((p+1)/2) hn hc hp
  have hpr : 16*(n:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast hsize
  have hx : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hfrac : (2*(n:ℝ))^2/((p:ℝ)-1) ≤ 2*(n:ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    nlinarith
  refine ⟨hc,hs,hl,hu,lt_of_le_of_lt ?_ h4,lt_of_le_of_lt ?_ h6,lt_of_le_of_lt ?_ h8⟩
  · linarith only [hfrac]
  · linarith only [show 0 ≤ (2*(n:ℝ))^3 by positivity]
  · linarith only [show 0 ≤ (2*(n:ℝ))^4 by positivity]

end ShortMoments
