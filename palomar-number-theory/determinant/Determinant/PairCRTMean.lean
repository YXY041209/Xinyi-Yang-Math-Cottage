module

public import Determinant.FrozenDeterminantMean
public import Determinant.CommonFactorMean
public import Determinant.ModeTotals

@[expose] public section

open Finset

namespace MobiusDeterminant

private theorem pair_block_count (T r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hrt : r ≤ T) (hst : s ≤ T) :
    (T^2 / r.lcm s + 1)*r*s ≤ 2*T^2*r.gcd s := by
  let L := r.lcm s
  let K := T^2/L+1
  have hL : L ≤ T^2 := by
    rw [sq]
    exact (Nat.le_of_dvd (Nat.mul_pos hr hs) (Nat.lcm_dvd_mul r s)).trans (Nat.mul_le_mul hrt hst)
  have hK : K*L ≤ 2*T^2 := by
    dsimp only [K]
    rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hL
  change K*r*s ≤ _
  calc
    _ = K*L*r.gcd s := by
      rw [mul_assoc K r s,←Nat.gcd_mul_lcm r s]
      dsimp only [L]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hK

/-- A pair of remainders and the quotient by the common period determine
the original sample. Dropping the compatibility condition costs a gcd. -/
theorem pair_crt_mean (T r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hrt : r ≤ T) (hst : s ≤ T)
    (F G : ℕ → ℝ) (hf : ∀ n, 0≤F n) (hg : ∀ n, 0≤G n)
    (hp : ∀ n, F n=F (n%r)) (hq : ∀ n, G n=G (n%s)) :
    (∑ n∈range (T^2), F n*G n) ≤ 2*(T:ℝ)^2*((r.gcd s:ℕ):ℝ)*
      ((∑ n∈range r,F n)/(r:ℝ))*((∑ n∈range s,G n)/(s:ℝ)) := by
  let L := r.lcm s
  let K := T^2/L+1
  let code (n : ℕ) := (n/L,n%r,n%s)
  let box := range K ×ˢ (range r ×ˢ range s)
  let W (z : ℕ × ℕ × ℕ) := F z.2.1 * G z.2.2
  have inj : Set.InjOn code (range (T^2)) := by
    intro m _ n _ e
    have eqQ : m/L = n/L := congrArg Prod.fst e
    have eqR : m%r = n%r := congrArg (fun z => z.2.1) e
    have eqS : m%s = n%s := congrArg (fun z => z.2.2) e
    have eqL : m%L = n%L := Nat.mod_lcm (show m ≡ n [MOD r] from eqR) (show m ≡ n [MOD s] from eqS)
    exact (Nat.mod_add_div m L).symm.trans (by rw [eqL,eqQ,Nat.mod_add_div])
  have sub : (range (T^2)).image code ⊆ box := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hr),mem_range.mpr (Nat.mod_lt n hs)⟩⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hn).le)
  have hcount : (K:ℝ)*r*s ≤ 2*(T:ℝ)^2*(r.gcd s:ℝ) := by
    exact_mod_cast pair_block_count T r s hr hs hrt hst
  let X := ∑ n ∈ range r, F n
  let Y := ∑ n ∈ range s, G n
  have hx : 0≤X := sum_nonneg (fun n _ => hf n)
  have hy : 0≤Y := sum_nonneg (fun n _ => hg n)
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hs0 : 0<(s:ℝ) := by exact_mod_cast hs
  calc
    _ ≤ ∑ z ∈ box, W z := by
      apply sum_le_sum_of_injOn code inj sub
      · intro n _
        exact (congrArg₂ (· * ·) (hp n) (hq n)).le
      · intro z _ _
        exact mul_nonneg (hf _) (hg _)
    _ = (K:ℝ)*(X*Y) := by
      simp only [box,W,sum_product,sum_const,card_range,nsmul_eq_mul,←mul_sum,←sum_mul,X,Y]
    _ = (K:ℝ)*r*s*(X/r)*(Y/s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (div_nonneg hx hr0.le))
      (div_nonneg hy hs0.le)

theorem pair_gcd_total (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T →
      (∑ r∈Icc 1 T,∑ s∈Icc 1 T,(r.gcd s:ℝ)) ≤ C*(T:ℝ)^(2+η) := by
  refine ⟨1+1/η,by positivity,?_⟩
  intro T hT
  have ht : 1≤(T:ℝ) := by exact_mod_cast hT
  have ht' : 0<(T:ℝ) := by linarith
  have hl : 1+Real.log T ≤ (1+1/η)*(T:ℝ)^η := by
    calc
      _ ≤ (T:ℝ)^η + (T:ℝ)^η/η := add_le_add (Real.one_le_rpow ht hη.le) (Real.log_le_rpow_div ht'.le hη)
      _ = _ := by ring
  calc
    _ ≤ ∑ r ∈ Icc 1 T, (T:ℝ)*r.divisors.card := by
      apply sum_le_sum
      intro r hr
      exact_mod_cast gcd_sum_le_divisor_count r T (mem_Icc.mp hr).1
    _ = (T:ℝ)*∑ r ∈ Icc 1 T, (r.divisors.card:ℝ) := (mul_sum ..).symm
    _ ≤ (T:ℝ)*((T:ℝ)*(1+Real.log T)) := mul_le_mul_of_nonneg_left (sum_tau_le_log T) ht'.le
    _ ≤ (T:ℝ)*((T:ℝ)*((1+1/η)*(T:ℝ)^η)) := by gcongr
    _ = _ := by rw [Real.rpow_add ht',Real.rpow_two]; ring


end MobiusDeterminant
