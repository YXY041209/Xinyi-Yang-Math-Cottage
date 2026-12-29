module

public import Determinant.FrozenDeterminantMean

@[expose] public section

open Finset InverseCompletion

namespace MobiusDeterminant

private theorem cutoff_eC_pow (x : ℝ) (n : ℕ) :
    eC (x*n) = (eC x)^n := by
  induction n with
  | zero => simp [eC_zero]
  | succ n ih =>
    rw [pow_succ,←ih,←eC_add]
    congr 1
    push_cast
    ring

/-- Translating the frequencies by half a grid step makes every geometric
sum of length K have the largest possible numerator, independent of the cutoff. -/
private theorem cutoff_prefix_norm (K k L : ℕ) (hK : 0<K) :
    let x := 1/(2*(K:ℝ)) - (k:ℝ)/K
    ‖∑ n ∈ range L, eC (x*n)‖ ≤ ‖∑ n ∈ range K, eC (x*n)‖ := by
  intro x
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have hx : x*K = 1/2-(k:ℝ) := by
    dsimp only [x]
    field_simp
  have hhalf : eC (1/2) = -1 := by
    rw [eC,show 2*Real.pi*(1/2)=Real.pi by ring]
    exact Complex.exp_pi_mul_I
  have hpow : (eC x)^K = -1 := by
    rw [←cutoff_eC_pow,hx,eC_sub,hhalf,eC_neg,eC_nat,inv_one,mul_one]
  have hne : eC x ≠ 1 := by
    intro h
    rw [h,one_pow] at hpow
    norm_num at hpow
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  simp_rw [cutoff_eC_pow]
  apply le_of_mul_le_mul_right _ hd
  rw [←norm_mul,←norm_mul,geom_sum_mul_neg,geom_sum_mul_neg,hpow]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_pow,norm_eC,one_pow,sub_neg_eq_add,one_add_one_eq_two,
    one_add_one_eq_two,Complex.norm_ofNat]

private theorem cutoff_char_sum (K d n : ℕ) [NeZero K] (hd : d<K) (hn : n<K) :
    (∑ k ∈ range K, ZMod.stdAddChar ((k:ZMod K)*((d:ZMod K)-(n:ZMod K)))) =
      if d=n then (K:ℂ) else 0 := by
  let g (k : ZMod K) := ZMod.stdAddChar (k*((d:ZMod K)-(n:ZMod K)))
  have he : (∑ k ∈ range K, g (k:ZMod K)) = ∑ k : ZMod K, g k := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv K)
    intro i
    cases K with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact congrArg g (ZMod.natCast_zmod_val (n := m+1) i)
  have hc : ((d:ZMod K)=(n:ZMod K)) ↔ d=n := by
    refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
    have hz := congrArg ZMod.val h
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hn] using hz
  apply he.trans
  dsimp only [g]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar K),ZMod.card]
  simp only [sub_eq_zero,hc,Nat.cast_ite,Nat.cast_zero]

private theorem cutoff_orthogonality (K d n : ℕ) [NeZero K] (hd : d<K) (hn : n<K) (α : ℝ) :
    (∑ k ∈ range K, eC ((α-(k:ℝ)/K)*n) * eC (-((α-(k:ℝ)/K)*d))) =
      if d=n then (K:ℂ) else 0 := by
  have hphase (k : ℕ) : eC ((α-(k:ℝ)/K)*n) * eC (-((α-(k:ℝ)/K)*d)) =
      eC (α*((n:ℝ)-d)) * ZMod.stdAddChar ((k:ZMod K)*((d:ZMod K)-(n:ZMod K))) := by
    have hz : (k:ZMod K)*((d:ZMod K)-(n:ZMod K)) =
        (((k:ℤ)*((d:ℤ)-n):ℤ):ZMod K) := by push_cast; rfl
    rw [hz,ZMod.stdAddChar_coe,←eC_add]
    unfold eC
    rw [←Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [hphase,←mul_sum,cutoff_char_sum K d n hd hn]
  by_cases h : d=n
  · simp [h,eC_zero]
  · simp [h]

private theorem cutoff_prefix_identity (K d L : ℕ) [NeZero K] (hd : d<K) (hl : L≤K) (α : ℝ) :
    (∑ k ∈ range K, ((K:ℂ)⁻¹ * ∑ n ∈ range L, eC ((α-(k:ℝ)/K)*n)) *
        eC (-((α-(k:ℝ)/K)*d))) = if d<L then (1:ℂ) else 0 := by
  simp_rw [mul_assoc,←mul_sum,sum_mul]
  rw [sum_comm]
  have he : (∑ n ∈ range L, ∑ k ∈ range K,
      eC ((α-(k:ℝ)/K)*n) * eC (-((α-(k:ℝ)/K)*d))) =
      ∑ n ∈ range L, if d=n then (K:ℂ) else 0 := by
    apply sum_congr rfl
    intro n hn
    exact cutoff_orthogonality K d n hd ((mem_range.mp hn).trans_le hl) α
  rw [he,sum_ite_eq]
  simp only [mem_range]
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne K
  split_ifs <;> simp [hk]

private theorem cutoff_log_budget {η : ℝ} (hη : 0<η) {K T : ℕ} (ht : 1≤T) (hk : K≤5*T) :
    5+2*Real.log (K:ℝ) ≤ (5+2*(5:ℝ)^η/η)*(T:ℝ)^η := by
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp := Real.one_le_rpow ht1 hη.le
  have hk5 : (K:ℝ) ≤ 5*T := by exact_mod_cast hk
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg K) hk5 hη.le
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤5) (Nat.cast_nonneg T)] at hpow
  have hl := (Real.log_le_rpow_div (Nat.cast_nonneg K) hη).trans
    (div_le_div_of_nonneg_right hpow hη.le)
  calc
    _ ≤ 5*(T:ℝ)^η + 2*((5:ℝ)^η*(T:ℝ)^η/η) := by linarith
    _ = _ := by ring

/-- All prefixes use the same frequencies and one summable envelope.
The interval includes zero, and D may extend beyond the whole sample. -/
theorem cutoff_expansion (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ T : ℕ, 1≤T →
      ∃ (K : ℕ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℂ) (M : ℕ → ℝ),
        (∀ k∈Finset.range K, 0≤M k) ∧
        (∑ k∈Finset.range K, M k) ≤ C*(T:ℝ)^η ∧
        (∀ k∈Finset.range K, ∀ D : ℕ, ‖a k D‖≤M k) ∧
        (∀ k∈Finset.range K, ∀ d : ℕ, ‖b k d‖≤1) ∧
        ∀ D d : ℕ, d≤4*T → (if d≤D then (1:ℂ) else 0) =
          ∑ k∈Finset.range K, a k D * b k d := by
  refine ⟨5+2*(5:ℝ)^η/η,by positivity,?_⟩
  intro T ht
  let K := 4*T+1
  have hk : 0<K := by dsimp only [K]; omega
  have hk' : 0<(K:ℝ) := by exact_mod_cast hk
  let : NeZero K := ⟨hk.ne'⟩
  let α := 1/(2*(K:ℝ))
  let x (k : ℕ) := α - (k:ℝ)/K
  let L (D : ℕ) := min D (4*T)+1
  let a (k D : ℕ) := (K:ℂ)⁻¹ * ∑ n ∈ range (L D), eC (x k*n)
  let b (k d : ℕ) := eC (-(x k*d))
  let M (k : ℕ) := (1/(K:ℝ)) * ‖∑ n ∈ range K, eC (x k*n)‖
  refine ⟨K,a,b,M,?_,?_,?_,?_,?_⟩
  · intro k _
    dsimp only [M]
    positivity
  · dsimp only [M]
    rw [←mul_sum]
    apply (sum_geom_eC_mod_q_le K K hk α).trans
    rw [div_self hk'.ne']
    apply le_trans _ (cutoff_log_budget hη ht (K := K) (by dsimp only [K]; omega))
    linarith
  · intro k _ D
    dsimp only [a,M]
    rw [norm_mul,norm_inv,Complex.norm_natCast,one_div]
    exact mul_le_mul_of_nonneg_left (cutoff_prefix_norm K k (L D) hk) (by positivity)
  · intro k _ d
    exact (norm_eC _).le
  · intro D d hd
    have hdK : d<K := by dsimp only [K]; omega
    have hL : L D ≤ K := by dsimp only [L,K]; omega
    have he : d<L D ↔ d≤D := by dsimp only [L]; omega
    symm
    simpa only [he] using cutoff_prefix_identity K d (L D) hdK hL α


end MobiusDeterminant
