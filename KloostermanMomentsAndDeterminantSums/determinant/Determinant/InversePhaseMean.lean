module

public import Determinant.KloostermanPairRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace MobiusDeterminant

/-- Parseval without a primality or unit restriction on the modulus. -/
theorem residue_phase_parseval (r : ℕ) [NeZero r] (c : ZMod r → ℂ) :
    (∑ x : ZMod r, ‖∑ y : ZMod r, c y * ZMod.stdAddChar (x*y)‖^2) =
      (r:ℝ)*∑ y : ZMod r, ‖c y‖^2 := by
  classical
  let F := fun x : ZMod r => ∑ y : ZMod r, c y * ZMod.stdAddChar (x*y)
  have hp (x y z : ZMod r) :
      (c y*ZMod.stdAddChar (x*y))*conj (c z*ZMod.stdAddChar (x*z)) =
      (c y*conj (c z))*ZMod.stdAddChar (x*(y-z)) := by
    rw [map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj, mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  have hcx : (∑ x : ZMod r, F x*conj (F x)) = (r:ℂ)*∑ y : ZMod r, c y*conj (c y) := by
    simp only [F,map_sum,sum_mul,mul_sum,hp]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    simp_rw [←mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar r),ZMod.card,sub_eq_zero]
    simp [eq_comm,mul_comm]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.mul_conj',F] using hcx

noncomputable def inversePrefix (r t : ℕ) [NeZero r] (c : ℕ → ℂ) (x : ZMod r) : ℂ :=
  ∑ m ∈ (Icc 1 t).filter (fun m => m.Coprime r), c m*ZMod.stdAddChar (x*(m:ZMod r)⁻¹)

private theorem inv_eq_of_units {r : ℕ} [NeZero r] {m n : ℕ}
    (hm : m.Coprime r) (hn : n.Coprime r) (h : (m:ZMod r)⁻¹=(n:ZMod r)⁻¹) :
    (m:ZMod r)=(n:ZMod r) := by
  let u := ZMod.unitOfCoprime m hm
  let v := ZMod.unitOfCoprime n hn
  have huv : u⁻¹=v⁻¹ := Units.ext (by simpa only [←ZMod.inv_coe_unit,u,v,ZMod.coe_unitOfCoprime] using h)
  have he := congrArg (fun w : (ZMod r)ˣ => ((w:ZMod r))) (inv_injective huv)
  simpa [u,v] using he

theorem inversePrefix_parseval_bound (r t : ℕ) [NeZero r] (ht : t≤4*r) (c : ℕ → ℂ)
    {B : ℝ} (hB : 0≤B) (hc : ∀ m ∈ Icc 1 t, ‖c m‖≤B) :
    (∑ x : ZMod r, ‖inversePrefix r t c x‖^2) ≤ (r:ℝ)^2*(5*B)^2 := by
  classical
  let S := (Icc 1 t).filter (fun m => m.Coprime r)
  let f := fun m : ℕ => (m:ZMod r)⁻¹
  let g := fun y : ZMod r => ∑ m ∈ S with f m=y, c m
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hcard (y : ZMod r) : (S.filter (fun m => f m=y)).card ≤ 5 := by
    apply (card_le_card_of_injOn (fun m : ℕ => m/r) (t := range 5) ?_ ?_).trans_eq (card_range _)
    · intro m hm
      have hmt := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).2
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hr).mpr (by omega))
    · intro m hm n hn hmn
      have m1 := mem_filter.mp hm
      have n1 := mem_filter.mp hn
      have he := inv_eq_of_units (mem_filter.mp m1.1).2 (mem_filter.mp n1.1).2 (m1.2.trans n1.2.symm)
      have hz := congrArg ZMod.val he
      simp only [ZMod.val_natCast] at hz
      change m/r=n/r at hmn
      have hm' := Nat.mod_add_div m r
      have hn' := Nat.mod_add_div n r
      rw [hz,hmn] at hm'
      omega
  have hg (y : ZMod r) : ‖g y‖ ≤ 5*B := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun m hm => hc m (mem_filter.mp (mem_filter.mp hm).1).1).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard y) hB
  have hF (x : ZMod r) : inversePrefix r t c x = ∑ y : ZMod r, g y*ZMod.stdAddChar (x*y) := by
    unfold inversePrefix
    change (∑ m ∈ S, c m*ZMod.stdAddChar (x*f m))=_
    rw [←sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _) (fun m => c m*ZMod.stdAddChar (x*f m))]
    apply sum_congr rfl
    intro y _
    simp only [g,sum_mul]
    exact sum_congr rfl (fun _ hm => by rw [(mem_filter.mp hm).2])
  simp_rw [hF]
  rw [residue_phase_parseval]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hg y) 2)) (Nat.cast_nonneg r)).trans_eq
  simp [ZMod.card]; ring

private theorem sum_zmod_over_range (r K : ℕ) [NeZero r] (F : ZMod r → ℝ) :
    ∑ i ∈ range (K*r), F (i:ZMod r) = (K:ℝ)*∑ x : ZMod r, F x := by
  have hp : ∑ i ∈ range r, F (i:ZMod r)=∑ x : ZMod r, F x := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv r)
    intro i
    cases r with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact congrArg F (ZMod.natCast_zmod_val (n := k+1) i)
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ]
    simp_rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,hp]
    ring

/-- A uniform bound on a whole interval of determinants for one incomplete
inverse sum. The coefficients are independent of the determinant. -/
theorem inversePrefix_sum_determinants (r t X : ℕ) [NeZero r] (ht : t≤4*r)
    (c : ℕ → ℂ) {B : ℝ} (hB : 0≤B) (hc : ∀ m ∈ Icc 1 t, ‖c m‖≤B)
    (h : ℤ) (hh : h≠0) :
    (∑ N ∈ range X, ‖inversePrefix r t c (((h*N:ℤ):ℤ):ZMod r)‖^2) ≤
      ((X/r+1:ℕ):ℝ)*h.natAbs*(r:ℝ)^2*(5*B)^2 := by
  let P := fun x : ZMod r => ‖inversePrefix r t c x‖^2
  let H := h.natAbs
  let K := X/r+1
  have hp : 0<H := Int.natAbs_pos.mpr hh
  have hr : 0<r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hX : X<K*r := (Nat.lt_mul_div_succ X hr).trans_eq (Nat.mul_comm ..)
  have hpos (x : ZMod r) : 0≤P x := sq_nonneg _
  have embed (F : ZMod r → ℝ) (hf : ∀ x, 0≤F x) :
      (∑ N ∈ range X, F ((H*N:ℕ):ZMod r)) ≤ (K:ℝ)*H*∑ x : ZMod r, F x := by
    calc
      _ = ∑ z ∈ (range X).image (fun n => H*n), F (z:ZMod r) :=
        (sum_image (f := fun z : ℕ => F (z:ZMod r)) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)).symm
      _ ≤ ∑ z ∈ range ((K*H)*r), F (z:ZMod r) := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hf _)
        intro z hz
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
        apply mem_range.mpr
        calc
          _ < H*(K*r) := Nat.mul_lt_mul_of_pos_left ((mem_range.mp hn).trans hX) hp
          _ = _ := by ring
      _ = _ := by rw [sum_zmod_over_range,Nat.cast_mul]
  have hmean := inversePrefix_parseval_bound r t ht c hB hc
  change (∑ N ∈ range X, P ((h*N:ℤ):ZMod r)) ≤ _
  have hsum : (∑ N ∈ range X, P ((h*N:ℤ):ZMod r)) ≤ (K:ℝ)*H*∑ x : ZMod r, P x := by
    cases h with
    | ofNat n => simpa [H] using embed P hpos
    | negSucc n =>
      have hh' := embed (fun x => P (-x)) (fun x => hpos (-x))
      have he : (∑ x : ZMod r, P (-x))=∑ x, P x := Equiv.sum_comp (Equiv.neg (ZMod r)) P
      rw [he] at hh'
      apply le_trans (le_of_eq ?_) hh'
      apply sum_congr rfl
      intro N _
      apply congrArg P
      change ((Int.negSucc n * (N:ℤ):ℤ):ZMod r) = -(((n+1)*N:ℕ):ZMod r)
      rw [Int.negSucc_eq,Int.cast_mul,Int.cast_neg]
      push_cast
      ring
  apply hsum.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmean (show 0≤(K:ℝ)*H by positivity)


end MobiusDeterminant
