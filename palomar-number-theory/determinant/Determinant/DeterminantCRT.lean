module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace MobiusDeterminant

/-- Kloosterman and Ramanujan sums with the positive additive-character convention. -/
noncomputable def kloosterman (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

noncomputable def ramanujan (q : ℕ) [NeZero q] (b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (b * (x : ZMod q))

/-- The additive character factors with the two Bezout multipliers. -/
theorem standardCharacterCRT {d r : ℕ} [NeZero d] [NeZero r]
    (cop : d.Coprime r) {u v : ℤ} (bez : (d : ℤ)*u + (r : ℤ)*v = 1)
    (x : ZMod (d*r)) :
    ZMod.stdAddChar x =
      ZMod.stdAddChar ((v : ZMod d) * ((ZMod.chineseRemainder cop) x).1) *
      ZMod.stdAddChar ((u : ZMod r) * ((ZMod.chineseRemainder cop) x).2) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
  rw [← Int.cast_mul, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  push_cast
  congr 1
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hb : (d : ℂ)*u + (r : ℂ)*v = 1 := by exact_mod_cast bez
  field_simp [hd,hr]
  linear_combination -(k : ℂ) * hb

/-- CRT for both frequencies and every coprime pair of moduli, including modulus one. -/
theorem kloostermanCRT {d r : ℕ} [NeZero d] [NeZero r]
    (cop : d.Coprime r) {u v : ℤ} (bez : (d : ℤ)*u + (r : ℤ)*v = 1)
    (a b : ZMod (d*r)) :
    let E := ZMod.chineseRemainder cop
    kloosterman (d*r) a b =
      kloosterman d ((v : ZMod d)*(E a).1) ((v : ZMod d)*(E b).1) *
      kloosterman r ((u : ZMod r)*(E a).2) ((u : ZMod r)*(E b).2) := by
  classical
  let E := ZMod.chineseRemainder cop
  let e := ((Units.mapEquiv E.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  let f := fun x : (ZMod d)ˣ => ZMod.stdAddChar
    (((v : ZMod d)*(E a).1) * (x : ZMod d) + ((v : ZMod d)*(E b).1) * (↑x⁻¹ : ZMod d))
  let g := fun x : (ZMod r)ˣ => ZMod.stdAddChar
    (((u : ZMod r)*(E a).2) * (x : ZMod r) + ((u : ZMod r)*(E b).2) * (↑x⁻¹ : ZMod r))
  change _ = (∑ x, f x) * ∑ x, g x
  calc
    _ = ∑ p : (ZMod d)ˣ × (ZMod r)ˣ, f p.1 * g p.2 := by
      apply Fintype.sum_equiv e
      intro x
      rw [standardCharacterCRT cop bez]
      change ZMod.stdAddChar ((v : ZMod d) * (E _).1) *
        ZMod.stdAddChar ((u : ZMod r) * (E _).2) = _
      simp only [map_add, map_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul]
      change ZMod.stdAddChar _ * ZMod.stdAddChar _ = ZMod.stdAddChar _ * ZMod.stdAddChar _
      congr 2 <;> ring_nf <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- A unit factor in the Ramanujan argument disappears by reindexing the units. -/
theorem zeroKloostermanUnit (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (b : ZMod q) :
    kloosterman q 0 ((a : ZMod q)*b) = ramanujan q b := by
  classical
  apply Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft a))
  intro x
  change ZMod.stdAddChar (0 * (x : ZMod q) + ((a : ZMod q)*b)*(↑x⁻¹ : ZMod q)) =
    ZMod.stdAddChar (b * ((↑(a*x⁻¹) : ZMod q)))
  rw [Units.val_mul]
  congr 1
  ring

/-- The determinant specialization S(dj,t;dr) = c_d(t) S(j,t/d;r).
Here u is the inverse of d modulo r, even when t shares prime factors with d. -/
theorem determinantKloostermanCRT {d r : ℕ} [NeZero d] [NeZero r]
    (cop : d.Coprime r) (j t : ℤ) :
    kloosterman (d*r) ((d : ZMod (d*r))*j) (t : ZMod (d*r)) =
      ramanujan d (t : ZMod d) *
      kloosterman r (j : ZMod r) ((d.gcdA r : ZMod r)*t) := by
  let u := d.gcdA r
  let v := d.gcdB r
  have bez : (d : ℤ)*u + (r : ℤ)*v = 1 := by
    simpa [u,v,cop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab d r).symm
  have hbD := congrArg (fun x : ℤ => (x : ZMod d)) bez
  have hbR := congrArg (fun x : ℤ => (x : ZMod r)) bez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, zero_mul, zero_add, add_zero] at hbD hbR
  let V : (ZMod d)ˣ := ⟨(v : ZMod d), (r : ZMod d), (mul_comm ..).trans hbD, hbD⟩
  have h := kloostermanCRT cop bez ((d : ZMod (d*r))*j) (t : ZMod (d*r))
  simp only [map_intCast, map_natCast, map_mul, Prod.fst_intCast, Prod.snd_intCast,
    Prod.fst_natCast, Prod.snd_natCast, Prod.fst_mul, Prod.snd_mul,
    ZMod.natCast_self, zero_mul, mul_zero] at h
  rw [h]
  have hx : (u : ZMod r)*((d : ZMod r)*(j : ZMod r)) = (j : ZMod r) := by
    rw [← mul_assoc, mul_comm (u : ZMod r), hbR, one_mul]
  rw [hx, zeroKloostermanUnit d V (t : ZMod d)]

/-- Canonical-inverse form of the specialization, ready for the Poisson d-sum. -/
theorem determinantKloostermanCRT_inv {d r : ℕ} [NeZero d] [NeZero r]
    (cop : d.Coprime r) (j t : ℤ) :
    kloosterman (d*r) ((d : ZMod (d*r))*j) (t : ZMod (d*r)) =
      ramanujan d (t : ZMod d) *
      kloosterman r (j : ZMod r) ((t : ZMod r)*(d : ZMod r)⁻¹) := by
  have bez : (d : ℤ)*(d.gcdA r) + (r : ℤ)*(d.gcdB r) = 1 := by
    simpa [cop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab d r).symm
  have hb := congrArg (fun x : ℤ => (x : ZMod r)) bez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, zero_mul, add_zero] at hb
  rw [determinantKloostermanCRT cop j t, ZMod.inv_eq_of_mul_eq_one r _ _ hb, mul_comm (t : ZMod r)]


end MobiusDeterminant
