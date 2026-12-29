module

public import Determinant.DeterminantCRT

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace MobiusDeterminant

/-- Write the second unit of the product as t*x. The two inverse frequencies may differ. -/
theorem kloosterman_pair_ratio_general (q : ℕ) [NeZero q] (a a' b b' : ZMod q) :
    kloosterman q a b * conj (kloosterman q a' b') =
      ∑ t : (ZMod q)ˣ, kloosterman q (a - (t : ZMod q)*a') (b - (↑t⁻¹ : ZMod q)*b') := by
  classical
  let phase := fun (u v : ZMod q) (x : (ZMod q)ˣ) => u*(x : ZMod q) + v*(↑x⁻¹ : ZMod q)
  let term := fun (x y : (ZMod q)ˣ) =>
    ZMod.stdAddChar (phase a b x) * conj (ZMod.stdAddChar (phase a' b' y))
  calc
    _ = ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ, term x y := by
      simp only [kloosterman, map_sum, sum_mul, mul_sum, term, phase]
      exact sum_comm
    _ = ∑ x : (ZMod q)ˣ, ∑ t : (ZMod q)ˣ, term x (t*x) := by
      apply sum_congr rfl
      intro x _
      symm
      apply Fintype.sum_equiv (Equiv.mulRight x)
      intro t
      rfl
    _ = ∑ t : (ZMod q)ˣ, ∑ x : (ZMod q)ˣ, term x (t*x) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro x _
      dsimp only [term,phase]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [mul_inv_rev, Units.val_mul]
      ring

/-- A pair with common inverse frequency H, with every unit ratio retained. -/
theorem kloosterman_pair_ratio (q : ℕ) [NeZero q] (a a' H : ZMod q) :
    kloosterman q a H * conj (kloosterman q a' H) =
      ∑ t : (ZMod q)ˣ, kloosterman q (a - (t : ZMod q)*a') (H*(1 - (↑t⁻¹ : ZMod q))) := by
  rw [kloosterman_pair_ratio_general]
  apply sum_congr rfl
  intro t _
  congr 1
  ring

/-- The t=1 term is the Ramanujan sum at the difference of the first frequencies. -/
theorem kloosterman_pair_ratio_split (q : ℕ) [NeZero q] (a a' H : ZMod q) :
    kloosterman q a H * conj (kloosterman q a' H) =
      ramanujan q (a-a') + ∑ t ∈ univ.erase (1 : (ZMod q)ˣ),
        kloosterman q (a - (t : ZMod q)*a') (H*(1 - (↑t⁻¹ : ZMod q))) := by
  classical
  rw [kloosterman_pair_ratio, ← add_sum_erase univ _ (mem_univ (1 : (ZMod q)ˣ))]
  simp [kloosterman, ramanujan]

/-- For modulus one the sole unit ratio is the identity and the product equals one. -/
theorem kloosterman_pair_ratio_mod_one (a a' H : ZMod 1) :
    kloosterman 1 a H * conj (kloosterman 1 a' H) = 1 := by
  have he : univ.erase (1 : (ZMod 1)ˣ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (mem_erase.mp ht).1 (Subsingleton.elim t 1)
  rw [kloosterman_pair_ratio_split,he,sum_empty,add_zero]
  simp [ramanujan, Subsingleton.elim a a']

end MobiusDeterminant
