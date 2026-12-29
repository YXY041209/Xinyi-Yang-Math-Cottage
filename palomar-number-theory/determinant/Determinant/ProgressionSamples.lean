module

public import Determinant.WeightWindow

@[expose] public section

namespace MobiusDeterminant

/-- Bézout provides one residue, simultaneously for all integer samples. -/
theorem frozen_class_iff (m r N : ℕ) (hm : m.Coprime r) (z : ℤ) :
    (r : ℤ) ∣ (N : ℤ) - m*z ↔ ∃ t : ℤ, Nat.gcdA m r * N + r*t = z := by
  let a : ℤ := Nat.gcdA m r * N
  have hi : (m : ℤ) * Nat.gcdA m r ≡ 1 [ZMOD (r : ℤ)] := by
    simpa [hm.gcd_eq_one] using Int.gcd_a_modEq m r
  have hclass : (m : ℤ)*z ≡ N [ZMOD (r : ℤ)] ↔ z ≡ a [ZMOD (r : ℤ)] := by
    constructor
    · intro hz
      calc
        z ≡ ((m : ℤ) * Nat.gcdA m r) * z [ZMOD (r : ℤ)] := by
          simpa using (hi.mul_right z).symm
        _ = Nat.gcdA m r * ((m : ℤ) * z) := by ring
        _ ≡ a [ZMOD (r : ℤ)] := hz.mul_left _
    · intro hz
      calc
        (m : ℤ) * z ≡ (m : ℤ) * a [ZMOD (r : ℤ)] := hz.mul_left _
        _ = ((m : ℤ)*Nat.gcdA m r) * N := by dsimp [a]; ring
        _ ≡ N [ZMOD (r : ℤ)] := by simpa using hi.mul_right (N : ℤ)
  rw [← Int.modEq_iff_dvd, hclass]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h.symm
    exact ⟨t, by change a + r*t = z; linarith⟩
  · rintro ⟨t, rfl⟩
    exact Int.modEq_add_fac_self

/-- The finite sample sum of TH-8006 equals the full affine progression sum used by Poisson. -/
theorem frozen_samples_eq_progression {f g : ℝ → ℝ}
    (hf : Function.support f ⊆ Set.Icc (1 / 4 : ℝ) 1)
    (hg : Function.support g ⊆ Set.Icc (1 / 4 : ℝ) 1)
    {U : ℝ} {m r N : ℕ} (hU : 0 < U) (hr : 0 < r) (hm : m.Coprime r) :
    let W := fun x : ℝ => f (x/U) * g (((N : ℝ)-(m : ℝ)*x)/((r : ℝ)*U))
    (∑ k ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k), W k) =
      ∑' t : ℤ, W (((Nat.gcdA m r * N + r*t : ℤ) : ℝ)) := by
  classical
  intro W
  let S := (Finset.Icc 1 ⌊U⌋₊).filter (fun k => m*k ≤ N ∧ r ∣ N-m*k)
  let castZ : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let e : ℤ → ℤ := fun t => Nat.gcdA m r * N + r*t
  let E : ℤ → ℝ := fun z => if (r : ℤ) ∣ N-m*z then W z else 0
  have cast_dvd {k : ℕ} (hle : m*k ≤ N) :
      ((r : ℤ) ∣ N - (m : ℤ) * (k : ℤ)) ↔ r ∣ N-m*k := by
    rw [← Nat.cast_mul, ← Nat.cast_sub hle, Int.natCast_dvd_natCast]
  have finite_eq : (∑' z : ℤ, E z) = ∑ k ∈ S, W k := by
    rw [tsum_eq_sum (s := S.map castZ) ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨_, hle, hdvd⟩ := Finset.mem_filter.mp hk
      have hc := (cast_dvd hle).mpr hdvd
      change (if (r : ℤ) ∣ N - (m : ℤ) * (k : ℤ) then W ((k : ℤ) : ℝ) else 0) = W k
      simp [hc]
    · intro z hz
      by_cases hc : (r : ℤ) ∣ N-m*z
      · change (if _ then W z else 0) = 0
        rw [ite_eq_left hc]
        by_contra hn
        obtain ⟨hz0, hj, hle⟩ := integer_sample_in_box hf hg hU hr hn
        have he : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
        have hdvd := (cast_dvd hle).mp (by rwa [he])
        exact hz (Finset.mem_map.mpr ⟨z.toNat, Finset.mem_filter.mpr ⟨hj, hle, hdvd⟩, he⟩)
      · simp [E, hc]
  have he_inj : Function.Injective e := by
    intro x y h
    have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    exact mul_left_cancel₀ hr' (add_left_cancel h)
  have he_sup : Function.support E ⊆ Set.range e := by
    intro z hz
    by_cases hc : (r : ℤ) ∣ N-m*z
    · exact (frozen_class_iff m r N hm z).mp hc
    · exact False.elim (hz (by simp [E, hc]))
  have he_val (t : ℤ) : E (e t) = W ((e t : ℤ) : ℝ) := by
    have hc := (frozen_class_iff m r N hm (e t)).mpr ⟨t, rfl⟩
    exact ite_eq_left hc
  calc
    _ = ∑' z : ℤ, E z := finite_eq.symm
    _ = ∑' t : ℤ, E (e t) := (he_inj.tsum_eq he_sup).symm
    _ = _ := tsum_congr he_val

end MobiusDeterminant
