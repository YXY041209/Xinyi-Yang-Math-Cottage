module

public import Determinant.FiberWeil

@[expose] public section

open Finset InverseCompletion

namespace MobiusDeterminant

noncomputable def middleInversePhase (q r : ℕ) (B : ℤ) : ℂ :=
  eC ((B : ℝ) * (((r : ZMod q)⁻¹).val : ℝ) / (q : ℝ))

/-- Either inverse representative gives the same character at the smaller modulus. -/
theorem middle_lift_inverse {q Q r : ℕ} [NeZero q] [NeZero Q]
    (hd : q ∣ Q) (hr : r.Coprime Q) (B : ℤ) :
    middleInversePhase q r B =
      eC ((B : ℝ) * (((r : ZMod Q)⁻¹).val : ℝ) / (q : ℝ)) := by
  let x := ((r : ZMod q)⁻¹).val
  let y := ((r : ZMod Q)⁻¹).val
  have hy : (r : ZMod Q) * (y : ZMod Q) = 1 := by
    rw [show (y : ZMod Q) = (r : ZMod Q)⁻¹ from ZMod.natCast_zmod_val _]
    exact ZMod.coe_mul_inv_eq_one r hr
  have hsm : (r : ZMod q) * (y : ZMod q) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using congrArg (ZMod.castHom hd (ZMod q)) hy
  have hcast : (x : ZMod q) = (y : ZMod q) :=
    (ZMod.natCast_zmod_val _).trans (ZMod.inv_eq_of_mul_eq_one q _ _ hsm)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x : ℤ) (y : ℤ) q).mp
    (by simpa only [Int.cast_natCast] using hcast)
  have hkR : (y : ℝ) - x = q * (k : ℝ) := by exact_mod_cast hk
  change eC ((B : ℝ) * x / q) = eC ((B : ℝ) * y / q)
  apply eC_eq_of_int_sub (k := -B*k)
  push_cast
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp [hq0]
  linear_combination -(B : ℝ) * hkR

private theorem middle_denominator_factor (l a b : ℕ) :
    (l*a)*(b/(a.gcd b)) = (l*a).lcm (l*b) := by
  rw [Nat.lcm_mul_left, Nat.mul_assoc, Nat.lcm_eq_mul_div,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]

private theorem middle_real_rescale {p Q z : ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (hz : p*z=Q) (x : ℝ) : x/p = x*z/Q := by
  apply (div_eq_div_iff (by exact_mod_cast hp.ne' : (p : ℝ) ≠ 0)
    (by exact_mod_cast hQ.ne' : (Q : ℝ) ≠ 0)).mpr
  rw [← show (p : ℝ) * (z : ℝ) = Q by exact_mod_cast hz]
  ring

/-- Positive phase on the first modulus and negative on the second. Swapping
the pair treats the opposite sign. No coprimality between d₁ and d₂ is needed. -/
theorem middle_inverse_pair {l d₁ d₂ r : ℕ} (hl : 0 < l) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hr : r.Coprime ((l*d₁).lcm (l*d₂))) (H : ℤ) :
    middleInversePhase (l*d₁) r H * middleInversePhase (l*d₂) r (-H) =
      middleInversePhase ((l*d₁).lcm (l*d₂)) r
        (H * (((d₂/(d₁.gcd d₂) : ℕ) : ℤ) - ((d₁/(d₁.gcd d₂) : ℕ) : ℤ))) := by
  let Q := (l*d₁).lcm (l*d₂)
  have hp₁ := Nat.mul_pos hl h₁
  have hp₂ := Nat.mul_pos hl h₂
  have hQ : 0 < Q := Nat.lcm_pos hp₁ hp₂
  let : NeZero (l*d₁) := ⟨hp₁.ne'⟩
  let : NeZero (l*d₂) := ⟨hp₂.ne'⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  have hfac₁ : (l*d₁)*(d₂/(d₁.gcd d₂)) = Q := middle_denominator_factor l d₁ d₂
  have hfac₂ : (l*d₂)*(d₁/(d₁.gcd d₂)) = Q := by
    simpa only [Q, Nat.gcd_comm d₂ d₁, Nat.lcm_comm (l*d₂) (l*d₁)] using
      middle_denominator_factor l d₂ d₁
  rw [middle_lift_inverse (Q := Q) (Nat.dvd_lcm_left _ _) hr H,
      middle_lift_inverse (Q := Q) (Nat.dvd_lcm_right _ _) hr (-H), ← eC_add]
  unfold middleInversePhase
  congr 1
  rw [middle_real_rescale hp₁ hQ hfac₁, middle_real_rescale hp₂ hQ hfac₂]
  dsimp only [Q]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_neg]
  ring

/-- Exact gcd retained in the completed reciprocal sum over a short row. -/
theorem middle_completed_row (Q M L : ℕ) [NeZero Q] (B : ℤ) (hL : L ≤ 8*Q) :
    ‖∑ r ∈ (Ico M (M+L)).filter (fun r => r.Coprime Q), middleInversePhase Q r B‖ ≤
      8 * (Q.divisors.card : ℝ) * ((B.natAbs.gcd Q : ℕ) : ℝ) +
      (Q.divisors.card : ℝ) * Real.sqrt (((B.natAbs.gcd Q : ℕ) : ℝ) * Q) *
        (12 + 2 * Real.log (Q : ℝ)) := by
  have hf := fiber_inverse_linear_weil Q 1 M L 1 B 0 (by simp) (by simp)
  simp only [one_mul, Nat.cast_one, mul_one, zero_mul, eC_zero] at hf
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have ht : (L : ℝ) / Q ≤ 8 := (div_le_iff₀ hQ).mpr (by exact_mod_cast hL)
  apply hf.trans
  have hs : (L : ℝ)/Q + 2*(Real.log Q+2) ≤ 12+2*Real.log Q := by linarith
  gcongr


theorem middle_pair_units (r p q : ℕ) :
    r.Coprime (p.lcm q) ↔ p.Coprime r ∧ q.Coprime r := by
  constructor
  · intro h
    exact ⟨(Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) h).symm,
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _) h).symm⟩
  · rintro ⟨h₁,h₂⟩
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (h₁.symm.mul_right h₂.symm)

theorem middle_pair_numerator_ne_zero {d₁ d₂ N : ℕ} {h : ℤ}
    (hN : 0 < N) (hh : h ≠ 0) (hneq : d₁ ≠ d₂) :
    h * (N : ℤ) * (((d₂/(d₁.gcd d₂) : ℕ) : ℤ) - ((d₁/(d₁.gcd d₂) : ℕ) : ℤ)) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero hh (by exact_mod_cast hN.ne'))
  apply sub_ne_zero.mpr
  intro he
  have hdiv : d₂ / (d₁.gcd d₂) = d₁ / (d₁.gcd d₂) := by exact_mod_cast he
  apply hneq
  calc
    d₁ = (d₁/(d₁.gcd d₂))*(d₁.gcd d₂) := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ = (d₂/(d₁.gcd d₂))*(d₁.gcd d₂) := by rw [hdiv]
    _ = d₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

/-- The entire unweighted off-diagonal row, with the two original masks and
the exact numerator hN(d₂/g-d₁/g). The diagonal identity is valid as well. -/
theorem middle_inverse_pair_row {l d₁ d₂ : ℕ} (hl : 0 < l) (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (h : ℤ) (N M L : ℕ) (hL : L ≤ 8*((l*d₁).lcm (l*d₂))) :
    let Q := (l*d₁).lcm (l*d₂)
    let B := h * (N : ℤ) * (((d₂/(d₁.gcd d₂) : ℕ) : ℤ) - ((d₁/(d₁.gcd d₂) : ℕ) : ℤ))
    ‖∑ r ∈ (Ico M (M+L)).filter (fun r => (l*d₁).Coprime r ∧ (l*d₂).Coprime r),
      middleInversePhase (l*d₁) r (h*N) * middleInversePhase (l*d₂) r (-(h*N))‖ ≤
      8 * (Q.divisors.card : ℝ) * ((B.natAbs.gcd Q : ℕ) : ℝ) +
      (Q.divisors.card : ℝ) * Real.sqrt (((B.natAbs.gcd Q : ℕ) : ℝ) * Q) *
        (12 + 2 * Real.log (Q : ℝ)) := by
  intro Q B
  let : NeZero Q := ⟨(Nat.lcm_pos (Nat.mul_pos hl h₁) (Nat.mul_pos hl h₂)).ne'⟩
  have hset : (Ico M (M+L)).filter (fun r => (l*d₁).Coprime r ∧ (l*d₂).Coprime r) =
      (Ico M (M+L)).filter (fun r => r.Coprime Q) := by
    ext r
    simp only [mem_filter, Q, middle_pair_units]
  rw [hset]
  have hsum : (∑ r ∈ (Ico M (M+L)).filter (fun r => r.Coprime Q),
      middleInversePhase (l*d₁) r (h*N) * middleInversePhase (l*d₂) r (-(h*N))) =
      ∑ r ∈ (Ico M (M+L)).filter (fun r => r.Coprime Q), middleInversePhase Q r B := by
    apply sum_congr rfl
    intro r hr
    exact middle_inverse_pair hl h₁ h₂ (mem_filter.mp hr).2 (h*N)
  rw [hsum]
  exact middle_completed_row Q M L B hL


/-- Single-square-root form used when averaging the common factors. -/
theorem middle_completed_row_sqrt (Q M L : ℕ) [NeZero Q] (B : ℤ) (hL : L ≤ 8*Q) :
    ‖∑ r ∈ (Ico M (M+L)).filter (fun r => r.Coprime Q), middleInversePhase Q r B‖ ≤
      (Q.divisors.card : ℝ) * Real.sqrt (((B.natAbs.gcd Q : ℕ) : ℝ) * Q) *
        (20 + 2 * Real.log (Q : ℝ)) := by
  apply (middle_completed_row Q M L B hL).trans
  let G : ℝ := ((B.natAbs.gcd Q : ℕ) : ℝ)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hGQ : G ≤ Q := by
    dsimp only [G]
    exact_mod_cast Nat.gcd_le_right B.natAbs (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hroot : G ≤ Real.sqrt (G*Q) := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hGQ hG)
  have hx := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 8 * (Q.divisors.card : ℝ) by positivity)
  dsimp only [G] at hx
  linarith only [hx]


end MobiusDeterminant
