module

public import Determinant.WindowVariation
public import Determinant.FrozenAmplitude
public import Determinant.FiberAbel
public import Determinant.FiberWeil

@[expose] public section

open Finset InverseCompletion
open scoped FourierTransform

namespace MobiusDeterminant

private theorem filtered_fiber_abel (A B : ℕ → ℂ) (keep : ℕ → Prop)
    [DecidablePred keep] (L : ℕ) {H V δ : ℝ}
    (hpre : ∀ t ≤ L, ‖∑ l ∈ (Ico 1 (1+t)).filter keep, A l‖ ≤ H)
    (hend : ‖B (1+(L-1))‖ ≤ V)
    (hstep : ∀ i ∈ range (L-1), ‖B (1+(i+1)) - B (1+i)‖ ≤ δ) :
    ‖∑ l ∈ (Icc 1 L).filter keep, A l * B l‖ ≤ H * (V + ((L-1 : ℕ) : ℝ)*δ) := by
  classical
  let c := fun i : ℕ => if keep (1+i) then A (1+i) else 0
  have hpre' (t : ℕ) (ht : t ≤ L) : ‖∑ i ∈ range t, c i‖ ≤ H := by
    simpa only [sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, c] using hpre t ht
  have hH : 0 ≤ H := by simpa using hpre' 0 (Nat.zero_le L)
  have heq : (∑ l ∈ (Icc 1 L).filter keep, A l * B l) =
      ∑ i ∈ range L, c i * B (1+i) := by
    rw [← Ico_add_one_right_eq_Icc, Nat.add_comm L 1, sum_filter, sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    apply sum_congr rfl
    intro i _
    by_cases hi : keep (1+i) <;> simp [c,hi]
  rw [heq]
  apply (fiber_abel_variation c (fun i => B (1+i)) L hpre').trans
  apply mul_le_mul_of_nonneg_left _ hH
  apply add_le_add hend
  simpa using sum_le_sum hstep

/-- One nonzero Poisson frequency and one positive divisor in the balanced frozen box.
The linear twist may be any real frequency. The row factors are outside this sum. -/
theorem frozen_single_frequency_fiber
    (w : Fin 4 → ℝ → ℝ)
    (hw : ∀ i, (∀ j : ℕ, ContDiff ℝ j (w i)) ∧ Function.support (w i) ⊆ Set.Icc (1/4 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : ℝ) (r d N : ℕ) (h : ℤ) (θ : ℝ),
      0 < U → 1 ≤ d → U/4 ≤ r → (r : ℝ) ≤ U → r.Coprime N → h ≠ 0 →
      let L := ⌊U⌋₊ / d
      let b := U / r
      ‖∑ l ∈ (Icc 1 L).filter (fun l => (d*l).Coprime r),
        (eC (θ * (l : ℝ)) *
          eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)) *
          𝓕 (normalizedWeight w (((d*l : ℕ) : ℝ)/U,b)) ((h : ℝ)*b)‖ ≤
        (r.divisors.card : ℝ) * Real.sqrt r * (1 + Real.log r) * C / (1 + |(h : ℝ)|^2) := by
  classical
  obtain ⟨E,hE,Ebound⟩ := frozen_weight_decay w hw 4
  obtain ⟨V,hV,Vbound⟩ := window_fourier_variation (normalizedWeight w)
    (normalizedWeight_smooth w (fun i => (hw i).1))
    (fun _ _ _ _ => normalizedWeight_support w (hw 2).2 _) 4
  refine ⟨12*(E+V),by positivity, ?_⟩
  intro U r d N h θ hU hd hrl hru hrN hh L b
  have hr : 0 < (r : ℝ) := by linarith
  have : NeZero r := ⟨by exact_mod_cast hr.ne'⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hlog := Real.log_nonneg hr1
  have hb : b ∈ Set.Icc (1 : ℝ) 4 :=
    ⟨(le_div_iff₀ hr).2 (by simpa using hru), (div_le_iff₀ hr).2 (by linarith)⟩
  let x := |(h : ℝ)|
  let Q := 1+x^4
  have hx : 0 ≤ x := abs_nonneg _
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have h2 : 0 < 1+x^2 := by positivity
  have habs : (h.natAbs : ℝ) = x := by simp [x, Nat.cast_natAbs]
  have hLd : d*L ≤ ⌊U⌋₊ := by simpa only [Nat.mul_comm d L] using Nat.div_mul_le_self ⌊U⌋₊ d
  have hfloor := Nat.floor_le hU.le
  have hLr : (L : ℝ) ≤ U := (by exact_mod_cast (Nat.div_le_self ⌊U⌋₊ d) : (L : ℝ) ≤ ⌊U⌋₊).trans hfloor
  have hbal : L ≤ 4*r := by exact_mod_cast (show (L : ℝ) ≤ 4*(r : ℝ) by linarith)
  have hLdR : (d : ℝ)*L ≤ U := (by exact_mod_cast hLd : (d : ℝ)*L ≤ ⌊U⌋₊).trans hfloor
  let A := fun l : ℕ => eC (θ * (l : ℝ)) *
    eC ((((h * (N : ℤ) : ℤ) : ℝ) * (((((d*l : ℕ) : ZMod r)⁻¹).val : ℝ))) / r)
  let u := fun l : ℕ => ((d*l : ℕ) : ℝ)/U
  let B := fun l : ℕ => 𝓕 (normalizedWeight w (u l,b)) ((h : ℝ)*b)
  let T := (r.divisors.card : ℝ) * Real.sqrt r
  let H := T*x*(12+2*Real.log r)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  change ‖∑ l ∈ (Icc 1 L).filter (fun l => (d*l).Coprime r), A l * B l‖ ≤
    T * (1+Real.log r) * (12*(E+V)) / (1+x^2)
  by_cases hzero : L = 0
  · simp [hzero]
    positivity
  have hpre (t : ℕ) (ht : t ≤ L) :
      ‖∑ l ∈ (Ico 1 (1+t)).filter (fun l => (d*l).Coprime r), A l‖ ≤ H := by
    by_cases hcop : d.Coprime r
    · simpa only [A,H,T,← habs, mul_right_comm (r.divisors.card : ℝ)
          (h.natAbs : ℝ) (Real.sqrt r)] using
        fiber_inverse_linear_weil_balanced r d 1 t N h θ hcop hrN hh (ht.trans hbal)
    · have hempty (l : ℕ) : ¬(d*l).Coprime r :=
        fun hc => hcop (Nat.Coprime.of_dvd_left (dvd_mul_right d l) hc)
      simpa [hempty] using hH
  have hu (l : ℕ) (hl : l ≤ L) : u l ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [u]; positivity
    · apply (div_le_iff₀ hU).2
      push_cast
      simpa using (mul_le_mul_of_nonneg_left (by exact_mod_cast hl : (l : ℝ) ≤ L)
        (Nat.cast_nonneg d)).trans hLdR
  have hlast : 1+(L-1) ≤ L := by rw [Nat.add_comm, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hzero)]
  have hend : ‖B (1+(L-1))‖ ≤ E/Q := by
    apply (le_div_iff₀ hQ).2
    simpa only [mul_comm Q, B, Q, x] using Ebound _ (hu (1+(L-1)) hlast) _ hb h
  have hfreq : Q ≤ 1+|(h : ℝ)*b|^4 := by
    apply add_le_add_right
    apply pow_le_pow_left₀ hx
    rw [abs_mul, abs_of_nonneg (by linarith [hb.1] : 0 ≤ b)]
    exact le_mul_of_one_le_right hx hb.1
  let δ := (V/Q)*((d : ℝ)/U)
  have hstep (i : ℕ) (hi : i ∈ range (L-1)) :
      ‖B (1+(i+1))-B (1+i)‖ ≤ δ := by
    have hi' := mem_range.mp hi
    have hv := Vbound _ (hu (1+(i+1)) (by omega)) _ (hu (1+i) (by omega)) _ hb ((h : ℝ)*b)
    have hg : u (1+(i+1))-u (1+i) = (d : ℝ)/U := by dsimp [u]; push_cast; ring
    rw [hg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hU.le)] at hv
    apply hv.trans
    calc
      _ ≤ V * ((d : ℝ)/U) / Q :=
        div_le_div_of_nonneg_left (by positivity) hQ hfreq
      _ = δ := by dsimp [δ]; ring
  have hwidth : ((L-1 : ℕ) : ℝ)*((d : ℝ)/U) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hU, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le L 1 : ((L-1 : ℕ) : ℝ) ≤ L)
      (Nat.cast_nonneg d)).trans hLdR
  have hvar : ((L-1 : ℕ) : ℝ)*δ ≤ V/Q := by
    calc
      _ = V/Q * (((L-1 : ℕ) : ℝ)*((d : ℝ)/U)) := by dsimp [δ]; ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hwidth (div_nonneg hV.le hQ.le)
  have hheight : x / Q ≤ 1/(1+x^2) := by
    apply (div_le_div_iff₀ hQ h2).2
    dsimp [Q]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x^2+x+1 by positivity)]
  apply (filtered_fiber_abel A B _ L hpre hend hstep).trans
  calc
    _ ≤ H * (E/Q + V/Q) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hvar) hH
    _ = T * (E+V) * (12+2*Real.log r) * (x/Q) := by dsimp [H]; ring
    _ ≤ T * (E+V) * (12*(1+Real.log r)) * (1/(1+x^2)) := by
      gcongr
      linarith
    _ = _ := by ring

end MobiusDeterminant
