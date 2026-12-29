module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoot1
public import Predecessors.HughesRoot2

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 RootcountLean507_3
section
open scoped BigOperators

section CopiedN59Proof450

namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators

private noncomputable def harmonicSum (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, 1/(r : ℝ)

private theorem harmonicSum_nonneg (R : ℕ) : 0 ≤ harmonicSum R := by
  unfold harmonicSum
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem harmonicSum_bound (n : ℕ) (hn : 1 ≤ n) :
    harmonicSum (n/2) + 1 ≤ 2 + Real.log n := by
  have he : harmonicSum (n/2) = (harmonic (n/2) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [harmonicSum, one_div]
  rw [he]
  by_cases h : n/2 = 0
  · simp only [h, harmonic_zero, Rat.cast_zero, zero_add]
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  · have hpos : (0 : ℝ) < (n/2 : ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    have hl := Real.log_le_log hpos (show ((n/2 : ℕ) : ℝ) ≤ n by exact_mod_cast (Nat.div_le_self n 2))
    have hb := harmonic_le_one_add_log (n/2)
    linarith

private theorem interval_zero_norm (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) 0‖ ≤ 1 := by
  rw [(hI n a L hL).1, norm_div]
  simp only [Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast (NeZero.pos n))).2 (by exact_mod_cast hL)

private theorem interval_weight_sum (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r) :
    (∑ x ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ * w x.valMinAbs.natAbs) ≤
      ∑ r ∈ Finset.Icc 1 (n/2), w r / (r : ℝ) := by
  classical
  let F := normalizedDFT (cycIndicator (cycInterval a L))
  let s : Finset (ZMod n) := Finset.univ.erase 0
  have maps : ∀ x ∈ s, x.valMinAbs.natAbs ∈ Finset.Icc 1 (n/2) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hz : x.valMinAbs ≠ 0 := by simpa using hx0
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by simpa using hz), ZMod.natAbs_valMinAbs_le x⟩
  change (∑ x ∈ s, ‖F x‖ * w x.valMinAbs.natAbs) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_le_sum
  intro r hr
  let t := s.filter (fun x => x.valMinAbs.natAbs = r)
  have hcard : t.card ≤ 2 := by
    have hsub : t ⊆ {(r : ZMod n), -(r : ZMod n)} := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have he' : x.valMinAbs.natAbs = (r : ℤ).natAbs := by simpa using he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq_natAbs_iff.mp he' with hp | hm
      · have hc := congrArg (fun z : ℤ => (z : ZMod n)) hp
        exact Or.inl (by simpa using hc)
      · have hc := congrArg (fun z : ℤ => (z : ZMod n)) hm
        exact Or.inr (by simpa using hc)
    exact (Finset.card_le_card hsub).trans (by
      simpa using Finset.card_insert_le (r : ZMod n) {-(r : ZMod n)})
  calc
    _ ≤ ∑ _x ∈ t, (1/(2*(r : ℝ))) * w r := by
      apply Finset.sum_le_sum
      intro x hx
      have ht := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp ht.1).1
      have hb := ((hI n a L hL).2 x hx0).trans (min_le_right _ _)
      change ‖F x‖ ≤ _ at hb
      rw [ht.2] at hb ⊢
      exact mul_le_mul_of_nonneg_right hb (hw r)
    _ = (t.card : ℝ) * ((1/(2*(r : ℝ))) * w r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((1/(2*(r : ℝ))) * w r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (hw r))
    _ = w r / (r : ℝ) := by ring

private theorem interval_norm_sum (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) :
    (∑ x : ZMod n, ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) ≤
      1 + harmonicSum (n/2) := by
  classical
  have hw := interval_weight_sum hI n a L hL (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hw
  have hz := interval_zero_norm hI n a L hL
  have he := Finset.sum_erase_add (Finset.univ : Finset (ZMod n))
    (fun x => ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) (Finset.mem_univ 0)
  change _ ≤ 1 + ∑ r ∈ Finset.Icc 1 (n/2), 1/(r : ℝ)
  linarith

private theorem gcd_quarter_le (r v : ℕ) (hv : 1 ≤ v) :
    (Nat.gcd r v : ℝ)^(1/4 : ℝ) ≤ Nat.gcd r v := by
  have hge : (1 : ℝ) ≤ Nat.gcd r v := by exact_mod_cast (Nat.gcd_pos_of_pos_right r hv)
  calc
    _ ≤ (Nat.gcd r v : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    _ = _ := Real.rpow_one _

private theorem interval_gcd_sum (hI : IntervalDFTBound) (hH : HarmonicGCD)
    (n : ℕ) [NeZero n] (a : ZMod n) (L : ℕ) (hL : L ≤ n)
    (v : ℕ) (hv : 1 ≤ v) :
    (∑ x ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ *
        (Nat.gcd x.valMinAbs.natAbs v : ℝ)^(1/4 : ℝ)) ≤
      (v.divisors.card : ℝ)*harmonicSum (n/2) := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 (n/2), (Nat.gcd r v : ℝ)^(1/4 : ℝ)/(r : ℝ) :=
      interval_weight_sum hI n a L hL _ (fun _ => by positivity)
    _ ≤ ∑ r ∈ Finset.Icc 1 (n/2), (Nat.gcd r v : ℝ)/(r : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      exact div_le_div_of_nonneg_right (gcd_quarter_le r v hv) (by positivity)
    _ ≤ _ := hH v (n/2) hv

private theorem divisors_le_tau3 (m : ℕ) (hm : m ≠ 0) : m.divisors.card ≤ tau3 m := by
  have he : (1 : ℕ) ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
  have hh := Finset.single_le_sum (f := fun d => (m/d).divisors.card)
    (s := m.divisors) (fun _ _ => Nat.zero_le _) he
  simpa only [Nat.div_one, tau3] using hh

private theorem frequency_upper (n : ℕ) [NeZero n] (x : ZMod n) :
    |x.valMinAbs| ≤ ((n/2 : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast ZMod.natAbs_valMinAbs_le x

private theorem frequency_nonzero (n : ℕ) [NeZero n] (x y : ZMod n)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < max |x.valMinAbs| |y.valMinAbs| := by
  rcases hxy with hx | hy
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hx)) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hy)) (le_max_right _ _)

theorem weightedFromGeneric : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting) := by
  classical
  intro hD hI hH
  refine ⟨1, zero_lt_one, ?_⟩
  intro u S _ hu hS M p K hK hfreq a b L1 L2 hL1 hL2
  let n := u*S
  let s := Nat.gcd u S
  let t := u*s
  let H := harmonicSum (n/2)
  let T : ℝ := tau3 t
  let Q : ℝ := (s : ℝ)^(1/4 : ℝ)
  let F := normalizedDFT (cycIndicator (cycInterval a L1))
  let G := normalizedDFT (cycIndicator (cycInterval b L2))
  let e : Finset (ZMod (u*S)) := Finset.univ.erase 0
  let A := ∑ h : ZMod (u*S), ‖F h‖
  let U := ∑ h ∈ e, ‖F h‖ * (Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)
  let V := ∑ k ∈ e, ‖G k‖ * (Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ)
  have hs : 1 ≤ s := Nat.gcd_pos_of_pos_left S hu
  have ht : 1 ≤ t := Nat.mul_pos hu hs
  have hn : 1 ≤ n := Nat.mul_pos hu hS
  have hH0 : 0 ≤ H := harmonicSum_nonneg _
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have hQ0 : 0 ≤ Q := le_trans zero_le_one hQ
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun _ _ => by positivity)
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have htu : (u.divisors.card : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : t ≠ 0)
      (show u ∣ t from dvd_mul_right u s))).trans (divisors_le_tau3 t (by omega))
  have htt : (t.divisors.card : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast divisors_le_tau3 t (by omega)
  have hUb : U ≤ T*H :=
    (interval_gcd_sum hI hH (u*S) a L1 hL1 u hu).trans (mul_le_mul_of_nonneg_right htu hH0)
  have hVb : V ≤ T*H :=
    (interval_gcd_sum hI hH (u*S) b L2 hL2 t ht).trans (mul_le_mul_of_nonneg_right htt hH0)
  have hAb : A ≤ 1+H := interval_norm_sum hI (u*S) a L1 hL1
  have hG0 : ‖G 0‖ ≤ 1 := interval_zero_norm hI (u*S) b L2 hL2
  have haxis : ∀ h ∈ e, ‖cycExp p h 0‖ ≤
      K*(Q*(Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)) := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hf := hfreq h.valMinAbs 0
      (by simpa using frequency_nonzero (u*S) h 0 (Or.inl hh0))
      (by simpa using max_le (frequency_upper (u*S) h) (frequency_upper (u*S) 0))
    simp only [Int.cast_zero, ZMod.coe_valMinAbs, ite_true, Nat.cast_mul] at hf
    rw [Real.mul_rpow (Nat.cast_nonneg (Nat.gcd u S)) (Nat.cast_nonneg (Nat.gcd h.valMinAbs.natAbs u))] at hf
    exact hf
  have hother : ∀ h : ZMod (u*S), ∀ k ∈ e, ‖cycExp p h k‖ ≤
      K*(Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ) := by
    intro h k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkz : k.valMinAbs ≠ 0 := by simpa using hk0
    have hf := hfreq h.valMinAbs k.valMinAbs
      (frequency_nonzero (u*S) h k (Or.inr hk0))
      (max_le (frequency_upper (u*S) h) (frequency_upper (u*S) k))
    simpa only [ZMod.coe_valMinAbs, ite_eq_right hkz] using hf
  let f := fun h k => F h * G k * cycExp p h k
  have hsplit : (cycCount p (cycInterval a L1) (cycInterval b L2) : ℂ) -
      (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ)) =
      (∑ h ∈ e, f h 0) + ∑ h : ZMod (u*S), ∑ k ∈ e, f h k := by
    have hz : f 0 0 = (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ)) := by
      dsimp [f, F, G]
      rw [(hI (u*S) a L1 hL1).1, (hI (u*S) b L2 hL2).1]
      simp only [cycExp, zero_mul, zero_add, AddChar.map_zero_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have hi := hD (u*S) M p (cycInterval a L1) (cycInterval b L2)
    change (cycCount p _ _ : ℂ) = ∑ h, ∑ k, f h k at hi
    have he (h : ZMod (u*S)) : (∑ k : ZMod (u*S), f h k) = (∑ k ∈ e, f h k)+f h 0 :=
      (Finset.sum_erase_add Finset.univ (f h) (Finset.mem_univ 0)).symm
    rw [hi]
    simp_rw [he]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_erase_add Finset.univ (fun h => f h 0) (Finset.mem_univ 0), hz]
    dsimp only [e]
    ring
  have hdisc : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      (∑ h ∈ e, ‖F h‖*‖G 0‖*‖cycExp p h 0‖) +
        ∑ h : ZMod (u*S), ∑ k ∈ e, ‖F h‖*‖G k‖*‖cycExp p h k‖ := by
    have hr : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| =
        ‖(cycCount p (cycInterval a L1) (cycInterval b L2) : ℂ) -
        (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [hr, hsplit]
    calc
      _ ≤ ‖∑ h ∈ e, f h 0‖ + ‖∑ h : ZMod (u*S), ∑ k ∈ e, f h k‖ := norm_add_le _ _
      _ ≤ (∑ h ∈ e, ‖f h 0‖) + ∑ h : ZMod (u*S), ∑ k ∈ e, ‖f h k‖ := by
        apply add_le_add (norm_sum_le _ _)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ = _ := by simp only [f, norm_mul]
  have hweighted : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      K*(‖G 0‖*Q*U+A*V) := by
    refine hdisc.trans ?_
    calc
      _ ≤ (∑ h ∈ e, ‖F h‖*‖G 0‖*(K*(Q*(Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)))) +
          ∑ h : ZMod (u*S), ∑ k ∈ e, ‖F h‖*‖G k‖*(K*(Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ)) := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (haxis h hh) (by positivity))
        · apply Finset.sum_le_sum
          intro h _
          exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hother h k hk) (by positivity))
      _ = _ := by
        dsimp only [A, U, V]
        simp_rw [mul_add, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro h _
          ring
        · rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro h _
          ring
  have hlog := harmonicSum_bound n hn
  have hlog0 : 0 ≤ 2+Real.log (n : ℝ) := le_trans (by linarith) hlog
  have hpoly : Q*(T*H)+(1+H)*(T*H) ≤ T*Q*(H+1)^2 := by
    have hx : (1+H)*(T*H) ≤ Q*((1+H)*(T*H)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (1+H)*(T*H))
    nlinarith [mul_nonneg hT0 hQ0]
  calc
    _ ≤ K*(‖G 0‖*Q*U+A*V) := hweighted
    _ ≤ K*(1*Q*(T*H)+(1+H)*(T*H)) := by gcongr
    _ = K*(Q*(T*H)+(1+H)*(T*H)) := by ring
    _ ≤ K*(T*Q*(H+1)^2) := mul_le_mul_of_nonneg_left hpoly hK
    _ ≤ K*(T*Q*(2+Real.log (n : ℝ))^2) := by gcongr
    _ = _ := by dsimp [T, Q, n, t, s]; ring

end RootcountJoins450

end CopiedN59Proof450

section CopiedRCAssembleWeightedCyclicCounting
namespace RootcountCAssembly
open RootcountCPlan
theorem weighted_of (h1 : DFTBoxIdentity) (h2 : IntervalDFTBound)
    (h3 : HarmonicGCD) (h4 : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting)) : WeightedCyclicCounting := h4 h1 h2 h3
end RootcountCAssembly

end CopiedRCAssembleWeightedCyclicCounting

section CopiedLogAbsorptionProof446

namespace RootcountCPlan

theorem logAbsorption_proof : LogAbsorption := by
  refine ⟨2704, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hy : 1 ≤ x ^ (1 / 50 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog : Real.log x ≤ 50 * x ^ (1 / 50 : ℝ) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 50)
    convert h using 1
    ring
  calc
    (2 + Real.log x) ^ 2 ≤ (52 * x ^ (1 / 50 : ℝ)) ^ 2 := by
      gcongr
      nlinarith
    _ = 2704 * (x ^ (1 / 50 : ℝ)) ^ 2 := by ring
    _ = 2704 * x ^ (1 / 25 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx0]
      norm_num

end RootcountCPlan

end CopiedLogAbsorptionProof446

section CopiedN72Proof441

-- Complete proof developed.
-- The following sections are kept in the order of the local development.

-- FiberCyclic441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def ruPoints (u S : ℕ) (c0 v0 d0 : ℤ) :
    Fin (ruModPairs u S c0 v0 d0).card → ZMod (u*S) × ZMod (u*S) :=
  fun i => ((ruModPairs u S c0 v0 d0).equivFin.symm i).val

theorem cycExp_ruPoints (hc : CanonicalRu) (u S : ℕ) [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : 1 ≤ S) (c0 v0 d0 h k : ℤ) :
    cycExp (ruPoints u S c0 v0 d0) (h : ZMod (u*S)) (k : ZMod (u*S)) =
      ruExp u S c0 v0 d0 h k := by
  rw [(hc u S hu hS c0 v0 d0).2.2]
  unfold cycExp ruPoints
  rw [← Finset.sum_coe_sort (ruModPairs u S c0 v0 d0)]
  exact Equiv.sum_comp (ruModPairs u S c0 v0 d0).equivFin.symm
    (fun q : ↥(ruModPairs u S c0 v0 d0) =>
      ZMod.stdAddChar ((h : ZMod (u*S))*q.val.1+(k : ZMod (u*S))*q.val.2))

theorem raw_cyclic_discrepancy (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ) *
        (tau3 (u*Nat.gcd u S) : ℝ) * (Nat.gcd u S : ℝ)^(1/4 : ℝ) *
        (2+Real.log ((u*S : ℕ) : ℝ))^2 := by
  obtain ⟨CK, hCK, hfull⟩ := hf
  obtain ⟨CW, hCW, hweighted⟩ := hw
  refine ⟨CW*CK, mul_nonneg hCW.le hCK, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  let K : ℝ := CK * ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)
  have hK : 0 ≤ K := mul_nonneg hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfreq : ∀ h k : ℤ, 0 < max |h| |k| →
      max |h| |k| ≤ ((u*S/2 : ℕ) : ℤ) →
      ‖cycExp (ruPoints u S c0 v0 d0) (h : ZMod (u*S)) (k : ZMod (u*S))‖ ≤
      K * (if k = 0 then ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ)
        else (Nat.gcd k.natAbs (u*Nat.gcd u S) : ℝ)^(1/4 : ℝ)) := by
    intro h k hne _
    rw [cycExp_ruPoints hc u S hu hS1]
    by_cases hk : k = 0
    · subst k
      have hh : h ≠ 0 := by intro hh; subst h; norm_num at hne
      simpa only [K, ite_true] using (hfull u S hu hS c0 v0 d0 hdet).2 h hh
    · simpa only [K, ite_eq_right hk] using (hfull u S hu hS c0 v0 d0 hdet).1 h k hk
  have h := hweighted u S hu hS1 (ruModPairs u S c0 v0 d0).card
    (ruPoints u S c0 v0 d0) K hK hfreq a b L1 L2 hL1 hL2
  simpa only [K, mul_assoc] using h

/-- Kept symbolic: the natural constant is large, but no huge numeral is
 evaluated in the proof. -/
theorem tau_eighth (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, m ≠ 0 → (tau3 m : ℝ) ≤ C * (m : ℝ)^(1/8 : ℝ) := by
  let c : ℕ := ((2*8)^(2*8))^(2^(2*8))
  refine ⟨(c : ℝ)^(1/8 : ℝ), Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  intro m hm
  have hn : tau3 m ^ 8 ≤ c*m := ht 8 (by decide) m hm
  have hr : (tau3 m : ℝ)^8 ≤ (c : ℝ)*(m : ℝ) := by exact_mod_cast hn
  have hroot := Real.rpow_le_rpow (show 0 ≤ (tau3 m : ℝ)^8 by positivity)
    hr (show 0 ≤ (1/8 : ℝ) by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 8 (1/8 : ℝ),
    Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg m)] at hroot
  norm_num only [Nat.cast_ofNat, mul_one, show (8 : ℝ)*(1/8) = 1 by norm_num,
    Real.rpow_one] at hroot
  exact hroot

theorem analytic_envelope (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u S : ℕ, 1 ≤ u → 1 ≤ S →
      ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ) *
        (tau3 (u*Nat.gcd u S) : ℝ) * (Nat.gcd u S : ℝ)^(1/4 : ℝ) *
        (2+Real.log ((u*S : ℕ) : ℝ))^2 ≤
      C * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
  obtain ⟨CT, hCT, htau⟩ := tau_eighth ht
  obtain ⟨CL, hCL, hlog⟩ := hl
  refine ⟨CT*CL, mul_nonneg hCT hCL.le, ?_⟩
  intro u S hu hS
  have hu0 : 0 < u := lt_of_lt_of_le (by decide) hu
  have hS0 : 0 < S := lt_of_lt_of_le (by decide) hS
  have hg0 : 0 < Nat.gcd u S := Nat.gcd_pos_of_pos_left S hu0
  have hm0 : u*Nat.gcd u S ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hu0 hg0)
  have hn0 : 0 < ((u*S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu0 hS0
  have hn1 : 1 ≤ ((u*S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hu hS
  have hmn : ((u*Nat.gcd u S : ℕ) : ℝ) ≤ ((u*S : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left u (Nat.gcd_le_right u hS0)
  have hgr : (Nat.gcd u S : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast Nat.gcd_le_right u hS0
  have ha := Real.rpow_le_rpow (show 0 ≤ ((u*Nat.gcd u S : ℕ) : ℝ) by positivity)
    hmn (show 0 ≤ (13/16 : ℝ) by norm_num)
  have ht' := (htau _ hm0).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn (show 0 ≤ (1/8 : ℝ) by norm_num)) hCT)
  have hg := Real.rpow_le_rpow (Nat.cast_nonneg _) hgr (show 0 ≤ (1/4 : ℝ) by norm_num)
  have hl' := hlog _ hn1
  calc
    _ ≤ ((u*S : ℕ) : ℝ)^(13/16 : ℝ) *
        (CT*((u*S : ℕ) : ℝ)^(1/8 : ℝ)) * (S : ℝ)^(1/4 : ℝ) *
        (CL*((u*S : ℕ) : ℝ)^(1/25 : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul ha ht' (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        hl' (sq_nonneg _) (by positivity)
    _ = (CT*CL) * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg S)]
      have huR : 0 < (u : ℝ) := by exact_mod_cast hu0
      have hSR : 0 < (S : ℝ) := by exact_mod_cast hS0
      have huEq : (u : ℝ)^(391/400 : ℝ) =
          (u : ℝ)^(13/16 : ℝ) * (u : ℝ)^(1/8 : ℝ) * (u : ℝ)^(1/25 : ℝ) := by
        rw [← Real.rpow_add huR, ← Real.rpow_add huR]; norm_num
      have hSEq : (S : ℝ)^(491/400 : ℝ) =
          (S : ℝ)^(13/16 : ℝ) * (S : ℝ)^(1/8 : ℝ) * (S : ℝ)^(1/4 : ℝ) *
          (S : ℝ)^(1/25 : ℝ) := by
        rw [← Real.rpow_add hSR, ← Real.rpow_add hSR, ← Real.rpow_add hSR]; norm_num
      rw [huEq, hSEq]
      ring

theorem cyclic_discrepancy (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
  obtain ⟨CR, hCR, hraw⟩ := raw_cyclic_discrepancy hc hf hw
  obtain ⟨CE, hCE, henv⟩ := analytic_envelope ht hl
  refine ⟨CR*CE, mul_nonneg hCR hCE, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have h := hraw u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have he := mul_le_mul_of_nonneg_left
    (henv u S hu (Nat.one_le_iff_ne_zero.mpr hS.ne_zero)) hCR
  exact h.trans (by simpa only [mul_assoc] using he)

theorem cyclic_discrepancy_relaxed (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * (u : ℝ)^(99/100 : ℝ) * (S : ℝ)^2 := by
  obtain ⟨C, hC, hcyc⟩ := cyclic_discrepancy hc hf hw ht hl
  refine ⟨C, hC, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  apply (hcyc u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2).trans
  have huR : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hSR : 1 ≤ (S : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have hU := Real.rpow_le_rpow_of_exponent_le huR
    (show (391/400 : ℝ) ≤ 99/100 by norm_num)
  have hS' := Real.rpow_le_rpow_of_exponent_le hSR
    (show (491/400 : ℝ) ≤ 2 by norm_num)
  rw [Real.rpow_two] at hS'
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU hC) hS'
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

end RootcountFiber441

-- PeriodCount441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

/-- Number of integers in a consecutive list whose image modulo m is x. -/
noncomputable def coordCount {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).card

/-- Count in a rectangle, allowing either coordinate to cross many periods. -/
noncomputable def gridCount {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ) : ℕ :=
  ∑ i, coordCount a (p i).1 L1 * coordCount b (p i).2 L2

theorem mem_cycInterval {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) :
    x ∈ cycInterval a L ↔ ∃ j : ℕ, j < L ∧ a+(j : ZMod m)=x := by
  classical
  simp [cycInterval]
  constructor
  · rintro ⟨j, hj, he⟩
    refine ⟨j, hj, ?_⟩
    rw [he]
    abel
  · rintro ⟨j, hj, he⟩
    refine ⟨j, hj, ?_⟩
    calc
      (j : ZMod m) = -a+(a+(j : ZMod m)) := by abel
      _ = -a+x := by rw [he]

theorem coordCount_zero {m : ℕ} [NeZero m] (a x : ZMod m) :
    coordCount a x 0 = 0 := by simp [coordCount]

theorem coordCount_add {m : ℕ} [NeZero m] (a x : ZMod m) (L1 L2 : ℕ) :
    coordCount a x (L1+L2) = coordCount a x L1 + coordCount (a+(L1 : ZMod m)) x L2 := by
  classical
  simp only [coordCount, Finset.card_filter, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]

theorem coordCount_short {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) (hL : L ≤ m) :
    coordCount a x L = if x ∈ cycInterval a L then 1 else 0 := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => a+(j : ZMod m)) (Finset.range L) := by
    intro i hi j hj hij
    have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hL
    have hj' : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hL
    have heq : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
    have hval := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hval
  have hcard : (((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).image
      (fun j : ℕ => a+(j : ZMod m))).card = coordCount a x L := by
    exact Finset.card_image_of_injOn (hinj.mono (by intro j hj; exact (Finset.mem_filter.mp hj).1))
  by_cases hx : x ∈ cycInterval a L
  · rw [ite_eq_left hx]
    have himg : ((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).image
        (fun j : ℕ => a+(j : ZMod m)) = {x} := by
      ext y
      constructor
      · intro hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
      · intro hy
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst y
        obtain ⟨j, hj, hjx⟩ := (mem_cycInterval a x L).mp hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjx⟩, hjx⟩
    rw [← hcard, himg, Finset.card_singleton]
  · rw [ite_eq_right hx]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hx ((mem_cycInterval a x L).mpr ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)

theorem coordCount_period {m : ℕ} [NeZero m] (a x : ZMod m) :
    coordCount a x m = 1 := by
  rw [coordCount_short a x m le_rfl, ite_eq_left]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  abel

theorem coordCount_mul {m : ℕ} [NeZero m] (a x : ZMod m) (q : ℕ) :
    coordCount a x (q*m) = q := by
  induction q with
  | zero => simp [coordCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul, coordCount_add, ih]
    simp [coordCount_period]

theorem coordCount_divmod {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) :
    coordCount a x L = L/m + if x ∈ cycInterval a (L%m) then 1 else 0 := by
  have heq : L = (L/m)*m + L%m := by simpa [Nat.mul_comm] using (Nat.div_add_mod L m).symm
  conv_lhs => rw [heq]
  rw [coordCount_add, coordCount_mul]
  simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  rw [coordCount_short a x (L%m) (Nat.mod_lt L (NeZero.pos m)).le]

theorem cycInterval_full {m : ℕ} [NeZero m] (a : ZMod m) :
    cycInterval a m = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  abel

theorem cycCount_eq_sum {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (s t : Finset (ZMod m)) :
    cycCount p s t = ∑ i, (if (p i).1 ∈ s then 1 else 0) *
      (if (p i).2 ∈ t then 1 else 0) := by
  classical
  unfold cycCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp_all

theorem gridCount_short {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ)
    (h1 : L1 ≤ m) (h2 : L2 ≤ m) :
    gridCount p a b L1 L2 = cycCount p (cycInterval a L1) (cycInterval b L2) := by
  classical
  simp only [gridCount, coordCount_short _ _ _ h1, coordCount_short _ _ _ h2,
    cycCount_eq_sum]

theorem gridCount_decompose {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ) :
    gridCount p a b L1 L2 = (L1/m)*(L2/m)*M +
      (L1/m)*cycCount p (cycInterval a m) (cycInterval b (L2%m)) +
      (L2/m)*cycCount p (cycInterval a (L1%m)) (cycInterval b m) +
      cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)) := by
  classical
  simp only [gridCount, coordCount_divmod, cycCount_eq_sum, cycInterval_full,
    Finset.mem_univ, ite_true, one_mul, mul_one]
  simp only [Nat.add_mul, Nat.mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

example : coordCount (0 : ZMod 2) 0 5 = 3 := by rw [coordCount_divmod]; norm_num [cycInterval]
example : coordCount (0 : ZMod 2) 1 5 = 2 := by rw [coordCount_divmod]; norm_num [cycInterval]

end RootcountFiber441

-- GridDiscrepancy441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem length_divmod_real (m L : ℕ) (hm : 0 < m) :
    (L : ℝ)/(m : ℝ) = ((L/m : ℕ) : ℝ) + ((L%m : ℕ) : ℝ)/(m : ℝ) := by
  have h : (L : ℝ) = (m : ℝ)*((L/m : ℕ) : ℝ) + ((L%m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod L m).symm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  apply (div_eq_iff hmR).mpr
  rw [h]
  field_simp

theorem grid_discrepancy {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (E : ℝ)
    (hE : ∀ a b : ZMod m, ∀ L1 L2 : ℕ, L1 ≤ m → L2 ≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤ E)
    (a b : ZMod m) (L1 L2 : ℕ) :
    |(gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤
      (((L1/m : ℕ) : ℝ)+((L2/m : ℕ) : ℝ)+1)*E := by
  have hr1 : L1%m ≤ m := (Nat.mod_lt L1 (NeZero.pos m)).le
  have hr2 : L2%m ≤ m := (Nat.mod_lt L2 (NeZero.pos m)).le
  let D1 : ℝ := (cycCount p (cycInterval a m) (cycInterval b (L2%m)) : ℝ) -
    (M : ℝ)*((m : ℝ)/m)*(((L2%m : ℕ) : ℝ)/m)
  let D2 : ℝ := (cycCount p (cycInterval a (L1%m)) (cycInterval b m) : ℝ) -
    (M : ℝ)*(((L1%m : ℕ) : ℝ)/m)*((m : ℝ)/m)
  let D3 : ℝ := (cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)) : ℝ) -
    (M : ℝ)*(((L1%m : ℕ) : ℝ)/m)*(((L2%m : ℕ) : ℝ)/m)
  have h1 : |D1| ≤ E := hE a b m (L2%m) le_rfl hr2
  have h2 : |D2| ≤ E := hE a b (L1%m) m hr1 le_rfl
  have h3 : |D3| ≤ E := hE a b (L1%m) (L2%m) hr1 hr2
  have heq : (gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m) =
      ((L1/m : ℕ) : ℝ)*D1 + ((L2/m : ℕ) : ℝ)*D2 + D3 := by
    rw [gridCount_decompose]
    push_cast
    rw [length_divmod_real m L1 (NeZero.pos m), length_divmod_real m L2 (NeZero.pos m)]
    dsimp [D1, D2, D3]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    rw [div_self hmR]
    ring
  rw [heq]
  calc
    _ ≤ |((L1/m : ℕ) : ℝ)*D1| + |((L2/m : ℕ) : ℝ)*D2| + |D3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = ((L1/m : ℕ) : ℝ)*|D1| + ((L2/m : ℕ) : ℝ)*|D2| + |D3| := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((L1/m : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((L2/m : ℕ) : ℝ) from Nat.cast_nonneg _)]
    _ ≤ ((L1/m : ℕ) : ℝ)*E + ((L2/m : ℕ) : ℝ)*E + E := by
      gcongr
    _ = _ := by ring

end RootcountFiber441

-- IntegerBox441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def enumResidues {m : ℕ} (R : Finset (ZMod m × ZMod m)) :
    Fin R.card → ZMod m × ZMod m := fun i => (R.equivFin.symm i).val

theorem enum_sum_indicator {m : ℕ} (R : Finset (ZMod m × ZMod m))
    (q : ZMod m × ZMod m) :
    (∑ i : Fin R.card, if enumResidues R i = q then 1 else 0) =
      if q ∈ R then 1 else 0 := by
  classical
  calc
    _ = ∑ r : ↥R, if r.val = q then 1 else 0 :=
      Equiv.sum_comp R.equivFin.symm (fun r : ↥R => if r.val=q then (1 : ℕ) else 0)
    _ = ∑ r ∈ R, if r = q then 1 else 0 := Finset.sum_coe_sort R (fun r => if r=q then (1 : ℕ) else 0)
    _ = _ := by simp

theorem gridCount_enum {m : ℕ} [NeZero m]
    (R : Finset (ZMod m × ZMod m)) (a b : ZMod m) (L1 L2 : ℕ) :
    gridCount (enumResidues R) a b L1 L2 =
      (((Finset.range L1) ×ˢ (Finset.range L2)).filter
        (fun jk : ℕ × ℕ => (a+(jk.1 : ZMod m),b+(jk.2 : ZMod m)) ∈ R)).card := by
  classical
  simp only [gridCount, coordCount, Finset.card_filter, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_product]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← enum_sum_indicator R (a+(j : ZMod m),b+(k : ZMod m))]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h1 : a+(j : ZMod m)=(enumResidues R i).1
  · by_cases h2 : b+(k : ZMod m)=(enumResidues R i).2
    · have he : enumResidues R i = (a+(j : ZMod m),b+(k : ZMod m)) := Prod.ext h1.symm h2.symm
      simp only [ite_eq_left h1,ite_eq_left h2,ite_eq_left he,one_mul]
    · have he : enumResidues R i ≠ (a+(j : ZMod m),b+(k : ZMod m)) :=
        fun h => h2 (congrArg Prod.snd h).symm
      simp only [ite_eq_left h1,ite_eq_right h2,ite_eq_right he,mul_zero]
  · have he : enumResidues R i ≠ (a+(j : ZMod m),b+(k : ZMod m)) :=
      fun h => h1 (congrArg Prod.fst h).symm
    simp only [ite_eq_right h1,ite_eq_right he,zero_mul]

noncomputable def integerBox (x y : ℤ) (L1 L2 : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range L1) ×ˢ (Finset.range L2)).image
    (fun jk : ℕ × ℕ => (x+(jk.1 : ℤ), y+(jk.2 : ℤ)))

theorem mem_integerBox (x y : ℤ) (L1 L2 : ℕ) (q : ℤ × ℤ) :
    q ∈ integerBox x y L1 L2 ↔
      x ≤ q.1 ∧ q.1 < x+(L1 : ℤ) ∧ y ≤ q.2 ∧ q.2 < y+(L2 : ℤ) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,k⟩, hjk, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_range] at hjk
    dsimp
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    apply Finset.mem_image.mpr
    refine ⟨((q.1-x).toNat,(q.2-y).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · apply Prod.ext <;> dsimp <;> omega

noncomputable def residueBox {m : ℕ} (R : Finset (ZMod m × ZMod m))
    (x y : ℤ) (L1 L2 : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (integerBox x y L1 L2).filter (fun q => ((q.1 : ZMod m),(q.2 : ZMod m)) ∈ R)

theorem residueBox_card {m : ℕ} [NeZero m]
    (R : Finset (ZMod m × ZMod m)) (x y : ℤ) (L1 L2 : ℕ) :
    (residueBox R x y L1 L2).card =
      gridCount (enumResidues R) (x : ZMod m) (y : ZMod m) L1 L2 := by
  classical
  rw [gridCount_enum]
  symm
  apply Finset.card_nbij (fun jk : ℕ × ℕ => (x+(jk.1 : ℤ),y+(jk.2 : ℤ)))
  · intro jk hjk
    obtain ⟨hrange,hR⟩ := Finset.mem_filter.mp hjk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨jk,hrange,rfl⟩, ?_⟩
    simpa only [Int.cast_add, Int.cast_natCast] using hR
  · intro jk1 h1 jk2 h2 he
    apply Prod.ext
    · have h := congrArg Prod.fst he
      dsimp at h
      exact_mod_cast add_left_cancel h
    · have h := congrArg Prod.snd he
      dsimp at h
      exact_mod_cast add_left_cancel h
  · intro q hq
    obtain ⟨hbox,hR⟩ := Finset.mem_filter.mp hq
    obtain ⟨jk,hjk,rfl⟩ := Finset.mem_image.mp hbox
    refine ⟨jk, Finset.mem_filter.mpr ⟨hjk, ?_⟩, rfl⟩
    simpa only [Int.cast_add, Int.cast_natCast] using hR

end RootcountFiber441

-- FiberResidues441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem mem_ruModPairs_iff (hb : RuBridge) (u S : ℕ) [NeZero (u*S)]
    (c0 v0 d0 c v : ℤ) :
    ((c : ZMod (u*S)),(v : ZMod (u*S))) ∈ ruModPairs u S c0 v0 d0 ↔
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
        Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1) := by
  classical
  have hdiv : (S : ℤ) ∣ ((u*S : ℕ) : ℤ) := by
    refine ⟨(u : ℤ), ?_⟩
    push_cast
    ring
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    have hR : q ∈ Rootcount.Ru u S c0 v0 d0 := by
      rw [← hb u S c0 v0 d0]
      exact hq
    have hc : Int.ModEq (u*S) c q.1 :=
      (ZMod.intCast_eq_intCast_iff c q.1 (u*S)).mp (congrArg Prod.fst he).symm
    have hv : Int.ModEq (u*S) v q.2 :=
      (ZMod.intCast_eq_intCast_iff v q.2 (u*S)).mp (congrArg Prod.snd he).symm
    exact ⟨(Int.ModEq.of_dvd hdiv hc).trans hR.2.2.2.2.1,
      (Int.ModEq.of_dvd hdiv hv).trans hR.2.2.2.2.2.1,
      (hc.mul hv).trans hR.2.2.2.2.2.2⟩
  · rintro ⟨hc,hv,hcv⟩
    let m : ℤ := ((u*S : ℕ) : ℤ)
    have hm : 0 < m := by
      dsimp [m]
      exact_mod_cast NeZero.pos (u*S)
    have hcm : Int.ModEq m (c%m) c := Int.mod_modEq c m
    have hvm : Int.ModEq m (v%m) v := Int.mod_modEq v m
    have hR : (c%m,v%m) ∈ Rootcount.Ru u S c0 v0 d0 :=
      ⟨Int.emod_nonneg c (ne_of_gt hm), Int.emod_lt_of_pos c hm,
       Int.emod_nonneg v (ne_of_gt hm), Int.emod_lt_of_pos v hm,
       (Int.ModEq.of_dvd hdiv hcm).trans hc,
       (Int.ModEq.of_dvd hdiv hvm).trans hv,
       (hcm.mul hvm).trans hcv⟩
    apply Finset.mem_image.mpr
    refine ⟨(c%m,v%m), ?_, ?_⟩
    · rw [← hb u S c0 v0 d0] at hR
      exact hR
    · apply Prod.ext
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm

noncomputable def cLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 0 1).val
noncomputable def vLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 1 0).val
noncomputable def dLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 1 1).val

theorem lifted_compatibility {S : ℕ} [NeZero S] (u : ℕ) (g0 : SL S)
    (hu : (u : ZMod S)=g0 0 0) :
    Int.ModEq S ((u : ℤ)*dLift g0-cLift g0*vLift g0) 1 := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simp only [cLift,vLift,dLift,Int.cast_natCast,ZMod.natCast_zmod_val,hu]
  simpa only [Matrix.det_fin_two] using g0.det_coe

/-- Exact pair description; completion is still kept as a separate integer. -/
theorem fiber_iff_residue (hb : RuBridge) (hn : Rootcount.Na)
    (B : ℝ) (u S : ℕ) [NeZero S] [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : Squarefree S) (g0 : SL S) (hres : (u : ZMod S)=g0 0 0)
    (I2 I3 : Set ℝ) (c v d : ℤ) :
    (c,v,d) ∈ fiber B u S g0 I2 I3 ↔
      0 ≤ c ∧ c < (u : ℤ) ∧ 1 ≤ v ∧ (v : ℝ)/B ∈ I2 ∧ (c : ℝ)/(u : ℝ) ∈ I3 ∧
      ((c : ZMod (u*S)),(v : ZMod (u*S))) ∈
        ruModPairs u S (cLift g0) (vLift g0) (dLift g0) ∧
      d = (1+c*v)/(u : ℤ) := by
  classical
  rw [mem_ruModPairs_iff hb]
  have hc : (c : ZMod S)=g0 0 1 ↔ Int.ModEq S c (cLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [cLift]
  have hv : (v : ZMod S)=g0 1 0 ↔ Int.ModEq S v (vLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [vLift]
  have hd : (d : ZMod S)=g0 1 1 ↔ Int.ModEq S d (dLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [dLift]
  have heq := hn.2 u S hu hS (cLift g0) (vLift g0) (dLift g0) c v
  constructor
  · intro h
    simp only [fiber, RootSet, Set.mem_setOf_eq, Int.cast_natCast] at h
    have hud : (u : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)
    have hdval : d = (1+c*v)/(u : ℤ) := by
      have hmul : 1+c*v=(u : ℤ)*d := by linarith [h.2.2.2.2.1]
      rw [hmul, Int.mul_ediv_cancel_left _ hud]
    have hcomplete : (u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c (cLift g0) ∧ Int.ModEq S v (vLift g0) ∧
      Int.ModEq S ((1+c*v)/(u : ℤ)) (dLift g0) := by
      rw [← hdval]
      exact ⟨h.2.2.2.2.1, hc.mp h.2.2.2.2.2.2.2.2.2.1,
        hv.mp h.2.2.2.2.2.2.2.2.2.2.1, hd.mp h.2.2.2.2.2.2.2.2.2.2.2⟩
    exact ⟨h.2.2.1,h.2.2.2.1,h.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
      heq.mpr hcomplete,hdval⟩
  · rintro ⟨hc0,hcu,hv1,hI2,hI3,hcong,rfl⟩
    have hdall := heq.mp hcong
    simp only [fiber, RootSet, Set.mem_setOf_eq, Int.cast_natCast]
    exact ⟨by exact_mod_cast hu,hv1,hc0,hcu,hdall.1,Set.mem_univ _,hI2,hI3,hres,
      hc.mpr hdall.2.1,hv.mpr hdall.2.2.1,(by simpa [dLift] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hdall.2.2.2)⟩

end RootcountFiber441

-- IntervalEndpoints441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def closedLo (a : ℝ) : ℤ := ⌈a⌉
noncomputable def closedLen (a b : ℝ) : ℕ := (⌊b⌋+1-⌈a⌉).toNat
noncomputable def openLo (a : ℝ) : ℤ := ⌊a⌋+1
noncomputable def openLen (a b : ℝ) : ℕ := (⌈b⌉-(⌊a⌋+1)).toNat

theorem length_estimate (l h : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (hl : t-1 ≤ (h : ℝ)-(l : ℝ)) (hh : (h : ℝ)-(l : ℝ) ≤ t+1) :
    |(((h-l).toNat : ℕ) : ℝ)-t| ≤ 1 := by
  by_cases hdelta : 0 ≤ h-l
  · have hcast : (((h-l).toNat : ℕ) : ℝ) = (h : ℝ)-(l : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdelta
    rw [hcast, abs_le]
    constructor <;> linarith
  · have hz : (h-l).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_lt (lt_of_not_ge hdelta))
    have hneg : (h : ℝ)-(l : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hdelta
    rw [hz, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith

theorem closedLen_estimate (a b : ℝ) (hab : a ≤ b) :
    |(closedLen a b : ℝ)-(b-a)| ≤ 1 := by
  apply length_estimate ⌈a⌉ (⌊b⌋+1) (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · push_cast
    linarith [Int.floor_le b, Int.le_ceil a]

theorem openLen_estimate (a b : ℝ) (hab : a ≤ b) :
    |(openLen a b : ℝ)-(b-a)| ≤ 1 := by
  apply length_estimate (⌊a⌋+1) ⌈b⌉ (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.floor_le a, Int.le_ceil b]
  · push_cast
    linarith [Int.lt_floor_add_one a, Int.ceil_lt_add_one b]

theorem mem_integerBox_endpoints (x h y k : ℤ) (q : ℤ × ℤ) :
    q ∈ integerBox x y (h-x).toNat (k-y).toNat ↔
      x ≤ q.1 ∧ q.1 < h ∧ y ≤ q.2 ∧ q.2 < k := by
  rw [mem_integerBox]
  omega

theorem mem_closedBox (a b c d : ℝ) (q : ℤ × ℤ) :
    q ∈ integerBox (closedLo a) (closedLo c) (closedLen a b) (closedLen c d) ↔
      a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b ∧ c ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ d := by
  unfold closedLo closedLen
  rw [mem_integerBox_endpoints]
  have h1 : ⌈a⌉ ≤ q.1 ↔ a ≤ (q.1 : ℝ) := Int.ceil_le
  have h2 : q.1 < ⌊b⌋+1 ↔ (q.1 : ℝ) ≤ b := by
    have hi : q.1 < ⌊b⌋+1 ↔ q.1 ≤ ⌊b⌋ := by omega
    exact hi.trans Int.le_floor
  have h3 : ⌈c⌉ ≤ q.2 ↔ c ≤ (q.2 : ℝ) := Int.ceil_le
  have h4 : q.2 < ⌊d⌋+1 ↔ (q.2 : ℝ) ≤ d := by
    have hi : q.2 < ⌊d⌋+1 ↔ q.2 ≤ ⌊d⌋ := by omega
    exact hi.trans Int.le_floor
  rw [h1,h2,h3,h4]

theorem mem_openBox (a b c d : ℝ) (q : ℤ × ℤ) :
    q ∈ integerBox (openLo a) (openLo c) (openLen a b) (openLen c d) ↔
      a < (q.1 : ℝ) ∧ (q.1 : ℝ) < b ∧ c < (q.2 : ℝ) ∧ (q.2 : ℝ) < d := by
  unfold openLo openLen
  rw [mem_integerBox_endpoints]
  have h1 : ⌊a⌋+1 ≤ q.1 ↔ a < (q.1 : ℝ) := by
    have hi : ⌊a⌋+1 ≤ q.1 ↔ ⌊a⌋ < q.1 := by omega
    exact hi.trans Int.floor_lt
  have h2 : q.1 < ⌈b⌉ ↔ (q.1 : ℝ) < b := Int.lt_ceil
  have h3 : ⌊c⌋+1 ≤ q.2 ↔ c < (q.2 : ℝ) := by
    have hi : ⌊c⌋+1 ≤ q.2 ↔ ⌊c⌋ < q.2 := by omega
    exact hi.trans Int.floor_lt
  have h4 : q.2 < ⌈d⌉ ↔ (q.2 : ℝ) < d := Int.lt_ceil
  rw [h1,h2,h3,h4]

end RootcountFiber441

-- FiberSandwich441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

def pairFiber (B : ℝ) (u S : ℕ) [NeZero S] (g0 : SL S) (I2 I3 : Set ℝ) : Set (ℤ × ℤ) :=
  {q | 0 ≤ q.1 ∧ q.1 < (u : ℤ) ∧ 1 ≤ q.2 ∧ (q.2 : ℝ)/B ∈ I2 ∧
    (q.1 : ℝ)/(u : ℝ) ∈ I3 ∧ ((q.1 : ZMod (u*S)),(q.2 : ZMod (u*S))) ∈
      ruModPairs u S (cLift g0) (vLift g0) (dLift g0)}

noncomputable def fiberPairEquiv (hb : RuBridge) (hn : Rootcount.Na)
    (B : ℝ) (u S : ℕ) [NeZero S] [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : Squarefree S) (g0 : SL S) (hres : (u : ZMod S)=g0 0 0)
    (I2 I3 : Set ℝ) : fiber B u S g0 I2 I3 ≃ pairFiber B u S g0 I2 I3 where
  toFun q := ⟨(q.val.1,q.val.2.1), by
    have h := (fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 q.val.1 q.val.2.1 q.val.2.2).mp q.property
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩⟩
  invFun q := by
    refine ⟨(q.val.1,q.val.2,(1+q.val.1*q.val.2)/(u : ℤ)), ?_⟩
    apply (fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mpr
    exact ⟨q.property.1,q.property.2.1,q.property.2.2.1,q.property.2.2.2.1,
      q.property.2.2.2.2.1,q.property.2.2.2.2.2,rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    exact ((fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mp q.property).2.2.2.2.2.2.symm
  right_inv q := by apply Subtype.ext; rfl

theorem pairFiber_sandwich
    (B : ℝ) (hB : 2 ≤ B) (u S : ℕ) [NeZero S] (hu : 1 ≤ u) (g0 : SL S)
    (a2 b2 a3 b3 : ℝ) (ha2 : 1 ≤ a2) (hb2 : b2 ≤ 16)
    (ha3 : 0 ≤ a3) (hb3 : b3 ≤ 1) (I2 I3 : Set ℝ)
    (hI2 : Between a2 b2 I2) (hI3 : Between a3 b3 I3) :
    let R := ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
    (residueBox R (openLo ((u : ℝ)*a3)) (openLo (B*a2))
      (openLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (openLen (B*a2) (B*b2)) : Set (ℤ × ℤ)) ⊆
      pairFiber B u S g0 I2 I3 ∧
    pairFiber B u S g0 I2 I3 ⊆
      (residueBox R (closedLo ((u : ℝ)*a3)) (closedLo (B*a2))
        (closedLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (closedLen (B*a2) (B*b2)) : Set (ℤ × ℤ)) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hu
  have hBR : 0 < B := by linarith
  constructor
  · intro q hq
    obtain ⟨hbox,hR⟩ := Finset.mem_filter.mp hq
    obtain ⟨hc1,hc2,hv1,hv2⟩ := (mem_openBox _ _ _ _ q).mp hbox
    have hI3' : (q.1 : ℝ)/(u : ℝ) ∈ Set.Ioo a3 b3 :=
      ⟨(lt_div_iff₀ huR).mpr (by nlinarith), (div_lt_iff₀ huR).mpr (by nlinarith)⟩
    have hI2' : (q.2 : ℝ)/B ∈ Set.Ioo a2 b2 :=
      ⟨(lt_div_iff₀ hBR).mpr (by nlinarith), (div_lt_iff₀ hBR).mpr (by nlinarith)⟩
    have hc0 : 0 ≤ q.1 := by
      have : 0 ≤ (q.1 : ℝ) := by nlinarith
      exact_mod_cast this
    have hcu : q.1 < (u : ℤ) := by
      have : (q.1 : ℝ) < (u : ℝ) := by nlinarith
      exact_mod_cast this
    have hv0 : 1 ≤ q.2 := by
      have : (1 : ℝ) ≤ (q.2 : ℝ) := by nlinarith
      exact_mod_cast this
    exact ⟨hc0,hcu,hv0,hI2.1 hI2',hI3.1 hI3',hR⟩
  · intro q hq
    obtain ⟨hc0,hcu,hv1,h2,h3,hR⟩ := hq
    have hc := hI3.2 h3
    have hv := hI2.2 h2
    apply Finset.mem_filter.mpr
    refine ⟨(mem_closedBox _ _ _ _ q).mpr ?_,hR⟩
    refine ⟨?_,?_,?_,?_⟩
    · have h := (le_div_iff₀ huR).mp hc.1
      nlinarith
    · have h := (div_le_iff₀ huR).mp hc.2
      nlinarith
    · have h := (le_div_iff₀ hBR).mp hv.1
      nlinarith
    · have h := (div_le_iff₀ hBR).mp hv.2
      nlinarith

theorem natCard_sandwich {α : Type*} (L U : Finset α) (F : Set α)
    (hl : (L : Set α) ⊆ F) (hu : F ⊆ (U : Set α)) :
    F.Finite ∧ L.card ≤ Nat.card F ∧ Nat.card F ≤ U.card := by
  have hF : F.Finite := U.finite_toSet.subset hu
  refine ⟨hF, ?_, ?_⟩
  · simpa using Nat.card_mono hF hl
  · simpa using Nat.card_mono U.finite_toSet hu

theorem primeWeight_le_one (u S : ℕ) : Rootcount.primeWeight u S ≤ 1 := by
  classical
  unfold Rootcount.primeWeight
  apply Finset.prod_le_one₀
  · intro p hp
    have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpR)
  · intro p hp
    exact sub_le_self _ (by positivity)

end RootcountFiber441

-- NumericAbsorption441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem grid_discrepancy_real {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ a b : ZMod m, ∀ L1 L2 : ℕ, L1 ≤ m → L2 ≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤ E)
    (a b : ZMod m) (L1 L2 : ℕ) :
    |(gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤
      ((L1 : ℝ)/m+(L2 : ℝ)/m+1)*E := by
  apply (grid_discrepancy p E hE a b L1 L2).trans
  apply mul_le_mul_of_nonneg_right _ hE0
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have h1 : ((L1/m : ℕ) : ℝ) ≤ (L1 : ℝ)/m := by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L1 m
  have h2 : ((L2/m : ℕ) : ℝ) ≤ (L2 : ℝ)/m := by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L2 m
  linarith

theorem absorb_rectangle (B u S C M N x y l1 l2 : ℝ)
    (hB : 2 ≤ B) (hu : 1 ≤ u) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hMu : M ≤ u)
    (hx0 : 0 ≤ x) (hxu : x ≤ u) (hy0 : 0 ≤ y) (hyB : y ≤ 15*B)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hL1 : |l1-x| ≤ 1) (hL2 : |l2-y| ≤ 1)
    (hN : |N-M*(l1/(u*S))*(l2/(u*S))| ≤
      (l1/(u*S)+l2/(u*S)+1)*(C*u^(99/100 : ℝ)*S^2)) :
    |N-M*(x/(u*S))*(y/(u*S))| ≤
      (16*(C+1))*(B/u+1)*u^(99/100 : ℝ)*S^2 := by
  have hu0 : 0 < u := by linarith
  have hS0 : 0 < S := by linarith
  have hm0 : 0 < u*S := mul_pos hu0 hS0
  have hmu : u ≤ u*S := by nlinarith
  have hBT : 0 ≤ B/u := by positivity
  have hl1u : l1 ≤ u+1 := by linarith [(abs_le.mp hL1).2]
  have hl2B : l2 ≤ 15*B+1 := by linarith [(abs_le.mp hL2).2]
  have hq1 : l1/(u*S) ≤ 2 := (div_le_iff₀ hm0).mpr (by nlinarith)
  have hq2 : l2/(u*S) ≤ 15*B/u+1 := by
    apply (div_le_iff₀ hm0).mpr
    have ht0 : 0 ≤ 15*B/u+1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hmu ht0
    have heq : (15*B/u+1)*u = 15*B+u := by field_simp <;> ring
    rw [heq] at hm
    linarith
  have hperiod : l1/(u*S)+l2/(u*S)+1 ≤ 16*(B/u+1) := by
    have heq : 15*B/u = 15*(B/u) := by ring
    rw [heq] at hq2
    linarith
  have hcoeff0 : 0 ≤ M/(u*S)^2 := by positivity
  have hcoeff : M/(u*S)^2 ≤ 1/u := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hm0) hu0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hMu) hu0.le,
      mul_nonneg (sub_nonneg.mpr hmu) (by positivity : (0 : ℝ) ≤ u*S+u)]
  have hprod : |l1*l2-x*y| ≤ u+15*B+1 := by
    calc
      _ = |l1*(l2-y)+y*(l1-x)| := by congr 1; ring
      _ ≤ |l1*(l2-y)|+|y*(l1-x)| := abs_add_le _ _
      _ = l1*|l2-y|+y*|l1-x| := by
        simp only [abs_mul, abs_of_nonneg hl1, abs_of_nonneg hy0]
      _ ≤ l1*1+y*1 := add_le_add
        (mul_le_mul_of_nonneg_left hL2 hl1) (mul_le_mul_of_nonneg_left hL1 hy0)
      _ ≤ u+15*B+1 := by linarith
  have hboundary : |M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))| ≤
      16*(B/u+1) := by
    have heq : M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)) =
        (M/(u*S)^2)*(l1*l2-x*y) := by ring
    rw [heq,abs_mul,abs_of_nonneg hcoeff0]
    calc
      _ ≤ (1/u)*(u+15*B+1) := mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)
      _ = (u+15*B+1)/u := by ring
      _ ≤ (16*B+16*u)/u := (div_le_div_iff_of_pos_right hu0).mpr (by linarith)
      _ = 16*(B/u+1) := by field_simp <;> ring
  have hD : 1 ≤ u^(99/100 : ℝ)*S^2 := by
    have hr := Real.rpow_le_rpow_of_exponent_le hu (show (0 : ℝ) ≤ 99/100 by norm_num)
    rw [Real.rpow_zero] at hr
    have hS2 : 1 ≤ S^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hS2)]
  calc
    _ = |(N-M*(l1/(u*S))*(l2/(u*S)))+
        (M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)))| := by congr 1; ring
    _ ≤ |N-M*(l1/(u*S))*(l2/(u*S))|+
        |M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))| := abs_add_le _ _
    _ ≤ (16*(B/u+1))*(C*u^(99/100 : ℝ)*S^2)+16*(B/u+1) :=
      add_le_add (hN.trans (mul_le_mul_of_nonneg_right hperiod (by positivity))) hboundary
    _ ≤ (16*(B/u+1))*(C*u^(99/100 : ℝ)*S^2)+16*(B/u+1)*(u^(99/100 : ℝ)*S^2) :=
      add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hD
          (show 0 ≤ 16*(B/u+1) by positivity))
    _ = _ := by ring

end RootcountFiber441

-- DirectFiberProof441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem directFiberFromCounting : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate) := by
  intro hb hc hn ht hf hw hl
  obtain ⟨C,hC,hcyc⟩ := cyclic_discrepancy_relaxed hc hf hw ht hl
  refine ⟨16*(C+1),by positivity,?_⟩
  intro B hB u S hu hS g0 hres a2 b2 a3 b3 ha2 hab2 hb2 ha3 hab3 hb3 I2 I3 hI2 hI3 hI3unit
  letI : NeZero S := ⟨hS.ne_zero⟩
  letI : NeZero (u*S) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)) hS.ne_zero⟩
  have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have huR : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hSR : 1 ≤ (S : ℝ) := by exact_mod_cast hS1
  have hu0 : 0 < (u : ℝ) := by linarith
  have hS0 : 0 < (S : ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  let R := ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
  let P := pairFiber B u S g0 I2 I3
  let x : ℝ := (u : ℝ)*(b3-a3)
  let y : ℝ := B*(b2-a2)
  let E : ℝ := C*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2
  let T : ℝ := B*(b2-a2)*(b3-a3)/(S : ℝ)^2*Rootcount.primeWeight u S
  let Z : ℝ := (16*(C+1))*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2
  have hdet := lifted_compatibility u g0 hres
  have hcard : (R.card : ℝ) = (u : ℝ)*Rootcount.primeWeight u S := by
    change ((ruModPairs u S (cLift g0) (vLift g0) (dLift g0)).card : ℝ) = _
    rw [(hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).2.1,
      (hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).1]
    exact (hn.1 u S hu hS (u : ℤ) (cLift g0) (vLift g0) (dLift g0)
      (Int.ModEq.refl _) hdet).2
  have hMu : (R.card : ℝ) ≤ (u : ℝ) := by
    rw [hcard]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (primeWeight_le_one u S) hu0.le
  have htarget : (R.card : ℝ)*(x/((u : ℝ)*(S : ℝ)))*(y/((u : ℝ)*(S : ℝ))) = T := by
    rw [hcard]
    dsimp [x,y,T]
    field_simp
    <;> ring
  have hx0 : 0 ≤ x := mul_nonneg hu0.le (sub_nonneg.mpr hab3)
  have hxu : x ≤ (u : ℝ) := by dsimp [x]; nlinarith
  have hy0 : 0 ≤ y := mul_nonneg hB0.le (sub_nonneg.mpr hab2)
  have hyB : y ≤ 15*B := by dsimp [y]; nlinarith
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hshort : ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
      |(cycCount (enumResidues R) (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (R.card : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤ E := by
    intro a b L1 L2 hL1 hL2
    exact hcyc u S hu hS (cLift g0) (vLift g0) (dLift g0) hdet a b L1 L2 hL1 hL2
  have hrect : ∀ (z w : ℤ) (L1 L2 : ℕ), |(L1 : ℝ)-x| ≤ 1 → |(L2 : ℝ)-y| ≤ 1 →
      |((residueBox R z w L1 L2).card : ℝ)-T| ≤ Z := by
    intro z w L1 L2 hL1 hL2
    have hgrid := grid_discrepancy_real (enumResidues R) E hE0 hshort
      (z : ZMod (u*S)) (w : ZMod (u*S)) L1 L2
    have hgrid' : |((residueBox R z w L1 L2).card : ℝ) -
        (R.card : ℝ)*((L1 : ℝ)/((u : ℝ)*(S : ℝ)))*((L2 : ℝ)/((u : ℝ)*(S : ℝ)))| ≤
        ((L1 : ℝ)/((u : ℝ)*(S : ℝ))+(L2 : ℝ)/((u : ℝ)*(S : ℝ))+1)*
          (C*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) := by
      rw [residueBox_card]
      simpa only [Nat.cast_mul, E] using hgrid
    have h := absorb_rectangle B (u : ℝ) (S : ℝ) C (R.card : ℝ)
      ((residueBox R z w L1 L2).card : ℝ) x y (L1 : ℝ) (L2 : ℝ)
      hB huR hSR hC (Nat.cast_nonneg _) hMu hx0 hxu hy0 hyB
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL1 hL2 hgrid'
    rw [htarget] at h
    exact h
  let L := residueBox R (openLo ((u : ℝ)*a3)) (openLo (B*a2))
    (openLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (openLen (B*a2) (B*b2))
  let U := residueBox R (closedLo ((u : ℝ)*a3)) (closedLo (B*a2))
    (closedLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (closedLen (B*a2) (B*b2))
  have hUL := pairFiber_sandwich B hB u S hu g0 a2 b2 a3 b3 ha2 hb2 ha3 hb3 I2 I3 hI2 hI3
  obtain ⟨hP,hPL,hPU⟩ := natCard_sandwich L U P hUL.1 hUL.2
  have hscale3 : (u : ℝ)*a3 ≤ (u : ℝ)*b3 := mul_le_mul_of_nonneg_left hab3 hu0.le
  have hscale2 : B*a2 ≤ B*b2 := mul_le_mul_of_nonneg_left hab2 hB0.le
  have hLo : |(L.card : ℝ)-T| ≤ Z := by
    apply hrect
    · simpa only [x,mul_sub] using openLen_estimate ((u : ℝ)*a3) ((u : ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using openLen_estimate (B*a2) (B*b2) hscale2
  have hHi : |(U.card : ℝ)-T| ≤ Z := by
    apply hrect
    · simpa only [x,mul_sub] using closedLen_estimate ((u : ℝ)*a3) ((u : ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using closedLen_estimate (B*a2) (B*b2) hscale2
  let e := fiberPairEquiv hb hn B u S hu hS g0 hres I2 I3
  have hfin : (fiber B u S g0 I2 I3).Finite := by
    letI := hP.fintype
    letI : Fintype (fiber B u S g0 I2 I3) := Fintype.ofEquiv P e.symm
    exact Set.toFinite _
  refine ⟨hfin,?_⟩
  have hnat : Nat.card (fiber B u S g0 I2 I3) = Nat.card P := Nat.card_congr e
  change |(Nat.card (fiber B u S g0 I2 I3) : ℝ)-T| ≤ Z
  rw [hnat]
  have hPLR : (L.card : ℝ) ≤ (Nat.card P : ℝ) := by exact_mod_cast hPL
  have hPUR : (Nat.card P : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hPU
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hLo).1]
  · linarith [(abs_le.mp hHi).2]

end RootcountFiber441

end CopiedN72Proof441

section CopiedRCAssembleFiberEstimate
namespace RootcountCAssembly
open RootcountCPlan
theorem fiber_of (h1 : RuBridge) (h2 : CanonicalRu) (h3 : Rootcount.Na)
    (h4 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (h5 : FullRuBounds) (h6 : WeightedCyclicCounting)
    (h7 : LogAbsorption) (h8 : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate)) : FiberEstimate :=
  h8 h1 h2 h3 h4 h5 h6 h7
end RootcountCAssembly

end CopiedRCAssembleFiberEstimate

section CopiedSumFiberErrorsProof454

/-! unit : proof of n74 `(∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2)`.
For u ∈ T we have 2 ≤ A ≤ u ≤ 16A ≤ 16B, so u > 0 and
 (B/u + 1) * u^(99/100) = (B + u) * (u^(99/100) / u) ≤ 17B * (A^(99/100) / A),
because u^(99/100) * A ≤ A^(99/100) * u (write u = (u/A)*A and use (u/A)^(99/100) ≤ u/A
for u/A ≥ 1). T ⊆ Icc ⌈A⌉₊ ⌊16A⌋₊ gives #T ≤ 15A + 1. Hence the sum is at most
 (15A + 1) * 17 * C*B*A^(99/100)*S^2 / A = 17*(15 + 1/A) * C*B*A^(99/100)*S^2,
and 17*(15 + 1/A) ≤ 263.5 ≤ 300 for A ≥ 2. -/

namespace RootcountCPlan

open scoped BigOperators

/-- For `0 < A ≤ u`: `u^(99/100) * A ≤ A^(99/100) * u`. -/
theorem rpow99_mul_le (A u : ℝ) (hA : 0 < A) (hAu : A ≤ u) :
    u ^ (99/100 : ℝ) * A ≤ A ^ (99/100 : ℝ) * u := by
  have hr : 1 ≤ u / A := by rw [le_div_iff₀ hA]; linarith
  have h1 : (u / A) ^ (99/100 : ℝ) ≤ u / A := by
    calc (u / A) ^ (99/100 : ℝ) ≤ (u / A) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ = u / A := Real.rpow_one _
  have h2 : u ^ (99/100 : ℝ) = (u / A) ^ (99/100 : ℝ) * A ^ (99/100 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) hA.le, div_mul_cancel₀ u hA.ne']
  have hApos : 0 < A ^ (99/100 : ℝ) := Real.rpow_pos_of_pos hA _
  rw [h2]
  calc (u / A) ^ (99/100 : ℝ) * A ^ (99/100 : ℝ) * A
      ≤ (u / A) * A ^ (99/100 : ℝ) * A := by
        apply mul_le_mul_of_nonneg_right _ hA.le
        exact mul_le_mul_of_nonneg_right h1 hApos.le
    _ = A ^ (99/100 : ℝ) * u := by field_simp

theorem sumFiberErrors_proof : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) := by
  intro A B C hA hAB hC S T hT
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have ha0 : 0 < A ^ (99/100 : ℝ) := Real.rpow_pos_of_pos hA0 _
  have hS2 : 0 ≤ (S : ℝ) ^ 2 := by positivity
  -- the per-term bound
  have hterm : ∀ u ∈ T, C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2 ≤
      17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hT u hu
    have hu0 : (0 : ℝ) < u := by linarith
    have key := rpow99_mul_le A u hA0 h1
    have e1 : (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) =
        (B + u) * ((u : ℝ) ^ (99/100 : ℝ) / u) := by
      field_simp
    have e2 : (u : ℝ) ^ (99/100 : ℝ) / u ≤ A ^ (99/100 : ℝ) / A := by
      rw [div_le_div_iff₀ hu0 hA0]; linarith [key]
    have e3 : B + u ≤ 17 * B := by linarith
    have e4 : 0 ≤ (u : ℝ) ^ (99/100 : ℝ) / u := by positivity
    have e5 : (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) ≤ 17 * B * (A ^ (99/100 : ℝ) / A) := by
      rw [e1]
      exact mul_le_mul e3 e2 e4 (by linarith)
    calc C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2
        = C * ((B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ)) * (S : ℝ) ^ 2 := by ring
      _ ≤ C * (17 * B * (A ^ (99/100 : ℝ) / A)) * (S : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hS2
        exact mul_le_mul_of_nonneg_left e5 hC
      _ = 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by ring
  -- the cardinality bound #T ≤ 15A + 1
  have hcard : (T.card : ℝ) ≤ 15 * A + 1 := by
    have hsub : T ⊆ Finset.Icc ⌈A⌉₊ ⌊16 * A⌋₊ := by
      intro u hu
      obtain ⟨h1, h2⟩ := hT u hu
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have hm : ((⌊16 * A⌋₊ : ℕ) : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
    have hk : A ≤ ((⌈A⌉₊ : ℕ) : ℝ) := Nat.le_ceil A
    have h2 : T.card + ⌈A⌉₊ ≤ ⌊16 * A⌋₊ + 1 ∨ T.card = 0 := by omega
    rcases h2 with h2 | h2
    · have h3 : ((T.card + ⌈A⌉₊ : ℕ) : ℝ) ≤ ((⌊16 * A⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    · rw [h2]; push_cast; linarith
  -- assemble
  have hM : 0 ≤ 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by
    have : 0 ≤ A ^ (99/100 : ℝ) / A := div_nonneg ha0.le hA0.le
    have hCB : 0 ≤ C * B := mul_nonneg hC hB0.le
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) hCB) this) hS2
    simpa [mul_assoc] using this
  have hK : 0 ≤ C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hB0.le) ha0.le) hS2
  calc (∑ u ∈ T, C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2)
      ≤ ∑ u ∈ T, 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (15 * A + 1) * (17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard hM
    _ = (17 * (15 * A + 1) / A) * (C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2) := by
        field_simp
    _ ≤ 300 * (C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hK
        rw [div_le_iff₀ hA0]; linarith
    _ = 300 * C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2 := by ring

end RootcountCPlan

end CopiedSumFiberErrorsProof454
end


-- 原模块 RCOrderedC
section
namespace RootcountCPlan
open scoped BigOperators

def OrderedC : Prop := ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ D : Data, D.A ≤ D.B →
  (roots D).Finite ∧ |(Nat.card (roots D) : ℝ)-mainTerm D| ≤ C0*errorScale D

end RootcountCPlan
end


-- 原模块 RootcountC
section
namespace Rootcount
def C : Prop := ∃ C0 : ℝ, ∀ A B : ℝ, 2 ≤ A → 2 ≤ B →
  ∀ S : ℕ, Squarefree S → ∀ g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
  ∀ a1 b1 a2 b2 a3 b3 : ℝ,
    1 ≤ a1 → a1 ≤ b1 → b1 ≤ 16 → 1 ≤ a2 → a2 ≤ b2 → b2 ≤ 16 →
    0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 → ∀ I1 I2 I3 : Set ℝ,
    Set.Ioo a1 b1 ⊆ I1 → I1 ⊆ Set.Icc a1 b1 →
    Set.Ioo a2 b2 ⊆ I2 → I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3 → I3 ⊆ Set.Icc a3 b3 → I3 ⊆ Set.Ico 0 1 →
    (RootSet A B S g0 I1 I2 I3).Finite ∧
    |(Nat.card (RootSet A B S g0 I1 I2 I3) : ℝ) -
      A * B * (b1-a1) * (b2-a2) * (b3-a3) /
        (Real.pi ^ 2 / 6 * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ))| ≤
      C0 * A * B * (S : ℝ)^2 * (min A B) ^ (-(1/100 : ℝ))
/-- Non-vacuity does not assume C: the main term dominates each fixed proposed error constant. -/
def CNonvacuous : Prop :=
  RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  (∀ C0 : ℝ, ∃ X : ℝ, 2 ≤ X ∧ ∀ A : ℝ, X ≤ A →
    C0 * A * A * (1 : ℝ)^2 * (min A A) ^ (-(1/100 : ℝ)) <
    A * A * (16-1) * (16-1) * (1-0) /
      (Real.pi ^ 2 / 6 * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 1)) : ℝ))) ∧
  (C → ∃ X : ℝ, 2 ≤ X ∧ ∀ A : ℝ, X ≤ A →
    (RootSet A A 1 1 (Set.Icc 1 16) (Set.Icc 1 16) (Set.Ico 0 1)).Nonempty)
end Rootcount
end


-- 原模块 RootcountLean507_4
section
open scoped BigOperators

section CopiedNb430Weight

/-!
N(b), part 1 (node n19): the Möbius expansion of `primeWeight`.

For `u ≠ 0`, `primeWeight u S = ∑ l ∈ u.divisors, gS S l`, where
`gS S l = μ(l)/l` if `gcd(l,S) = 1` and `0` otherwise.

Proof: `WS S u = ∏_{p ∣ u} (if p ∣ S then 1 else 1 - 1/p)` and `GS S * ζ` are both
multiplicative, and they agree on prime powers: at `p^(k+1)` the divisor sum is
`1 + GS(p) = 1 - [p ∤ S]/p`, since `μ(p^j) = 0` for `j ≥ 2`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Rootcount

/-- `μ(l)/l` on `l` coprime to `S`, and `0` otherwise. -/
noncomputable def gS (S l : ℕ) : ℝ := if Nat.Coprime l S then (μ l : ℝ) / l else 0

lemma gS_zero (S : ℕ) : gS S 0 = 0 := by
  simp [gS]

lemma abs_gS_le (S l : ℕ) : |gS S l| ≤ 1 / (l : ℝ) := by
  unfold gS
  split_ifs
  · rw [abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg l)
    exact_mod_cast abs_moebius_le_one
  · simp

/-- `l ↦ [gcd(l,S)=1]/l` as an arithmetic function. -/
noncomputable def hS (S : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun l => if Nat.Coprime l S then 1 / (l : ℝ) else 0, by simp⟩

lemma hS_apply (S l : ℕ) : hS S l = if Nat.Coprime l S then 1 / (l : ℝ) else 0 := rfl

lemma hS_mult (S : ℕ) : (hS S).IsMultiplicative := by
  refine ⟨by simp [hS_apply], ?_⟩
  intro m n _
  rw [hS_apply, hS_apply, hS_apply]
  by_cases hm : Nat.Coprime m S
  · by_cases hn : Nat.Coprime n S
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn, Nat.cast_mul,
        one_div_mul_one_div]
    · rw [ite_eq_right (fun h => hn (Nat.coprime_mul_iff_left.mp h).2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), ite_eq_right hm, zero_mul]

/-- The Möbius weight as an arithmetic function. -/
noncomputable def GS (S : ℕ) : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) (hS S)

lemma GS_apply (S l : ℕ) : GS S l = gS S l := by
  simp only [GS, pmul_apply, intCoe_apply, hS_apply, gS]
  split_ifs <;> ring

lemma GS_mult (S : ℕ) : (GS S).IsMultiplicative :=
  (isMultiplicative_moebius.intCast).pmul (hS_mult S)

/-- `n ↦ ∏_{p ∣ n} (if p ∣ S then 1 else 1 - 1/p)` as a multiplicative arithmetic function. -/
noncomputable def WS (S : ℕ) : ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => if p ∣ S then (1 : ℝ) else 1 - 1 / (p : ℝ))

lemma WS_apply (S u : ℕ) (hu : u ≠ 0) : WS S u = primeWeight u S := by
  rw [WS, prodPrimeFactors_apply hu, primeWeight, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p ∣ S <;> simp [h]

lemma WS_mult (S : ℕ) : (WS S).IsMultiplicative := IsMultiplicative.prodPrimeFactors _

lemma WS_eq (S : ℕ) : WS S = GS S * (ζ : ArithmeticFunction ℝ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers (WS S) (WS_mult S) _
    ((GS_mult S).mul isMultiplicative_zeta.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases i with _ | k
  · simp [WS, (GS_mult S).map_one]
  · rw [WS, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, Finset.prod_singleton]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ x ∈ range k, GS S (p ^ (x + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [GS, pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega)]
      simp
    rw [hz, zero_add, pow_zero, (GS_mult S).map_one, zero_add, pow_one, GS_apply, gS,
      moebius_apply_prime hp]
    by_cases h : p ∣ S
    · have hc : ¬ p.Coprime S := fun hc => (hp.coprime_iff_not_dvd.mp hc) h
      rw [ite_eq_left h, ite_eq_right hc, zero_add]
    · have hc : p.Coprime S := hp.coprime_iff_not_dvd.mpr h
      rw [ite_eq_right h, ite_eq_left hc]
      push_cast
      ring

/-- The Möbius expansion of `primeWeight`. -/
theorem primeWeight_eq_sum (S u : ℕ) (hu : u ≠ 0) :
    primeWeight u S = ∑ l ∈ u.divisors, gS S l := by
  rw [← WS_apply S u hu, WS_eq, coe_mul_zeta_apply]
  exact Finset.sum_congr rfl (fun l _ => GS_apply S l)

end Rootcount

end CopiedNb430Weight

section CopiedNb430Const

/-!
N(b), part 2 (node n19): the constant and the tail.

`∑' l, gS S l / l = 1 / (slFactor S * (π^2/6))` for `S ≠ 0`, from
`DirichletCharacter.LSeries.mul_mu_eq_one` for the trivial character `χ₀` mod `S`
(`L(χ₀,2) L(χ₀ μ,2) = 1`), `DirichletCharacter.LFunction_eq_LSeries`,
`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`
(`L(χ₀,2) = ∏_{p ∣ S} (1 - p^{-2}) ζ(2)`) and `riemannZeta_two`.
Tail: `|∑' l, gS S l / l - ∑_{l ≤ N} gS S l / l| ≤ 2/(N+1)` from `sum_Ioo_inv_sq_le`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace Rootcount

lemma gS_div_abs_le (S l : ℕ) : |gS S l / l| ≤ 1 / (l : ℝ) ^ 2 := by
  rw [abs_div, Nat.abs_cast]
  calc |gS S l| / l ≤ (1 / l) / l :=
        div_le_div_of_nonneg_right (abs_gS_le S l) (Nat.cast_nonneg l)
    _ = 1 / (l : ℝ) ^ 2 := by rw [div_div, sq]

lemma summable_gS (S : ℕ) : Summable (fun l : ℕ => gS S l / l) := by
  apply Summable.of_norm_bounded (g := fun l : ℕ => 1 / (l : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  intro l
  rw [Real.norm_eq_abs]
  exact gS_div_abs_le S l

lemma slFactor_pos (S : ℕ) : 0 < slFactor S := by
  unfold slFactor
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : ((p : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  linarith

lemma cpow_two_nat (x : ℂ) : x ^ (2 : ℂ) = x ^ (2 : ℕ) := by
  exact_mod_cast Complex.cpow_natCast x 2

theorem tsum_gS (S : ℕ) [NeZero S] :
    ∑' l : ℕ, gS S l / l = 1 / (slFactor S * (Real.pi ^ 2 / 6)) := by
  have hre : 1 < (2 : ℂ).re := by norm_num
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ S) hre
  have h2 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ S) (n : ZMod S)) 2 =
      ((slFactor S : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / 6) := by
    rw [← DirichletCharacter.LFunction_eq_LSeries _ hre]
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := S) (s := 2)
      (by norm_num)
    rw [show DirichletCharacter.LFunction (1 : DirichletCharacter ℂ S) 2 =
      (∏ p ∈ S.primeFactors, (1 - (p : ℂ) ^ (-(2 : ℂ)))) * riemannZeta 2 from h,
      riemannZeta_two]
    congr 1
    unfold slFactor
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    rw [Complex.cpow_neg, cpow_two_nat]
  have h3 : LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ S) (n : ZMod S)) *
      fun n : ℕ => ((μ n : ℤ) : ℂ)) 2 =
      ((∑' l : ℕ, gS S l / l : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    funext n
    rw [LSeries.term_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [gS_zero]
    · rw [ite_eq_right hn, Pi.mul_apply, cpow_two_nat]
      unfold gS
      by_cases hc : Nat.Coprime n S
      · rw [ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n S).mpr hc)]
        push_cast
        ring
      · rw [ite_eq_right hc, MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n S).mp h))]
        simp
  rw [h2, h3] at h1
  have hsl := slFactor_pos S
  have key : (∑' l : ℕ, gS S l / l) * (slFactor S * (Real.pi ^ 2 / 6)) = 1 := by
    apply Complex.ofReal_injective
    push_cast at h1 ⊢
    linear_combination h1
  have hpos : 0 < slFactor S * (Real.pi ^ 2 / 6) := by positivity
  rw [eq_div_iff hpos.ne']
  exact key

/-- `∑_{i < n} 1/(i+N+1)^2 ≤ 2/(N+1)`. -/
lemma sum_shift_inv_sq_le (N n : ℕ) :
    ∑ i ∈ range n, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 ≤ 2 / ((N : ℝ) + 1) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) N (N + 1 + n)
  rw [← Finset.Ico_add_one_left_eq_Ioo, Finset.sum_Ico_eq_sum_range] at h
  have e : N + 1 + n - (N + 1) = n := by omega
  rw [e] at h
  calc ∑ i ∈ range n, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2
      = ∑ k ∈ range n, (((N + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [one_div, add_comm k (N + 1)]
    _ ≤ 2 / ((N : ℝ) + 1) := h

/-- The tail of the constant series past `N`. -/
theorem tail_gS_le (S N : ℕ) :
    |∑' l : ℕ, gS S l / l - ∑ l ∈ range (N + 1), gS S l / l| ≤ 2 / ((N : ℝ) + 1) := by
  have hs := summable_gS S
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hshift : Summable (fun i : ℕ => gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)) :=
    (summable_nat_add_iff (N + 1)).mpr hs
  have hdiff : ∑' l : ℕ, gS S l / l - ∑ l ∈ range (N + 1), gS S l / l =
      ∑' i : ℕ, gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ) := by
    rw [← hsplit]
    ring
  rw [hdiff]
  have hb : Summable (fun i : ℕ => 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun l : ℕ => 1 / (l : ℝ) ^ 2) (N + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  calc |∑' i : ℕ, gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)|
      ≤ ∑' i : ℕ, |gS S (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)| := by
        have := norm_tsum_le_tsum_norm hshift.norm
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' i : ℕ, 1 / ((i + (N + 1) : ℕ) : ℝ) ^ 2 :=
        Summable.tsum_le_tsum (fun i => gS_div_abs_le S (i + (N + 1))) hshift.abs hb
    _ ≤ 2 / ((N : ℝ) + 1) :=
        Real.tsum_le_of_sum_range_le (fun i => by positivity) (fun n => sum_shift_inv_sq_le N n)

end Rootcount

end CopiedNb430Const

section CopiedNb430Count

/-!
N(b), part 3 (node n19): counting one residue class in a real window.

If every element of `T` lies in `[x, y]` and is `≡ v (mod m)`, and every `w` with
`x < w < y`, `w ≡ v (mod m)` lies in `T`, then `|#T - (y - x)/m| ≤ 2`.
From `Nat.Ico_filter_modEq_card` on `[⌈x⌉₊, ⌊y⌋₊ + 1)` and `[⌊x⌋₊ + 1, ⌈y⌉₊)`.
-/

open Finset

namespace Rootcount

lemma ico_count_bounds (m : ℕ) (hm : 0 < m) (v a b : ℕ) :
    ((b : ℝ) - a) / m - 1 ≤ (#{w ∈ Ico a b | w ≡ v [MOD m]} : ℝ) ∧
    (a ≤ b → (#{w ∈ Ico a b | w ≡ v [MOD m]} : ℝ) ≤ ((b : ℝ) - a) / m + 1) := by
  have h := Nat.Ico_filter_modEq_card a b hm v
  set c := #{w ∈ Ico a b | w ≡ v [MOD m]} with hc
  set p : ℚ := ((b : ℚ) - v) / m with hp
  set q : ℚ := ((a : ℚ) - v) / m with hq
  have hpq : p - q = ((b : ℚ) - a) / m := by rw [hp, hq]; ring
  have hp1 : (⌈p⌉ : ℚ) < p + 1 := Int.ceil_lt_add_one p
  have hp2 : p ≤ ⌈p⌉ := Int.le_ceil p
  have hq1 : (⌈q⌉ : ℚ) < q + 1 := Int.ceil_lt_add_one q
  have hq2 : q ≤ ⌈q⌉ := Int.le_ceil q
  have hcq : (c : ℚ) = max ((⌈p⌉ : ℚ) - ⌈q⌉) 0 := by
    have e : ((c : ℤ) : ℚ) = ((max (⌈p⌉ - ⌈q⌉) 0 : ℤ) : ℚ) := by rw [h]
    push_cast at e
    exact e
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  constructor
  · have e : ((b : ℚ) - a) / m - 1 ≤ (c : ℚ) := by
      rw [hcq]
      apply le_trans _ (le_max_left _ _)
      rw [← hpq]
      linarith
    have e2 := (Rat.cast_le (K := ℝ)).mpr e
    push_cast at e2
    exact e2
  · intro hab
    have e : (c : ℚ) ≤ ((b : ℚ) - a) / m + 1 := by
      rw [hcq]
      apply max_le
      · rw [← hpq]
        linarith
      · have hba : (0 : ℚ) ≤ (b : ℚ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
        have : (0 : ℚ) ≤ ((b : ℚ) - a) / m := div_nonneg hba hm'.le
        linarith
    have e2 := (Rat.cast_le (K := ℝ)).mpr e
    push_cast at e2
    exact e2

theorem count_window (m : ℕ) (hm : 0 < m) (v : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (T : Finset ℕ)
    (h1 : ∀ w ∈ T, x ≤ (w : ℝ) ∧ (w : ℝ) ≤ y ∧ w ≡ v [MOD m])
    (h2 : ∀ w : ℕ, x < (w : ℝ) → (w : ℝ) < y → w ≡ v [MOD m] → w ∈ T) :
    |(T.card : ℝ) - (y - x) / m| ≤ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound
    have hsub : T ⊆ {w ∈ Ico ⌈x⌉₊ (⌊y⌋₊ + 1) | w ≡ v [MOD m]} := by
      intro w hw
      obtain ⟨h1x, h1y, h1v⟩ := h1 w hw
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.ceil_le.mpr h1x, Nat.lt_succ_of_le (Nat.le_floor h1y)⟩, h1v⟩
    have hab : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith [Nat.lt_floor_add_one y]
    have hc := (ico_count_bounds m hm v ⌈x⌉₊ (⌊y⌋₊ + 1)).2 hab
    have hcard : (T.card : ℝ) ≤ (#{w ∈ Ico ⌈x⌉₊ (⌊y⌋₊ + 1) | w ≡ v [MOD m]} : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_trans hx hxy)
    have hce : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have key : (((⌊y⌋₊ + 1 : ℕ) : ℝ) - (⌈x⌉₊ : ℝ)) / m ≤ (y - x) / m + 1 := by
      rw [div_le_iff₀ hm0]
      have e : ((y - x) / m + 1) * m = (y - x) + m := by field_simp
      rw [e]
      push_cast
      linarith
    linarith
  · -- lower bound
    by_cases hab : ⌊x⌋₊ + 1 ≤ ⌈y⌉₊
    · have hsub : {w ∈ Ico (⌊x⌋₊ + 1) ⌈y⌉₊ | w ≡ v [MOD m]} ⊆ T := by
        intro w hw
        rw [Finset.mem_filter, Finset.mem_Ico] at hw
        obtain ⟨⟨hw1, hw2⟩, hwv⟩ := hw
        refine h2 w ?_ (Nat.lt_ceil.mp hw2) hwv
        have e : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast hw1
        push_cast at e
        linarith [Nat.lt_floor_add_one x]
      have hc := (ico_count_bounds m hm v (⌊x⌋₊ + 1) ⌈y⌉₊).1
      have hcard : (#{w ∈ Ico (⌊x⌋₊ + 1) ⌈y⌉₊ | w ≡ v [MOD m]} : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have hce : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
      have key : (y - x) / m - 1 ≤ (((⌈y⌉₊ : ℕ) : ℝ) - ((⌊x⌋₊ + 1 : ℕ) : ℝ)) / m := by
        rw [le_div_iff₀ hm0]
        have e : ((y - x) / m - 1) * m = (y - x) - m := by field_simp
        rw [e]
        push_cast
        linarith
      linarith
    · rw [not_le] at hab
      have h3 : (⌈y⌉₊ : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hab
      have hyx : y ≤ x := le_trans (Nat.le_ceil y) (le_trans h3 (Nat.floor_le hx))
      have e : (y - x) / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le
      have e2 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      linarith

end Rootcount

end CopiedNb430Count

section CopiedNb430Main

/-!
N(b) (node n19, `Rootcount.Nb`), with the explicit constant `C = 10`.

Let `N = ⌊16A⌋₊`, `L = A(b-a)`, `U` the summation set of `progressionSum`, `n_l = #{u ∈ U : l ∣ u}`.
1. `progressionSum = ∑_{l ≤ N} gS S l · n_l` (Möbius expansion `primeWeight_eq_sum`, swap).
2. For `l ≥ 1` coprime to `S`: `|n_l - L/(lS)| ≤ 2` (`u = l w`, `w ≡ u0 l⁻¹ mod S`,
 `w ∈ (aA/l, bA/l)` or its closure; `count_window`).
3. `∑' l, gS S l / l = 1/(slFactor S · π²/6)` (`tsum_gS`), so the main term is `(L/S) ∑' gS/l`.
4. `|E| ≤ 2 ∑_{l ≤ N} 1/l + (L/S) · 2/(N+1) ≤ 2(1 + log N) + 2 ≤ 10 log(2A)`.
-/

open ArithmeticFunction Finset

namespace Rootcount

/-- Swap: `∑_{u ∈ U} primeWeight u S = ∑_{l ≤ N} gS S l · #{u ∈ U : l ∣ u}` for `U ⊆ [1, N]`. -/
lemma swap_sum (S N : ℕ) (U : Finset ℕ) (hU : ∀ u ∈ U, 1 ≤ u ∧ u ≤ N) :
    ∑ u ∈ U, primeWeight u S =
      ∑ l ∈ range (N + 1), gS S l * ((U.filter (fun u => l ∣ u)).card : ℝ) := by
  calc ∑ u ∈ U, primeWeight u S
      = ∑ u ∈ U, ∑ l ∈ range (N + 1), if l ∣ u then gS S l else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨hu1, huN⟩ := hU u hu
        rw [primeWeight_eq_sum S u (by omega), ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext l
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hl, -⟩
          have := Nat.le_of_dvd (by omega) hl
          exact ⟨by omega, hl⟩
        · rintro ⟨-, hl⟩
          exact ⟨hl, by omega⟩
    _ = ∑ l ∈ range (N + 1), ∑ u ∈ U, if l ∣ u then gS S l else 0 := Finset.sum_comm
    _ = ∑ l ∈ range (N + 1), gS S l * ((U.filter (fun u => l ∣ u)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The multiples of `l` in the summation set: within 2 of `A(b-a)/(lS)`. -/
lemma count_l (A : ℝ) (hA : 2 ≤ A) (S : ℕ) [NeZero S] (u0 : ZMod S) (a b : ℝ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 16) (I : Set ℝ) (hI1 : Set.Ioo a b ⊆ I) (hI2 : I ⊆ Set.Icc a b)
    (U : Finset ℕ)
    (hU : ∀ u, u ∈ U ↔ (u ∈ Finset.Icc 1 ⌊16 * A⌋₊ ∧ ((u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I)))
    (l : ℕ) (hl : 1 ≤ l) (hlS : Nat.Coprime l S) :
    |((U.filter (fun u => l ∣ u)).card : ℝ) - A * (b - a) / (l * S)| ≤ 2 := by
  have hA0 : 0 < A := by linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hS0 : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS0' : (0 : ℝ) < S := by exact_mod_cast hS0
  set V := U.filter (fun u => l ∣ u) with hV
  set T := V.image (fun u => u / l) with hT
  have hinj : Set.InjOn (fun u => u / l) (V : Set ℕ) := by
    intro u hu u' hu' huu
    rw [hV, Finset.coe_filter, Set.mem_setOf_eq] at hu hu'
    have e1 := Nat.div_mul_cancel hu.2
    have e2 := Nat.div_mul_cancel hu'.2
    simp only at huu
    rw [← e1, ← e2, huu]
  have hcardT : T.card = V.card := Finset.card_image_of_injOn hinj
  set r : ZMod S := u0 * ((l : ℕ) : ZMod S)⁻¹ with hr
  have hll : ((l : ℕ) : ZMod S) * ((l : ℕ) : ZMod S)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one l hlS
  have hxy : a * A / l ≤ b * A / l := by
    apply div_le_div_of_nonneg_right _ hl0.le
    nlinarith
  have h1 : ∀ w ∈ T, a * A / l ≤ (w : ℝ) ∧ (w : ℝ) ≤ b * A / l ∧ w ≡ r.val [MOD S] := by
    intro w hw
    rw [hT, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hV, Finset.mem_filter, hU] at hu
    obtain ⟨⟨_, hu0, huI⟩, hlu⟩ := hu
    have hu_eq : l * (u / l) = u := Nat.mul_div_cancel' hlu
    have hmem := hI2 huI
    rw [Set.mem_Icc, le_div_iff₀ hA0, div_le_iff₀ hA0] at hmem
    have hcast : (u : ℝ) = l * ((u / l : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hu_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hl0]
      nlinarith
    · rw [le_div_iff₀ hl0]
      nlinarith
    · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      have hlw : ((l : ℕ) : ZMod S) * ((u / l : ℕ) : ZMod S) = u0 := by
        rw [← Nat.cast_mul, hu_eq, hu0]
      calc ((u / l : ℕ) : ZMod S)
          = (((l : ℕ) : ZMod S)⁻¹ * ((l : ℕ) : ZMod S)) * ((u / l : ℕ) : ZMod S) := by
            rw [mul_comm (((l : ℕ) : ZMod S)⁻¹), hll, one_mul]
        _ = r := by rw [mul_assoc, hlw, hr, mul_comm]
  have h2 : ∀ w : ℕ, a * A / l < (w : ℝ) → (w : ℝ) < b * A / l → w ≡ r.val [MOD S] →
      w ∈ T := by
    intro w hxw hwy hwv
    rw [div_lt_iff₀ hl0] at hxw
    rw [lt_div_iff₀ hl0] at hwy
    rw [hT, Finset.mem_image]
    refine ⟨l * w, ?_, Nat.mul_div_cancel_left w (by omega)⟩
    rw [hV, Finset.mem_filter, hU]
    refine ⟨⟨?_, ?_, ?_⟩, dvd_mul_right l w⟩
    · rw [Finset.mem_Icc]
      constructor
      · have hpos : (0 : ℝ) < ((l * w : ℕ) : ℝ) := by push_cast; nlinarith
        have := Nat.cast_pos.mp hpos
        omega
      · apply Nat.le_floor
        push_cast
        nlinarith
    · have hw' : (w : ZMod S) = r := by
        rw [← ZMod.natCast_zmod_val r]
        exact (ZMod.natCast_eq_natCast_iff w r.val S).mpr hwv
      push_cast
      rw [hw', hr, ← mul_assoc, mul_comm ((l : ℕ) : ZMod S) u0, mul_assoc, hll, mul_one]
    · apply hI1
      rw [Set.mem_Ioo, lt_div_iff₀ hA0, div_lt_iff₀ hA0]
      push_cast
      constructor <;> nlinarith
  have key := count_window S hS0 r.val (a * A / l) (b * A / l) (by positivity) hxy T h1 h2
  rw [hcardT] at key
  have e : (b * A / l - a * A / l) / S = A * (b - a) / (l * S) := by
    field_simp
  rw [e] at key
  exact key

/-- Node n19: `Rootcount.Nb`, with `C = 10`. -/
theorem nb_main : Nb := by
  refine ⟨10, ?_⟩
  intro A hA S hS u0 a b ha hab hb I hI1 hI2
  have hS0 : S ≠ 0 := hS.ne_zero
  have : NeZero S := ⟨hS0⟩
  have hA0 : 0 < A := by linarith
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS0
  have hS0' : (0 : ℝ) < S := by linarith
  obtain ⟨U, hPS, hU⟩ : ∃ U : Finset ℕ, progressionSum A S u0 I = ∑ u ∈ U, primeWeight u S ∧
      ∀ u, u ∈ U ↔ (u ∈ Finset.Icc 1 ⌊16 * A⌋₊ ∧ ((u : ZMod S) = u0 ∧ (u : ℝ) / A ∈ I)) := by
    unfold progressionSum
    classical
    exact ⟨_, rfl, fun u => Finset.mem_filter⟩
  set N := ⌊16 * A⌋₊ with hN
  have hUN : ∀ u ∈ U, 1 ≤ u ∧ u ≤ N := fun u hu => Finset.mem_Icc.mp ((hU u).mp hu).1
  rw [hPS, swap_sum S N U hUN]
  set L := A * (b - a) with hL
  have hL0 : 0 ≤ L := by rw [hL]; nlinarith
  have hL15 : L ≤ 15 * A := by rw [hL]; nlinarith
  set cS := ∑' l : ℕ, gS S l / l with hcS
  have hcS' : cS = 1 / (slFactor S * (Real.pi ^ 2 / 6)) := tsum_gS S
  have hsl := slFactor_pos S
  have hmain : A * (b - a) / ((S : ℝ) * (Real.pi ^ 2 / 6)) * (slFactor S)⁻¹ = L / S * cS := by
    rw [hcS', hL]
    field_simp
  rw [hmain]
  set n : ℕ → ℝ := fun l => ((U.filter (fun u => l ∣ u)).card : ℝ) with hn
  have hdecomp : ∑ l ∈ range (N + 1), gS S l * n l - L / S * cS =
      ∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S)) +
        L / S * (∑ l ∈ range (N + 1), gS S l / l - cS) := by
    have e : ∑ l ∈ range (N + 1), gS S l * (L / (l * S)) =
        L / S * ∑ l ∈ range (N + 1), gS S l / l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e]
    ring
  rw [hdecomp]
  -- the divisor-count error
  have hE1 : |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S))| ≤
      2 * ∑ l ∈ range (N + 1), (1 / (l : ℝ)) := by
    rw [Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul]
    by_cases hl0 : l = 0
    · subst hl0
      simp [gS_zero]
    by_cases hc : Nat.Coprime l S
    · have hg := abs_gS_le S l
      have hcnt := count_l A hA S u0 a b ha hab hb I hI1 hI2 U hU l (by omega) hc
      calc |gS S l| * |n l - L / (l * S)| ≤ (1 / l) * 2 :=
            mul_le_mul hg hcnt (abs_nonneg _) (by positivity)
        _ = 2 * (1 / l) := by ring
    · have hg0 : gS S l = 0 := by simp only [gS, ite_eq_right hc]
      rw [hg0, abs_zero, zero_mul]
      positivity
  -- the harmonic sum
  have hH : ∑ l ∈ range (N + 1), (1 / (l : ℝ)) ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    have e : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ range N, 1 / ((i + 1 : ℕ) : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    rw [← e]
    exact h
  -- the tail of the constant
  have hE2 : |L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / S), abs_sub_comm]
    have ht := tail_gS_le S N
    have hN1 : 16 * A < (N : ℝ) + 1 := Nat.lt_floor_add_one (16 * A)
    have hLS : L / S ≤ 15 * A := by
      rw [div_le_iff₀ hS0']
      nlinarith
    calc L / S * |cS - ∑ l ∈ range (N + 1), gS S l / l| ≤ (15 * A) * (2 / ((N : ℝ) + 1)) :=
          mul_le_mul hLS ht (abs_nonneg _) (by positivity)
      _ ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- logarithms
  have hlogN : Real.log N ≤ 3 * Real.log 2 + Real.log (2 * A) := by
    have h32 : (32 : ℕ) ≤ N := Nat.le_floor (by push_cast; linarith)
    have hNpos : (0 : ℝ) < N := by
      have : (32 : ℝ) ≤ N := by exact_mod_cast h32
      linarith
    have h1 : Real.log N ≤ Real.log (16 * A) :=
      Real.log_le_log hNpos (Nat.floor_le (by positivity))
    have h2 : Real.log (16 * A) = Real.log 8 + Real.log (2 * A) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog2A : 2 * Real.log 2 ≤ Real.log (2 * A) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * A)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hl2 := Real.log_two_gt_d9
  calc |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S)) +
        L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)|
      ≤ |∑ l ∈ range (N + 1), gS S l * (n l - L / (l * S))| +
        |L / S * (∑ l ∈ range (N + 1), gS S l / l - cS)| := abs_add_le _ _
    _ ≤ 2 * (1 + Real.log N) + 2 := by linarith
    _ ≤ 10 * Real.log (2 * A) := by linarith

end Rootcount

end CopiedNb430Main

section CopiedOrderedAssemblyProof455

/-! unit : proof of n76 `((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC)`, the implication
(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Nb → SLCard → OrderedC.
Witness: C0 = 300*CF + (1000/33)*|CN|, with CF from FiberEstimate and CN from Nb.
For D with A ≤ B, writing s = S, K = B(b2-a2)(b3-a3)/s², P = progressionSum A S (g0 0 0) I1,
Q = A(b1-a1)/(s·π²/6)·slFactor⁻¹:
 |#roots - K P| ≤ Σ_{u ∈ uRange} CF(B/u+1)u^0.99 s² ≤ 300 CF B A^0.99 s² (n73, n71, n74)
 |K P - K Q| ≤ K |CN| log 2A ≤ (1000/33)|CN| B A^0.99 (Nb, K ≤ 15B)
 mainTerm = K Q (SLCard)
 errorScale = B A^0.99 s² (min A B = A). -/

namespace RootcountCPlan
open scoped BigOperators

theorem oa_I1_sub (D : Data) : D.I1 ⊆ Set.Icc 1 16 := fun _ hx =>
  ⟨le_trans D.ha1 (D.hI1.2 hx).1, le_trans (D.hI1.2 hx).2 D.hb1⟩

theorem oa_I2_sub (D : Data) : D.I2 ⊆ Set.Icc 1 16 := fun _ hx =>
  ⟨le_trans D.ha2 (D.hI2.2 hx).1, le_trans (D.hI2.2 hx).2 D.hb2⟩

/-- Every u in uRange D has A ≤ u ≤ 16A, 1 ≤ u and the residue condition. -/
theorem oa_uRange_facts (D : Data) (u : ℕ) (hu : u ∈ uRange D) :
    D.A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16 * D.A ∧ 1 ≤ u ∧ (u : ZMod D.S) = D.g0 0 0 := by
  classical
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  simp only [uRange, Finset.mem_filter, Finset.mem_Icc] at hu
  obtain ⟨⟨hu1, -⟩, hres, hI⟩ := hu
  have hmem := D.hI1.2 hI
  have hlo : 1 ≤ (u : ℝ) / D.A := le_trans D.ha1 hmem.1
  have hhi : (u : ℝ) / D.A ≤ 16 := le_trans hmem.2 D.hb1
  refine ⟨?_, ?_, hu1, hres⟩
  · rwa [le_div_iff₀ hA, one_mul] at hlo
  · rw [div_le_iff₀ hA] at hhi; linarith

/-- The sum of prime weights over uRange D is literally Nb's progression sum. -/
theorem oa_uRange_sum (D : Data) :
    ∑ u ∈ uRange D, Rootcount.primeWeight u D.S =
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 := rfl

/-- log(2A) ≤ (200/99) A^(99/100) for A ≥ 2. -/
theorem oa_log_bound (A : ℝ) (hA : 2 ≤ A) :
    Real.log (2 * A) ≤ (200 / 99) * A ^ (99 / 100 : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  have h1 : Real.log (2 * A) ≤ (2 * A) ^ (99 / 100 : ℝ) / (99 / 100) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (2 * A) ^ (99 / 100 : ℝ) = (2 : ℝ) ^ (99 / 100 : ℝ) * A ^ (99 / 100 : ℝ) :=
    Real.mul_rpow (by norm_num) hA0
  have h3 : (2 : ℝ) ^ (99 / 100 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ A ^ (99 / 100 : ℝ) := Real.rpow_nonneg hA0 _
  rw [h2] at h1
  calc Real.log (2 * A) ≤ (2 : ℝ) ^ (99 / 100 : ℝ) * A ^ (99 / 100 : ℝ) / (99 / 100) := h1
    _ ≤ 2 * A ^ (99 / 100 : ℝ) / (99 / 100) := by gcongr
    _ = (200 / 99) * A ^ (99 / 100 : ℝ) := by ring

/-- For A ≤ B the error scale is B A^(99/100) S². -/
theorem oa_errorScale_eq (D : Data) (h : D.A ≤ D.B) :
    errorScale D = D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
  have hApos : 0 < D.A := by linarith [D.hA]
  have hpow : D.A ^ (99 / 100 : ℝ) = D.A * D.A ^ (-(1 / 100 : ℝ)) := by
    calc D.A ^ (99 / 100 : ℝ) = D.A ^ ((1 : ℝ) + (-(1 / 100 : ℝ))) := by norm_num
      _ = D.A ^ (1 : ℝ) * D.A ^ (-(1 / 100 : ℝ)) := Real.rpow_add hApos _ _
      _ = D.A * D.A ^ (-(1 / 100 : ℝ)) := by rw [Real.rpow_one]
  unfold errorScale
  rw [min_eq_left h, hpow]
  ring

/-- With SLCard, the main term factors as K * Q (no nonvanishing of slFactor needed). -/
theorem oa_mainTerm_eq (hSL : Rootcount.SLCard) (D : Data) :
    mainTerm D = D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
      (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) * (Rootcount.slFactor D.S)⁻¹) := by
  unfold mainTerm
  rw [hSL D.S D.hS]
  ring

theorem orderedAssembly_proof : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC) := by
  intro h70 h73 h71 h74 hNb hSL
  obtain ⟨CF, hCF0, hCF⟩ := h71
  obtain ⟨CN, hCN⟩ := hNb
  refine ⟨300 * CF + (1000 / 33) * |CN|, by positivity, ?_⟩
  intro D hAB
  have hApos : (0 : ℝ) < D.A := by linarith [D.hA]
  have hBpos : (0 : ℝ) < D.B := by linarith [D.hB]
  have hS1 : (1 : ℝ) ≤ (D.S : ℝ) := by
    have h : 1 ≤ D.S := Nat.one_le_iff_ne_zero.mpr D.hS.ne_zero
    exact_mod_cast h
  have hs2 : (1 : ℝ) ≤ (D.S : ℝ) ^ 2 := by nlinarith
  -- (a) finiteness, from n70
  refine ⟨h70 D.A D.B hApos hBpos D.S D.g0 D.I1 D.I2 D.I3 (oa_I1_sub D) (oa_I2_sub D), ?_⟩
  -- (b)-(d) fibre sum, from n73, n71, n74
  have hcount : (Nat.card (roots D) : ℝ) =
      ∑ u ∈ uRange D, (Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) := by
    rw [h73 D, Nat.cast_sum]
  have hfib : ∀ u ∈ uRange D,
      |(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) -
        D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * Rootcount.primeWeight u D.S| ≤
      CF * (D.B / (u : ℝ) + 1) * (u : ℝ) ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
    intro u hu
    obtain ⟨-, -, hu1, hres⟩ := oa_uRange_facts D u hu
    exact (hCF D.B D.hB u D.S hu1 D.hS D.g0 hres D.a2 D.b2 D.a3 D.b3 D.ha2 D.hab2 D.hb2
      D.ha3 D.hab3 D.hb3 D.I2 D.I3 D.hI2 D.hI3 D.hI3unit).2
  have hsum74 := h74 D.A D.B CF D.hA hAB hCF0 D.S (uRange D)
    (fun u hu => ⟨(oa_uRange_facts D u hu).1, (oa_uRange_facts D u hu).2.1⟩)
  have hstep1 : |(Nat.card (roots D) : ℝ) - D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| ≤
      300 * CF * D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 := by
    rw [hcount, ← oa_uRange_sum D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ u ∈ uRange D, |(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3) : ℝ) -
          D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * Rootcount.primeWeight u D.S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ uRange D, CF * (D.B / (u : ℝ) + 1) * (u : ℝ) ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 :=
          Finset.sum_le_sum hfib
      _ ≤ _ := hsum74
  -- (f) the progression sum, from Nb
  have hNbD := hCN D.A D.hA D.S D.hS (D.g0 0 0) D.a1 D.b1 D.ha1 D.hab1 D.hb1 D.I1 D.hI1.1 D.hI1.2
  -- (g) the main term, from SLCard; (h) the error scale
  rw [oa_mainTerm_eq hSL D, oa_errorScale_eq D hAB]
  -- bounds on K
  have hL2 : 0 ≤ D.b2 - D.a2 := by linarith [D.hab2]
  have hL2' : D.b2 - D.a2 ≤ 15 := by linarith [D.ha2, D.hb2]
  have hL3 : 0 ≤ D.b3 - D.a3 := by linarith [D.hab3]
  have hL3' : D.b3 - D.a3 ≤ 1 := by linarith [D.ha3, D.hb3]
  have hnum0 : 0 ≤ D.B * (D.b2 - D.a2) * (D.b3 - D.a3) :=
    mul_nonneg (mul_nonneg hBpos.le hL2) hL3
  have hK0 : 0 ≤ D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 :=
    div_nonneg hnum0 (by positivity)
  have hK15 : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 ≤ 15 * D.B := by
    have hnum : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) ≤ 15 * D.B := by
      have h23 : (D.b2 - D.a2) * (D.b3 - D.a3) ≤ 15 := by nlinarith
      nlinarith
    exact (div_le_self hnum0 hs2).trans hnum
  have hlog := oa_log_bound D.A D.hA
  have hlog0 : 0 ≤ Real.log (2 * D.A) := Real.log_nonneg (by linarith [D.hA])
  have hAp0 : 0 ≤ D.A ^ (99 / 100 : ℝ) := Real.rpow_nonneg hApos.le _
  have hPQ : |D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
        Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
      D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
        (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) * (Rootcount.slFactor D.S)⁻¹)| ≤
      D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hK0]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact hNbD.trans (mul_le_mul_of_nonneg_right (le_abs_self CN) hlog0)
  have hKlog : D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A)) ≤
      (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
    have hBA0 : 0 ≤ D.B * D.A ^ (99 / 100 : ℝ) := mul_nonneg hBpos.le hAp0
    calc D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 * (|CN| * Real.log (2 * D.A))
        ≤ (15 * D.B) * (|CN| * ((200 / 99) * D.A ^ (99 / 100 : ℝ))) := by
          apply mul_le_mul hK15 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (abs_nonneg CN)
      _ = (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ)) := by ring
      _ ≤ (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right hBA0 hs2
  calc _ ≤ |(Nat.card (roots D) : ℝ) - D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| +
        |D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
        D.B * (D.b2 - D.a2) * (D.b3 - D.a3) / (D.S : ℝ) ^ 2 *
          (D.A * (D.b1 - D.a1) / ((D.S : ℝ) * (Real.pi ^ 2 / 6)) *
            (Rootcount.slFactor D.S)⁻¹)| := abs_sub_le _ _ _
    _ ≤ 300 * CF * D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2 +
        (1000 / 33) * |CN| * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) :=
        add_le_add hstep1 (hPQ.trans hKlog)
    _ = (300 * CF + (1000 / 33) * |CN|) * (D.B * D.A ^ (99 / 100 : ℝ) * (D.S : ℝ) ^ 2) := by
        ring

end RootcountCPlan

end CopiedOrderedAssemblyProof455

section CopiedRCAssembleOrderedC
namespace RootcountCAssembly
open RootcountCPlan
theorem ordered_of (h1 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2 : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))) (h3 : FiberEstimate)
    (h4 : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2)) (h5 : Rootcount.Nb) (h6 : Rootcount.SLCard)
    (h7 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC)) : OrderedC := h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly

end CopiedRCAssembleOrderedC

section CopiedFullAssemblyProof457

/-! Proof of the frozen implication `((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C)` (node n81).
Witness: if `K` witnesses `OrderedC`, then `K + 150` witnesses `Rootcount.C`.
`(∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))` is not used: `swapTuple` is an involution on all of ℤ⁴. -/

namespace RootcountCPlan
open scoped BigOperators

theorem swapTuple_swapTuple457 (q : Quad) : swapTuple (swapTuple q) = q := by
  obtain ⟨u, c, v, d⟩ := q
  simp [swapTuple]

theorem swapTuple_injective457 : Function.Injective swapTuple := by
  intro x y h
  have h2 := congrArg swapTuple h
  rwa [swapTuple_swapTuple457, swapTuple_swapTuple457] at h2

theorem card_le_of_swap_image457 {X Y : Set Quad} (hY : Y.Finite)
    (h : swapTuple '' X ⊆ Y) : Nat.card X ≤ Nat.card Y := by
  rw [← Nat.card_image_of_injective swapTuple_injective457 X]
  exact Nat.card_mono hY h

/-- `errorScale D ≥ 1`: `m^(-1/100) ≥ m⁻¹` for `m = min A B ≥ 2`, and `A*B*S^2 ≥ m`. -/
theorem errorScale_ge_one457 (D : Data) : 1 ≤ errorScale D := by
  unfold errorScale
  have hA : 2 ≤ D.A := D.hA
  have hB : 2 ≤ D.B := D.hB
  have hS1 : (1 : ℝ) ≤ (D.S : ℝ) := by
    have h0 : D.S ≠ 0 := D.hS.ne_zero
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hm2 : 2 ≤ min D.A D.B := le_min hA hB
  have hm1 : (1 : ℝ) ≤ min D.A D.B := by linarith
  have hmpos : (0 : ℝ) < min D.A D.B := by linarith
  have hmB : min D.A D.B ≤ D.B := min_le_right _ _
  have hrp : (min D.A D.B) ^ (-1 : ℝ) ≤ (min D.A D.B) ^ (-(1/100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [Real.rpow_neg_one] at hrp
  have hS2 : (1 : ℝ) ≤ (D.S : ℝ) ^ 2 := by nlinarith
  have hAB0 : 0 ≤ D.A * D.B := mul_nonneg (by linarith) (by linarith)
  have hX : min D.A D.B ≤ D.A * D.B * (D.S : ℝ) ^ 2 := by
    have h2 : D.B ≤ D.A * D.B := by nlinarith
    have h3 : D.A * D.B ≤ D.A * D.B * (D.S : ℝ) ^ 2 := by nlinarith
    linarith
  have hinv0 : 0 ≤ (min D.A D.B)⁻¹ := inv_nonneg.mpr hmpos.le
  have hcancel : min D.A D.B * (min D.A D.B)⁻¹ = 1 := mul_inv_cancel₀ hmpos.ne'
  have key : 1 ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hX hinv0
    linarith
  have hX0 : 0 ≤ D.A * D.B * (D.S : ℝ) ^ 2 := mul_nonneg hAB0 (sq_nonneg _)
  calc (1 : ℝ) ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B)⁻¹ := key
    _ ≤ D.A * D.B * (D.S : ℝ) ^ 2 * (min D.A D.B) ^ (-(1/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrp hX0

/-- The main-term denominator is either `0` (then every main term is `0`) or at least `3/2`. -/
theorem denom_cases457 (S : ℕ) : (Real.pi ^ 2 / 6 * (Nat.card (SL S) : ℝ)) = 0 ∨
    3/2 ≤ Real.pi ^ 2 / 6 * (Nat.card (SL S) : ℝ) := by
  rcases Nat.eq_zero_or_pos (Nat.card (SL S)) with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℝ) ≤ (Nat.card (SL S) : ℝ) := by exact_mod_cast h
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpi2 : 9 < Real.pi ^ 2 := by nlinarith
    nlinarith

/-- Main-term shift when the third interval length moves by at most `δ = 1/(A*B)`. -/
theorem main_shift457 (A B L1 L2 l l' Q δ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hL1 : 0 ≤ L1) (hL1' : L1 ≤ 15) (hL2 : 0 ≤ L2) (hL2' : L2 ≤ 15)
    (hδ : δ = 1 / (A * B)) (hl : |l' - l| ≤ δ) (hQ : Q = 0 ∨ 3/2 ≤ Q) :
    |B * A * L2 * L1 * l' / Q - A * B * L1 * L2 * l / Q| ≤ 150 := by
  rcases hQ with hQ | hQ
  · simp [hQ]
  · have hQpos : 0 < Q := by linarith
    have hAB : 0 < A * B := mul_pos hA hB
    rw [show B * A * L2 * L1 * l' / Q - A * B * L1 * L2 * l / Q
        = (A * B) * (L1 * L2) * (l' - l) / Q by ring]
    rw [abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos]
    rw [abs_mul, abs_mul, abs_of_pos hAB, abs_of_nonneg (mul_nonneg hL1 hL2)]
    have hL : L1 * L2 ≤ 225 := by nlinarith
    have h1 : (A * B) * |l' - l| ≤ 1 := by
      calc (A * B) * |l' - l| ≤ (A * B) * δ := mul_le_mul_of_nonneg_left hl hAB.le
        _ = 1 := by rw [hδ, mul_one_div_cancel hAB.ne']
    have h2 : 0 ≤ (A * B) * |l' - l| := mul_nonneg hAB.le (abs_nonneg _)
    calc A * B * (L1 * L2) * |l' - l| = (L1 * L2) * ((A * B) * |l' - l|) := by ring
      _ ≤ 225 * 1 := mul_le_mul hL h1 h2 (by norm_num)
      _ ≤ 150 * Q := by linarith

theorem fullAssembly_proof457 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C) := by
  intro hFin _hComp hRes hInt hSand hOrd
  unfold OrderedC at hOrd
  obtain ⟨K, _hK, hOrdK⟩ := hOrd
  unfold Rootcount.C
  refine ⟨K + 150, ?_⟩
  intro A B hA hB S hS g0 a1 b1 a2 b2 a3 b3 ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    I1 I2 I3 hI1l hI1u hI2l hI2u hI3l hI3u hI3unit
  let D : Data :=
    { A := A, B := B, hA := hA, hB := hB, S := S, hS := hS, g0 := g0,
      a1 := a1, b1 := b1, a2 := a2, b2 := b2, a3 := a3, b3 := b3,
      ha1 := ha1, hab1 := hab1, hb1 := hb1, ha2 := ha2, hab2 := hab2, hb2 := hb2,
      ha3 := ha3, hab3 := hab3, hb3 := hb3, I1 := I1, I2 := I2, I3 := I3,
      hI1 := ⟨hI1l, hI1u⟩, hI2 := ⟨hI2l, hI2u⟩, hI3 := ⟨hI3l, hI3u⟩,
      hI3unit := hI3unit }
  have hI1box : I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans ha1 (hI1u hx).1, le_trans (hI1u hx).2 hb1⟩
  have hI2box : I2 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans ha2 (hI2u hx).1, le_trans (hI2u hx).2 hb2⟩
  have hfinD : (RootSet A B S g0 I1 I2 I3).Finite :=
    hFin A B (by linarith) (by linarith) S g0 I1 I2 I3 hI1box hI2box
  refine ⟨hfinD, ?_⟩
  have hE1 : 1 ≤ errorScale D := errorScale_ge_one457 D
  have hEeq : errorScale D = A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ)) := rfl
  -- reduce the goal to a statement about `D`
  suffices hmain : |(Nat.card (roots D) : ℝ) - mainTerm D| ≤ (K + 150) * errorScale D by
    have h2 : (K + 150) * errorScale D =
        (K + 150) * A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ)) := by
      rw [hEeq]; ring
    rw [h2] at hmain
    exact hmain
  rcases le_or_gt A B with hAB | hBA
  · -- the ordered case A ≤ B
    obtain ⟨_, h⟩ := hOrdK D hAB
    have hE0 : 0 ≤ errorScale D := by linarith
    calc |(Nat.card (roots D) : ℝ) - mainTerm D| ≤ K * errorScale D := h
      _ ≤ (K + 150) * errorScale D := by linarith
  · -- the swapped case B < A (source line 1155)
    obtain ⟨e, he, _⟩ := hRes S
    have hsw : SwappedClass g0 (e g0) := he g0
    have hABpos : 0 < A * B := mul_pos (by linarith) (by linarith)
    have hδ0 : (0 : ℝ) ≤ 1 / (A * B) := le_of_lt (one_div_pos.mpr hABpos)
    have hJ : Interval a3 b3 I3 := ⟨ha3, hab3, hb3, hI3l, hI3u, hI3unit⟩
    obtain ⟨hIn, hOut, hLin, hLout⟩ := hInt a3 b3 (1 / (A * B)) hδ0 I3 hJ
    obtain ⟨hIn1, hIn2, hIn3, hIn4, hIn5, hIn6⟩ := hIn
    obtain ⟨hOut1, hOut2, hOut3, hOut4, hOut5, hOut6⟩ := hOut
    let Din : Data :=
      { A := B, B := A, hA := hB, hB := hA, S := S, hS := hS, g0 := e g0,
        a1 := a2, b1 := b2, a2 := a1, b2 := b1,
        a3 := innerLeft a3 b3 (1 / (A * B)), b3 := innerRight a3 b3 (1 / (A * B)),
        ha1 := ha2, hab1 := hab2, hb1 := hb2, ha2 := ha1, hab2 := hab1, hb2 := hb1,
        ha3 := hIn1, hab3 := hIn2, hb3 := hIn3,
        I1 := I2, I2 := I1, I3 := inner a3 b3 (1 / (A * B)),
        hI1 := ⟨hI2l, hI2u⟩, hI2 := ⟨hI1l, hI1u⟩,
        hI3 := ⟨hIn4, hIn5⟩, hI3unit := hIn6 }
    let Dout : Data :=
      { A := B, B := A, hA := hB, hB := hA, S := S, hS := hS, g0 := e g0,
        a1 := a2, b1 := b2, a2 := a1, b2 := b1,
        a3 := outerLeft a3 b3 (1 / (A * B)), b3 := outerRight a3 b3 (1 / (A * B)),
        ha1 := ha2, hab1 := hab2, hb1 := hb2, ha2 := ha1, hab2 := hab1, hb2 := hb1,
        ha3 := hOut1, hab3 := hOut2, hb3 := hOut3,
        I1 := I2, I2 := I1, I3 := outer a3 b3 (1 / (A * B)),
        hI1 := ⟨hI2l, hI2u⟩, hI2 := ⟨hI1l, hI1u⟩,
        hI3 := ⟨hOut4, hOut5⟩, hI3unit := hOut6 }
    have hBA' : Din.A ≤ Din.B := hBA.le
    have hBA'' : Dout.A ≤ Dout.B := hBA.le
    obtain ⟨_, hIn_est⟩ := hOrdK Din hBA'
    obtain ⟨hfinOut, hOut_est⟩ := hOrdK Dout hBA''
    obtain ⟨hs1, hs2⟩ := hSand D (e g0) hsw
    have hcard1 : Nat.card (roots Din) ≤ Nat.card (roots D) :=
      card_le_of_swap_image457 (X := roots Din) (Y := roots D) hfinD hs1
    have hcard2 : Nat.card (roots D) ≤ Nat.card (roots Dout) :=
      card_le_of_swap_image457 (X := roots D) (Y := roots Dout) hfinOut hs2
    have hEin : errorScale Din = errorScale D := by
      show B * A * (S : ℝ) ^ 2 * (min B A) ^ (-(1/100 : ℝ)) =
        A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ))
      rw [min_comm, mul_comm B A]
    have hEout : errorScale Dout = errorScale D := by
      show B * A * (S : ℝ) ^ 2 * (min B A) ^ (-(1/100 : ℝ)) =
        A * B * (S : ℝ) ^ 2 * (min A B) ^ (-(1/100 : ℝ))
      rw [min_comm, mul_comm B A]
    have hQ := denom_cases457 S
    have hshiftIn : |mainTerm Din - mainTerm D| ≤ 150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (innerRight a3 b3 (1 / (A * B)) - innerLeft a3 b3 (1 / (A * B))) _ (1 / (A * B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLin hQ
    have hshiftOut : |mainTerm Dout - mainTerm D| ≤ 150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (outerRight a3 b3 (1 / (A * B)) - outerLeft a3 b3 (1 / (A * B))) _ (1 / (A * B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLout hQ
    rw [hEin] at hIn_est
    rw [hEout] at hOut_est
    have c1 : (Nat.card (roots Din) : ℝ) ≤ (Nat.card (roots D) : ℝ) := by
      exact_mod_cast hcard1
    have c2 : (Nat.card (roots D) : ℝ) ≤ (Nat.card (roots Dout) : ℝ) := by
      exact_mod_cast hcard2
    rw [abs_le] at hIn_est hOut_est hshiftIn hshiftOut ⊢
    obtain ⟨i1, i2⟩ := hIn_est
    obtain ⟨o1, o2⟩ := hOut_est
    obtain ⟨s1, s2⟩ := hshiftIn
    obtain ⟨t1, t2⟩ := hshiftOut
    constructor
    · linarith
    · linarith

end RootcountCPlan

end CopiedFullAssemblyProof457

section CopiedRCAssembleC
namespace RootcountCAssembly
open RootcountCPlan
theorem root_of (h1 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) (h3 : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e))
    (h4 : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)) (h5 : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))) (h6 : OrderedC)
    (h7 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C)) : Rootcount.C := h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly

end CopiedRCAssembleC


namespace RootcountCopies507

theorem source_n20 : Rootcount.SLCard :=
  RootcountSL.slCard

theorem source_n70 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) :=
  RootcountCPlan.finiteRoots_proof

theorem source_n77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) :=
  RootcountCPlan.swapCompletionProof

theorem source_n78 : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) :=
  RootcountCPlan.swapResidueProof

theorem source_n79 : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) :=
  RootcountCPlan.swapIntervalFactsProof

theorem source_n80 : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) :=
  RootcountSwap456.swapSandwich source_n77

theorem source_n73 : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) :=
  RootcountCPlan.fiberDecomposition_proof source_n70

theorem source_n60 : RootcountCPlan.RuBridge :=
  RootcountCPlan.ruBridge_proof

theorem source_n61 : RootcountCPlan.CanonicalRu :=
  RootcountCPlan.canonicalRu_proof source_n60

theorem source_n18 : Rootcount.Na :=
  Rootcount.NaProof.na

theorem source_n49 : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2) :=
  RootcountCPlan.tauCompare_proof

theorem source_n50 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m) :=
  RootcountCPlan.ordinaryDivisorPower_proof

theorem source_n51 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) :=
  RootcountCAssembly.tauPower_of source_n49 source_n50

theorem source_n15 : Rootcount.Orthogonality :=
  Rootcount.orthogonality_proof

theorem source_n16 : Rootcount.UnitInvariance :=
  Rootcount.unitInvariance_proof

theorem source_n17 : Rootcount.TmBound :=
  Rootcount.tmBound425

theorem source_n14 : Rootcount.K :=
  Rootcount.K_of_uses428 source_n15 source_n16 source_n17

theorem source_n53 : RootcountCPlan.TotientRatio :=
  RootcountCPlan.totientRatio_proof

theorem source_n66 : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK) :=
  RootcountJoins450.pointwiseFromK

theorem source_n64 : RootcountCPlan.PointwiseK :=
  RootcountCAssembly.pointwise_of source_n14 source_n53 source_n66

theorem source_n62 : RootcountCPlan.CRTReduction :=
  CRT440.main

theorem source_n63 : RootcountCPlan.GcdBounds :=
  RootcountCPlan.gcdBounds_proof

theorem source_n68 : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds) :=
  RootcountJoins450.allFromInputs

theorem source_n67 : RootcountCPlan.FullRuBounds :=
  RootcountCAssembly.fullRu_of source_n64 source_n51 source_n62 source_n63 source_n68

theorem source_n54 : RootcountCPlan.DFTBoxIdentity :=
  RootcountCPlan.dftBoxIdentity445

theorem source_n56 : RootcountCPlan.IntervalDFTBound :=
  RootcountCPlan.intervalDFTBound443

theorem source_n57 : RootcountCPlan.HarmonicGCD :=
  RootcountCPlan.harmonicGCD443

theorem source_n59 : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting) :=
  RootcountJoins450.weightedFromGeneric

theorem source_n58 : RootcountCPlan.WeightedCyclicCounting :=
  RootcountCAssembly.weighted_of source_n54 source_n56 source_n57 source_n59

theorem source_n69 : RootcountCPlan.LogAbsorption :=
  RootcountCPlan.logAbsorption_proof

theorem source_n72 : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate) :=
  RootcountFiber441.directFiberFromCounting

theorem source_n71 : RootcountCPlan.FiberEstimate :=
  RootcountCAssembly.fiber_of source_n60 source_n61 source_n18 source_n51 source_n67 source_n58 source_n69 source_n72

theorem source_n74 : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) :=
  RootcountCPlan.sumFiberErrors_proof

theorem source_n19 : Rootcount.Nb :=
  Rootcount.nb_main

theorem source_n76 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) → RootcountCPlan.FiberEstimate → (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) → Rootcount.Nb → Rootcount.SLCard → RootcountCPlan.OrderedC) :=
  RootcountCPlan.orderedAssembly_proof

theorem source_n75 : RootcountCPlan.OrderedC :=
  RootcountCAssembly.ordered_of source_n70 source_n73 source_n71 source_n74 source_n19 source_n20 source_n76

theorem source_n81 : ((∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) → (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) → (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) → (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) → (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) → RootcountCPlan.OrderedC → Rootcount.C) :=
  RootcountCPlan.fullAssembly_proof457

theorem source_n21 : Rootcount.C :=
  RootcountCAssembly.root_of source_n70 source_n77 source_n78 source_n79 source_n80 source_n75 source_n81

theorem target : Rootcount.C := source_n21

end RootcountCopies507
end


-- 原模块 RootClassEstimate479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassEstimate; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassEstimate : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ)
    (lam : (p : ℕ) → Option (ZMod p)) (a1 b1 a2 b2 a3 b3 : ℝ) (I1 I2 I3 : Set ℝ),
    2 ≤ A → 2 ≤ B → (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    1 ≤ a1 → a1 ≤ b1 → b1 ≤ 16 → 1 ≤ a2 → a2 ≤ b2 → b2 ≤ 2 → 0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 →
    Set.Ioo a1 b1 ⊆ I1 → I1 ⊆ Set.Icc a1 b1 → Set.Ioo a2 b2 ⊆ I2 → I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3 → I3 ⊆ Set.Icc a3 b3 → I3 ⊆ Set.Ico 0 1 →
    |(lineCount A B ν Sp lam I1 I2 I3 : ℝ) -
        A * B * (b1 - a1) * (b2 - a2) * (b3 - a3) / (Real.pi ^ 2 / 6) *
          ∏ p ∈ Sp, ((p : ℝ) + 1)⁻¹| ≤
      C0 * A * B * (modulus Sp : ℝ) ^ 4 * (min A B) ^ (-(1 / 100 : ℝ))

end RootDecomp479
end


-- 原模块 ClassEstimateFrom504
section
namespace ClassEstimateFrom504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma card_bound (Sp : Finset ℕ) : (∏ p ∈ Sp,p*(p-1)) ≤ (modulus Sp)^2 := by
  calc
    _ ≤ ∏ p ∈ Sp,p^2 := Finset.prod_le_prod (fun p _ => by
      simpa [sq] using Nat.mul_le_mul_left p (Nat.sub_le p 1))
    _ = (modulus Sp)^2 := by rw [modulus,Finset.prod_pow]

 theorem estimate (h64 : RootDecomp479.ClassAlgebra) (h65 : RootDecomp479.ClassPartition)
    (hC : Rootcount.C) : RootDecomp479.ClassEstimate := by
  obtain ⟨C,hC⟩ := hC
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro A B ν Sp lam a1 b1 a2 b2 a3 b3 I1 I2 I3 hA hB hp
    ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3 hIo1 hIc1 hIo2 hIc2 hIo3 hIc3 hI3
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hI1 : I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨ha1.trans (hIc1 hx).1,(hIc1 hx).2.trans hb1⟩
  have hI2 : I2 ⊆ Set.Icc 1 2 := fun x hx =>
    ⟨ha2.trans (hIc2 hx).1,(hIc2 hx).2.trans hb2⟩
  obtain ⟨hsq,hfinite,hcard,hdensity⟩ := h64 ν Sp lam hp
  obtain ⟨hc,hpartition⟩ := h65 A B ν Sp lam I1 I2 I3 hAp hBp hp hI1 hI2 hI3
  letI : Fintype (classes Sp ν lam) := hc.fintype
  let G := hc.toFinset
  let D : ℝ := Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp)))
  let M : ℝ := A*B*(b1-a1)*(b2-a2)*(b3-a3)/(Real.pi^2/6)
  let E : ℝ := max C 0*A*B*(modulus Sp : ℝ)^2*(min A B)^(-(1/100 : ℝ))
  have hG : (G.card : ℝ) = Nat.card (classes Sp ν lam) := by
    have hn : G.card = Nat.card (classes Sp ν lam) := by
      rw [Nat.card_eq_fintype_card]
      exact Set.toFinset_card (classes Sp ν lam)
    exact_mod_cast hn
  have hsum : (lineCount A B ν Sp lam I1 I2 I3 : ℝ) =
      ∑ g ∈ G,(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ) := by
    exact_mod_cast hpartition
  have hlocal (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :
      |(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D| ≤ E := by
    have h := (hC A B hA hB (modulus Sp) hsq g a1 b1 a2 b2 a3 b3
      ha1 hab1 hb1 ha2 hab2 (by linarith) ha3 hab3 hb3 I1 I2 I3
      hIo1 hIc1 hIo2 hIc2 hIo3 hIc3 hI3).2
    have hmain : A*B*(b1-a1)*(b2-a2)*(b3-a3)/
        (Real.pi^2/6*(Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) : ℝ)) = M/D := by
      dsimp [M,D]
      rw [div_mul_eq_div_div]
    rw [hmain] at h
    apply h.trans
    dsimp [E]
    gcongr
    exact le_max_left C 0
  have hGc : (G.card : ℝ) ≤ (modulus Sp : ℝ)^2 := by
    rw [hG,hcard]
    exact_mod_cast card_bound Sp
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  change |(lineCount A B ν Sp lam I1 I2 I3 : ℝ)-M*_| ≤ _
  calc
    _ = |∑ g ∈ G,((Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D)| := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,hsum]
      congr 1
      rw [nsmul_eq_mul,hG]
      dsimp [D] at hdensity ⊢
      rw [← hdensity]
      ring
    _ ≤ ∑ g ∈ G,|(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ G,E := Finset.sum_le_sum (fun g _ => hlocal g)
    _ = (G.card : ℝ)*E := by simp
    _ ≤ (modulus Sp : ℝ)^2*E := mul_le_mul_of_nonneg_right hGc hE
    _ = _ := by dsimp [E];ring
end ClassEstimateFrom504
end


-- 原模块 RootGoodConst479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen GoodConst; source/hypothesis/edge map and proof price: REPORT479.md. -/
def GoodConst : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (Pmax : ℝ) (z : Vec) (G : Finset (Site X)),
    ν ≠ 0 → 1 ≤ k.Y → 1 ≤ Pmax → Primitive z → IsG (setup X) G →
    (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) →
    ∃ Bp : Finset ℝ,
      Bp.card ≤ (2 * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1) * (X.K + 1) *
        (2 * (256 * ν.natAbs * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1)) ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
        (∀ r ∈ Set.Ico a b, 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16) →
        (∀ r ∈ Set.Ico a b, r ∉ Bp) →
        ∀ r ∈ Set.Ico a b, ∀ r' ∈ Set.Ico a b,
          ((Test1r X k G (rhoR ν r z) ∧ Test2r X G (rhoR ν r z)) ↔
            (Test1r X k G (rhoR ν r' z) ∧ Test2r X G (rhoR ν r' z)))

end RootDecomp479
end


-- 原模块 GoodConstProof505
section
/-! Gate proof of n68 GoodConst.
Route: every atom `c < dZ (m ρ(r))` or `c ≤ dZ (m ρ(r))` of the two tests has an integer multiplier
`|m| ≤ N` and a threshold in the `K+1`-element set `Cfin`. For each `(m, c, σ)` the breakpoints
`{r ∈ window : m ρ(r) - σ c ∈ ℤ}` number at most `256 |ν| |m| + 1` (ρ is injective with
`|ρ r - ρ r'| ≤ 256 |ν| |r - r'|` on the τ-window, from `det(z, wc z) = 1`). On a slab free of all
breakpoints every atom is constant (IVT for the continuous `dZ ∘ (m ρ)`), hence so are both tests,
by congruence through their quantifiers (no reasoning about the sets `E` is needed). -/

namespace GoodConstProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479

/-! ## `dZ` -/

lemma dZ_le (x y : ℝ) : dZ x ≤ |x - y| + dZ y := by
  unfold dZ
  calc |x - (round x : ℝ)| ≤ |x - ((round y : ℤ) : ℝ)| := round_le x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

lemma dZ_cont : Continuous dZ := by
  have hL : LipschitzWith 1 dZ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · have := dZ_le y x
      rw [abs_sub_comm] at this
      linarith
    · have := dZ_le x y
      linarith
  exact hL.continuous

lemma dZ_eq (x c : ℝ) (h : dZ x = c) :
    (∃ j : ℤ, x - 1 * c = j) ∨ (∃ j : ℤ, x - (-1) * c = j) := by
  unfold dZ at h
  have hc : 0 ≤ c := h ▸ abs_nonneg _
  rcases (abs_eq hc).mp h with h1 | h1
  · left; exact ⟨round x, by linarith⟩
  · right; exact ⟨round x, by linarith⟩

/-! ## The root slope `ρ` -/

lemma rho_num (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ) :
    tau ((ν : ℝ) * r) (wc z) * tau ((ν : ℝ) * r') z - tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') (wc z) =
      -((ν : ℝ) * (r - r')) := by
  have hg := Int.gcd_eq_gcd_ab z.1 z.2
  have h1 : z.1 * Int.gcdA z.1 z.2 + z.2 * Int.gcdB z.1 z.2 = 1 := by
    rw [← hg]; exact_mod_cast hz
  have hdet : (z.1 : ℝ) * (Int.gcdA z.1 z.2 : ℝ) + (z.2 : ℝ) * (Int.gcdB z.1 z.2 : ℝ) = 1 := by
    exact_mod_cast h1
  simp only [tau, wc]
  push_cast
  linear_combination (-(ν : ℝ) * (r - r')) * hdet

lemma rho_diff (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (h1 : tau ((ν : ℝ) * r) z ≠ 0) (h2 : tau ((ν : ℝ) * r') z ≠ 0) :
    rhoR ν r z - rhoR ν r' z =
      -((ν : ℝ) * (r - r')) / (tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z) := by
  unfold rhoR
  rw [div_sub_div _ _ h1 h2, rho_num ν z hz r r']

lemma rho_lip (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (hr : 1 / 16 ≤ tau ((ν : ℝ) * r) z) (hr' : 1 / 16 ≤ tau ((ν : ℝ) * r') z) :
    |rhoR ν r z - rhoR ν r' z| ≤ 256 * |(ν : ℝ)| * |r - r'| := by
  have p1 : 0 < tau ((ν : ℝ) * r) z := by linarith
  have p2 : 0 < tau ((ν : ℝ) * r') z := by linarith
  rw [rho_diff ν z hz r r' p1.ne' p2.ne', abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos p1 p2),
    div_le_iff₀ (mul_pos p1 p2)]
  have hp : 1 / 256 ≤ tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z := by nlinarith
  have h0 : 0 ≤ |(ν : ℝ)| * |r - r'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

lemma rho_inj (ν : ℤ) (hν : ν ≠ 0) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (hr : 1 / 16 ≤ tau ((ν : ℝ) * r) z) (hr' : 1 / 16 ≤ tau ((ν : ℝ) * r') z)
    (h : rhoR ν r z = rhoR ν r' z) : r = r' := by
  have p1 : 0 < tau ((ν : ℝ) * r) z := by linarith
  have p2 : 0 < tau ((ν : ℝ) * r') z := by linarith
  have e := rho_diff ν z hz r r' p1.ne' p2.ne'
  rw [h, sub_self] at e
  have hd : tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z ≠ 0 := (mul_pos p1 p2).ne'
  have e2 : (ν : ℝ) * (r - r') = 0 := by
    rcases div_eq_zero_iff.mp e.symm with h' | h'
    · linarith
    · exact absurd h' hd
  have hν' : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
  have := (mul_eq_zero.mp e2).resolve_left hν'
  linarith

lemma rho_contOn (ν : ℤ) (z : Vec) (s : Set ℝ) (hs : ∀ t ∈ s, tau ((ν : ℝ) * t) z ≠ 0) :
    ContinuousOn (fun t => rhoR ν t z) s := by
  unfold rhoR
  have hc (w : Vec) : ContinuousOn (fun t : ℝ => tau ((ν : ℝ) * t) w) s := by
    unfold tau
    fun_prop
  exact (hc (wc z)).div (hc z) hs

/-! ## Counting integers of bounded spread -/

lemma int_card (T : Set ℤ) (L : ℕ) (h : ∀ j ∈ T, ∀ j' ∈ T, j' - j ≤ L) :
    T.Finite ∧ T.ncard ≤ L + 1 := by
  rcases T.eq_empty_or_nonempty with hT | ⟨j0, hj0⟩
  · subst hT; simp
  · obtain ⟨jm, hjm, hmin⟩ := Int.exists_least_of_bdd
      ⟨j0 - L, fun j hj => by have := h j hj j0 hj0; linarith⟩ ⟨j0, hj0⟩
    have hsub : T ⊆ (Finset.Icc jm (jm + L) : Set ℤ) := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hmin j hj, by have := h jm hjm j hj; linarith⟩
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc T.ncard ≤ ((Finset.Icc jm (jm + L) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc jm (jm + L)).card := Set.ncard_coe_finset _
      _ = L + 1 := by rw [Int.card_Icc]; omega

/-! ## Breakpoints of one atom -/

/-- `r` in the τ-window with `m ρ(r) - σ c ∈ ℤ` (empty for `m = 0`). -/
def BS (ν : ℤ) (z : Vec) (m : ℤ) (c σ : ℝ) : Set ℝ :=
  {r | m ≠ 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16 ∧
    ∃ j : ℤ, (m : ℝ) * rhoR ν r z - σ * c = j}

lemma mem_BS {ν : ℤ} {z : Vec} {m : ℤ} {c σ r : ℝ} :
    r ∈ BS ν z m c σ ↔ (m ≠ 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧
      tau ((ν : ℝ) * r) z ≤ 16 ∧ ∃ j : ℤ, (m : ℝ) * rhoR ν r z - σ * c = j) := Iff.rfl

lemma BS_fin (ν : ℤ) (hν : ν ≠ 0) (z : Vec) (hz : Primitive z) (m : ℤ) (c σ : ℝ) :
    (BS ν z m c σ).Finite ∧ (BS ν z m c σ).ncard ≤ 256 * ν.natAbs * m.natAbs + 1 := by
  obtain ⟨ψ, hψd⟩ : ∃ ψ : ℝ → ℤ, ∀ r, ψ r = round ((m : ℝ) * rhoR ν r z - σ * c) :=
    ⟨_, fun _ => rfl⟩
  have hψ : ∀ r ∈ BS ν z m c σ, ((ψ r : ℤ) : ℝ) = (m : ℝ) * rhoR ν r z - σ * c := by
    intro r hr
    obtain ⟨-, -, -, -, -, j, hj⟩ := mem_BS.mp hr
    rw [hψd, hj, round_intCast]
  have hinj : Set.InjOn ψ (BS ν z m c σ) := by
    intro r hr r' hr' he
    have e1 := hψ r hr
    have e2 := hψ r' hr'
    have hr1 := mem_BS.mp hr
    have hr2 := mem_BS.mp hr'
    have hmul : (m : ℝ) * rhoR ν r z = (m : ℝ) * rhoR ν r' z := by
      have : ((ψ r : ℤ) : ℝ) = ((ψ r' : ℤ) : ℝ) := by rw [he]
      linarith
    have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr1.1
    exact rho_inj ν hν z hz r r' hr1.2.2.2.1 hr2.2.2.2.1 (mul_left_cancel₀ hm hmul)
  have hdiam : ∀ j ∈ ψ '' BS ν z m c σ, ∀ j' ∈ ψ '' BS ν z m c σ,
      j' - j ≤ ((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    have e1 := hψ r hr
    have e2 := hψ r' hr'
    have hr1 := mem_BS.mp hr
    have hr2 := mem_BS.mp hr'
    have hl := rho_lip ν z hz r' r hr2.2.2.2.1 hr1.2.2.2.1
    have hrr : |r' - r| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hr1.2.1, hr1.2.2.1, hr2.2.1, hr2.2.2.1]
    have key : ((ψ r' - ψ r : ℤ) : ℝ) ≤ (((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) : ℝ) := by
      have ec : (((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) : ℝ) = 256 * |(ν : ℝ)| * |(m : ℝ)| := by
        push_cast; rfl
      rw [ec, Int.cast_sub, e1, e2]
      have : (m : ℝ) * rhoR ν r' z - σ * c - ((m : ℝ) * rhoR ν r z - σ * c) =
          (m : ℝ) * (rhoR ν r' z - rhoR ν r z) := by ring
      rw [this]
      calc (m : ℝ) * (rhoR ν r' z - rhoR ν r z) ≤ |(m : ℝ) * (rhoR ν r' z - rhoR ν r z)| :=
            le_abs_self _
        _ = |(m : ℝ)| * |rhoR ν r' z - rhoR ν r z| := abs_mul _ _
        _ ≤ |(m : ℝ)| * (256 * |(ν : ℝ)| * |r' - r|) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
        _ ≤ |(m : ℝ)| * (256 * |(ν : ℝ)| * 1) := by gcongr
        _ = 256 * |(ν : ℝ)| * |(m : ℝ)| := by ring
    exact_mod_cast key
  obtain ⟨hf, hc⟩ := int_card _ _ hdiam
  refine ⟨Set.Finite.of_finite_image hf hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact hc

/-! ## One atom is constant on a breakpoint-free slab -/

lemma atom_const (ν : ℤ) (z : Vec) (m : ℤ) (c a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hτ : ∀ r ∈ Set.Ico a b, 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16)
    (hB : ∀ r ∈ Set.Ico a b, r ∉ BS ν z m c 1 ∧ r ∉ BS ν z m c (-1))
    (r r' : ℝ) (hr : r ∈ Set.Ico a b) (hr' : r' ∈ Set.Ico a b) (hle : r ≤ r') :
    (c < dZ ((m : ℝ) * rhoR ν r z) ↔ c < dZ ((m : ℝ) * rhoR ν r' z)) ∧
      (c ≤ dZ ((m : ℝ) * rhoR ν r z) ↔ c ≤ dZ ((m : ℝ) * rhoR ν r' z)) := by
  by_cases hm : m = 0
  · subst hm; simp
  have hsub : Set.Icc r r' ⊆ Set.Ico a b := fun t ht =>
    ⟨le_trans hr.1 ht.1, lt_of_le_of_lt ht.2 hr'.2⟩
  have hcont : ContinuousOn (fun t => dZ ((m : ℝ) * rhoR ν t z)) (Set.Icc r r') :=
    dZ_cont.comp_continuousOn (continuousOn_const.mul (rho_contOn ν z _ (fun t ht => by
      have := (hτ t (hsub ht)).1
      exact (show (0 : ℝ) < tau ((ν : ℝ) * t) z by linarith).ne')))
  have hno : ∀ t ∈ Set.Icc r r', dZ ((m : ℝ) * rhoR ν t z) ≠ c := by
    intro t ht he
    have ht' := hsub ht
    rcases dZ_eq _ _ he with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (hB t ht').1 (mem_BS.mpr ⟨hm, le_trans ha ht'.1, by linarith [ht'.2],
        (hτ t ht').1, (hτ t ht').2, j, hj⟩)
    · exact (hB t ht').2 (mem_BS.mpr ⟨hm, le_trans ha ht'.1, by linarith [ht'.2],
        (hτ t ht').1, (hτ t ht').2, j, hj⟩)
  refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle hcont ⟨h2, h1.le⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hcont ⟨h2, h1.le⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle hcont ⟨h2.le, h1⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hcont ⟨h2.le, h1⟩
    exact hno t ht hft

/-! ## Multiplier bounds -/

lemma val_le (X : Data) (Pmax : ℝ) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (q : Site X) :
    val q ≤ ⌈Pmax⌉₊ := by
  have h1 : q.2.1 ∈ X.band q.1 := (Finset.mem_filter.mp q.2.2).1
  exact Nat.cast_le.mp (le_trans (hband q.1 q.2.1 h1) (Nat.le_ceil Pmax))

lemma P_le (X : Data) (Pmax : ℝ) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (i : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i) : p ≤ ⌈Pmax⌉₊ := by
  have h1 : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  exact Nat.cast_le.mp (le_trans (hband i p h1) (Nat.le_ceil Pmax))

lemma card_G (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    G.card = X.K * X.J + X.K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
      ({a ∈ G | a.fst = i} : Finset (Site X)).card = X.J + 1 := fun i _ => hG i
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma omission_le (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) (Pmax : ℝ)
    (hP : 1 ≤ Pmax) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (Dd : ℕ)
    (hD : IsOmission X G Dd) : Dd ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := by
  obtain ⟨o, -, rfl⟩ := hD
  have h1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  calc ∏ q ∈ G \ Finset.univ.image o, val q ≤ ∏ q ∈ G \ Finset.univ.image o, ⌈Pmax⌉₊ :=
        Finset.prod_le_prod' (fun q _ => val_le X Pmax hband q)
    _ = ⌈Pmax⌉₊ ^ (G \ Finset.univ.image o).card := Finset.prod_const _
    _ ≤ ⌈Pmax⌉₊ ^ G.card := Nat.pow_le_pow_right h1 (Finset.card_le_card Finset.sdiff_subset)
    _ = ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := by rw [card_G X G hG]

lemma tuple_le (X : Data) (Pmax : ℝ) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (I : Finset (Fin X.K)) (istar : Fin X.K)
    (x y : Fin X.K → ℕ) (hx : x ∈ TfTuples X I) (hy : y ∈ ZTuples X I istar) :
    (∏ i, y i) * (∏ i, x i) ≤ ⌈Pmax⌉₊ ^ X.K := by
  have h1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  rw [← Finset.prod_mul_distrib]
  calc ∏ i, y i * x i ≤ ∏ _i : Fin X.K, ⌈Pmax⌉₊ := by
        apply Finset.prod_le_prod'
        intro i _
        have hxi := Fintype.mem_piFinset.mp hx i
        have hyi := Fintype.mem_piFinset.mp hy i
        by_cases hI : i ∈ I
        · rw [ite_eq_left hI, Finset.mem_singleton] at hxi
          rw [hxi, mul_one]
          by_cases hs : i ∈ I ∧ i ≠ istar
          · rw [ite_eq_left hs] at hyi
            exact P_le X Pmax hband i _ hyi
          · rw [ite_eq_right hs, Finset.mem_singleton] at hyi
            rw [hyi]; exact h1
        · rw [ite_eq_right hI] at hxi
          rw [ite_eq_right (fun h => hI h.1), Finset.mem_singleton] at hyi
          rw [hyi, one_mul]
          exact P_le X Pmax hband i _ hxi
    _ = ⌈Pmax⌉₊ ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Assembly -/

theorem goodConst : GoodConst := by
  intro X k ν Pmax z G hν hY hP hz hG hband
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) := ⟨_, rfl⟩
  rw [← hN]
  have hP1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  have hY1 : 1 ≤ ⌈k.Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈k.Y⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hY (Nat.le_ceil k.Y))
    exact_mod_cast this.ne')
  -- multiplier bounds against `N`
  have hNP : ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) ≤ N := by
    rw [hN]; exact Nat.le_mul_of_pos_left _ hY1
  obtain ⟨Cfin, hCfin⟩ : ∃ C : Finset ℝ, C = insert (k.Y ^ (-0.7 : ℝ))
      (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i)))) := ⟨_, rfl⟩
  obtain ⟨Idx, hIdx⟩ : ∃ I : Finset (ℤ × ℝ × ℝ),
      I = Finset.Icc (-(N : ℤ)) N ×ˢ Cfin ×ˢ ({1, -1} : Finset ℝ) := ⟨_, rfl⟩
  have hfin : ∀ t : ℤ × ℝ × ℝ, (BS ν z t.1 t.2.1 t.2.2).Finite := fun t =>
    (BS_fin ν hν z hz _ _ _).1
  refine ⟨Idx.biUnion (fun t => (hfin t).toFinset), ?_, ?_⟩
  · -- the cardinality bound
    have hC : Cfin.card ≤ X.K + 1 := by
      rw [hCfin]
      calc (insert (k.Y ^ (-0.7 : ℝ))
            (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i))))).card
          ≤ (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i)))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin X.K)).card + 1 := by
            gcongr; exact Finset.card_image_le
        _ = X.K + 1 := by rw [Finset.card_univ, Fintype.card_fin]
    have hI : Idx.card ≤ (2 * N + 1) * (X.K + 1) * 2 := by
      rw [hIdx, Finset.card_product, Finset.card_product, Int.card_Icc]
      have h3 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h3]
      calc (2 * N + 1) * (Cfin.card * ({1, -1} : Finset ℝ).card) ≤ (2 * N + 1) * ((X.K + 1) * 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Finset.card_le_two)
        _ = (2 * N + 1) * (X.K + 1) * 2 := by ring
    calc (Idx.biUnion (fun t => (hfin t).toFinset)).card
        ≤ ∑ t ∈ Idx, (hfin t).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Idx, (256 * ν.natAbs * N + 1) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [← Set.ncard_eq_toFinset_card _ (hfin t)]
        have h1 := (BS_fin ν hν z hz t.1 t.2.1 t.2.2).2
        have h2 : t.1.natAbs ≤ N := by
          rw [hIdx] at ht
          have := (Finset.mem_product.mp ht).1
          rw [Finset.mem_Icc] at this
          omega
        have : 256 * ν.natAbs * t.1.natAbs ≤ 256 * ν.natAbs * N := Nat.mul_le_mul_left _ h2
        omega
      _ = Idx.card * (256 * ν.natAbs * N + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((2 * N + 1) * (X.K + 1) * 2) * (256 * ν.natAbs * N + 1) := Nat.mul_le_mul_right _ hI
      _ = (2 * N + 1) * (X.K + 1) * (2 * (256 * ν.natAbs * N + 1)) := by ring
  · intro a b ha hb hτ hB r hr r' hr'
    have hnot : ∀ m : ℤ, m.natAbs ≤ N → ∀ c ∈ Cfin, ∀ t ∈ Set.Ico a b,
        t ∉ BS ν z m c 1 ∧ t ∉ BS ν z m c (-1) := by
      intro m hm c hc t ht
      have hmI : m ∈ Finset.Icc (-(N : ℤ)) N := by rw [Finset.mem_Icc]; omega
      constructor
      · intro hmem
        apply hB t ht
        rw [Finset.mem_biUnion]
        refine ⟨(m, c, 1), ?_, (Set.Finite.mem_toFinset _).mpr hmem⟩
        rw [hIdx]
        exact Finset.mem_product.mpr ⟨hmI, Finset.mem_product.mpr ⟨hc, by simp⟩⟩
      · intro hmem
        apply hB t ht
        rw [Finset.mem_biUnion]
        refine ⟨(m, c, -1), ?_, (Set.Finite.mem_toFinset _).mpr hmem⟩
        rw [hIdx]
        exact Finset.mem_product.mpr ⟨hmI, Finset.mem_product.mpr ⟨hc, by simp⟩⟩
    have hatom : ∀ m : ℤ, m.natAbs ≤ N → ∀ c ∈ Cfin,
        (c < dZ ((m : ℝ) * rhoR ν r z) ↔ c < dZ ((m : ℝ) * rhoR ν r' z)) ∧
          (c ≤ dZ ((m : ℝ) * rhoR ν r z) ↔ c ≤ dZ ((m : ℝ) * rhoR ν r' z)) := by
      intro m hm c hc
      rcases le_total r r' with hle | hle
      · exact atom_const ν z m c a b ha hb hτ (hnot m hm c hc) r r' hr hr' hle
      · have := atom_const ν z m c a b ha hb hτ (hnot m hm c hc) r' r hr' hr hle
        exact ⟨this.1.symm, this.2.symm⟩
    have hc1 : k.Y ^ (-0.7 : ℝ) ∈ Cfin := by rw [hCfin]; exact Finset.mem_insert_self _ _
    have hc2 : ∀ i : Fin X.K, 100 * Real.exp (-(X.w i)) ∈ Cfin := fun i => by
      rw [hCfin]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hT1 : Test1r X k G (rhoR ν r z) ↔ Test1r X k G (rhoR ν r' z) := by
      unfold Test1r
      refine forall_congr' fun Dd => forall_congr' fun hDd => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun ℓ => forall_congr' fun _ =>
          forall_congr' fun hℓ2 => ?_
      have hℓ : ℓ ≤ ⌈k.Y⌉₊ := by
        have h1 : k.Y ^ (0.2 : ℝ) ≤ k.Y := by
          calc k.Y ^ (0.2 : ℝ) ≤ k.Y ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
            _ = k.Y := Real.rpow_one _
        exact Nat.cast_le.mp (le_trans hℓ2 (le_trans h1 (Nat.le_ceil k.Y)))
      have hD := omission_le X G hG Pmax hP hband Dd hDd
      have hm : (((ℓ * Dd : ℕ) : ℤ)).natAbs ≤ N := by
        rw [Int.natAbs_natCast]
        calc ℓ * Dd ≤ ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := Nat.mul_le_mul hℓ hD
          _ ≤ ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by omega))
          _ = N := hN.symm
      have e : ∀ x : ℝ, (ℓ : ℝ) * (Dd : ℝ) * x = ((((ℓ * Dd : ℕ) : ℤ)) : ℝ) * x := fun x => by
        push_cast; ring
      rw [e, e]
      exact (hatom _ hm _ hc1).1
    have hT2 : Test2r X G (rhoR ν r z) ↔ Test2r X G (rhoR ν r' z) := by
      unfold Test2r
      refine forall_congr' fun I => forall_congr' fun hI => exists_congr fun E =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
          forall_congr' fun hx => forall_congr' fun _ => forall_congr' fun Dd =>
            forall_congr' fun Dd' => forall_congr' fun hD => forall_congr' fun hD' =>
              forall_congr' fun y => forall_congr' fun hy => forall_congr' fun y' =>
                forall_congr' fun hy' => forall_congr' fun _ => ?_
      have b1 := omission_le X G hG Pmax hP hband Dd hD
      have b2 := omission_le X G hG Pmax hP hband Dd' hD'
      have t1 := tuple_le X Pmax hP hband I (I.max' hI) x y hx hy
      have t2 := tuple_le X Pmax hP hband I (I.max' hI) x y' hx hy'
      have hexp : ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K =
          ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) := by rw [← pow_add]; ring_nf
      have hA : Dd * (∏ i, y i) * (∏ i, x i) ≤ N := by
        calc Dd * (∏ i, y i) * (∏ i, x i) = Dd * ((∏ i, y i) * (∏ i, x i)) := by ring
          _ ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K := Nat.mul_le_mul b1 t1
          _ ≤ N := by rw [hexp]; exact hNP
      have hB' : Dd' * (∏ i, y' i) * (∏ i, x i) ≤ N := by
        calc Dd' * (∏ i, y' i) * (∏ i, x i) = Dd' * ((∏ i, y' i) * (∏ i, x i)) := by ring
          _ ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K := Nat.mul_le_mul b2 t2
          _ ≤ N := by rw [hexp]; exact hNP
      have hm : ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)) *
          ((∏ i, x i : ℕ) : ℤ)).natAbs ≤ N := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hsub : (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)).natAbs ≤
            max (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) := by omega
        calc (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)).natAbs * (∏ i, x i)
            ≤ max (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) * (∏ i, x i) := Nat.mul_le_mul_right _ hsub
          _ ≤ N := by
              rcases le_total (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) with h | h
              · rw [max_eq_right h]; exact hB'
              · rw [max_eq_left h]; exact hA
      have e : ∀ w : ℝ, (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
          (∏ i, x i : ℕ) * w =
          (((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)) *
            ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ) * w := fun w => by
        push_cast; ring
      rw [e, e]
      exact (hatom _ hm _ (hc2 _)).2
    exact and_congr hT1 hT2

end GoodConstProof505
end


-- 原模块 RootSandwich479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen Sandwich; source/hypothesis/edge map and proof price: REPORT479.md. -/
def Sandwich : Prop :=
  ∀ (ν : ℤ) (A B Z2 a δ : ℝ) (n : ℕ) (z : Fin n → Vec),
    0 < A → 0 < B → 0 < δ → 0 ≤ Z2 → (∀ j, |((z j).2 : ℝ)| ≤ Z2) →
    (∀ j, ∀ r ∈ Set.Ico a (a + δ),
      1 / 16 ≤ tau ((ν : ℝ) * r) (z j) ∧ tau ((ν : ℝ) * r) (z j) ≤ 16) →
    ∃ sI tI sO tO : ℝ × ℝ,
      1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
      sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
      (∀ r ∈ Set.Ico a (a + δ), ∀ s ∈ Set.Icc sI.1 sI.2, ∀ t0 ∈ Set.Icc tI.1 tI.2,
        ∀ j, InW A B (gEr ν A B s t0 r (z j))) ∧
      (∀ r ∈ Set.Ico a (a + δ), ∀ s t0 : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
        (∀ j, InW A B (gEr ν A B s t0 r (z j))) → s ∈ Set.Icc sO.1 sO.2 ∧ t0 ∈ Set.Icc tO.1 tO.2) ∧
      max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) ≤
        4 * (4096 * |(ν : ℝ)| * Z2 * δ) +
          60 * (512 * |(ν : ℝ)| * Z2 * δ + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
          16 * (4096 * |(ν : ℝ)| * Z2 * δ) * (512 * |(ν : ℝ)| * Z2 * δ + 16 * |(ν : ℝ)| * Z2 / (A * B))

end RootDecomp479
end


-- 原模块 SandwichProof505
section
/-! Gate proof of n69 Sandwich.
Construction: reference point `r = a`, `φ_j = 1/τ_j(a)`, `h = 256 |ν| Z2 δ`, `C = 16 |ν| Z2/(A B)`.
On the slab `|1/τ_j(r) - φ_j| ≤ h`; the `t`-correction `ν z_2/(A s)` is at most `B C τ` in absolute value.
Outer: `s ∈ [max(1, φ_j - h), min(16, 16(φ_j + h))]`, `t ∈ [max(1, φ_j - h - C), min(2, 2φ_j + 2h + C)]`.
Inner: `s ∈ [max(1, φ_j + h), min(16, 16(φ_j - h))]`, `t ∈ [max(1, φ_j + h + C), min(2, 2φ_j - 2h - C)]`.
Area gap `≤ 15 (6h + 4C) + 34 h = 124 h + 60 C`, below the frozen bound. -/

namespace SandwichProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479

lemma fmax_ge_b {n : ℕ} (b : ℝ) (f : Fin n → ℝ) : b ≤ Finset.univ.fold max b f :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

lemma fmax_ge {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (j : Fin n) : f j ≤ Finset.univ.fold max b f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)

lemma fmax_le {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (c : ℝ) (hb : b ≤ c) (hf : ∀ j, f j ≤ c) :
    Finset.univ.fold max b f ≤ c :=
  (Finset.fold_max_le _).2 ⟨hb, fun j _ => hf j⟩

lemma fmin_le_b {n : ℕ} (b : ℝ) (f : Fin n → ℝ) : Finset.univ.fold min b f ≤ b :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

lemma fmin_le {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (j : Fin n) : Finset.univ.fold min b f ≤ f j :=
  (Finset.fold_min_le _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)

lemma le_fmin {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (c : ℝ) (hb : c ≤ b) (hf : ∀ j, c ≤ f j) :
    c ≤ Finset.univ.fold min b f :=
  (Finset.le_fold_min _).2 ⟨hb, fun j _ => hf j⟩

/-- `τ` moves by at most `|ν| Z2 δ` on the slab. -/
lemma tau_var {ν : ℤ} {Z2 a δ r : ℝ} {z : Vec} (hz : |((z.2 : ℤ) : ℝ)| ≤ Z2)
    (hr : r ∈ Set.Ico a (a + δ)) (hδ : 0 < δ) :
    |tau ((ν : ℝ) * r) z - tau ((ν : ℝ) * a) z| ≤ |(ν : ℝ)| * Z2 * δ := by
  have e : tau ((ν : ℝ) * r) z - tau ((ν : ℝ) * a) z = -((ν : ℝ) * (r - a) * ((z.2 : ℤ) : ℝ)) := by
    unfold tau; ring
  rw [e, abs_neg, abs_mul, abs_mul]
  have h1 : |r - a| ≤ δ := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  calc |(ν : ℝ)| * |r - a| * |((z.2 : ℤ) : ℝ)| ≤ |(ν : ℝ)| * δ * |((z.2 : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
    _ ≤ |(ν : ℝ)| * δ * Z2 := mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) hδ.le)
    _ = |(ν : ℝ)| * Z2 * δ := by ring

/-- `1/τ` moves by at most `256 u` when `τ` moves by `u` inside `[1/16, 16]`. -/
lemma inv_var {τr τa u : ℝ} (hr1 : 1 / 16 ≤ τr) (ha1 : 1 / 16 ≤ τa) (hd : |τr - τa| ≤ u) :
    1 / τa - 256 * u ≤ 1 / τr ∧ 1 / τr ≤ 1 / τa + 256 * u := by
  have hr0 : 0 < τr := by linarith
  have ha0 : 0 < τa := by linarith
  have key : 1 / τr - 1 / τa = (τa - τr) * ((1 / τr) * (1 / τa)) := by
    field_simp
  have hy : 1 / τr ≤ 16 := by rw [div_le_iff₀ hr0]; linarith
  have hφ : 1 / τa ≤ 16 := by rw [div_le_iff₀ ha0]; linarith
  have hp0 : 0 ≤ (1 / τr) * (1 / τa) :=
    mul_nonneg (one_div_nonneg.mpr hr0.le) (one_div_nonneg.mpr ha0.le)
  have hp : (1 / τr) * (1 / τa) ≤ 256 := by
    have := mul_le_mul hy hφ (one_div_nonneg.mpr ha0.le) (by norm_num)
    linarith
  have hd' : |τa - τr| ≤ u := by rwa [abs_sub_comm]
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) hd
  have hb : |1 / τr - 1 / τa| ≤ 256 * u := by
    rw [key, abs_mul, abs_of_nonneg hp0]
    calc |τa - τr| * ((1 / τr) * (1 / τa)) ≤ u * 256 := mul_le_mul hd' hp hp0 hu0
      _ = 256 * u := by ring
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- The `t`-correction of `gEr` is at most `B C τ`. -/
lemma w_bound {ν : ℤ} {A B s τ Z2 z2 : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 1 ≤ s)
    (hτ : 1 / 16 ≤ τ) (hz : |z2| ≤ Z2) :
    |(ν : ℝ) * z2 / (A * s)| ≤ B * (16 * |(ν : ℝ)| * Z2 / (A * B)) * τ := by
  have hAs : 0 < A * s := mul_pos hA (by linarith)
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  rw [abs_div, abs_mul, abs_of_pos hAs]
  have e : B * (16 * |(ν : ℝ)| * Z2 / (A * B)) * τ = (16 * τ) * (|(ν : ℝ)| * Z2 / A) := by
    field_simp
  rw [e]
  have hZ0 : 0 ≤ Z2 := le_trans (abs_nonneg _) hz
  have h1 : |(ν : ℝ)| * |z2| / (A * s) ≤ |(ν : ℝ)| * Z2 / A := by
    rw [div_le_div_iff₀ hAs hA]
    have k1 : |(ν : ℝ)| * |z2| * A ≤ |(ν : ℝ)| * Z2 * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hA.le
    have k2 : |(ν : ℝ)| * Z2 * A ≤ |(ν : ℝ)| * Z2 * (A * s) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (abs_nonneg _) hZ0)
    linarith
  have h2 : 0 ≤ |(ν : ℝ)| * Z2 / A := div_nonneg (mul_nonneg (abs_nonneg _) hZ0) hA.le
  have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 16 * τ by linarith) h2
  linarith

/-- Inner containment at one point. -/
lemma inner_pt {A B s t0 τ y φ h Cc w : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ)
    (hyτ : y * τ = 1) (hy1 : φ - h ≤ y) (hy2 : y ≤ φ + h) (hw : |w| ≤ B * Cc * τ)
    (hs1 : φ + h ≤ s) (hs2 : s ≤ 16 * (φ - h)) (ht1 : φ + h + Cc ≤ t0)
    (ht2 : t0 ≤ 2 * φ - 2 * h - Cc) :
    InW A B (A * s * τ, B * t0 * τ - w) := by
  have hw1 := le_abs_self w
  have hw2 := neg_abs_le w
  have e1 : 1 ≤ s * τ := by
    have := mul_le_mul_of_nonneg_right (show y ≤ s by linarith) hτ.le
    linarith
  have e2 : s * τ ≤ 16 := by
    have := mul_le_mul_of_nonneg_right (show s ≤ 16 * y by linarith) hτ.le
    have k : 16 * y * τ = 16 := by rw [mul_assoc, hyτ, mul_one]
    linarith
  have e3 : 1 + Cc * τ ≤ t0 * τ := by
    have := mul_le_mul_of_nonneg_right (show y + Cc ≤ t0 by linarith) hτ.le
    have k : (y + Cc) * τ = 1 + Cc * τ := by rw [add_mul, hyτ]
    linarith
  have e4 : t0 * τ ≤ 2 - Cc * τ := by
    have := mul_le_mul_of_nonneg_right (show t0 ≤ 2 * y - Cc by linarith) hτ.le
    have k : (2 * y - Cc) * τ = 2 - Cc * τ := by rw [sub_mul, mul_assoc, hyτ, mul_one]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show A ≤ A * s * τ
    have := mul_le_mul_of_nonneg_left e1 hA.le
    have k : A * (s * τ) = A * s * τ := by ring
    linarith
  · show A * s * τ ≤ 16 * A
    have := mul_le_mul_of_nonneg_left e2 hA.le
    have k : A * (s * τ) = A * s * τ := by ring
    linarith
  · show B ≤ B * t0 * τ - w
    have := mul_le_mul_of_nonneg_left e3 hB.le
    have k : B * (t0 * τ) = B * t0 * τ := by ring
    have k2 : B * (1 + Cc * τ) = B + B * Cc * τ := by ring
    linarith
  · show B * t0 * τ - w ≤ 2 * B
    have := mul_le_mul_of_nonneg_left e4 hB.le
    have k : B * (t0 * τ) = B * t0 * τ := by ring
    have k2 : B * (2 - Cc * τ) = 2 * B - B * Cc * τ := by ring
    linarith

/-- Outer containment at one point. -/
lemma outer_pt {A B s t0 τ y φ h Cc w : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ)
    (hyτ : y * τ = 1) (hy0 : 0 < y) (hy1 : φ - h ≤ y) (hy2 : y ≤ φ + h)
    (hw : |w| ≤ B * Cc * τ) (hin : InW A B (A * s * τ, B * t0 * τ - w)) :
    φ - h ≤ s ∧ s ≤ 16 * (φ + h) ∧ φ - h - Cc ≤ t0 ∧ t0 ≤ 2 * φ + 2 * h + Cc := by
  obtain ⟨i1, i2, i3, i4⟩ := hin
  have i1' : A ≤ A * s * τ := i1
  have i2' : A * s * τ ≤ 16 * A := i2
  have i3' : B ≤ B * t0 * τ - w := i3
  have i4' : B * t0 * τ - w ≤ 2 * B := i4
  have hw1 := le_abs_self w
  have hw2 := neg_abs_le w
  have ks : s * τ * y = s := by
    calc s * τ * y = s * (y * τ) := by ring
      _ = s := by rw [hyτ, mul_one]
  have kt : t0 * τ * y = t0 := by
    calc t0 * τ * y = t0 * (y * τ) := by ring
      _ = t0 := by rw [hyτ, mul_one]
  have kc : Cc * τ * y = Cc := by
    calc Cc * τ * y = Cc * (y * τ) := by ring
      _ = Cc := by rw [hyτ, mul_one]
  have e1 : 1 ≤ s * τ := le_of_mul_le_mul_left (by linarith [i1'] : A * 1 ≤ A * (s * τ)) hA
  have e2 : s * τ ≤ 16 := le_of_mul_le_mul_left (by linarith [i2'] : A * (s * τ) ≤ A * 16) hA
  have e3 : 1 - Cc * τ ≤ t0 * τ :=
    le_of_mul_le_mul_left (by nlinarith [i3'] : B * (1 - Cc * τ) ≤ B * (t0 * τ)) hB
  have e4 : t0 * τ ≤ 2 + Cc * τ :=
    le_of_mul_le_mul_left (by nlinarith [i4'] : B * (t0 * τ) ≤ B * (2 + Cc * τ)) hB
  have f1 := mul_le_mul_of_nonneg_right e1 hy0.le
  have f2 := mul_le_mul_of_nonneg_right e2 hy0.le
  have f3 := mul_le_mul_of_nonneg_right e3 hy0.le
  have f4 := mul_le_mul_of_nonneg_right e4 hy0.le
  have g3 : (1 - Cc * τ) * y = y - Cc := by
    have : (1 - Cc * τ) * y = y - Cc * τ * y := by ring
    rw [this, kc]
  have g4 : (2 + Cc * τ) * y = 2 * y + Cc := by
    have : (2 + Cc * τ) * y = 2 * y + Cc * τ * y := by ring
    rw [this, kc]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sandwich : Sandwich := by
  intro ν A B Z2 a δ n z hA hB hδ hZ2 hz hτ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |(ν : ℝ)| * Z2 * δ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 256 * u := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 16 * |(ν : ℝ)| * Z2 / (A * B) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (mul_nonneg (abs_nonneg _) hZ2) hδ.le
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hC0 : 0 ≤ Cc := by
    rw [hCc]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hZ2) (mul_pos hA hB).le
  have ha : a ∈ Set.Ico a (a + δ) := ⟨le_refl a, by linarith⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ, ∀ j, φ j = 1 / tau ((ν : ℝ) * a) (z j) :=
    ⟨fun j => 1 / tau ((ν : ℝ) * a) (z j), fun _ => rfl⟩
  have hpos : ∀ j, ∀ r ∈ Set.Ico a (a + δ), 0 < tau ((ν : ℝ) * r) (z j) := fun j r hr => by
    linarith [(hτ j r hr).1]
  have hvar : ∀ j, ∀ r ∈ Set.Ico a (a + δ),
      φ j - h ≤ 1 / tau ((ν : ℝ) * r) (z j) ∧ 1 / tau ((ν : ℝ) * r) (z j) ≤ φ j + h := by
    intro j r hr
    have := inv_var (hτ j r hr).1 (hτ j a ha).1 (tau_var (ν := ν) (hz j) hr hδ)
    rw [hφ j, hh, hu]
    exact this
  have hwb : ∀ j, ∀ r ∈ Set.Ico a (a + δ), ∀ s : ℝ, 1 ≤ s →
      |(ν : ℝ) * (((z j).2 : ℤ) : ℝ) / (A * s)| ≤ B * Cc * tau ((ν : ℝ) * r) (z j) := by
    intro j r hr s hs
    rw [hCc]
    exact w_bound hA hB hs (hτ j r hr).1 (hz j)
  have hyτ : ∀ j, ∀ r ∈ Set.Ico a (a + δ), 1 / tau ((ν : ℝ) * r) (z j) * tau ((ν : ℝ) * r) (z j) = 1 :=
    fun j r hr => one_div_mul_cancel (hpos j r hr).ne'
  -- the eight edges
  obtain ⟨sO1, hsO1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j - h) := ⟨_, rfl⟩
  obtain ⟨sO2, hsO2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 16 (fun j => 16 * (φ j + h)) := ⟨_, rfl⟩
  obtain ⟨sI1, hsI1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j + h) := ⟨_, rfl⟩
  obtain ⟨sI2, hsI2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 16 (fun j => 16 * (φ j - h)) := ⟨_, rfl⟩
  obtain ⟨tO1, htO1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j - h - Cc) := ⟨_, rfl⟩
  obtain ⟨tO2, htO2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 2 (fun j => 2 * φ j + 2 * h + Cc) :=
    ⟨_, rfl⟩
  obtain ⟨tI1, htI1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j + h + Cc) := ⟨_, rfl⟩
  obtain ⟨tI2, htI2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 2 (fun j => 2 * φ j - 2 * h - Cc) :=
    ⟨_, rfl⟩
  -- basic fold facts
  have sO1_b : 1 ≤ sO1 := hsO1 ▸ fmax_ge_b _ _
  have sO1_f : ∀ j, φ j - h ≤ sO1 := fun j => hsO1 ▸ fmax_ge _ (fun j => φ j - h) j
  have sO2_b : sO2 ≤ 16 := hsO2 ▸ fmin_le_b _ _
  have sO2_f : ∀ j, sO2 ≤ 16 * (φ j + h) := fun j => hsO2 ▸ fmin_le _ (fun j => 16 * (φ j + h)) j
  have sI1_b : 1 ≤ sI1 := hsI1 ▸ fmax_ge_b _ _
  have sI1_f : ∀ j, φ j + h ≤ sI1 := fun j => hsI1 ▸ fmax_ge _ (fun j => φ j + h) j
  have sI2_b : sI2 ≤ 16 := hsI2 ▸ fmin_le_b _ _
  have sI2_f : ∀ j, sI2 ≤ 16 * (φ j - h) := fun j => hsI2 ▸ fmin_le _ (fun j => 16 * (φ j - h)) j
  have tO1_b : 1 ≤ tO1 := htO1 ▸ fmax_ge_b _ _
  have tO1_f : ∀ j, φ j - h - Cc ≤ tO1 := fun j => htO1 ▸ fmax_ge _ (fun j => φ j - h - Cc) j
  have tO2_b : tO2 ≤ 2 := htO2 ▸ fmin_le_b _ _
  have tO2_f : ∀ j, tO2 ≤ 2 * φ j + 2 * h + Cc := fun j =>
    htO2 ▸ fmin_le _ (fun j => 2 * φ j + 2 * h + Cc) j
  have tI1_b : 1 ≤ tI1 := htI1 ▸ fmax_ge_b _ _
  have tI1_f : ∀ j, φ j + h + Cc ≤ tI1 := fun j => htI1 ▸ fmax_ge _ (fun j => φ j + h + Cc) j
  have tI2_b : tI2 ≤ 2 := htI2 ▸ fmin_le_b _ _
  have tI2_f : ∀ j, tI2 ≤ 2 * φ j - 2 * h - Cc := fun j =>
    htI2 ▸ fmin_le _ (fun j => 2 * φ j - 2 * h - Cc) j
  -- nesting
  have n1 : sO1 ≤ sI1 := by
    rw [hsO1]; exact fmax_le _ _ _ sI1_b (fun j => (by linarith [sI1_f j] : φ j - h ≤ sI1))
  have n2 : sI2 ≤ sO2 := by
    rw [hsO2]; exact le_fmin _ _ _ sI2_b (fun j => (by linarith [sI2_f j] : sI2 ≤ 16 * (φ j + h)))
  have n3 : tO1 ≤ tI1 := by
    rw [htO1]; exact fmax_le _ _ _ tI1_b (fun j => (by linarith [tI1_f j] : φ j - h - Cc ≤ tI1))
  have n4 : tI2 ≤ tO2 := by
    rw [htO2]; exact le_fmin _ _ _ tI2_b
      (fun j => (by linarith [tI2_f j] : tI2 ≤ 2 * φ j + 2 * h + Cc))
  -- gaps between edges
  have d1 : sI1 ≤ sO1 + 2 * h := by
    rw [hsI1]; exact fmax_le _ _ _ (by linarith)
      (fun j => (by linarith [sO1_f j] : φ j + h ≤ sO1 + 2 * h))
  have d2 : sO2 - 32 * h ≤ sI2 := by
    rw [hsI2]; exact le_fmin _ _ _ (by linarith)
      (fun j => (by linarith [sO2_f j] : sO2 - 32 * h ≤ 16 * (φ j - h)))
  have d3 : tI1 ≤ tO1 + 2 * h + 2 * Cc := by
    rw [htI1]; exact fmax_le _ _ _ (by linarith)
      (fun j => (by linarith [tO1_f j] : φ j + h + Cc ≤ tO1 + 2 * h + 2 * Cc))
  have d4 : tO2 - 4 * h - 2 * Cc ≤ tI2 := by
    rw [htI2]; exact le_fmin _ _ _ (by linarith)
      (fun j => (by linarith [tO2_f j] : tO2 - 4 * h - 2 * Cc ≤ 2 * φ j - 2 * h - Cc))
  refine ⟨⟨sI1, sI2⟩, ⟨tI1, tI2⟩, ⟨sO1, sO2⟩, ⟨tO1, tO2⟩, sO1_b, sO2_b, tO1_b, tO2_b, n1, n2, n3, n4,
    ?_, ?_, ?_⟩
  · -- inner containment
    intro r hr s hs t0 ht j
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨ht1, ht2⟩ := ht
    have hs1' : sI1 ≤ s := hs1
    have hs2' : s ≤ sI2 := hs2
    have ht1' : tI1 ≤ t0 := ht1
    have ht2' : t0 ≤ tI2 := ht2
    show InW A B (A * s * tau ((ν : ℝ) * r) (z j),
      B * t0 * tau ((ν : ℝ) * r) (z j) - (ν : ℝ) * (((z j).2 : ℤ) : ℝ) / (A * s))
    exact inner_pt hA hB (hpos j r hr) (hyτ j r hr) (hvar j r hr).1 (hvar j r hr).2
      (hwb j r hr s (by linarith)) (by linarith [sI1_f j]) (by linarith [sI2_f j])
      (by linarith [tI1_f j]) (by linarith [tI2_f j])
  · -- outer containment
    intro r hr s t0 hs1 hs2 ht1 ht2 hall
    have key : ∀ j, φ j - h ≤ s ∧ s ≤ 16 * (φ j + h) ∧ φ j - h - Cc ≤ t0 ∧
        t0 ≤ 2 * φ j + 2 * h + Cc := fun j =>
      outer_pt hA hB (hpos j r hr) (hyτ j r hr) (one_div_pos.mpr (hpos j r hr))
        (hvar j r hr).1 (hvar j r hr).2 (hwb j r hr s hs1) (hall j)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show sO1 ≤ s
      rw [hsO1]; exact fmax_le _ _ _ hs1 (fun j => (key j).1)
    · show s ≤ sO2
      rw [hsO2]; exact le_fmin _ _ _ hs2 (fun j => (key j).2.1)
    · show tO1 ≤ t0
      rw [htO1]; exact fmax_le _ _ _ ht1 (fun j => (key j).2.2.1)
    · show t0 ≤ tO2
      rw [htO2]; exact le_fmin _ _ _ ht2 (fun j => (key j).2.2.2)
  · -- area gap
    show max 0 (sO2 - sO1) * max 0 (tO2 - tO1) - max 0 (sI2 - sI1) * max 0 (tI2 - tI1) ≤ _
    have X15 : max 0 (sO2 - sO1) ≤ 15 := max_le (by norm_num) (by linarith)
    have Y1 : max 0 (tO2 - tO1) ≤ 1 := max_le (by norm_num) (by linarith)
    have X'0 : 0 ≤ max 0 (sI2 - sI1) := le_max_left _ _
    have Y'0 : 0 ≤ max 0 (tI2 - tI1) := le_max_left _ _
    have XX' : max 0 (sI2 - sI1) ≤ max 0 (sO2 - sO1) := max_le_max le_rfl (by linarith)
    have YY' : max 0 (tI2 - tI1) ≤ max 0 (tO2 - tO1) := max_le_max le_rfl (by linarith)
    have Xd : max 0 (sO2 - sO1) - max 0 (sI2 - sI1) ≤ 34 * h := by
      have : max 0 (sO2 - sO1) ≤ max 0 (sI2 - sI1) + 34 * h :=
        max_le (by linarith) (by linarith [le_max_right 0 (sI2 - sI1)])
      linarith
    have Yd : max 0 (tO2 - tO1) - max 0 (tI2 - tI1) ≤ 6 * h + 4 * Cc := by
      have : max 0 (tO2 - tO1) ≤ max 0 (tI2 - tI1) + (6 * h + 4 * Cc) :=
        max_le (by linarith) (by linarith [le_max_right 0 (tI2 - tI1)])
      linarith
    have p1 : max 0 (sO2 - sO1) * (max 0 (tO2 - tO1) - max 0 (tI2 - tI1)) ≤ 15 * (6 * h + 4 * Cc) :=
      mul_le_mul X15 Yd (by linarith) (by norm_num)
    have p2 : max 0 (tI2 - tI1) * (max 0 (sO2 - sO1) - max 0 (sI2 - sI1)) ≤ 1 * (34 * h) :=
      mul_le_mul (le_trans YY' Y1) Xd (by linarith) (by norm_num)
    have split : max 0 (sO2 - sO1) * max 0 (tO2 - tO1) - max 0 (sI2 - sI1) * max 0 (tI2 - tI1) =
        max 0 (sO2 - sO1) * (max 0 (tO2 - tO1) - max 0 (tI2 - tI1)) +
          max 0 (tI2 - tI1) * (max 0 (sO2 - sO1) - max 0 (sI2 - sI1)) := by ring
    have e1 : 4096 * |(ν : ℝ)| * Z2 * δ = 4096 * u := by rw [hu]; ring
    have e2 : 512 * |(ν : ℝ)| * Z2 * δ = 512 * u := by rw [hu]; ring
    have e3 : 16 * |(ν : ℝ)| * Z2 / (A * B) = Cc := hCc.symm
    rw [e1, e2, e3]
    have q : 0 ≤ 16 * (4096 * u) * (512 * u + Cc) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hu0)) (by linarith)
    rw [hh] at p1 p2
    linarith

end SandwichProof505
end


-- 原模块 SlabCore506
section
/-! Abstract slab summation for n71 SlabEstimate.
A finite family of points `φ Q` (`Q ∈ Ω`) is counted in subsets of `ℝ³`; a measurable `V ⊆ rootBox` is
cut into the `M` slabs `r ∈ [i/M, i/M + 1/M)`. If every box `[a1,b1] × [a2,b2] × slab` has count within
`E` of `D` times its volume, every slab outside a set `Bad` is either empty or sandwiched between two
such boxes whose areas differ by at most `H`, then the count of `V` is within
`2 M E + Dmax H + Dmax 15 #Bad / M` of `D vol V`. No number theory here. -/

namespace SlabCore506
open MeasureTheory EngineRoot

/-- The slab `[i/M, i/M + 1/M)` (written so that it is literally `Ico a (a + δ)` with `δ = 1/M`). -/
noncomputable def slab (M i : ℕ) : Set ℝ := Set.Ico ((i : ℝ) / M) ((i : ℝ) / M + 1 / M)

/-- The points of `ℝ³` whose third coordinate lies in the slab. -/
noncomputable def slabSet (M i : ℕ) : Set (ℝ × ℝ × ℝ) := {q | q.2.2 ∈ slab M i}

lemma mem_slab_iff {M i : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    r ∈ slab M i ↔ ⌊(M : ℝ) * r⌋₊ = i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.floor_eq_iff (mul_nonneg hM'.le hr)]
  simp only [slab, Set.mem_Ico]
  rw [← add_div, div_le_iff₀ hM', lt_div_iff₀ hM']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

lemma slab_nonneg {M i : ℕ} {r : ℝ} (h : r ∈ slab M i) : 0 ≤ r :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h.1

lemma slab_end_le_one {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) : (i : ℝ) / M + 1 / M ≤ 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← add_div, div_le_one hM']
  have : i + 1 ≤ M := hi
  exact_mod_cast this

lemma slab_lt_one {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) {r : ℝ} (h : r ∈ slab M i) : r < 1 :=
  lt_of_lt_of_le h.2 (slab_end_le_one hM hi)

lemma slab_sub {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) : slab M i ⊆ Set.Ico 0 1 :=
  fun _ h => ⟨slab_nonneg h, slab_lt_one hM hi h⟩

lemma slab_disj {M i i' : ℕ} (hM : 1 ≤ M) {r : ℝ} (h : r ∈ slab M i) (h' : r ∈ slab M i') :
    i = i' :=
  ((mem_slab_iff hM (slab_nonneg h)).1 h).symm.trans ((mem_slab_iff hM (slab_nonneg h)).1 h')

lemma mem_slab_floor {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 ≤ r) : r ∈ slab M ⌊(M : ℝ) * r⌋₊ :=
  (mem_slab_iff hM hr).2 rfl

lemma floor_lt {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : ⌊(M : ℝ) * r⌋₊ < M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.floor_lt (mul_nonneg hM'.le hr0)]
  nlinarith

lemma slab_lt {M i i' : ℕ} (hM : 1 ≤ M) (h : i < i') {x y : ℝ} (hx : x ∈ slab M i)
    (hy : y ∈ slab M i') : x < y := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : x < ((i : ℝ) + 1) / M := by rw [add_div]; exact hx.2
  have h2 : ((i : ℝ) + 1) / M ≤ (i' : ℝ) / M := by
    apply div_le_div_of_nonneg_right _ hM'.le
    have : i + 1 ≤ i' := h
    exact_mod_cast this
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hy.1

lemma measurableSet_slabSet (M i : ℕ) : MeasurableSet (slabSet M i) := by
  change MeasurableSet ((fun q : ℝ × ℝ × ℝ => q.2.2) ⁻¹' slab M i)
  exact measurable_snd.snd measurableSet_Ico

/-! Counting. -/

/-! Filter lemmas with the decidability instance as an ordinary implicit argument. -/
theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_congr' {α : Type*} {p q : α → Prop} {ip : DecidablePred p} {iq : DecidablePred q}
    {s : Finset α} (H : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s := Finset.filter_congr H

/-- The number of `Q ∈ Ω` with `φ Q ∈ S`. -/
noncomputable def cnt {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)) : ℕ := by
  classical exact (Ω.filter (fun Q => φ Q ∈ S)).card

lemma cnt_mono {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) {S S' : Set (ℝ × ℝ × ℝ)}
    (h : S ⊆ S') : cnt Ω φ S ≤ cnt Ω φ S' := by
  unfold cnt
  apply Finset.card_le_card
  intro Q hQ
  rw [mem_filter'] at hQ ⊢
  exact ⟨hQ.1, h hQ.2⟩

lemma cnt_empty {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) : cnt Ω φ ∅ = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro Q hQ
  exact (mem_filter'.1 hQ).2

lemma cnt_split {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ))
    (hS : ∀ q ∈ S, 0 ≤ q.2.2 ∧ q.2.2 < 1) (M : ℕ) (hM : 1 ≤ M) :
    cnt Ω φ S = ∑ i ∈ Finset.range M, cnt Ω φ (S ∩ slabSet M i) := by
  classical
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun Q => ⌊(M : ℝ) * (φ Q).2.2⌋₊)
    (t := Finset.range M)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (mem_slab_iff hM (hS _ h1).1).2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (mem_slab_iff hM (hS _ h1).1).1 h2⟩
  · intro Q hQ
    have hQ' := (mem_filter'.1 hQ).2
    exact Finset.mem_range.2 (floor_lt hM (hS _ hQ').1 (hS _ hQ').2)

/-! Volumes. -/

lemma vol_rootBox : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma vol_ne_top {S : Set (ℝ × ℝ × ℝ)} (h : S ⊆ rootBox) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [vol_rootBox]; exact ENNReal.ofNat_ne_top) (measure_mono h)

lemma box_sub {a1 b1 a2 b2 : ℝ} {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) (ha1 : 1 ≤ a1) (hb1 : b1 ≤ 16)
    (ha2 : 1 ≤ a2) (hb2 : b2 ≤ 2) :
    Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i ⊆ rootBox :=
  Set.prod_mono (Set.Icc_subset_Icc ha1 hb1)
    (Set.prod_mono (Set.Icc_subset_Icc ha2 hb2) (slab_sub hM hi))

lemma vol_box (a1 b1 a2 b2 : ℝ) (M i : ℕ) :
    (volume (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i)).toReal =
      max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M) := by
  change ((volume.prod (volume.prod volume))
    (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i)).toReal = _
  rw [Measure.prod_prod, Measure.prod_prod]
  simp only [slab, Real.volume_Icc, Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  have h1 : (i : ℝ) / M + 1 / M - (i : ℝ) / M = 1 / M := by ring
  have h2 : max (1 / (M : ℝ)) 0 = 1 / M := max_eq_left (div_nonneg zero_le_one (Nat.cast_nonneg _))
  rw [h1, h2, max_comm (b1 - a1), max_comm (b2 - a2), mul_assoc]

lemma vol_split (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : ∀ q ∈ S, 0 ≤ q.2.2 ∧ q.2.2 < 1)
    (M : ℕ) (hM : 1 ≤ M) :
    volume S = ∑ i ∈ Finset.range M, volume (S ∩ slabSet M i) := by
  have hU : S = ⋃ i ∈ Finset.range M, (S ∩ slabSet M i) := by
    ext q
    constructor
    · intro hq
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
      exact ⟨⌊(M : ℝ) * q.2.2⌋₊, floor_lt hM (hsub q hq).1 (hsub q hq).2, hq,
        mem_slab_floor hM (hsub q hq).1⟩
    · intro hq
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hq
      obtain ⟨i, _, h, _⟩ := hq
      exact h
  conv_lhs => rw [hU]
  apply measure_biUnion_finset
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨_, hqi⟩ ⟨_, hqj⟩
    exact hij (slab_disj hM hqi hqj)
  · intro i _
    exact hS.inter (measurableSet_slabSet M i)

/-! The abstract slab summation. -/

theorem slab_sum {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ))
    (hVm : MeasurableSet V) (hVsub : V ⊆ rootBox) (M : ℕ) (hM : 1 ≤ M)
    (D Dmax E H : ℝ) (NB : ℕ) (Bad : Finset ℕ)
    (hD0 : 0 ≤ D) (hDmax : D ≤ Dmax) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hbox : ∀ a1 b1 a2 b2 : ℝ, 1 ≤ a1 → b1 ≤ 16 → 1 ≤ a2 → b2 ≤ 2 → ∀ i < M,
      |(cnt Ω φ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i) : ℝ) -
        D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M))| ≤ E)
    (hbad : Bad.card ≤ NB)
    (hgood : ∀ i < M, i ∉ Bad → V ∩ slabSet M i = ∅ ∨
      ∃ sI tI sO tO : ℝ × ℝ, 1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
        sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
        Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ V ∧
        V ∩ slabSet M i ⊆ Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i ∧
        max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) ≤ H) :
    |(cnt Ω φ V : ℝ) - D * (volume V).toReal| ≤ 2 * M * E + Dmax * H + Dmax * 15 * NB / M := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hDm0 : 0 ≤ Dmax := hD0.trans hDmax
  have hV01 : ∀ q ∈ V, 0 ≤ q.2.2 ∧ q.2.2 < 1 := fun q hq => (hVsub hq).2.2
  have hVi : ∀ i, V ∩ slabSet M i ⊆ rootBox := fun i => Set.inter_subset_left.trans hVsub
  have hvolR : (volume V).toReal = ∑ i ∈ Finset.range M, (volume (V ∩ slabSet M i)).toReal := by
    rw [vol_split V hVm hV01 M hM, ENNReal.toReal_sum (fun i _ => vol_ne_top (hVi i))]
  have hHM : 0 ≤ Dmax * H / M := div_nonneg (mul_nonneg hDm0 hH) hM0.le
  have h15 : 0 ≤ Dmax * 15 / M := div_nonneg (mul_nonneg hDm0 (by norm_num)) hM0.le
  have hper : ∀ i ∈ Finset.range M,
      |(cnt Ω φ (V ∩ slabSet M i) : ℝ) - D * (volume (V ∩ slabSet M i)).toReal| ≤
        2 * E + Dmax * H / M + (if i ∈ Bad then Dmax * 15 / M else 0) := by
    intro i hi
    have hi' : i < M := Finset.mem_range.1 hi
    have hc0 : (0 : ℝ) ≤ cnt Ω φ (V ∩ slabSet M i) := Nat.cast_nonneg _
    have hv0 : 0 ≤ (volume (V ∩ slabSet M i)).toReal := ENNReal.toReal_nonneg
    -- the bound valid on every slab
    have hgen : |(cnt Ω φ (V ∩ slabSet M i) : ℝ) - D * (volume (V ∩ slabSet M i)).toReal| ≤
        E + Dmax * 15 / M := by
      have hsubB : V ∩ slabSet M i ⊆ Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ slab M i := by
        rintro ⟨s, t, r⟩ ⟨hq, hr⟩
        have h := hVsub hq
        exact ⟨h.1, h.2.1, hr⟩
      have hb := hbox 1 16 1 2 le_rfl le_rfl le_rfl le_rfl i hi'
      have hb' : max (0 : ℝ) (16 - 1) * max 0 (2 - 1) * (1 / M) = 15 / M := by
        rw [max_eq_right (by norm_num), max_eq_right (by norm_num)]
        ring
      rw [hb'] at hb
      have hcB : (cnt Ω φ (V ∩ slabSet M i) : ℝ) ≤ cnt Ω φ (Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ slab M i) := by
        exact_mod_cast cnt_mono Ω φ hsubB
      have hvB : (volume (V ∩ slabSet M i)).toReal ≤ 15 / M := by
        have h1 := vol_box 1 16 1 2 M i
        rw [hb'] at h1
        rw [← h1]
        exact ENNReal.toReal_mono (vol_ne_top (box_sub hM hi' le_rfl le_rfl le_rfl le_rfl))
          (measure_mono hsubB)
      have hDv : D * (volume (V ∩ slabSet M i)).toReal ≤ D * (15 / M) :=
        mul_le_mul_of_nonneg_left hvB hD0
      have hDD : D * (15 / M) ≤ Dmax * 15 / M := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hDmax (div_nonneg (by norm_num) hM0.le)
      have hDv0 : 0 ≤ D * (volume (V ∩ slabSet M i)).toReal := mul_nonneg hD0 hv0
      rw [abs_le]
      constructor
      · linarith
      · linarith [(abs_le.1 hb).2]
    by_cases hb : i ∈ Bad
    · rw [ite_eq_left hb]
      linarith
    · rw [ite_eq_right hb, add_zero]
      rcases hgood i hi' hb with h0 | h
      · rw [h0, cnt_empty, measure_empty, ENNReal.toReal_zero, Nat.cast_zero, mul_zero, sub_zero,
          abs_zero]
        linarith
      · obtain ⟨sI, tI, sO, tO, hsO1, hsO2, htO1, htO2, hsIO1, hsIO2, htIO1, htIO2, hIn, hOut,
          hgap⟩ := h
        have hO := hbox sO.1 sO.2 tO.1 tO.2 hsO1 hsO2 htO1 htO2 i hi'
        have hI := hbox sI.1 sI.2 tI.1 tI.2 (hsO1.trans hsIO1) (hsIO2.trans hsO2)
          (htO1.trans htIO1) (htIO2.trans htO2) i hi'
        have hInV : Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ V ∩ slabSet M i :=
          fun q hq => ⟨hIn hq, hq.2.2⟩
        have c1 : (cnt Ω φ (V ∩ slabSet M i) : ℝ) ≤
            cnt Ω φ (Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i) := by
          exact_mod_cast cnt_mono Ω φ hOut
        have c2 : (cnt Ω φ (Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i) : ℝ) ≤
            cnt Ω φ (V ∩ slabSet M i) := by
          exact_mod_cast cnt_mono Ω φ hInV
        have v1 : (volume (V ∩ slabSet M i)).toReal ≤
            max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) * (1 / M) := by
          rw [← vol_box]
          exact ENNReal.toReal_mono (vol_ne_top (box_sub hM hi' hsO1 hsO2 htO1 htO2))
            (measure_mono hOut)
        have v2 : max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) * (1 / M) ≤
            (volume (V ∩ slabSet M i)).toReal := by
          rw [← vol_box]
          exact ENNReal.toReal_mono (vol_ne_top (hVi i)) (measure_mono hInV)
        have hO' := (abs_le.1 hO).2
        have hI' := (abs_le.1 hI).1
        have d1 := mul_le_mul_of_nonneg_left v1 hD0
        have d2 := mul_le_mul_of_nonneg_left v2 hD0
        have hgapM : (max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) -
            max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1)) * (1 / M) ≤ H * (1 / M) :=
          mul_le_mul_of_nonneg_right hgap (div_nonneg zero_le_one hM0.le)
        have hgapD := mul_le_mul_of_nonneg_left hgapM hD0
        have hDH : D * (H * (1 / M)) ≤ Dmax * H / M := by
          rw [mul_one_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDmax hH) hM0.le
        rw [abs_le]
        constructor
        · nlinarith
        · nlinarith
  have hcnt := cnt_split Ω φ V hV01 M hM
  rw [hcnt, hvolR, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_le_sum hper
  have hcalc : ∑ i ∈ Finset.range M, (2 * E + Dmax * H / M + (if i ∈ Bad then Dmax * 15 / M else 0))
      = M * (2 * E + Dmax * H / M) + ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : ((Finset.range M ∩ Bad).card : ℝ) ≤ NB := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hbad
  have hfin : (M : ℝ) * (2 * E + Dmax * H / M) + ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M)
      ≤ 2 * M * E + Dmax * H + Dmax * 15 * NB / M := by
    have e1 : (M : ℝ) * (2 * E + Dmax * H / M) = 2 * M * E + Dmax * H := by
      field_simp
    have e2 : ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M) ≤ (NB : ℝ) * (Dmax * 15 / M) :=
      mul_le_mul_of_nonneg_right hcard h15
    have e3 : (NB : ℝ) * (Dmax * 15 / M) = Dmax * 15 * NB / M := by ring
    linarith
  calc _ ≤ ∑ i ∈ Finset.range M, |(cnt Ω φ (V ∩ slabSet M i) : ℝ) -
        D * (volume (V ∩ slabSet M i)).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := hsum
    _ = _ := hcalc
    _ ≤ _ := hfin

/-- At most two slabs meet an order-convex set without lying inside it. -/
lemma boundary_count (C : Set ℝ) (hC : ∀ x y z : ℝ, x ≤ y → y ≤ z → x ∈ C → z ∈ C → y ∈ C)
    (M : ℕ) (hM : 1 ≤ M) [DecidablePred (fun i : ℕ => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))] :
    ((Finset.range M).filter
      (fun i => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))).card ≤ 2 := by
  set S := (Finset.range M).filter (fun i => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]
    simp
  · have hsub : S ⊆ {S.min' h, S.max' h} := by
      intro i hi
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      have h1 : S.min' h < i := lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne.1)
      have h2 : i < S.max' h := lt_of_le_of_ne (S.le_max' i hi) hne.2
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := (Finset.mem_filter.1 (S.min'_mem h)).2
      obtain ⟨-, ⟨y, hy, hyC⟩⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨⟨z, hz, hzC⟩, -⟩ := (Finset.mem_filter.1 (S.max'_mem h)).2
      exact hyC (hC x y z (slab_lt hM h1 hx hy).le (slab_lt hM h2 hy hz).le hxC hzC)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- At most `#Bp` slabs contain a point of a finite set. -/
lemma breakpoint_count (Bp : Finset ℝ) (M : ℕ) (hM : 1 ≤ M)
    [DecidablePred (fun i : ℕ => ∃ b ∈ Bp, b ∈ slab M i)] :
    ((Finset.range M).filter (fun i => ∃ b ∈ Bp, b ∈ slab M i)).card ≤ Bp.card := by
  classical
  calc _ ≤ (Bp.image (fun b => ⌊(M : ℝ) * b⌋₊)).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨b, hb, hbi⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_image.2 ⟨b, hb, (mem_slab_iff hM (slab_nonneg hbi)).1 hbi⟩
    _ ≤ Bp.card := Finset.card_image_le

end SlabCore506
end


-- 原模块 RootSlabEstimate479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen SlabEstimate; source/hypothesis/edge map and proof price: REPORT479.md. -/
def SlabEstimate : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T Pmax : ℝ) (R M : ℕ) (p : PathV X R),
    2 ≤ A → 2 ≤ B → ν ≠ 0 → 1 ≤ k.Y → 1 ≤ M → 1 ≤ Pmax → 1 ≤ R →
    (∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Pmax ∧ ¬ (q : ℤ) ∣ ν) →
    (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) →
    p ∈ closedPaths X ν T R → Coherent X R p →
    |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤
      A * B * slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
        (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν

end RootDecomp479
end


-- 原模块 SlabProof506
section
/-! Gate proof of n71 SlabEstimate from the frozen statements of n63 PathClassMap, n66 ClassEstimate,
n68 GoodConst, n69 Sandwich and n70 VMeas; the derivation is n98's L1-L7.
`C0` is n66's constant. The arithmetic points are `φ Q = (Q₁/A, Q₂/B, cOf Q/Q₁)` for `Q ∈ boxPts A B`
with the prescribed lines; n63 turns `LineCond` into the prime conditions of `lineCount` (the band
values are injective because the bands are disjoint), so n66 counts every box. The slabs
`[i/M, i/M + 1/M)` containing a breakpoint of n68 (at most `(2R+1)·L`) or an end of the convex window
`{r : 1/16 ≤ τ_j(r) ≤ 16 ∀ j}` (at most 2) are bad; on the others either `Vset` has no point, or the
goodness tests are constant (n68) and n69 sandwiches the section between two boxes. n70 gives the
measurability for the additivity of volume. The bookkeeping is `SlabCore506.slab_sum`. -/

namespace SlabProof506
open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479 SlabCore506 MeasureTheory

/-- The real point of an integer point of the box. -/
noncomputable def phi (A B : ℝ) (Q : Vec) : ℝ × ℝ × ℝ :=
  ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1)

section
variable {X : Data}

lemma val_injective (hdisj : ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) :
    Function.Injective (val (X := X)) := by
  rintro ⟨i, q, hq⟩ ⟨i', q', hq'⟩ h
  simp only [val] at h
  subst h
  by_cases hii : i = i'
  · subst hii
    rfl
  · exfalso
    exact Finset.disjoint_left.1 (hdisj i i' hii) (mem_filter'.1 hq).1 (mem_filter'.1 hq').1

lemma val_mem_band (q : Site X) : val q ∈ X.band q.1 := (mem_filter'.1 q.2.2).1

lemma val_prime (q : Site X) : (val q).Prime := (mem_filter'.1 q.2.2).2

lemma card_of_isG {G : Finset (Site X)} (hG : IsG (setup X) G) : G.card = X.K * (X.J + 1) := by
  calc G.card = ∑ i : Fin X.K, (G.filter (fun q : Site X => q.1 = i)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    _ = ∑ _i : Fin X.K, (X.J + 1) := Finset.sum_congr rfl (fun i _ => hG i)
    _ = X.K * (X.J + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_sitesOf_le {R : ℕ} (p : PathV X R) (hG : ∀ j, IsG (setup X) (p j).2) :
    (sitesOf X R p).card ≤ (2 * R + 1) * X.K * (X.J + 1) := by
  unfold sitesOf
  calc _ ≤ ∑ j : Fin (2 * R + 1), ((p j).2).card := Finset.card_biUnion_le
    _ = ∑ _j : Fin (2 * R + 1), X.K * (X.J + 1) :=
        Finset.sum_congr rfl (fun j _ => card_of_isG (hG j))
    _ = (2 * R + 1) * X.K * (X.J + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

lemma modulus_le {R : ℕ} (p : PathV X R) {Pmax : ℝ} (hPmax : 1 ≤ Pmax)
    (hinj : Function.Injective (val (X := X))) (hle : ∀ q : Site X, (val q : ℝ) ≤ Pmax)
    (hG : ∀ j, IsG (setup X) (p j).2) :
    ((modulus (primesOf X R p) : ℕ) : ℝ) ≤ Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := by
  unfold modulus primesOf
  rw [Finset.prod_image (fun x _ y _ h => hinj h), Nat.cast_prod]
  calc ∏ q ∈ sitesOf X R p, ((val q : ℕ) : ℝ) ≤ ∏ _q ∈ sitesOf X R p, Pmax :=
        Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _) (fun q _ => hle q)
    _ = Pmax ^ (sitesOf X R p).card := Finset.prod_const _
    _ ≤ Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := pow_le_pow_right₀ hPmax (card_sitesOf_le p hG)

lemma prod_inv_eq {R : ℕ} (p : PathV X R) (hinj : Function.Injective (val (X := X))) :
    ∏ q ∈ primesOf X R p, ((q : ℝ) + 1)⁻¹ = ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ := by
  unfold primesOf
  rw [Finset.prod_image (fun x _ y _ h => hinj h)]

lemma node_of_mem {ν : ℤ} {T : ℝ} {R : ℕ} {p : PathV X R} (hp : p ∈ closedPaths X ν T R)
    (j : Fin (2 * R + 1)) : Cnu ν (p j).1 ∧ (p j).1 ∈ boxT T ∧ IsG (setup X) (p j).2 := by
  have h1 := (mem_filter'.1 hp).1
  have h2 := Fintype.mem_piFinset.1 h1 j
  have h3 := Finset.mem_product.1 h2
  have h4 := mem_filter'.1 h3.1
  exact ⟨h4.2, h4.1, (mem_filter'.1 h3.2).2⟩

end

lemma abs_le_of_boxT {T : ℝ} {z : Vec} (h : z ∈ boxT T) :
    |(z.1 : ℝ)| ≤ T ∧ |(z.2 : ℝ)| ≤ T ∧ 0 ≤ T := by
  unfold boxT at h
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hT : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
  have h1' : (-(⌊T⌋ : ℝ)) ≤ z.1 := by exact_mod_cast h1
  have h2' : (z.1 : ℝ) ≤ ⌊T⌋ := by exact_mod_cast h2
  have h3' : (-(⌊T⌋ : ℝ)) ≤ z.2 := by exact_mod_cast h3
  have h4' : (z.2 : ℝ) ≤ ⌊T⌋ := by exact_mod_cast h4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

lemma phi_mem_rootBox {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {Q : Vec} (hQ : Q ∈ boxPts A B) :
    phi A B Q ∈ rootBox := by
  have h := (mem_filter'.1 hQ).1
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : A ≤ (Q.1 : ℝ) := Int.ceil_le.1 h1
  have h2' : (Q.1 : ℝ) ≤ 16 * A := Int.le_floor.1 h2
  have h3' : B ≤ (Q.2 : ℝ) := Int.ceil_le.1 h3
  have h4' : (Q.2 : ℝ) ≤ 2 * B := Int.le_floor.1 h4
  have hQ1r : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA h1'
  have hQ1 : (0 : ℤ) < Q.1 := by exact_mod_cast hQ1r
  have hc0 : 0 ≤ cOf Q := Int.emod_nonneg _ (ne_of_gt hQ1)
  have hc1 : cOf Q < Q.1 := Int.emod_lt_of_pos _ hQ1
  simp only [phi, rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hB]; linarith
  · rw [div_le_iff₀ hB]; linarith
  · exact div_nonneg (by exact_mod_cast hc0) hQ1r.le
  · rw [div_lt_one hQ1r]; exact_mod_cast hc1

lemma tau_window_of_InW {ν : ℤ} {A B s t0 r : ℝ} {z : Vec} (hA : 0 < A) (hs1 : 1 ≤ s)
    (hs16 : s ≤ 16) (h : InW A B (gEr ν A B s t0 r z)) :
    1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16 := by
  obtain ⟨h1, h2, -, -⟩ := h
  have h1' : A ≤ A * s * tau ((ν : ℝ) * r) z := h1
  have h2' : A * s * tau ((ν : ℝ) * r) z ≤ 16 * A := h2
  generalize tau ((ν : ℝ) * r) z = τ at h1' h2' ⊢
  have e1 : A * 1 ≤ A * (s * τ) := by linarith [mul_assoc A s τ]
  have hsτ1 : 1 ≤ s * τ := le_of_mul_le_mul_left e1 hA
  have e2 : A * (s * τ) ≤ A * 16 := by linarith [mul_assoc A s τ]
  have hsτ2 : s * τ ≤ 16 := le_of_mul_le_mul_left e2 hA
  have hτ0 : 0 < τ := by nlinarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 16 - s) hτ0.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hτ0.le]

lemma tau_mid (ν : ℤ) (z : Vec) {x y w : ℝ} (hxy : x ≤ y) (hyw : y ≤ w)
    (hx : 1 / 16 ≤ tau ((ν : ℝ) * x) z ∧ tau ((ν : ℝ) * x) z ≤ 16)
    (hw : 1 / 16 ≤ tau ((ν : ℝ) * w) z ∧ tau ((ν : ℝ) * w) z ≤ 16) :
    1 / 16 ≤ tau ((ν : ℝ) * y) z ∧ tau ((ν : ℝ) * y) z ≤ 16 := by
  unfold tau at *
  rcases le_total 0 ((ν : ℝ) * z.2) with hc | hc
  · have e1 := mul_le_mul_of_nonneg_right hxy hc
    have e2 := mul_le_mul_of_nonneg_right hyw hc
    constructor <;> nlinarith
  · have e1 := mul_le_mul_of_nonpos_right hxy hc
    have e2 := mul_le_mul_of_nonpos_right hyw hc
    constructor <;> nlinarith

theorem slabEstimate (h63 : PathClassMap) (h66 : ClassEstimate) (h68 : GoodConst)
    (h69 : Sandwich) (h70 : VMeas) : SlabEstimate := by
  classical
  obtain ⟨C0, hC0, hCE⟩ := h66
  refine ⟨C0, hC0, ?_⟩
  intro X k ν A B T Pmax R M p hA hB hν hY hM hPmax _hR hband hdisj hp hcoh
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hAB : (0 : ℝ) < A * B := mul_pos hA0 hB0
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hnode := node_of_mem hp
  have hT0 : 0 ≤ T := (abs_le_of_boxT (hnode 0).2.1).2.2
  have hz2 : ∀ j, |(((p j).1.2 : ℤ) : ℝ)| ≤ T := fun j => (abs_le_of_boxT (hnode j).2.1).2.1
  have hG : ∀ j, IsG (setup X) (p j).2 := fun j => (hnode j).2.2
  have hinj := val_injective hdisj
  have hle : ∀ q : Site X, (val q : ℝ) ≤ Pmax := fun q => (hband q.1 (val q) (val_mem_band q)).2.1
  -- n63: the prescribed lines are conditions at the actual primes
  have hline := h63.1 X ν R p hinj hcoh
  have hSp : ∀ q ∈ primesOf X R p, q.Prime ∧ ¬ (q : ℤ) ∣ ν := by
    intro q hq
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨val_prime s, (hband s.1 (val s) (val_mem_band s)).2.2⟩
  -- the constants
  obtain ⟨Smax, hSmax⟩ : ∃ S : ℝ, S = Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A * B / (Real.pi ^ 2 / 6) * w := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C0 * A * B * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 4 * (4096 * |(ν : ℝ)| * T / M) +
      60 * (512 * |(ν : ℝ)| * T / M + 16 * |(ν : ℝ)| * T / (A * B)) +
      16 * (4096 * |(ν : ℝ)| * T / M) * (512 * |(ν : ℝ)| * T / M + 16 * |(ν : ℝ)| * T / (A * B)) :=
    ⟨_, rfl⟩
  have hSmax1 : 1 ≤ Smax := by rw [hSmax]; exact one_le_pow₀ hPmax
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact Finset.prod_nonneg (fun q _ => by positivity)
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact Finset.prod_le_one₀ (fun q _ => by positivity)
      (fun q _ => inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    have := Real.pi_gt_three
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hpi0 : (0 : ℝ) < Real.pi ^ 2 / 6 := lt_of_lt_of_le one_pos hpi
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (div_nonneg hAB.le hpi0.le) hw0
  have hDle : D ≤ A * B := by
    rw [hD]
    calc A * B / (Real.pi ^ 2 / 6) * w ≤ A * B / (Real.pi ^ 2 / 6) * 1 :=
          mul_le_mul_of_nonneg_left hw1 (div_nonneg hAB.le hpi0.le)
      _ ≤ A * B := by rw [mul_one]; exact div_le_self hAB.le hpi
  have hmin : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg (le_min hA0.le hB0.le) _
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hA0.le) hB0.le)
      (pow_nonneg (by linarith) 4)) hmin
  have hH0 : 0 ≤ H := by
    have hνT : 0 ≤ |(ν : ℝ)| * T := mul_nonneg (abs_nonneg _) hT0
    have t1 : 0 ≤ 4096 * |(ν : ℝ)| * T / M := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hM0.le
    have t2 : 0 ≤ 512 * |(ν : ℝ)| * T / M := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hM0.le
    have t3 : 0 ≤ 16 * |(ν : ℝ)| * T / (A * B) := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hAB.le
    have t4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) t1) (add_nonneg t2 t3)
    rw [hH]
    linarith
  -- the counted points
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset Vec, Ω = (boxPts A B).filter (fun Q => LineCond X ν R p Q) :=
    ⟨_, rfl⟩
  have hN : ((Ncount X k ν A B R p : ℕ) : ℝ) = cnt Ω (phi A B) (Vset X k ν A B R p) := by
    congr 1
    unfold Ncount cnt
    rw [hΩ, Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q hQ
    have hb := phi_mem_rootBox hA0 hB0 hQ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, show phi A B Q ∈ rootBox ∧ Vcond X k ν A B R p (phi A B Q) from ⟨hb, h1⟩⟩
    · rintro ⟨h2, h3⟩
      exact ⟨(show phi A B Q ∈ rootBox ∧ Vcond X k ν A B R p (phi A B Q) from h3).2, h2⟩
  have hmain : mainN X k ν A B R p = D * (volume (Vset X k ν A B R p)).toReal := by
    unfold mainN
    rw [hD, hw]
  -- n66 on every box
  have hlc : ∀ I1 I2 I3 : Set ℝ, lineCount A B ν (primesOf X R p) (lambdaOf X R p) I1 I2 I3 =
      cnt Ω (phi A B) (I1 ×ˢ I2 ×ˢ I3) := by
    intro I1 I2 I3
    unfold lineCount cnt
    rw [hΩ, Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q _
    rw [hline Q]
    simp only [phi, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h4, h1, h2, h3⟩
    · rintro ⟨h4, h1, h2, h3⟩
      exact ⟨h1, h2, h3, h4⟩
  have hbox : ∀ a1 b1 a2 b2 : ℝ, 1 ≤ a1 → b1 ≤ 16 → 1 ≤ a2 → b2 ≤ 2 → ∀ i < M,
      |(cnt Ω (phi A B) (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i) : ℝ) -
        D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M))| ≤ E := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 i hi
    by_cases h12 : a1 ≤ b1 ∧ a2 ≤ b2
    · have key := hCE A B ν (primesOf X R p) (lambdaOf X R p) a1 b1 a2 b2 ((i : ℝ) / M)
        ((i : ℝ) / M + 1 / M) (Set.Icc a1 b1) (Set.Icc a2 b2) (slab M i) hA hB hSp ha1 h12.1 hb1
        ha2 h12.2 hb2 (div_nonneg (Nat.cast_nonneg _) hM0.le) (by linarith [div_pos one_pos hM0])
        (slab_end_le_one hM hi) Set.Ioo_subset_Icc_self subset_rfl Set.Ioo_subset_Icc_self
        subset_rfl Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self (slab_sub hM hi)
      rw [hlc, prod_inv_eq p hinj] at key
      have hmod : ((modulus (primesOf X R p) : ℕ) : ℝ) ^ 4 ≤ Smax ^ 4 := by
        rw [hSmax]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_le p hPmax hinj hle hG) 4
      have herr : C0 * A * B * ((modulus (primesOf X R p) : ℕ) : ℝ) ^ 4 *
          (min A B) ^ (-(1 / 100 : ℝ)) ≤ E := by
        rw [hE]
        have h2 : 0 ≤ C0 * A * B := mul_nonneg (mul_nonneg hC0 hA0.le) hB0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod h2) hmin
      have hmt : A * B * (b1 - a1) * (b2 - a2) * ((i : ℝ) / M + 1 / M - (i : ℝ) / M) /
          (Real.pi ^ 2 / 6) * ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ =
          D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M)) := by
        rw [max_eq_right (sub_nonneg.2 h12.1), max_eq_right (sub_nonneg.2 h12.2), hD, hw]
        ring
      have key2 := key.trans herr
      rwa [hmt] at key2
    · have hempty : Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i = ∅ := by
        rcases not_and_or.1 h12 with h | h
        · rw [Set.Icc_eq_empty h, Set.empty_prod]
        · rw [Set.Icc_eq_empty h, Set.empty_prod, Set.prod_empty]
      have hmax : max 0 (b1 - a1) * max 0 (b2 - a2) = 0 := by
        rcases not_and_or.1 h12 with h | h
        · rw [max_eq_left (show b1 - a1 ≤ 0 by linarith [not_le.1 h]), zero_mul]
        · rw [max_eq_left (show b2 - a2 ≤ 0 by linarith [not_le.1 h]), mul_zero]
      rw [hempty, cnt_empty, hmax, zero_mul, mul_zero, Nat.cast_zero, sub_zero, abs_zero]
      exact hE0
  -- n68: breakpoints, and the window of the positions
  choose Bpj hBpcard hBpconst using fun j : Fin (2 * R + 1) =>
    h68 X k ν Pmax (p j).1 (p j).2 hν hY hPmax (hnode j).1.1 (hG j)
      (fun i q hq => (hband i q hq).2.1)
  obtain ⟨Lc, hLc⟩ : ∃ L : ℕ, L = (2 * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1) * (X.K + 1) *
      (2 * (256 * ν.natAbs * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1)) := ⟨_, rfl⟩
  have hBpL : ∀ j, (Bpj j).card ≤ Lc := fun j => by rw [hLc]; exact hBpcard j
  obtain ⟨Bp, hBp⟩ : ∃ Bp : Finset ℝ, Bp = Finset.univ.biUnion Bpj := ⟨_, rfl⟩
  have hmemBp : ∀ (j : Fin (2 * R + 1)) (r : ℝ), r ∈ Bpj j → r ∈ Bp := by
    intro j r h
    rw [hBp]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩
  have hBpcard' : Bp.card ≤ (2 * R + 1) * Lc := by
    rw [hBp]
    calc _ ≤ ∑ j : Fin (2 * R + 1), (Bpj j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (2 * R + 1), Lc := Finset.sum_le_sum (fun j _ => hBpL j)
      _ = (2 * R + 1) * Lc := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨Cτ, hCτ⟩ : ∃ C : Set ℝ, C = {r : ℝ | ∀ j : Fin (2 * R + 1),
      1 / 16 ≤ tau ((ν : ℝ) * r) (p j).1 ∧ tau ((ν : ℝ) * r) (p j).1 ≤ 16} := ⟨_, rfl⟩
  have hCconv : ∀ x y z : ℝ, x ≤ y → y ≤ z → x ∈ Cτ → z ∈ Cτ → y ∈ Cτ := by
    intro x y z hxy hyz hx hz
    simp only [hCτ, Set.mem_ofPred_eq] at hx hz ⊢
    exact fun j => tau_mid ν (p j).1 hxy hyz (hx j) (hz j)
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ, Bad = (Finset.range M).filter (fun i =>
      (∃ b ∈ Bp, b ∈ slab M i) ∨ ((∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ))) :=
    ⟨_, rfl⟩
  have hBadcard : Bad.card ≤ nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) := by
    have hsub : Bad ⊆ (Finset.range M).filter (fun i => ∃ b ∈ Bp, b ∈ slab M i) ∪
        (Finset.range M).filter (fun i => (∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ)) := by
      intro i hi
      rw [hBad] at hi
      obtain ⟨hi1, hi2⟩ := mem_filter'.1 hi
      rcases hi2 with h | h
      · exact Finset.mem_union_left _ (mem_filter'.2 ⟨hi1, h⟩)
      · exact Finset.mem_union_right _ (mem_filter'.2 ⟨hi1, h⟩)
    calc Bad.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ Bp.card + 2 := Nat.add_le_add (breakpoint_count Bp M hM) (boundary_count Cτ hCconv M hM)
      _ ≤ (2 * R + 1) * Lc + 4 := Nat.add_le_add hBpcard' (by norm_num)
      _ = _ := by rw [hLc]; rfl
  -- the slabs outside Bad
  have hgood : ∀ i < M, i ∉ Bad → Vset X k ν A B R p ∩ slabSet M i = ∅ ∨
      ∃ sI tI sO tO : ℝ × ℝ, 1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
        sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
        Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ Vset X k ν A B R p ∧
        Vset X k ν A B R p ∩ slabSet M i ⊆ Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i ∧
        max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1)
          ≤ H := by
    intro i hi hnb
    have hnb' : ¬ ((∃ b ∈ Bp, b ∈ slab M i) ∨
        ((∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ))) := by
      intro h
      exact hnb (by rw [hBad]; exact mem_filter'.2 ⟨Finset.mem_range.2 hi, h⟩)
    obtain ⟨hnoBp, hnbd⟩ := not_or.1 hnb'
    have hVC : ∀ q ∈ Vset X k ν A B R p, q.2.2 ∈ Cτ := by
      rintro ⟨s, t0, r⟩ hq
      have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
      obtain ⟨hbx, hV⟩ := hq'
      simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hbx
      simp only [hCτ, Set.mem_ofPred_eq]
      exact fun j => tau_window_of_InW hA0 hbx.1.1 hbx.1.2 (hV j).1
    by_cases hin : ∃ x ∈ slab M i, x ∈ Cτ
    · have hall : ∀ y ∈ slab M i, y ∈ Cτ := by
        intro y hy
        by_contra hyC
        exact hnbd ⟨hin, ⟨y, hy, hyC⟩⟩
      have hwin : ∀ j : Fin (2 * R + 1), ∀ r ∈ slab M i,
          1 / 16 ≤ tau ((ν : ℝ) * r) (p j).1 ∧ tau ((ν : ℝ) * r) (p j).1 ≤ 16 := by
        intro j r hr
        have h := hall r hr
        simp only [hCτ, Set.mem_ofPred_eq] at h
        exact h j
      have hconst : ∀ j : Fin (2 * R + 1), ∀ r ∈ slab M i, ∀ r' ∈ slab M i,
          ((Test1r X k (p j).2 (rhoR ν r (p j).1) ∧ Test2r X (p j).2 (rhoR ν r (p j).1)) ↔
            (Test1r X k (p j).2 (rhoR ν r' (p j).1) ∧ Test2r X (p j).2 (rhoR ν r' (p j).1))) := by
        intro j
        exact hBpconst j ((i : ℝ) / M) ((i : ℝ) / M + 1 / M)
          (div_nonneg (Nat.cast_nonneg _) hM0.le) (slab_end_le_one hM hi) (hwin j)
          (fun r hr hrB => hnoBp ⟨r, hmemBp j r hrB, hr⟩)
      by_cases hgall : ∀ r ∈ slab M i, ∀ j : Fin (2 * R + 1),
          Test1r X k (p j).2 (rhoR ν r (p j).1) ∧ Test2r X (p j).2 (rhoR ν r (p j).1)
      · right
        obtain ⟨sI, tI, sO, tO, h1, h2, h3, h4, h5, h6, h7, h8, hIn, hOut, hgap⟩ :=
          h69 ν A B T ((i : ℝ) / M) (1 / M) (2 * R + 1) (fun j => (p j).1) hA0 hB0
            (div_pos one_pos hM0) hT0 hz2 hwin
        refine ⟨sI, tI, sO, tO, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
        · rintro ⟨s, t0, r⟩ ⟨hs, ht, hr⟩
          show (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r)
          refine ⟨?_, fun j => ⟨hIn r hr s hs t0 ht j, hgall r hr j⟩⟩
          simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            slab_nonneg hr, slab_lt_one hM hi hr⟩
        · rintro ⟨s, t0, r⟩ ⟨hq, hr⟩
          have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
          obtain ⟨hbx, hV⟩ := hq'
          simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hbx
          obtain ⟨hsO, htO⟩ := hOut r hr s t0 hbx.1.1 hbx.1.2 hbx.2.1.1 hbx.2.1.2
            (fun j => (hV j).1)
          exact ⟨hsO, htO, hr⟩
        · calc _ ≤ _ := hgap
            _ = H := by rw [hH]; simp only [mul_one_div]
      · left
        obtain ⟨r0, hr0, j0, hj0⟩ : ∃ r0 ∈ slab M i, ∃ j0 : Fin (2 * R + 1),
            ¬ (Test1r X k (p j0).2 (rhoR ν r0 (p j0).1) ∧
              Test2r X (p j0).2 (rhoR ν r0 (p j0).1)) := by
          by_contra hcon
          exact hgall (fun r hr j => by_contra (fun hn => hcon ⟨r, hr, j, hn⟩))
        apply Set.eq_empty_of_forall_notMem
        rintro ⟨s, t0, r⟩ ⟨hq, hr⟩
        have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
        exact hj0 ((hconst j0 r hr r0 hr0).1 (hq'.2 j0).2)
    · left
      apply Set.eq_empty_of_forall_notMem
      rintro q ⟨hq, hr⟩
      exact hin ⟨q.2.2, hr, hVC q hq⟩
  -- assemble
  have hsum := slab_sum Ω (phi A B) (Vset X k ν A B R p) (h70 X k ν A B R p)
    (fun q hq => (show q ∈ rootBox ∧ Vcond X k ν A B R p q from hq).1) M hM
    D (A * B) E H _ Bad hD0 hDle hE0 hH0 hbox hBadcard hgood
  rw [hN, hmain]
  calc _ ≤ _ := hsum
    _ = A * B * slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
          (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν := by
      unfold slabErr
      rw [← hSmax, hE, hH]
      ring

end SlabProof506
end
