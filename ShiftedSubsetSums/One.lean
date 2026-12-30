import Batteries.Tactic.Lemma
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Support
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.SubsetSum
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Computability.Ackermann
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

section
-- Walk.lean
open Finset
open scoped BigOperators
namespace ESS

noncomputable def walk : List (Finset ℕ) → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | B :: L, f => 𝔼 x ∈ B, walk L (fun y => f (x + y))

noncomputable def collision (p : ℕ) (B : Finset ℕ) : ℝ :=
  𝔼 x ∈ B, 𝔼 y ∈ B, if x % p = y % p then (1 : ℝ) else 0

noncomputable def cost (p : ℕ) (L : List (Finset ℕ)) : ℝ :=
  (L.map (collision p)).sum

def coin (a : ℕ) : Finset ℕ := {0,a}

def valid (L : List (Finset ℕ)) := ∀ B ∈ L, B.Nonempty

end ESS
end

section
-- WalkLemmas.lean
open Finset
open scoped BigOperators
namespace ESS
noncomputable section
variable {L R : List (Finset ℕ)} {B A : Finset ℕ} {f g : ℕ → ℝ}

theorem valid0 : valid [] := by simp [valid]
theorem valid_cons : valid (B :: L) ↔ B.Nonempty ∧ valid L := by simp [valid]
theorem valid_app : valid (L ++ R) ↔ valid L ∧ valid R := by
  simp only [valid, List.mem_append, or_imp, forall_and]

theorem valid_coins (l : List ℕ) : valid (l.map coin) := by
  intro B hb
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨0, by simp [coin]⟩

theorem walk_const (h : valid L) (c : ℝ) : walk L (fun _ => c) = c := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    obtain ⟨hb,hl⟩ := valid_cons.mp h
    simp only [walk, ih hl, expect_const hb]

theorem walk_le (L : List (Finset ℕ)) (h : ∀ x, f x ≤ g x) : walk L f ≤ walk L g := by
  induction L generalizing f g with
  | nil => exact h 0
  | cons B L ih =>
    simp only [walk]
    exact expect_le_expect fun x _ => ih fun y => h (x+y)

theorem walk_le_const {c : ℝ} (hl : valid L) (h : ∀ x, f x ≤ c) : walk L f ≤ c :=
  (walk_le (g := fun _ => c) L h).trans_eq (walk_const hl c)

theorem const_le_walk {c : ℝ} (hl : valid L) (h : ∀ x, c ≤ f x) : c ≤ walk L f :=
  (walk_const hl c).symm.trans_le (walk_le (f := fun _ => c) L h)

theorem walk_add (L : List (Finset ℕ)) (f g : ℕ → ℝ) :
    walk L (fun x => f x + g x) = walk L f + walk L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons B L ih => simp only [walk, ih, expect_add_distrib]

theorem walk_mul (L : List (Finset ℕ)) (c : ℝ) (f : ℕ → ℝ) :
    walk L (fun x => c * f x) = c * walk L f := by
  induction L generalizing f with
  | nil => rfl
  | cons B L ih => simp only [walk, ih, ← mul_expect]

theorem walk_sum {ι : Type*} (L : List (Finset ℕ)) (s : Finset ι) (f : ℕ → ι → ℝ) :
    walk L (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, walk L (fun x => f x i) := by
  induction L generalizing f with
  | nil => rfl
  | cons B L ih => simp only [walk, ih, expect_sum_comm]

theorem walk_app (L R : List (Finset ℕ)) (f : ℕ → ℝ) :
    walk (L ++ R) f = walk L (fun x => walk R (fun y => f (x+y))) := by
  induction L generalizing f with
  | nil => simp [walk]
  | cons B L ih => simp only [List.cons_append, walk, ih, Nat.add_assoc]

theorem walk_expect {ι : Type*} (L : List (Finset ℕ)) (s : Finset ι) (f : ℕ → ι → ℝ) :
    walk L (fun x => 𝔼 i ∈ s, f x i) = 𝔼 i ∈ s, walk L (fun x => f x i) := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul, walk_mul, walk_sum]

theorem walk_app_comm (L R : List (Finset ℕ)) (f : ℕ → ℝ) :
    walk (L ++ R) f = walk (R ++ L) f := by
  induction L generalizing f with
  | nil => simp
  | cons B L ih =>
    simp only [List.cons_append, walk, ih, walk_app, walk_expect]
    simp only [walk, Nat.add_left_comm]

theorem walk_coin_bound {a : ℕ} {c : ℝ} (ha : 0 < a) (hL : valid L)
    (hm : coin a ∈ L) (h : ∀ x, c ≤ f x + f (x+a)) : c ≤ 2 * walk L f := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hm
  rw [valid_app, valid_cons] at hL
  rw [walk_app_comm, List.cons_append, walk, expect_eq_sum_div_card, coin,
    sum_pair ha.ne, card_pair ha.ne]
  have hr := valid_app.mpr (And.intro hL.2.2 hL.1)
  have step := const_le_walk (f := fun x => f x + f (x+a)) hr h
  rw [walk_add] at step
  simp only [zero_add, show (fun y => f (a+y)) = (fun y => f (y+a)) from
    funext fun y => by rw [Nat.add_comm a], Nat.cast_ofNat]
  linarith

def reachable : List (Finset ℕ) → ℕ → Prop
  | [], x => x = 0
  | B :: L, x => ∃ b ∈ B, ∃ y, reachable L y ∧ x = b+y

theorem walk_le_on (h : ∀ x, reachable L x → f x ≤ g x) : walk L f ≤ walk L g := by
  induction L generalizing f g with
  | nil => exact h 0 rfl
  | cons B L ih =>
    simp only [walk]
    exact expect_le_expect fun x hx => ih fun y hy => h (x+y) ⟨x,hx,y,hy,rfl⟩

theorem reachable_app {x : ℕ} (h : reachable (L ++ R) x) :
    ∃ a b, reachable L a ∧ reachable R b ∧ x=a+b := by
  induction L generalizing x with
  | nil => exact ⟨0,x,rfl,h,(zero_add x).symm⟩
  | cons B L ih =>
    obtain ⟨c,hc,y,hy,rfl⟩ := h
    obtain ⟨a,b,ha,hb,rfl⟩ := ih hy
    exact ⟨c+a,b,⟨c,hc,a,ha,rfl⟩,hb,(add_assoc c a b).symm⟩

end
end ESS
end

section
-- Arithmetic.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section

def common (a b u : ℕ) := Nat.gcd (Nat.gcd a b) u

def ht (a b u : ℕ) : ℝ :=
  if u = 0 then 0 else Real.log (((u+a+b) / common a b u : ℕ) : ℝ)

def factors (a b u : ℕ) : Finset ℕ :=
  let g := common a b u
  ((u/g) * ((u+a)/g) * ((u+b)/g) * ((u+a+b)/g)).primeFactors

def QuadBound : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → 0 < u →
    ht a b u ≤ B * (1 + ∑ p ∈ factors a b u, Real.log (p:ℝ))

end
end ESS
end

section
-- FourTermSeven.lean
/- Original definitions: Levent Alpöge, Apache 2.0. Source and license in
../数学成果_2026-12-29/02_Alpoge_41项/原始命题 (statements/FourTermEquation.lean).
Placeholder theorem removed. -/






set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound



end FourTermEquation

namespace LocalAudit
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open NumberField IsDedekindDomain Height Module
theorem seven (h : FourTermEquation.Bound) (c x : Fin 4 → ℚ)
    (hc : ∀ i, c i ≠ 0) (he : ∑ i, c i * x i ^ 7 = 0)
    (hne : ∀ i j, i ≠ j → c i * x i ^ 7 + c j * x j ^ 7 ≠ 0) :
    7 * logHeight x ≤ logHeight (fun i => (c i)⁻¹) +
      ((ack 13 28 : ℕ) * (count fun v : HeightOneSpectrum (𝓞 ℚ) =>
        ∃ i, v.valuation ℚ (c i) ≠ 1) + (ack 13 30 : ℕ)) := by
  have hv := h ℚ 7 (by decide) (by decide) c x hc he hne
  unfold FourTermEquation.Arithmetic.PlaneOctic.HeightLe at hv
  rw [Module.finrank_self, Rat.numberField_discr, Int.cast_one, abs_one,
    Real.log_one, add_zero, mul_one, Nat.cast_ofNat] at hv
  exact hv

theorem primitive_tuple (x : Fin 4 → ℤ) (hx : Finset.univ.gcd x = 1) :
    logHeight (fun i => (x i : ℚ)) = Real.log ↑(⨆ i, |x i|) :=
  Rat.logHeight_eq_max_abs_of_gcd_eq_one hx

theorem inverse_tuple (c : Fin 4 → ℚ) (y : Fin 4 → ℤ) (L : ℚ)
    (hL : L ≠ 0) (hy : Finset.univ.gcd y = 1) (hc : ∀ i, (y i : ℚ) = L / c i) :
    logHeight c⁻¹ = Real.log ↑(⨆ i, |y i|) := by
  have hvec : L • c⁻¹ = fun i => (y i : ℚ) := by
    funext i
    simp only [Pi.smul_apply, Pi.inv_apply, smul_eq_mul, hc, div_eq_mul_inv]
  rw [← logHeight_smul_eq_logHeight c⁻¹ hL, hvec, primitive_tuple y hy]




end LocalAudit
end
end

section
-- FourFactors.lean
open Finset
namespace FourBridge

def radical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

lemma radical_pos (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma log_radical (m : ℕ) :
    Real.log ((radical m : ℕ) : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
  unfold radical
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma extract_nat {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ m) :
    ∃ c x : ℕ, n = c * x ^ 7 ∧ c ∣ radical m ^ 6 := by
  let c := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 7)
  let x := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 7)
  refine ⟨c, x, ?_, ?_⟩
  · calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ = c * x ^ 7 := by
        unfold c x
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  · refine dvd_trans (b := (radical n)^6) ?_ ?_
    · unfold radical c
      rw [← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (by omega)
    · exact pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _
        (Nat.primeFactors_mono hd hm)) 6

lemma extract_int {t : ℤ} {m : ℕ} (ht : t ≠ 0) (hm : m ≠ 0)
    (hd : t.natAbs ∣ m) :
    ∃ c x : ℤ, t = c * x ^ 7 ∧ c ∣ ((radical m ^ 6 : ℕ) : ℤ) := by
  obtain ⟨c, x, he, hc⟩ := extract_nat (Int.natAbs_ne_zero.mpr ht) hm hd
  refine ⟨t.sign * (c : ℤ), x, ?_, ?_⟩
  · have H := Int.sign_mul_natAbs t
    rw [he, Nat.cast_mul, Nat.cast_pow, ← mul_assoc] at H
    exact H.symm
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_sign, ite_eq_right ht, one_mul]
    exact hc

lemma abs_le_of_dvd_nat {z : ℤ} {n : ℕ} (hn : 0 < n) (hd : z ∣ (n : ℤ)) :
    |z| ≤ (n : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.le_of_dvd hn (show z.natAbs ∣ n from Int.natAbs_dvd_natAbs.mpr hd)

end FourBridge
end

section
-- FourPlaces.lean
open NumberField IsDedekindDomain Height Module Finset
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
namespace FourBridge

lemma norm_product {M : ℕ} (s : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hs : ∀ v ∈ s, (M : 𝓞 ℚ) ∈ v.asIdeal) :
    (∏ v ∈ s, Ideal.absNorm v.asIdeal) ∣ M := by
  classical
  have hd : Ideal.span {(M : 𝓞 ℚ)} ≤ ∏ v ∈ s, v.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (fun v _ w _ h => HeightOneSpectrum.isCoprime_of_ne v w h)]
    exact le_iInf fun v => le_iInf fun hv => (Ideal.span_singleton_le_iff_mem _).mpr (hs v hv)
  have hn := Ideal.absNorm_dvd_absNorm_of_le hd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at hn
  exact hn

lemma count_le_log {M : ℕ} (hM : 0 < M) (P : HeightOneSpectrum (𝓞 ℚ) → Prop)
    (hp : ∀ v, P v → (M : 𝓞 ℚ) ∈ v.asIdeal) :
    count P ≤ Real.log (M : ℝ) := by
  classical
  let f (v : HeightOneSpectrum (𝓞 ℚ)) := ∑ᶠ _ : P v, Real.log (Ideal.absNorm v.asIdeal)
  change (∑ᶠ v, f v) ≤ _
  by_cases hf : Function.HasFiniteSupport f
  · let s := hf.toFinset
    have hs : ∀ v ∈ s, P v := by
      intro v hv
      have hv' : f v ≠ 0 := (Set.Finite.mem_toFinset hf).mp hv
      by_contra hn
      apply hv'
      simp [f, hn]
    have hd := norm_product s (fun v hv => hp v (hs v hv))
    have hp' (v : HeightOneSpectrum (𝓞 ℚ)) : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    have hpos : 0 < ∏ v ∈ s, Ideal.absNorm v.asIdeal :=
      Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (hp' v)
    calc
      (∑ᶠ v, f v) = ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal) := by
        rw [finsum_eq_sum f hf]
        refine Finset.sum_congr rfl fun v hv => ?_
        exact finsum_eq_single _ (hs v hv) (fun x h => (h (Subsingleton.elim _ _)).elim)
      _ = Real.log ((∏ v ∈ s, Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro v _
        exact_mod_cast hp' v
      _ ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.le_of_dvd hM hd)
  · rw [finsum_of_not_hasFiniteSupport hf]
    exact Real.log_natCast_nonneg M

lemma count_coeff {M : ℕ} (hM : 0 < M) (c : Fin 4 → ℤ) (hc : ∀ i, c i ∣ (M : ℤ)) :
    (count fun v : HeightOneSpectrum (𝓞 ℚ) => ∃ i, v.valuation ℚ (c i) ≠ 1)
      ≤ Real.log (M : ℝ) := by
  apply count_le_log hM
  rintro v ⟨i, hi⟩
  have hmem : (c i : 𝓞 ℚ) ∈ v.asIdeal := by
    by_contra hn
    have eq := (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr hn
    apply hi
    simpa only [map_intCast] using eq
  exact v.asIdeal.mem_of_dvd (by exact_mod_cast (map_dvd (Int.castRingHom (𝓞 ℚ)) (hc i))) hmem

lemma inverse_height {M : ℕ} (hM : 0 < M) (c : Fin 4 → ℤ)
    (hc : ∀ i, c i ∣ (M : ℤ)) :
    logHeight (fun i => (c i : ℚ)⁻¹) ≤ Real.log (M : ℝ) := by
  classical
  choose y hy using hc
  let z : Option (Fin 4) → ℤ := fun j => Option.elim j 1 y
  have hg : Finset.univ.gcd z = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one]
    exact Finset.gcd_dvd (f := z) (Finset.mem_univ none)
  have hsup : (⨆ i, |z i|) ≤ (M : ℤ) := by
    apply ciSup_le
    intro j
    apply abs_le_of_dvd_nat hM
    cases j with
    | none => exact one_dvd _
    | some i => exact ⟨c i, (hy i).trans (mul_comm _ _)⟩
  have hlo : (1 : ℤ) ≤ (⨆ i, |z i|) := by
    simpa [z] using (Finite.le_ciSup (fun i => |z i|) none)
  have hq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have he : (M : ℚ) • (fun i => (c i : ℚ)⁻¹) = ((Int.cast : ℤ → ℚ) ∘ z) ∘ some := by
    funext i
    change (M : ℚ) * (c i : ℚ)⁻¹ = (y i : ℚ)
    have hci : (c i : ℚ) ≠ 0 := by
      intro h
      have E : (M : ℚ) = (c i : ℚ) * (y i : ℚ) := by exact_mod_cast hy i
      exact hq (by rw [E, h, zero_mul])
    rw [← div_eq_mul_inv, div_eq_iff hci, mul_comm]
    exact_mod_cast hy i
  rw [← logHeight_smul_eq_logHeight _ hq, he]
  refine (logHeight_comp_le _ _).trans ?_
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hg]
  exact Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hlo)
    (by exact_mod_cast hsup)
end FourBridge
end

section
-- FourTuple.lean
open Finset
namespace FourBridge

def frame (p q r : ℕ) : Fin 4 → ℤ :=
  ![(p : ℤ), -((p+q:ℕ) : ℤ), -((p+r:ℕ) : ℤ), ((p+q+r:ℕ) : ℤ)]

def content (p q r : ℕ) := p * (p+q) * (p+r) * (p+q+r)

lemma frame_abs (p q r : ℕ) (i : Fin 4) :
    (frame p q r i).natAbs ∣ content p q r := by
  unfold content
  fin_cases i
  · change p ∣ _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p (p+q)) _) _
  · change (-((p+q:ℕ) : ℤ)).natAbs ∣ _
    rw [Int.natAbs_neg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left (p+q) p) _) _
  · change (-((p+r:ℕ) : ℤ)).natAbs ∣ _
    rw [Int.natAbs_neg]
    exact dvd_mul_of_dvd_left (dvd_mul_left (p+r) (p*(p+q))) _
  · exact dvd_mul_left (p+q+r) (p*(p+q)*(p+r))

lemma frame_sum (p q r : ℕ) : ∑ i, frame p q r i = 0 := by
  rw [Fin.sum_univ_four]
  simp [frame]
  omega

lemma frame_pair {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∀ i j, i ≠ j → frame p q r i + frame p q r j ≠ 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [frame] <;> omega

lemma frame_pos {p q r : ℕ} (hp : 0 < p) :
    ∀ i, frame p q r i ≠ 0 := by
  intro i
  fin_cases i <;> simp [frame] <;> omega

lemma frame_primitive {p q r : ℕ}
    (hp : ∀ d : ℕ, d ∣ p → d ∣ q → d ∣ r → d ∣ 1)
    (z : ℤ) (hz : ∀ i, z ∣ frame p q r i) : z ∣ 1 := by
  have hd (i : Fin 4) := Int.natAbs_dvd_natAbs.mpr (hz i)
  have h₀ : z.natAbs ∣ p := by simpa [frame] using hd 0
  have h₁ : z.natAbs ∣ p + q := by
    have e : z.natAbs ∣ (-((p+q:ℕ) : ℤ)).natAbs := hd 1
    rw [Int.natAbs_neg] at e
    exact e
  have h₂ : z.natAbs ∣ p + r := by
    have e : z.natAbs ∣ (-((p+r:ℕ) : ℤ)).natAbs := hd 2
    rw [Int.natAbs_neg] at e
    exact e
  exact Int.natAbs_dvd_natAbs.mp
    (hp _ h₀ ((Nat.dvd_add_iff_right h₀).mpr h₁) ((Nat.dvd_add_iff_right h₀).mpr h₂))

lemma reduce (a b u : ℕ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
      (∀ d : ℕ, d ∣ p → d ∣ q → d ∣ r → d ∣ 1) ∧
      ESS.ht a b u = Real.log ((p+q+r : ℕ) : ℝ) ∧
      ESS.factors a b u = (content p q r).primeFactors := by
  let g := ESS.common a b u
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgu : g ∣ u := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgu hu
  obtain ⟨p,hp⟩ := hgu
  obtain ⟨q,hq⟩ := hga
  obtain ⟨r,hr⟩ := hgb
  have dp : 0 < p := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
  have dq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hq; omega
  have dr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hr; omega
  refine ⟨p,q,r,dp,dq,dr,?_,?_,?_⟩
  · intro d h₁ h₂ h₃
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [mul_one]
    change g * d ∣ Nat.gcd (Nat.gcd a b) u
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
    · rw [hq]; exact mul_dvd_mul_left _ h₂
    · rw [hr]; exact mul_dvd_mul_left _ h₃
    · rw [hp]; exact mul_dvd_mul_left _ h₁
  · unfold ESS.ht
    rw [ite_eq_right hu.ne']
    change Real.log (((u+a+b)/g : ℕ) : ℝ) = _
    rw [hp, hq, hr, ← mul_add, ← mul_add, Nat.mul_div_cancel_left _ hg]
  · change ((u/g) * ((u+a)/g) * ((u+b)/g) * ((u+a+b)/g)).primeFactors = _
    rw [hp, hq, hr, ← mul_add, ← mul_add, ← mul_add]
    simp only [Nat.mul_div_cancel_left _ hg, content]
end FourBridge
end

section
-- FourBridge.lean
open Finset Height NumberField IsDedekindDomain
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm

namespace FourBridge

lemma height_of_factor {M : ℕ} (hM : 0 < M) (t c x : Fin 4 → ℤ)
    (ht : ∀ i, t i ≠ 0) (he : ∀ i, t i = c i * x i ^ 7)
    (hc : ∀ i, c i ∣ (M : ℤ)) (hg : Finset.univ.gcd x = 1) (j : Fin 4) :
    Real.log (|t j| : ℤ) ≤ Real.log (M : ℝ) + 7 * logHeight (fun i => (x i : ℚ)) := by
  let X := ⨆ i, |x i|
  have hx : |x j| ≤ X := Finite.le_ciSup (fun i => |x i|) j
  have hxj : x j ≠ 0 := by
    intro h
    apply ht j
    rw [he j, h]
    simp
  have hX : 0 < X := lt_of_lt_of_le (abs_pos.mpr hxj) hx
  have hz : |t j| ≤ (M : ℤ) * X ^ 7 := by
    rw [he j, abs_mul, abs_pow]
    exact mul_le_mul (abs_le_of_dvd_nat hM (hc j)) (pow_le_pow_left₀ (abs_nonneg _) hx 7)
      (by positivity) (by positivity)
  rw [LocalAudit.primitive_tuple x hg]
  change Real.log ((|t j| : ℤ) : ℝ) ≤ Real.log (M : ℝ) + 7 * Real.log (X : ℝ)
  calc
    _ ≤ Real.log ((M : ℝ) * (X : ℝ)^7) :=
      Real.log_le_log (by exact_mod_cast abs_pos.mpr (ht j)) (by exact_mod_cast hz)
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num

lemma from_coefficients (h : FourTermEquation.Bound)
    {M : ℕ} (hM : 0 < M) (t c x : Fin 4 → ℤ)
    (ht : ∀ i, t i ≠ 0) (he : ∀ i, t i = c i * x i ^ 7)
    (hc : ∀ i, c i ∣ (M : ℤ)) (hg : Finset.univ.gcd x = 1)
    (hs : ∑ i, t i = 0) (ho : ∀ i j, i ≠ j → t i + t j ≠ 0) (j : Fin 4) :
    Real.log (|t j| : ℤ) ≤ Real.log (M : ℝ) + (Real.log (M : ℝ) +
      ((ack 13 28 : ℕ) * Real.log (M : ℝ) + (ack 13 30 : ℕ))) := by
  have hn : ∀ i, (c i : ℚ) ≠ 0 := by
    intro i
    have hn' : c i ≠ 0 := by
      intro hh
      exact ht i (by rw [he i, hh, zero_mul])
    exact_mod_cast hn'
  have eq : ∀ i, (c i : ℚ) * (x i : ℚ)^7 = (t i : ℚ) := by
    intro i
    exact_mod_cast (he i).symm
  have hs' : ∑ i, (c i : ℚ) * (x i : ℚ)^7 = 0 := by
    simp_rw [eq]
    exact_mod_cast hs
  have ho' : ∀ i k, i ≠ k → (c i : ℚ) * (x i : ℚ)^7 + (c k : ℚ) * (x k : ℚ)^7 ≠ 0 := by
    intro i k hik
    rw [eq, eq]
    exact_mod_cast ho i k hik
  have bnd := LocalAudit.seven h (fun i => (c i : ℚ)) (fun i => (x i : ℚ)) hn hs' ho'
  refine (height_of_factor hM t c x ht he hc hg j).trans (add_le_add le_rfl (bnd.trans ?_))
  exact add_le_add (inverse_height hM c hc)
    (add_le_add (mul_le_mul_of_nonneg_left (count_coeff hM c hc) (Nat.cast_nonneg _)) le_rfl)

lemma from_integers (h : FourTermEquation.Bound) (m : ℕ) (t : Fin 4 → ℤ)
    (hm : m ≠ 0) (ht : ∀ i, t i ≠ 0) (hd : ∀ i, (t i).natAbs ∣ m)
    (hg : ∀ d : ℤ, (∀ i, d ∣ t i) → d ∣ 1)
    (hs : ∑ i, t i = 0) (ho : ∀ i j, i ≠ j → t i + t j ≠ 0) (j : Fin 4) :
    Real.log (|t j| : ℤ) ≤
      let L := Real.log ((radical m ^ 6 : ℕ) : ℝ)
      L + (L + ((ack 13 28 : ℕ) * L + (ack 13 30 : ℕ))) := by
  choose c x he hc using fun i => extract_int (ht i) hm (hd i)
  have hx : Finset.univ.gcd x = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one]
    apply hg
    intro i
    rw [he i]
    exact dvd_mul_of_dvd_right (dvd_pow (Finset.gcd_dvd (Finset.mem_univ i)) (by decide : 7 ≠ 0)) _
  exact from_coefficients h (pow_pos (radical_pos m) 6) t c x ht he hc hx hs ho j

lemma numerical_bound (A B : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : y = 6*x) :
    y + (y + (A * y + B)) ≤
      ((6*(A:ℝ)+12)+(B:ℝ)) * (1+x) := by
  rw [hy]
  have h₁ : 0 ≤ (A:ℝ) := Nat.cast_nonneg A
  have h₂ : 0 ≤ (B:ℝ)*x := mul_nonneg (Nat.cast_nonneg B) hx
  nlinarith

lemma frame_bound (h : FourTermEquation.Bound) {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hg : ∀ d : ℕ, d ∣ p → d ∣ q → d ∣ r → d ∣ 1) :
    Real.log ((p+q+r : ℕ) : ℝ) ≤
      ((6*((ack 13 28 : ℕ) : ℝ)+12)+((ack 13 30 : ℕ):ℝ)) *
        (1+ ∑ s ∈ (content p q r).primeFactors, Real.log (s:ℝ)) := by
  have hm : content p q r ≠ 0 := by unfold content; positivity
  have hh := from_integers h _ _ hm (frame_pos hp) (frame_abs p q r)
    (frame_primitive hg) (frame_sum p q r) (frame_pair hp hq hr) 3
  have he : |frame p q r 3| = ((p+q+r:ℕ) : ℤ) := abs_of_nonneg (Int.natCast_nonneg _)
  rw [he, Int.cast_natCast] at hh
  rw [← log_radical]
  refine hh.trans (numerical_bound _ _ _ _ (Real.log_natCast_nonneg _) ?_)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

end FourBridge

theorem quad_of_four (h : FourTermEquation.Bound) : ESS.QuadBound := by
  refine ⟨((6*((ack 13 28 : ℕ) : ℝ)+12)+((ack 13 30 : ℕ):ℝ)), ?_, ?_⟩
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by norm_num))
      (Nat.cast_nonneg _)
  · intro a b u ha hb hu
    obtain ⟨p,q,r,hp,hq,hr,hg,ht,hf⟩ := FourBridge.reduce a b u ha hb hu
    rw [ht, hf]
    exact FourBridge.frame_bound h hp hq hr hg
end

section
-- Lower.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {a b u v p N : ℕ} {L R : List (Finset ℕ)}

theorem comm_a (a b u : ℕ) : common a b u ∣ a :=
  dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
theorem comm_b (a b u : ℕ) : common a b u ∣ b :=
  dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
theorem comm_u (a b u : ℕ) : common a b u ∣ u :=
  Nat.gcd_dvd_right _ _
theorem comm_pos (ha : 0 < a) (b u : ℕ) : 0 < common a b u :=
  Nat.pos_of_dvd_of_pos (comm_a a b u) ha

theorem logNat_mono (hu : 0 < u) (huv : u ≤ v) : log (u:ℝ) ≤ log (v:ℝ) :=
  log_le_log (by positivity) (by exact_mod_cast huv)
theorem logNat_nn (u : ℕ) : 0 ≤ log (u:ℝ) := by
  rcases Nat.eq_zero_or_pos u with h|h
  · simp [h]
  exact log_nonneg (by exact_mod_cast h)

theorem ht_a (ha : 0 < a) (b : ℕ) (hu : 0 < u) :
    log ((a / common a b u : ℕ) : ℝ) ≤ ht a b u := by
  rw [ht, ite_eq_right hu.ne']
  exact logNat_mono (Nat.div_pos (Nat.le_of_dvd ha (comm_a a b u)) (comm_pos ha b u))
    (Nat.div_le_div_right (by omega))

theorem ht_nn (ha : 0 < a) (b u : ℕ) : 0 ≤ ht a b u := by
  by_cases hu : u = 0
  · simp [ht,hu]
  exact (logNat_nn _).trans (ht_a ha b (Nat.pos_of_ne_zero hu))

theorem ht_max (ha : 0 < a) (hu : 0 < u) (hN : 0 < N) (h : N ≤ u + a + b) :
    log (N:ℝ) - log (a:ℝ) ≤ ht a b u := by
  rw [ht, ite_eq_right hu.ne', sub_le_iff_le_add']
  let g := common a b u
  have hd : g ∣ u + a + b := dvd_add (dvd_add (comm_u ..) (comm_a ..)) (comm_b ..)
  have hp : 0 < (u+a+b)/g := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (comm_pos ha b u)
  have hl := logNat_mono hN (h.trans (le_of_eq (Nat.mul_div_cancel' hd).symm))
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (comm_pos ha b u).ne')
      (Nat.cast_ne_zero.mpr hp.ne')] at hl
  exact hl.trans (add_le_add_left (logNat_mono (comm_pos ha b u)
    (Nat.le_of_dvd ha (comm_a a b u))) _)

def wt (a p : ℕ) : ℝ := (a.factorization p : ℝ) * log (p:ℝ)
theorem wt_nn (a p : ℕ) : 0 ≤ wt a p := mul_nonneg (Nat.cast_nonneg _) (logNat_nn p)

theorem sum_wt (ha : 0 < a) : ∑ p ∈ a.primeFactors, wt a p = log (a:ℝ) := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization ha.ne', Nat.cast_prod]
  rw [log_prod]
  · simp only [wt, Nat.cast_pow, log_pow]
  · intro p hp
    have hpos := (Nat.mem_primeFactors.mp hp).1.pos
    positivity

def saved (a b u p : ℕ) : ℝ :=
  if u ≠ 0 ∧ ¬p ∣ common a b u then wt a p else 0

theorem saved_nn (a b u p : ℕ) : 0 ≤ saved a b u p := by
  unfold saved
  split
  · exact wt_nn _ _
  · exact le_rfl

theorem sum_saved (ha : 0 < a) (b u : ℕ) :
    ∑ p ∈ a.primeFactors, saved a b u p ≤ ht a b u := by
  by_cases hu : u = 0
  · simp [hu,saved,ht]
  let g := common a b u
  have hg : g ∣ a := comm_a a b u
  have hp : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha hg) (comm_pos ha b u)
  refine le_trans ?_ (ht_a ha b (Nat.pos_of_ne_zero hu))
  change _ ≤ log ((a/g:ℕ) : ℝ)
  rw [← sum_wt hp, sum_subset
    (show (a/g).primeFactors ⊆ a.primeFactors from fun q hq =>
      Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
        dvd_trans (Nat.mem_primeFactors.mp hq).2.1 (Nat.div_dvd_of_dvd hg), ha.ne'⟩)
    (f := wt (a/g))]
  · refine sum_le_sum fun p _ => ?_
    unfold saved
    split
    · next hy => simp [wt, Nat.factorization_div hg, Nat.factorization_eq_zero_of_not_dvd hy.2, g]
    · exact wt_nn _ _
  · intro p hpa hp'
    have hn : ¬p ∣ a/g := by
      intro hd
      exact hp' (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hpa).1,hd,hp.ne'⟩)
    simp [wt, Nat.factorization_eq_zero_of_not_dvd hn]

theorem saved_when (hu : u ≠ 0) (h : ¬p ∣ u) (a b : ℕ) : saved a b u p = wt a p :=
  ite_eq_left ⟨hu, fun hd => h (dvd_trans hd (comm_u ..))⟩

theorem saved_coin (a b : ℕ) (hv : 0 < v) (hv' : ¬p ∣ v)
    (hl : valid L) (hm : coin v ∈ L) :
    wt a p ≤ 2 * walk L (fun u => saved a b u p) := by
  apply walk_coin_bound hv hl hm
  intro x
  by_cases hd : p ∣ x
  · have hn : ¬ p ∣ x+v := fun h => hv' ((Nat.dvd_add_iff_right hd).mpr h)
    rw [saved_when (by omega : x+v ≠ 0) hn]
    exact le_add_of_nonneg_left (saved_nn ..)
  · have hn : x ≠ 0 := fun h => hd (by simp [h])
    rw [saved_when hn hd]
    exact le_add_of_nonneg_right (saved_nn ..)

theorem saved_b (a : ℕ) (hb : ¬p ∣ b) (hv : 0 < v)
    (hl : valid L) (hm : coin v ∈ L) :
    wt a p ≤ 2 * walk L (fun u => saved a b u p) := by
  apply walk_coin_bound hv hl hm
  intro x
  have hn : ¬p ∣ common a b (x+v) := fun hd => hb (dvd_trans hd (comm_b ..))
  have he : saved a b (x+v) p = wt a p := ite_eq_left ⟨by omega,hn⟩
  rw [he]
  exact le_add_of_nonneg_left (saved_nn ..)

def covers (A : Finset ℕ) (a b : ℕ) (L R : List (Finset ℕ)) : Prop :=
  valid L ∧ valid R ∧ (∃ v, 0 < v ∧ coin v ∈ L) ∧
    ∀ v ∈ A, v = a ∨ v = b ∨ coin v ∈ L ∨ coin v ∈ R

def primitive (A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ v ∈ A, ¬p ∣ v

variable {A : Finset ℕ}

theorem sum_saved_le (ha : 0 < a) (b : ℕ) (L : List (Finset ℕ)) :
    ∑ p ∈ a.primeFactors, walk L (fun u => saved a b u p) ≤ walk L (ht a b) := by
  rw [← walk_sum]
  exact walk_le L (sum_saved ha b)

theorem base_lower (ha : 0 < a) (hpos : ∀ v ∈ A, 0 < v) (hpr : primitive A)
    (hc : covers A a b L R) :
    log (a:ℝ) ≤ 2 * (walk L (ht a b) + walk R (ht a b)) := by
  obtain ⟨hl,hr,⟨w,hw,hwm⟩,hv⟩ := hc
  rw [← sum_wt ha]
  have aux (p : ℕ) (hp : p ∈ a.primeFactors) :
      wt a p ≤ 2 * walk L (fun u => saved a b u p) + 2 * walk R (fun u => saved a b u p) := by
    have pl : 0 ≤ walk L (fun u => saved a b u p) := const_le_walk hl fun u => saved_nn ..
    have pr : 0 ≤ walk R (fun u => saved a b u p) := const_le_walk hr fun u => saved_nn ..
    obtain ⟨v,hvA,hv'⟩ := hpr p (Nat.mem_primeFactors.mp hp).1
    rcases hv v hvA with h|h|h|h
    · exact (hv' (h.symm ▸ (Nat.mem_primeFactors.mp hp).2.1)).elim
    · subst v
      linarith [saved_b a hv' hw hl hwm]
    · linarith [saved_coin a b (hpos v hvA) hv' hl h]
    · linarith [saved_coin a b (hpos v hvA) hv' hr h]
  have hh := Finset.sum_le_sum aux
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  linarith [sum_saved_le ha b L, sum_saved_le ha b R]

theorem max_lower (ha : 0 < a) (hN : 0 < N)
    (hl : valid L) (hv : 0 < v) (hm : coin v ∈ L)
    (h : N = a ∨ N = b ∨ N = v) :
    log (N:ℝ) - log (a:ℝ) ≤ 2 * walk L (ht a b) := by
  apply walk_coin_bound hv hl hm
  intro x
  exact (ht_max ha (by omega : 0 < x+v) hN (by omega : N ≤ x+v+a+b)).trans
    (le_add_of_nonneg_left (ht_nn ha b x))

theorem paired_lower (ha : 0 < a) (hpos : ∀ v ∈ A, 0 < v) (hpr : primitive A)
    (hc : covers A a b L R) (hN : N ∈ A) :
    log (N:ℝ) ≤ 4 * (walk L (ht a b) + walk R (ht a b)) := by
  have hx := base_lower ha hpos hpr hc
  obtain ⟨hl,hr,⟨w,hw,hwm⟩,hv⟩ := hc
  have pl : 0 ≤ walk L (ht a b) := const_le_walk hl (ht_nn ha b)
  have pr : 0 ≤ walk R (ht a b) := const_le_walk hr (ht_nn ha b)
  have hn := hpos N hN
  rcases hv N hN with h|h|h|h
  · linarith [max_lower (b := b) ha hn hl hw hwm (Or.inl h)]
  · linarith [max_lower (b := b) ha hn hl hw hwm (Or.inr (Or.inl h))]
  · linarith [max_lower (b := b) ha hn hl hn h (Or.inr (Or.inr rfl))]
  · linarith [max_lower (b := b) ha hn hr hn h (Or.inr (Or.inr rfl))]

end
end ESS
end

section
-- Sample.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A J I X Y : Finset ℕ} {a b u v k m y : ℕ} {L R : List (Finset ℕ)}

theorem feasible_mono (h : I ⊆ A) (hu : u ∈ I.subsetSum) : u ∈ A.subsetSum :=
  Finset.subsetSum_mono h hu

theorem feasible_add (hX : X ⊆ A) (hY : Y ⊆ A) (h : Disjoint X Y)
    (hu : u ∈ X.subsetSum) (hv : v ∈ Y.subsetSum) : u+v ∈ A.subsetSum := by
  obtain ⟨B,hB,rfl⟩ := mem_subsetSum_iff.mp hu
  obtain ⟨C,hC,rfl⟩ := mem_subsetSum_iff.mp hv
  exact mem_subsetSum_iff.mpr ⟨B ∪ C,union_subset (hB.trans hX) (hC.trans hY),
    sum_union (h.mono hB hC)⟩

theorem feasible_remove (ha : a ∈ A) (hu : u ∈ (A.erase a).subsetSum) :
    u+a ∈ A.subsetSum := by
  exact feasible_add (erase_subset _ _) (singleton_subset_iff.mpr ha)
    (by simp) hu (subset_subsetSum (mem_singleton_self _))

theorem coins_ok {l : List ℕ} (hd : l.Nodup)
    (h : reachable (l.map coin) u) : u ∈ l.toFinset.subsetSum := by
  induction l generalizing u with
  | nil =>
    change u = 0 at h
    simp [h]
  | cons a l ih =>
    obtain ⟨hna,hl⟩ := List.nodup_cons.mp hd
    obtain ⟨x,hx,z,hz,rfl⟩ := h
    have hu := ih hl hz
    rw [List.toFinset_cons]
    simp only [coin, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · simpa only [zero_add] using feasible_mono (subset_insert a _) hu
    · rw [add_comm]
      exact feasible_remove (mem_insert_self _ _)
        (by simpa [Finset.erase_insert, hna] using hu)

def blocks (J : Finset ℕ) (L : List (Finset ℕ)) (k y : ℕ) : Prop :=
  L.length = k ∧ valid L ∧ (∀ u, reachable L u → u ∈ J.subsetSum) ∧
    ∀ D ∈ L, y ≤ D.card ∧ D ⊆ J.subsetSum

theorem make_blocks (hp : ∀ a ∈ J, 0<a) (hsize : J.card = k*m)
    (hy : 2*y ≤ m^2) : ∃ L, blocks J L k y := by
  induction k generalizing J with
  | zero =>
    refine ⟨[],rfl,valid0,?_,by simp⟩
    intro u hu
    change u = 0 at hu
    simp [hu]
  | succ k ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨D,hD,hd⟩ := exists_subset_card_eq (s := J) (n := m) (by omega)
    have hj : (J \ D).card = k*m := by rw [card_sdiff_of_subset hD]; omega
    obtain ⟨L,hk,hl,hs,hy'⟩ := ih (J := J \ D) (fun a ha => hp a (mem_sdiff.mp ha).1) hj
    refine ⟨D.subsetSum :: L,by simp [hk],valid_cons.mpr ⟨subsetSum_nonempty,hl⟩,?_,?_⟩
    · intro u hu
      obtain ⟨d,hd',z,hz,rfl⟩ := hu
      exact feasible_add hD sdiff_subset Finset.disjoint_sdiff hd' (hs _ hz)
    · intro B hb
      rcases List.mem_cons.mp hb with rfl|h
      · have hh := card_succ_choose_two_lt_card_subsetSum_of_pos (A := D)
          (fun a ha => hp a (hD ha))
        rw [Nat.choose_two_right,hd,Nat.add_sub_cancel,Nat.add_mul,one_mul,← sq] at hh
        exact ⟨by omega, subsetSum_mono hD⟩
      · exact ⟨(hy' B h).1, (hy' B h).2.trans (subsetSum_mono sdiff_subset)⟩

def body (A J : Finset ℕ) (a b : ℕ) := ((A \ J).erase b).erase a

def draw (A J : Finset ℕ) (L : List (Finset ℕ)) (a b : ℕ) :=
  L ++ (body A J a b).toList.map coin

theorem valid_draw (A J : Finset ℕ) (a b : ℕ) (h : valid L) :
    valid (draw A J L a b) := valid_app.mpr ⟨h, valid_coins _⟩

theorem coin_mem_draw (hv : v ∈ A) (hj : v ∉ J) (ha : v ≠ a) (hb : v ≠ b)
    (L : List (Finset ℕ)) : coin v ∈ draw A J L a b := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨v, by simp [body, hv,hj,ha,hb],rfl⟩

theorem reachable_draw (hj : J ⊆ A) (ha : a ∉ J) (hb : b ∉ J) (h : blocks J L k y)
    (hr : reachable (draw A J L a b) u) : u ∈ ((A.erase b).erase a).subsetSum := by
  obtain ⟨v,w,hv,hw,rfl⟩ := reachable_app hr
  have hc : w ∈ (body A J a b).subsetSum := by
    simpa using coins_ok (nodup_toList (body A J a b)) hw
  refine feasible_add ?_ ?_ ?_ (h.2.2.1 v hv) hc
  · intro x hx
    exact mem_erase.mpr ⟨fun e => ha (e ▸ hx),mem_erase.mpr ⟨fun e => hb (e ▸ hx),hj hx⟩⟩
  · intro x hx
    simp only [body,mem_erase,mem_sdiff] at hx
    exact mem_erase.mpr ⟨hx.1,mem_erase.mpr ⟨hx.2.1,hx.2.2.1⟩⟩
  · intro s hs ht x hx
    have hq := ht hx
    simp only [body,mem_erase,mem_sdiff] at hq
    exact (hq.2.2.2 (hs hx)).elim

structure Setup (A J X Y : Finset ℕ) (L : List (Finset ℕ)) (k m y : ℕ) : Prop where
  sub : J ⊆ A
  left : X ⊆ A \ J
  right : Y ⊆ A \ J
  sep : Disjoint X Y
  cx : X.card = m
  cy : Y.card = m
  blk : blocks J L k y

theorem two_samples {J₁ J₂ : Finset ℕ} (hs : Setup A J₁ X Y L k m y)
    (hs' : Setup A J₂ X Y R k m y) (hj : Disjoint J₁ J₂)
    (hpos : ∀ t ∈ A, 0<t) (hm : 2 ≤ m) (ha : a ∈ X) :
    covers A a b (draw A J₁ L a b) (draw A J₂ R a b) := by
  refine ⟨valid_draw _ _ _ _ hs.blk.2.1,valid_draw _ _ _ _ hs'.blk.2.1,?_,?_⟩
  · obtain ⟨v,hv,hva⟩ := Finset.exists_mem_ne (s := X) (by rw [hs.cx]; omega) a
    obtain ⟨hvA,hvj⟩ := mem_sdiff.mp (hs.left hv)
    by_cases he : v=b
    · obtain ⟨w,hw,hwa⟩ := Finset.exists_mem_ne (s := Y) (by rw [hs.cy]; omega) a
      obtain ⟨hwA,hwj⟩ := mem_sdiff.mp (hs.right hw)
      have hwb : w ≠ b := fun h => disjoint_left.mp hs.sep (by rwa [h,← he]) hw
      exact ⟨w,hpos w hwA,coin_mem_draw hwA hwj hwa hwb L⟩
    exact ⟨v,hpos v hvA,coin_mem_draw hvA hvj hva he L⟩
  · intro v hv
    by_cases he : v=a
    · exact Or.inl he
    by_cases he' : v=b
    · exact Or.inr (Or.inl he')
    refine Or.inr (Or.inr ?_)
    by_cases hj' : v ∈ J₁
    · exact Or.inr (coin_mem_draw hv (disjoint_left.mp hj hj') he he' R)
    exact Or.inl (coin_mem_draw hv hj' he he' L)

theorem setup_exists (hp : ∀ a ∈ A, 0<a) (hsize : 2*(k*m)+2*m ≤ A.card)
    (hy : 2*y ≤ m^2) :
    ∃ J₁ J₂ X Y L R, Setup A J₁ X Y L k m y ∧ Setup A J₂ X Y R k m y ∧
      Disjoint J₁ J₂ := by
  obtain ⟨J₁,h₁,c₁⟩ := exists_subset_card_eq (s := A) (n := k*m) (by omega)
  obtain ⟨J₂,h₂,c₂⟩ := exists_subset_card_eq (s := A \ J₁) (n := k*m)
    (by rw [card_sdiff_of_subset h₁]; omega)
  let I := (A \ J₁) \ J₂
  have hi : 2*m ≤ I.card := by
    unfold I
    rw [card_sdiff_of_subset h₂,card_sdiff_of_subset h₁]
    omega
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (s := I) (n := m) (by omega)
  obtain ⟨Y,hY,cY⟩ := exists_subset_card_eq (s := I \ X) (n := m)
    (by rw [card_sdiff_of_subset hX]; omega)
  have h₂' : J₂ ⊆ A := h₂.trans sdiff_subset
  have hI₁ : I ⊆ A \ J₁ := sdiff_subset
  have hI₂ : I ⊆ A \ J₂ := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
  have hY' : Y ⊆ I := hY.trans sdiff_subset
  have hd : Disjoint X Y := disjoint_sdiff.mono_right hY
  obtain ⟨L,hl⟩ := make_blocks (fun v hv => hp v (h₁ hv)) c₁ hy
  obtain ⟨R,hr⟩ := make_blocks (fun v hv => hp v (h₂' hv)) c₂ hy
  exact ⟨J₁,J₂,X,Y,L,R,
    ⟨h₁,hX.trans hI₁,hY'.trans hI₁,hd,cX,cY,hl⟩,
    ⟨h₂',hX.trans hI₂,hY'.trans hI₂,hd,cX,cY,hr⟩,disjoint_sdiff.mono_right h₂⟩

end
end ESS
end

section
-- Collision.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A P D J : Finset ℕ} {T n x y k m N : ℕ} {L : List (Finset ℕ)}

theorem prod_limit {d : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 < d) (h : ∀ p ∈ P, p ∣ d) :
    ∑ p ∈ P, log (p:ℝ) ≤ log (d:ℝ) := by
  have hs : P ⊆ d.primeFactors :=
    fun p hq => Nat.mem_primeFactors.mpr ⟨hp p hq, h p hq,hd.ne'⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => logNat_nn p)).trans ?_
  let f := d.primeFactors
  have ht (p : ℕ) (hq : p ∈ f) : 0 < p := (Nat.mem_primeFactors.mp hq).1.pos
  have hl := logNat_mono (Finset.prod_pos ht) (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
  rw [Nat.cast_prod,log_prod (fun i hi => Nat.cast_ne_zero.mpr (ht i hi).ne')] at hl
  exact hl

def agree (p x y : ℕ) : ℝ := if x % p = y % p then 1 else 0

theorem diff_budget (hp : ∀ p ∈ P, Nat.Prime p) (hne : x ≠ y) (hx : x ≤ T) (hy : y ≤ T) :
    ∑ p ∈ P, log (p:ℝ) * agree p x y ≤ log (T:ℝ) := by
  simp only [agree, mul_ite, mul_one, mul_zero, ← sum_filter]
  let Q := P.filter (fun p => x % p = y % p)
  have hq (p : ℕ) (h : p ∈ Q) := hp p (mem_filter.mp h).1
  rcases lt_or_gt_of_ne hne with h|h
  · refine (prod_limit hq (by omega : 0 < y-x) ?_).trans (logNat_mono (by omega) (by omega))
    intro p hq'
    exact Nat.ModEq.dvd' (mem_filter.mp hq').2
  · refine (prod_limit hq (by omega : 0 < x-y) ?_).trans (logNat_mono (by omega) (by omega))
    intro p hq'
    exact Nat.ModEq.dvd' (mem_filter.mp hq').2.symm

theorem point_budget (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ T)
    (hx : x ≤ T) (hy : y ≤ T) :
    ∑ p ∈ P, log (p:ℝ) * agree p x y ≤ log (T:ℝ) +
      (if y = x then (P.card:ℝ)*log (T:ℝ) else 0) := by
  split
  · next h =>
    subst y
    simp only [agree, ↓reduceIte, mul_one]
    have hb := Finset.sum_le_sum (s:=P) (f := fun p : ℕ => log (p:ℝ)) (g := fun _ => log (T:ℝ))
      (fun p hq => logNat_mono (hp p hq).pos (ht p hq))
    simpa only [sum_const,nsmul_eq_mul] using (hb.trans (le_add_of_nonneg_left (logNat_nn T)))
  · next h =>
    rw [add_zero]
    exact diff_budget hp (Ne.symm h) hx hy

theorem row_budget (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ T)
    (hd : ∀ u ∈ D, u ≤ T) (hc : P.card ≤ D.card) (hx : x ∈ D) :
    𝔼 y ∈ D, ∑ p ∈ P, log (p:ℝ) * agree p x y ≤ 2 * log (T:ℝ) := by
  have he : D.Nonempty := ⟨_,hx⟩
  refine (expect_le_expect (s := D) (fun y hy => point_budget hp ht (hd x hx) (hd y hy))).trans ?_
  rw [expect_add_distrib, expect_const he, expect_eq_sum_div_card, sum_ite_eq', ite_eq_left hx]
  have hdp : (0:ℝ) < D.card := by exact_mod_cast he.card_pos
  have hp' : (P.card:ℝ) ≤ D.card := by exact_mod_cast hc
  have hi : (P.card:ℝ)*log (T:ℝ)/D.card ≤ log (T:ℝ) := by
    rw [div_le_iff₀ hdp,mul_comm (log _)]
    exact mul_le_mul_of_nonneg_right hp' (logNat_nn T)
  linarith

theorem block_budget (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ T)
    (hd : ∀ u ∈ D, u ≤ T) (hc : P.card ≤ D.card) (he : D.Nonempty) :
    ∑ p ∈ P, log (p:ℝ) * collision p D ≤ 2 * log (T:ℝ) := by
  have aux : (𝔼 x ∈ D, 𝔼 y ∈ D, ∑ p ∈ P, log (p:ℝ) * agree p x y) ≤ 2 * log (T:ℝ) :=
    expect_le he fun _ hx => row_budget hp ht hd hc hx
  simpa only [expect_sum_comm, ← mul_expect, agree, collision] using aux

theorem cost_nn (p : ℕ) (L : List (Finset ℕ)) : 0 ≤ cost p L := by
  induction L with
  | nil => simp [cost]
  | cons D L ih =>
    change 0 ≤ collision p D + cost p L
    exact add_nonneg (expect_nonneg fun x _ => expect_nonneg fun y _ => by split <;> norm_num) ih

theorem total_budget (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, p ≤ T)
    (hv : valid L) (hh : ∀ D ∈ L, P.card ≤ D.card ∧ ∀ x ∈ D, x ≤ T) :
    ∑ p ∈ P, log (p:ℝ) * cost p L ≤ L.length * (2 * log (T:ℝ)) := by
  induction L with
  | nil => simp [cost]
  | cons D L ih =>
    obtain ⟨hd,hl⟩ := valid_cons.mp hv
    obtain ⟨hc,hb⟩ := hh D List.mem_cons_self
    have hcost (p : ℕ) : cost p (D::L) = collision p D + cost p L := by simp [cost]
    simp only [hcost, mul_add, sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [block_budget hp ht hb hc hd, ih hl (fun B h => hh B (List.mem_cons_of_mem _ h))]

theorem sub_le_total (hm : ∀ t ∈ A, t ≤ N) (hx : x ∈ A.subsetSum) : x ≤ A.card*N := by
  obtain ⟨D,hD,rfl⟩ := mem_subsetSum_iff.mp hx
  exact (sum_le_card_nsmul D id N (fun a ha => hm a (hD ha))).trans
    (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right N (card_le_card hD))

end
end ESS
end

section
-- CountBase.lean
open Finset
namespace ESS

/-- All primes dividing at least one nonzero subset sum. -/
def support (A : Finset ℕ) : Finset ℕ := A.subsetSum.biUnion Nat.primeFactors

def CountTarget : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
    c * ((Nat.primesLE (A.card^2)).card : ℝ) < (support A).card

lemma mem_support {A : Finset ℕ} {p : ℕ} :
    p ∈ support A ↔ ∃ u ∈ A.subsetSum, p.Prime ∧ p ∣ u ∧ u ≠ 0 := by
  simp only [support, mem_biUnion, Nat.mem_primeFactors]

end ESS
end

section
-- SharpBase.lean
namespace ESS

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

def missing (A : Finset ℕ) : Finset ℕ := Nat.primesLE (tri A.card) \ support A

def Balandraud : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), p.Prime → (∀ a ∈ A, 0 < a) →
    (∀ u ∈ A.subsetSum, u ≠ 0 → ¬p ∣ u) →
      tri (A.image (fun a => a % p)).card < p

end ESS
end

section
-- MBase.lean
open Finset Real
namespace ESS.Multi
noncomputable section

def total (n d : ℕ) : ℕ := ∑ i ∈ range n, (i / d + 1)

def sums (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (A.powerset.erase ∅).image (fun I => t + ∑ i ∈ I, a i)

def primes (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (sums A a t).biUnion Nat.primeFactors

def mult (A : Finset ℕ) (a : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ v : ℕ, (A.filter (fun i => a i = v)).card ≤ d

def prim (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ t → ∃ i ∈ A, ¬ p ∣ a i

lemma mem_sums {A : Finset ℕ} {a : ℕ → ℕ} {t x : ℕ} :
    x ∈ sums A a t ↔ ∃ I ⊆ A, I.Nonempty ∧ t + ∑ i ∈ I, a i = x := by
  simp only [sums, mem_image, mem_erase, mem_powerset, nonempty_iff_ne_empty]
  constructor
  · rintro ⟨I,⟨h1,h2⟩,h3⟩
    exact ⟨I,h2,h1,h3⟩
  · rintro ⟨I,h2,h1,h3⟩
    exact ⟨I,⟨h1,h2⟩,h3⟩

lemma mem_primes {A : Finset ℕ} {a : ℕ → ℕ} {t p : ℕ} :
    p ∈ primes A a t ↔ ∃ u ∈ sums A a t, p.Prime ∧ p ∣ u ∧ u ≠ 0 := by
  simp only [primes, mem_biUnion, Nat.mem_primeFactors]

def Height : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
  ∀ (A : Finset ℕ) (a : ℕ → ℕ) (t d : ℕ), n₀ ≤ A.card →
    1 ≤ d → d ≤ A.card → (∀ i ∈ A, 0 < a i) → mult A a d → prim A a t →
    (primes A a t).card ≤ (Nat.primesLE (total A.card d)).card →
    ∀ i ∈ A, log (a i : ℝ) ≤ C * (1 + log (A.card:ℝ))

end
end ESS.Multi
end

section
-- MHSums.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

def fs (a : ℕ → ℕ) (I : Finset ℕ) : Finset ℕ := I.powerset.image fun S => ∑ i ∈ S, a i

lemma mem_fs : x ∈ fs a I ↔ ∃ S ⊆ I, ∑ i ∈ S, a i = x := by
  simp only [fs,mem_image,mem_powerset]

lemma fs_empty : 0 ∈ fs a I := mem_fs.mpr ⟨∅,empty_subset _,sum_empty⟩

lemma fs_mono (h : I ⊆ J) : fs a I ⊆ fs a J := by
  intro x hx
  obtain ⟨S,hS,rfl⟩ := mem_fs.mp hx
  exact mem_fs.mpr ⟨S,hS.trans h,rfl⟩

lemma fs_add (hI : I ⊆ A) (hJ : J ⊆ A) (hd : Disjoint I J)
    (hu : u ∈ fs a I) (hv : v ∈ fs a J) : u+v ∈ fs a A := by
  obtain ⟨S,hS,rfl⟩ := mem_fs.mp hu
  obtain ⟨T,hT,rfl⟩ := mem_fs.mp hv
  exact mem_fs.mpr ⟨S ∪ T,union_subset (hS.trans hI) (hT.trans hJ),
    sum_union (hd.mono hS hT)⟩

lemma fs_add_single (hi : i ∈ I) (hu : u ∈ fs a (I.erase i)) :
    u+a i ∈ fs a I := by
  exact fs_add (erase_subset i I) (singleton_subset_iff.mpr hi)
    (by simp) hu (mem_fs.mpr ⟨{i},Subset.rfl,by simp⟩)

lemma fs_le (hu : u ∈ fs a I) : u ≤ ∑ i ∈ I, a i := by
  obtain ⟨S,hS,rfl⟩ := mem_fs.mp hu
  exact sum_le_sum_of_subset hS

lemma total_le_card (hN : ∀ i ∈ I, a i ≤ N) : ∑ i ∈ I, a i ≤ I.card*N := by
  simpa only [smul_eq_mul] using sum_le_card_nsmul I a N hN

lemma mult_mono (h : I ⊆ J) (hm : mult J a d) : mult I a d :=
  fun x => (card_le_card (filter_subset_filter _ h)).trans (hm x)

lemma card_image_mult (hm : mult I a d) : I.card ≤ d * (I.image a).card := by
  exact card_le_mul_card_image I d (fun v _ => hm v)

private lemma new_sums (hi : i ∈ I) (hp : ∀ j ∈ I, 0 < a j)
    (hmax : ∀ j ∈ I, a j ≤ a i) :
    (fs a (I.erase i)).card + (I.image a).card ≤ (fs a I).card := by
  let T := ∑ j ∈ I, a j
  let U := I.image a
  let f := fun x : ℕ => T - (if x = a i then 0 else x)
  have hval (x : ℕ) (hx : x ∈ U) : 0 < x ∧ x ≤ a i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨hp _ hj,hmax _ hj⟩
  have total : (∑ j ∈ I.erase i, a j) + a i = T := sum_erase_add _ _ hi
  have fresh (x : ℕ) (hx : x ∈ U) : (∑ j ∈ I.erase i, a j) < f x := by
    obtain ⟨hx1,hx2⟩ := hval _ hx
    unfold f
    split <;> omega
  have inj : Set.InjOn f (↑U : Set ℕ) := by
    intro x hx y hy e
    obtain ⟨hx1,hx2⟩ := hval _ hx
    obtain ⟨hy1,hy2⟩ := hval _ hy
    unfold f at e
    split at e <;> split at e <;> omega
  have hd : Disjoint (fs a (I.erase i)) (U.image f) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (not_lt_of_ge (fs_le hx)) (fresh _ hv)
  have hs : U.image f ⊆ fs a I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    unfold f
    split
    · exact mem_fs.mpr ⟨I,Subset.rfl,by simp [T]⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_fs.mpr ⟨I.erase j,erase_subset _ _,by
        have := sum_erase_add I a hj
        unfold T
        omega⟩
  have hh := card_le_card (union_subset (fs_mono (erase_subset i I)) hs)
  rw [card_union_of_disjoint hd, card_image_of_injOn inj] at hh
  exact hh

theorem fs_quadratic (hp : ∀ j ∈ I, 0 < a j) (hm : mult I a d) :
    I.card^2 ≤ 2*d*(fs a I).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases he : I.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image I a he
      have sub := erase_subset i I
      have h1 := ih (I.erase i) (erase_ssubset hi)
        (fun j hj => hp _ (sub hj)) (mult_mono sub hm)
      have h2 := Nat.mul_le_mul_left (2*d) (new_sums hi hp hmax)
      have h3 := card_image_mult hm
      have hc := card_erase_add_one hi
      rw [← hc] at h3 ⊢
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp he]

end
end ESS.Multi.MH
end

section
-- MHSetup.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

def blocks (a : ℕ → ℕ) (J : Finset ℕ) (L : List (Finset ℕ)) (k y : ℕ) : Prop :=
  L.length = k ∧ valid L ∧ (∀ u, reachable L u → u ∈ fs a J) ∧
    ∀ D ∈ L, y ≤ D.card ∧ D ⊆ fs a J

lemma make_blocks (hp : ∀ i ∈ J, 0 < a i) (hm : mult J a d) (hd : 0 < d)
    (hsize : J.card = k*m) (hy : 2*d*y ≤ m^2) :
    ∃ L, blocks a J L k y := by
  induction k generalizing J with
  | zero =>
    refine ⟨[],rfl,valid0,?_,by simp⟩
    intro u hu
    change u = 0 at hu
    rw [hu]
    exact fs_empty
  | succ k ih =>
    rw [Nat.succ_mul] at hsize
    obtain ⟨D,hD,hc⟩ := exists_subset_card_eq (s:=J) (n:=m) (by omega)
    have hJ : (J \ D).card = k*m := by rw [card_sdiff_of_subset hD]; omega
    obtain ⟨L,hk,hl,hs,hb⟩ := ih (fun i hi => hp i (mem_sdiff.mp hi).1)
      (mult_mono sdiff_subset hm) hJ
    refine ⟨fs a D :: L,by simp [hk],valid_cons.mpr ⟨⟨0,fs_empty⟩,hl⟩,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,z,hz,rfl⟩ := hu
      exact fs_add hD sdiff_subset Finset.disjoint_sdiff hx (hs _ hz)
    · intro B hB
      rcases List.mem_cons.mp hB with rfl|h
      · have he := fs_quadratic (fun j hj => hp j (hD hj)) (mult_mono hD hm)
        rw [hc] at he
        exact ⟨Nat.le_of_mul_le_mul_left (hy.trans he) (by positivity),fs_mono hD⟩
      · exact ⟨(hb B h).1,(hb B h).2.trans (fs_mono sdiff_subset)⟩

structure Setup (A : Finset ℕ) (a : ℕ → ℕ) (J X Y : Finset ℕ)
    (g : ℕ) (L : List (Finset ℕ)) (k m y : ℕ) : Prop where
  sub : J ⊆ A
  left : X ⊆ A \ J
  right : Y ⊆ A \ J
  sep : Disjoint X Y
  cx : X.card = m
  cy : Y.card = m
  guard : g ∈ J
  blk : blocks a (J.erase g) L k y

lemma setup_exists (hp : ∀ i ∈ A, 0 < a i) (hm : mult A a d) (hd : 0 < d)
    (hsize : 2*(k*m+1)+2*m ≤ A.card) (hy : 2*d*y ≤ m^2) :
    ∃ J₁ J₂ X Y g₁ g₂ L R, Setup A a J₁ X Y g₁ L k m y ∧ Setup A a J₂ X Y g₂ R k m y ∧
      Disjoint J₁ J₂ := by
  obtain ⟨J₁,h₁,c₁⟩ := exists_subset_card_eq (s := A) (n := k*m+1) (by omega)
  obtain ⟨J₂,h₂,c₂⟩ := exists_subset_card_eq (s := A \ J₁) (n := k*m+1)
    (by rw [card_sdiff_of_subset h₁]; omega)
  let I := (A \ J₁) \ J₂
  have hi : 2*m ≤ I.card := by
    unfold I
    rw [card_sdiff_of_subset h₂,card_sdiff_of_subset h₁]
    omega
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (s := I) (n := m) (by omega)
  obtain ⟨Y,hY,cY⟩ := exists_subset_card_eq (s := I \ X) (n := m)
    (by rw [card_sdiff_of_subset hX]; omega)
  have h₂' : J₂ ⊆ A := h₂.trans sdiff_subset
  have hI₁ : I ⊆ A \ J₁ := sdiff_subset
  have hI₂ : I ⊆ A \ J₂ := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
  have hY' : Y ⊆ I := hY.trans sdiff_subset
  have hdis : Disjoint X Y := disjoint_sdiff.mono_right hY
  obtain ⟨g₁,hg₁⟩ := card_pos.mp (show 0 < J₁.card by omega)
  obtain ⟨g₂,hg₂⟩ := card_pos.mp (show 0 < J₂.card by omega)
  have u₁ := (erase_subset g₁ J₁).trans h₁
  have u₂ := (erase_subset g₂ J₂).trans h₂'
  obtain ⟨L,hl⟩ := make_blocks (fun j hj => hp j (u₁ hj)) (mult_mono u₁ hm) hd
    (by rw [card_erase_of_mem hg₁,c₁]; omega : (J₁.erase g₁).card = k*m) hy
  obtain ⟨R,hr⟩ := make_blocks (fun j hj => hp j (u₂ hj)) (mult_mono u₂ hm) hd
    (by rw [card_erase_of_mem hg₂,c₂]; omega : (J₂.erase g₂).card = k*m) hy
  exact ⟨J₁,J₂,X,Y,g₁,g₂,L,R,
    ⟨h₁,hX.trans hI₁,hY'.trans hI₁,hdis,cX,cY,hg₁,hl⟩,
    ⟨h₂',hX.trans hI₂,hY'.trans hI₂,hdis,cX,cY,hg₂,hr⟩,disjoint_sdiff.mono_right h₂⟩

variable {g : ℕ}

def draw (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) (J : Finset ℕ) (g : ℕ)
    (L : List (Finset ℕ)) (i j : ℕ) : List (Finset ℕ) :=
  L ++ [{t+a g}] ++ (((body A J i j).toList.map a).map coin)

lemma valid_draw (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) (J : Finset ℕ) (g i j : ℕ)
    (h : valid L) : valid (draw A a t J g L i j) :=
  valid_app.mpr ⟨valid_app.mpr ⟨h,by simp [valid]⟩,valid_coins _⟩

lemma coin_mem_draw (hA : v ∈ A) (hj : v ∉ J) (hvi : v ≠ i) (hvj : v ≠ j)
    (a : ℕ → ℕ) (t g : ℕ) (L : List (Finset ℕ)) :
    coin (a v) ∈ draw A a t J g L i j := by
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨a v,List.mem_map.mpr ⟨v, by simp [body,hA,hj,hvi,hvj],rfl⟩,rfl⟩)

lemma coins_ok {l : List ℕ} (hd : l.Nodup)
    (h : reachable ((l.map a).map coin) u) : u ∈ fs a l.toFinset := by
  induction l generalizing u with
  | nil =>
    change u = 0 at h
    rw [h]
    exact fs_empty
  | cons i l ih =>
    obtain ⟨hna,hl⟩ := List.nodup_cons.mp hd
    obtain ⟨x,hx,z,hz,rfl⟩ := h
    have hu := ih hl hz
    rw [List.toFinset_cons]
    simp only [coin, mem_insert, mem_singleton] at hx
    rcases hx with rfl|h
    · simpa only [zero_add] using fs_mono (a:=a) (subset_insert i _) hu
    · rw [h,add_comm]
      exact fs_add_single (mem_insert_self _ _) (by simpa [Finset.erase_insert,hna] using hu)

lemma reach_draw (hs : Setup A a J X Y g L k m y) (hi : i ∉ J) (hj : j ∉ J)
    (hr : reachable (draw A a t J g L i j) u) :
    u ∈ sums ((A.erase j).erase i) a t := by
  obtain ⟨v,w,hv,hw,rfl⟩ := reachable_app hr
  obtain ⟨r,s,hr',hs',rfl⟩ := reachable_app hv
  obtain ⟨b,hb,z,hz,rfl⟩ := hs'
  change z = 0 at hz
  rw [mem_singleton.mp hb,hz,add_zero]
  have hc : w ∈ fs a (body A J i j) := by
    simpa using coins_ok (nodup_toList (body A J i j)) hw
  obtain ⟨S,hS,he⟩ := mem_fs.mp (hs.blk.2.2.1 r hr')
  obtain ⟨T,hT,ht⟩ := mem_fs.mp hc
  have hsg : g ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  have isub : insert g S ⊆ J := insert_subset hs.guard (hS.trans (erase_subset _ _))
  have sub : J ⊆ (A.erase j).erase i := fun x hx =>
    mem_erase.mpr ⟨fun e => hi (e ▸ hx),mem_erase.mpr ⟨fun e => hj (e ▸ hx),hs.sub hx⟩⟩
  have sub' : body A J i j ⊆ (A.erase j).erase i := by
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    obtain ⟨hne',hx''⟩ := mem_erase.mp hx'
    exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨hne',(mem_sdiff.mp hx'').1⟩⟩
  have dj : Disjoint J (body A J i j) := by
    apply disjoint_left.mpr
    intro x hx hw
    exact (mem_sdiff.mp ((erase_subset _ _).trans (erase_subset _ _) hw)).2 hx
  refine mem_sums.mpr ⟨insert g S ∪ T,union_subset (isub.trans sub) (hT.trans sub'),
    ⟨g,mem_union_left _ (mem_insert_self _ _)⟩,?_⟩
  rw [sum_union (dj.mono isub hT),sum_insert hsg,he,ht]
  omega

lemma sums_mono (h : I ⊆ J) (hu : u ∈ sums I a t) : u ∈ sums J a t := by
  obtain ⟨S,hS,hne,rfl⟩ := mem_sums.mp hu
  exact mem_sums.mpr ⟨S,hS.trans h,hne,rfl⟩

lemma sums_add (hi : i ∈ I) (hu : u ∈ sums (I.erase i) a t) :
    u+a i ∈ sums I a t := by
  obtain ⟨S,hS,_,rfl⟩ := mem_sums.mp hu
  have hni : i ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  refine mem_sums.mpr ⟨insert i S,insert_subset hi (hS.trans (erase_subset _ _)),
    ⟨i,mem_insert_self _ _⟩,?_⟩
  rw [sum_insert hni]
  omega

end
end ESS.Multi.MH
end

section
-- LocalPrime.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {a b x u p q z t y : ℕ} {L R : List (Finset ℕ)}

def rankVal (a b p : ℕ) := min (a.factorization p) (b.factorization p)

theorem removed_power (hp : Nat.Prime p) (ha : 0<a) (hb : 0<b)
    (ht : ∀ d : ℕ, d ∣ a → d ∣ b → d ∣ t)
    (h : p ∣ (u+t) / common a b u) :
    p ^ (rankVal a b p + 1) ∣ u+t := by
  let g := common a b u
  have hg : g ∣ u+t := dvd_add (comm_u ..) (ht g (comm_a ..) (comm_b ..))
  have hgp := comm_pos ha b u
  have hd : p ^ (g.factorization p+1) ∣ u+t := by
    rw [pow_succ]
    have hh := (hp.pow_dvd_iff_le_factorization (show g ≠ 0 from hgp.ne')).mpr (le_refl _)
    exact (Nat.mul_div_cancel' hg) ▸ (show p ^ (g.factorization p)*p ∣ g*((u+t)/g) from
      Nat.mul_dvd_mul hh h)
  by_cases hl : rankVal a b p ≤ g.factorization p
  · exact dvd_trans (pow_dvd_pow p (Nat.succ_le_succ hl)) hd
  unfold rankVal at hl
  have hda := (hp.pow_dvd_iff_le_factorization ha.ne').mpr
    (by omega : g.factorization p + 1 ≤ a.factorization p)
  have hdb := (hp.pow_dvd_iff_le_factorization hb.ne').mpr
    (by omega : g.factorization p + 1 ≤ b.factorization p)
  have hdu := (Nat.dvd_add_iff_left (ht _ hda hdb)).mpr hd
  have hc : p ^ (g.factorization p + 1) ∣ g :=
    Nat.dvd_gcd (Nat.dvd_gcd hda hdb) hdu
  exact (Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hgp.ne').mp hc)).elim

theorem four_powers (ha : 0<a) (hb : 0<b) (hp : p ∈ factors a b u)
    (hq : q ∣ p ^ (rankVal a b p + 1)) :
    q ∣ u ∨ q ∣ u+a ∨ q ∣ u+b ∨ q ∣ u+(a+b) := by
  obtain ⟨h,hp',_⟩ := Nat.mem_primeFactors.mp hp
  simp only [Nat.Prime.dvd_mul h] at hp'
  rcases hp' with ((he|he)|he)|he
  · exact Or.inl (dvd_trans hq (by simpa using
      (removed_power (u:=u) (t:=0) h ha hb (fun _ _ _ => dvd_zero _) (by simpa using he))))
  · exact Or.inr (Or.inl (dvd_trans hq (removed_power h ha hb (fun _ h _ => h) he)))
  · exact Or.inr (Or.inr (Or.inl (dvd_trans hq (removed_power h ha hb (fun _ _ h => h) he))))
  · exact Or.inr (Or.inr (Or.inr (dvd_trans hq
      (removed_power h ha hb (fun _ h h' => dvd_add h h') (by simpa [add_assoc] using he)))))

def hit (a b p u : ℕ) : ℝ := if p ∈ factors a b u then 1 else 0
def divides (q u : ℕ) : ℝ := if q ∣ u then 1 else 0

theorem hit_le (a b p u : ℕ) : hit a b p u ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem div_nn (q u : ℕ) : 0 ≤ divides q u := by
  unfold divides
  split <;> norm_num

theorem union_bound (ha : 0<a) (hb : 0<b)
    (hq : q ∣ p ^ (rankVal a b p + 1)) (u : ℕ) :
    hit a b p u ≤ divides q u + divides q (u+a) + divides q (u+b) + divides q (u+(a+b)) := by
  have h₀ := div_nn q u
  have h₁ := div_nn q (u+a)
  have h₂ := div_nn q (u+b)
  have h₃ := div_nn q (u+(a+b))
  unfold hit
  split
  · next h =>
    rcases four_powers ha hb h hq with he|he|he|he
    · have : divides q u = 1 := ite_eq_left he
      linarith
    · have : divides q (u+a) = 1 := ite_eq_left he
      linarith
    · have : divides q (u+b) = 1 := ite_eq_left he
      linarith
    · have : divides q (u+(a+b)) = 1 := ite_eq_left he
      linarith
  · linarith

def peak (L : List (Finset ℕ)) (q : ℕ) (c : ℝ) : Prop :=
  ∀ z : ℕ, walk L (fun u => if u%q = z%q then (1:ℝ) else 0) ≤ c

theorem peak_div {c : ℝ} (hv : valid L) (hn : 0 ≤ c) (hp : peak L q c) (t : ℕ) :
    walk L (fun u => divides q (u+t)) ≤ c := by
  by_cases he : ∃ z : ℕ, q ∣ z+t
  · obtain ⟨z,hz⟩ := he
    refine le_trans (walk_le L ?_) (hp z)
    intro u
    unfold divides
    split
    · next h =>
      have hq : u%q = z%q :=
        Nat.ModEq.add_right_cancel' t (h.modEq_zero_nat.trans hz.zero_modEq_nat)
      simp [hq]
    · split <;> norm_num
  · exact walk_le_const hv fun u => by rw [divides, ite_eq_right (fun hd => he ⟨u,hd⟩)]; exact hn

theorem hit_peak {c : ℝ} (ha : 0<a) (hb : 0<b)
    (hq : q ∣ p ^ (rankVal a b p + 1))
    (hl : valid L) (hr : valid R) (hn : 0 ≤ c) (hp : peak L q c) :
    walk (L ++ R) (hit a b p) ≤ 4*c := by
  have aux (t : ℕ) : walk (L ++ R) (fun u => divides q (u+t)) ≤ c := by
    rw [walk_app_comm,walk_app]
    apply walk_le_const hr
    intro x
    simpa only [add_assoc,add_left_comm,add_comm] using peak_div hl hn hp (x+t)
  have hh := walk_le (L ++ R) (union_bound ha hb hq)
  simp only [walk_add] at hh
  have h₀ := aux 0
  simp only [add_zero] at h₀
  linarith [aux a,aux b,aux (a+b)]

end
end ESS
end

section
-- EnergyBase.lean
open Finset
open scoped Pointwise
noncomputable section
namespace ESS.Energy

variable {q : ℕ} [NeZero q]

def energy (f : ZMod q → ℝ) := ∑ t, (f t)^2

def corr (f : ZMod q → ℝ) (x : ZMod q) := ∑ t, f (t - x) * f t

def gap (f : ZMod q → ℝ) (x : ZMod q) := ∑ t, (f (t-x) - f t)^2

def conv (μ f : ZMod q → ℝ) (t : ZMod q) := ∑ x, μ x * f (t-x)

structure Prob (f : ZMod q → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  tot : ∑ t, f t = 1

lemma shift_sum (f : ZMod q → ℝ) (x : ZMod q) : ∑ t, f (t-x) = ∑ t, f t :=
  (Equiv.subRight x).sum_comp f

lemma rev_sum (f : ZMod q → ℝ) (x : ZMod q) : ∑ t, f (x-t) = ∑ t, f t :=
  (Equiv.subLeft x).sum_comp f

lemma energy_nn (f : ZMod q → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma gap_nn (f : ZMod q → ℝ) (x : ZMod q) : 0 ≤ gap f x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma corr_nn {f : ZMod q → ℝ} (hf : Prob f) (x : ZMod q) : 0 ≤ corr f x :=
  sum_nonneg fun _ _ => mul_nonneg (hf.nn _) (hf.nn _)

lemma gap_eq (f : ZMod q → ℝ) (x : ZMod q) :
    gap f x = 2 * energy f - 2 * corr f x := by
  have e : ∑ t, f (t-x)^2 = energy f := shift_sum (fun z => f z ^ 2) x
  calc
    _ = ∑ t, ((f (t-x)^2 + f t^2) - 2 * (f (t-x)*f t)) := by
        apply sum_congr rfl
        intro t _
        ring
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, e, ← mul_sum]; unfold energy corr; ring

lemma corr_le (f : ZMod q → ℝ) (x : ZMod q) : corr f x ≤ energy f := by
  linarith [gap_eq f x, gap_nn f x]

lemma corr_total {f : ZMod q → ℝ} (hf : Prob f) : ∑ x, corr f x = 1 := by
  unfold corr
  rw [sum_comm]
  simp only [← sum_mul, rev_sum, hf.tot, one_mul]

lemma Prob.conv_prob {μ f : ZMod q → ℝ} (hμ : Prob μ) (hf : Prob f) : Prob (conv μ f) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => mul_nonneg (hμ.nn _) (hf.nn _), ?_⟩
  unfold conv
  rw [sum_comm]
  simp only [← mul_sum, shift_sum, hf.tot, mul_one, hμ.tot]

lemma conv_le (μ f : ZMod q → ℝ) (t : ZMod q) :
    conv μ f t ≤ (energy μ + energy f) / 2 := by
  have e : ∑ x, f (t-x)^2 = energy f := rev_sum (fun z => f z ^ 2) t
  rw [← e, energy, ← sum_add_distrib, le_div_iff₀ (by norm_num : (0:ℝ)<2), conv, sum_mul]
  apply sum_le_sum
  intro x _
  nlinarith [sq_nonneg (μ x - f (t - x))]

lemma corr_conv (μ f : ZMod q → ℝ) :
    ∑ d, corr μ d * corr f d = energy (conv μ f) := by
  have pair (x y : ZMod q) :
      corr f (x-y) = ∑ t, f (t-x) * f (t-y) := by
    rw [corr, ← shift_sum (fun t => f (t - (x-y)) * f t) y]
    apply sum_congr rfl
    intro t _
    rw [show t - y - (x-y) = t-x by abel]
  calc
    _ = ∑ x, ∑ d, μ (x-d) * μ x * corr f d := by
      simp only [corr, sum_mul]
      rw [sum_comm]
    _ = ∑ x, ∑ y, μ y * μ x * corr f (x-y) := by
      apply sum_congr rfl
      intro x _
      rw [← rev_sum (fun y => μ y * μ x * corr f (x-y)) x]
      simp only [sub_sub_cancel]
    _ = ∑ x, ∑ y, ∑ t, μ y * μ x * (f (t-x) * f (t-y)) := by
      simp only [pair, mul_sum]
    _ = ∑ t, ∑ x, ∑ y, μ y * μ x * (f (t-x) * f (t-y)) := by
      conv_lhs => arg 2; ext x; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      unfold energy conv
      apply sum_congr rfl
      intro t _
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring

lemma avg_gap {μ : ZMod q → ℝ} (hμ : Prob μ) (f : ZMod q → ℝ) :
    ∑ d, corr μ d * gap f d = 2 * (energy f - energy (conv μ f)) := by
  simp only [gap_eq, mul_sub, sum_sub_distrib]
  rw [← sum_mul, corr_total hμ, ← corr_conv]
  congr 1
  · ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring

lemma energy_le {μ : ZMod q → ℝ} (hμ : Prob μ) (f : ZMod q → ℝ) :
    energy (conv μ f) ≤ energy f := by
  have t : 0 ≤ ∑ d, corr μ d * gap f d :=
    sum_nonneg fun d _ => mul_nonneg (corr_nn hμ d) (gap_nn f d)
  rw [avg_gap hμ] at t
  linarith

end ESS.Energy
end
end

section
-- EnergyGrowth.lean
open Finset
open scoped Pointwise
noncomputable section
namespace ESS.Energy

variable {q : ℕ} [NeZero q]

lemma one_gap (f : ZMod q → ℝ) (x y : ZMod q) (n : ℝ) :
    n * gap f (x+y) ≤ (n+1) * gap f x + n*(n+1) * gap f y := by
  have e : ∑ t, (f (t-y-x) - f (t-y))^2 = gap f x :=
    shift_sum (fun z => (f (z-x) - f z)^2) y
  rw [← e, gap, gap, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [show t-(x+y)=t-y-x by abel]
  linarith only [sq_nonneg ((f (t-y-x)-f (t-y))-n*(f (t-y)-f t))]

lemma gap_add (f : ZMod q → ℝ) {x y : ZMod q} {n t : ℝ} (hn : 0 < n)
    (hx : gap f x ≤ n^2 * t) (hy : gap f y ≤ t) :
    gap f (x+y) ≤ (n+1)^2 * t := by
  apply le_of_mul_le_mul_left _ hn
  refine (one_gap f x y n).trans ?_
  calc
    _ ≤ (n+1) * (n^2 * t) + n*(n+1) * t :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = _ := by ring

lemma cd {p : ℕ} (hmin : AddMonoid.minOrder (ZMod q) = p)
    {U V : Finset (ZMod q)} (hu : U.Nonempty) (hv : V.Nonempty) :
    min p (U.card + V.card - 1) ≤ (U+V).card := by
  have a := cauchy_davenport_minOrder_add hu hv
  simpa only [hmin, min_le_iff, Nat.cast_le] using a

lemma grow {p : ℕ} (hmin : AddMonoid.minOrder (ZMod q) = p)
    (f : ZMod q → ℝ) {D : Finset (ZMod q)} (hd : D.Nonempty)
    {t : ℝ} (ht : ∀ x ∈ D, gap f x ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Finset (ZMod q), F.Nonempty ∧ min p (1+n*(D.card-1)) ≤ F.card ∧
      ∀ z ∈ F, gap f z ≤ (n:ℝ)^2*t := by
  have dpos := card_pos.mpr hd
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨D,hd,?_,?_⟩
    · rw [one_mul]
      omega
    · simpa using ht
  | succ n hn ih =>
    obtain ⟨F,hf,hcard,hgap⟩ := ih
    refine ⟨F+D,add_nonempty.mpr ⟨hf,hd⟩,?_,?_⟩
    · apply le_trans _ (cd hmin hf hd)
      rw [Nat.succ_mul]
      omega
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      rw [Nat.cast_succ]
      exact gap_add f (by exact_mod_cast hn : 0 < (n:ℝ)) (hgap x hx) (ht y hy)

lemma small_gap_card {μ : ZMod q → ℝ} (hμ : Prob μ)
    {R a : ℝ} (ha : 0 < a) (hR : energy μ ≤ R) (f : ZMod q → ℝ)
    (hloss : energy f - energy (conv μ f) ≤ a) :
    ∃ D : Finset (ZMod q), (2:ℝ)/3 ≤ (D.card:ℝ) * R ∧ ∀ x ∈ D, gap f x ≤ 6*a := by
  classical
  let D := univ.filter fun x : ZMod q => gap f x ≤ 6*a
  refine ⟨D,?_,fun x hx => (mem_filter.mp hx).2⟩
  have ht : ∑ x, corr μ x * (6*a) ≤
      ∑ x, ((if x ∈ D then R*(6*a) else 0) + corr μ x * gap f x) := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ D
    · rw [ite_eq_left hx]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right ((corr_le μ x).trans hR) (by positivity))
        (mul_nonneg (corr_nn hμ _) (gap_nn _ _))
    · rw [ite_eq_right hx,zero_add]
      have h' : 6*a < gap f x := by simpa [D] using hx
      exact mul_le_mul_of_nonneg_left h'.le (corr_nn hμ x)
  rw [← sum_mul, corr_total hμ, one_mul, sum_add_distrib, avg_gap hμ f,
    ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_right _ ha
  linarith

lemma by_corr {f : ZMod q → ℝ} (hf : Prob f) {F : Finset (ZMod q)} (hF : F.Nonempty)
    {t : ℝ} (ht : ∀ x ∈ F, gap f x ≤ 2*t) :
    energy f ≤ 1/(F.card:ℝ)+t := by
  have hi : ∑ _ ∈ F, (energy f - t) ≤ ∑ x, corr f x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun x _ _ => corr_nn hf x))
    apply sum_le_sum
    intro x hx
    linarith only [ht x hx,gap_eq f x]
  rw [corr_total hf,sum_const,nsmul_eq_mul,mul_comm] at hi
  have pos : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  exact (sub_le_iff_le_add).mp ((le_div_iff₀ pos).mpr hi)

lemma loss_step {μ f : ZMod q → ℝ} (hμ : Prob μ) (hf : Prob f)
    {p h : ℕ} (hh : 2 ≤ h) (hp : 0 < p) (hmin : AddMonoid.minOrder (ZMod q) = p)
    {R a : ℝ} (ha : 0 < a) (hR : energy μ ≤ R) (hr : R ≤ 1/2)
    (hloss : energy f - energy (conv μ f) ≤ a) :
    ∃ d : ℕ, 1 ≤ d ∧ 1 ≤ 6 * (d:ℝ) * R ∧
      energy f ≤ 1/(↑(min p (1+h*d)):ℝ) + 3 * (h:ℝ)^2 * a := by
  obtain ⟨D,hcard,ht⟩ := small_gap_card hμ ha hR f hloss
  have d2real : 2 ≤ (D.card:ℝ) := by
    by_contra! h'
    have h'1 : D.card < 2 := by exact_mod_cast h'
    have h'2 : (D.card:ℝ) ≤ 1 := by exact_mod_cast (show D.card ≤ 1 by omega)
    nlinarith [(show 0 ≤ (D.card:ℝ) by positivity)]
  have d2 : 2 ≤ D.card := by exact_mod_cast d2real
  have hd : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨F,hf',hF,hgap⟩ := grow hmin f hd ht h (by omega)
  refine ⟨D.card-1,by omega,?_,?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ D.card),Nat.cast_one]
    linarith
  · have p' : 0 < (↑(min p (1+h*(D.card-1))) : ℝ) := by positivity
    refine le_trans ?_ (add_le_add (one_div_le_one_div_of_le p'
        (Nat.cast_le.mpr hF)) (le_refl (3 * (h:ℝ)^2 * a)))
    exact by_corr hf hf' (fun x hx => by linarith only [hgap x hx])

end ESS.Energy
end
end

section
-- EnergyLaw.lean
open Finset
open scoped Pointwise BigOperators
noncomputable section
namespace ESS.Energy

variable {q : ℕ} [NeZero q]

def law (q : ℕ) (L : List (Finset ℕ)) (z : ZMod q) :=
  walk L (fun u => if (u:ZMod q) = z then (1:ℝ) else 0)

lemma law_nat (q : ℕ) (L : List (Finset ℕ)) (z : ℕ) :
    walk L (fun u => if u%q=z%q then (1:ℝ) else 0) = law q L z := by
  simp only [law,ZMod.natCast_eq_natCast_iff']

lemma law_cons (B : Finset ℕ) (L : List (Finset ℕ)) (z : ZMod q) :
    law q (B::L) z = (𝔼 x ∈ B, law q L (z-x)) := by
  unfold law
  rw [walk]
  refine expect_congr rfl (fun x _ => ?_)
  congr 1
  funext y
  simp only [Nat.cast_add,eq_sub_iff_add_eq,add_comm]

omit [NeZero q] in
lemma law_one (B : Finset ℕ) (z : ZMod q) :
    law q [B] z = (𝔼 x ∈ B, if (x:ZMod q) = z then (1:ℝ) else 0) := by
  simp [law,walk]

lemma law_prob {L : List (Finset ℕ)} (hv : valid L) : Prob (law q L) := by
  induction L with
  | nil =>
    constructor
    · intro x
      simp [law,walk]
      split <;> norm_num
    · simp [law,walk]
  | cons B L ih =>
    have hB := hv B List.mem_cons_self
    have hl := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    refine ⟨fun z => ?_,?_⟩
    · rw [law_cons]
      exact expect_nonneg fun x _ => hl.nn _
    · simp only [law_cons]
      rw [← expect_sum_comm]
      simp only [shift_sum,hl.tot,expect_const hB]

lemma law_eval (B : Finset ℕ) (g : ZMod q → ℝ) :
    ∑ t, law q [B] t * g t = (𝔼 x ∈ B, g x) := by
  simp only [law_one,expect_mul]
  rw [← expect_sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

lemma law_energy (B : Finset ℕ) : energy (law q [B]) = collision q B := by
  simp only [energy,sq]
  rw [law_eval]
  simp only [law_one,collision,ZMod.natCast_eq_natCast_iff']
  rw [expect_comm]

lemma law_append (L K : List (Finset ℕ)) :
    law q (L++K) = conv (law q L) (law q K) := by
  induction L with
  | nil =>
    funext z
    simp [conv,law,walk]
  | cons B L ih =>
    funext z
    rw [List.cons_append,law_cons,ih]
    simp only [conv,law_cons,expect_mul]
    rw [← expect_sum_comm]
    refine expect_congr rfl (fun x _ => ?_)
    rw [← shift_sum (fun t => law q L t * law q K (z - x - t)) (x:ZMod q)]
    apply sum_congr rfl
    intro t _
    rw [show z - x - (t - x) = z - t by abel]

lemma law_perm {L K : List (Finset ℕ)} (hp : L.Perm K) : law q L = law q K := by
  induction hp with
  | nil => rfl
  | cons a hp ih =>
    funext z
    simp only [law_cons,ih]
  | swap a b L =>
    funext z
    simp only [law_cons]
    rw [expect_comm]
    apply expect_congr rfl
    intro x _
    apply expect_congr rfl
    intro y _
    rw [sub_right_comm]
  | trans p1 p2 h1 h2 => exact h1.trans h2

lemma law_step (B : Finset ℕ) (L : List (Finset ℕ)) :
    law q (B::L) = conv (law q [B]) (law q L) := law_append [B] L

lemma valid_one {B : Finset ℕ} (hB : B.Nonempty) : valid [B] := by
  simpa [valid] using hB

omit [NeZero q] in
lemma coin_collision {x : ℕ} (hx : x%q≠0) : collision q (coin x) = 1/2 := by
  have hn : x ≠ 0 := by intro e; simp [e] at hx
  have hz : (0:ℕ) ∉ ({x} : Finset ℕ) := by simpa using hn.symm
  simp only [collision,coin,expect_eq_sum_div_card,sum_insert hz,sum_singleton,
    card_insert_of_notMem hz,card_singleton]
  norm_num [hx,hx.symm]

lemma law_ignores {L K : List (Finset ℕ)} (hv : valid K)
    {W : ℝ} (hw : ∀ z, law q L z ≤ W) : ∀ z, law q (K++L) z ≤ W := by
  induction K with
  | nil => simpa
  | cons B K ih =>
    have hB := hv B List.mem_cons_self
    have hb := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    intro z
    rw [List.cons_append,law_cons]
    exact (expect_le_expect (g:=fun _ => W) (fun _ _ => hb _)).trans_eq (expect_const hB _)

end ESS.Energy
end
end

section
-- EnergyGroups.lean
open Finset
open scoped Pointwise
noncomputable section
namespace ESS.Energy

variable {q : ℕ} [NeZero q]

lemma seq_bound {R a W : ℝ} (_ha : 0 < a)
    (step : ∀ μ f : ZMod q → ℝ, Prob μ → Prob f → energy μ ≤ R →
      energy f - energy (conv μ f) ≤ a → energy f ≤ W)
    {L : List (Finset ℕ)} (hv : valid L) (hb : ∀ B ∈ L, collision q B ≤ R)
    (hL : L ≠ []) (hw : W < energy (law q L)) :
    energy (law q L) + ((L.length:ℝ)-1) * a ≤ R := by
  induction L with
  | nil => contradiction
  | cons B T ih =>
    have he : energy (law q [B]) ≤ R := by
      rw [law_energy]
      exact hb B List.mem_cons_self
    by_cases ht : T = []
    · subst T
      simpa using he
    have hvt : valid T := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hp : Prob (law q [B]) := law_prob (valid_one (hv _ List.mem_cons_self))
    have hle : energy (law q (B::T)) ≤ energy (law q T) := by
      rw [law_step]
      exact energy_le hp _
    have hwt := hw.trans_le hle
    have hdrop : a < energy (law q T) - energy (law q (B::T)) := by
      rw [law_step]
      by_contra! hn
      exact (not_le.mpr hwt) (step _ _ hp (law_prob hvt) he hn)
    have hr := ih hvt (fun x hx => hb x (List.mem_cons_of_mem _ hx)) ht hwt
    rw [List.length_cons,Nat.cast_succ]
    linarith

lemma long_bound {R a W : ℝ} (ha : 0 < a) (hw : 0 ≤ W)
    (step : ∀ μ f : ZMod q → ℝ, Prob μ → Prob f → energy μ ≤ R →
      energy f - energy (conv μ f) ≤ a → energy f ≤ W)
    {L : List (Finset ℕ)} (hv : valid L) (hb : ∀ B ∈ L, collision q B ≤ R)
    (hL : 0 < L.length) (hlen : R ≤ ((L.length:ℝ)-1)*a) :
    energy (law q L) ≤ W := by
  by_contra! h
  have hh := seq_bound ha step hv hb (List.ne_nil_of_length_pos hL) h
  linarith

lemma with_groups {L U V : List (Finset ℕ)} (hl : (U++V).Perm L)
    (hv : valid L) {t : ℕ} (ht : 2*t ≤ V.length)
    {R W : ℝ} (hr : ∀ B ∈ V, collision q B ≤ R)
    (groups : ∀ J : List (Finset ℕ), valid J → t ≤ J.length →
      (∀ B ∈ J, collision q B ≤ R) → energy (law q J) ≤ W) :
    ∀ z, law q L z ≤ W := by
  have hv' : valid (U++V) := fun B hB => hv B (hl.mem_iff.mp hB)
  have hu : valid U := fun B hB => hv' B (List.mem_append_left V hB)
  have hvv : valid V := fun B hB => hv' B (List.mem_append_right U hB)
  have g1 := groups (V.take t)
    (fun B hB => hvv B (List.mem_of_mem_take hB))
    (by rw [List.length_take]; omega)
    (fun B hB => hr B (List.mem_of_mem_take hB))
  have g2 := groups (V.drop t)
    (fun B hB => hvv B (List.mem_of_mem_drop hB))
    (by rw [List.length_drop]; omega)
    (fun B hB => hr B (List.mem_of_mem_drop hB))
  rw [← law_perm hl]
  apply law_ignores hu
  intro z
  rw [← List.take_append_drop t V,law_append]
  exact (conv_le _ _ _).trans (by linarith)

lemma growth_for_blocks {p h : ℕ} [NeZero p] (hh : 2 ≤ h) (hp : p.Prime)
    {R : ℝ} (hr : R ≤ 1/2) (hpos : 0 < R) {J : List (Finset ℕ)}
    (hv : valid J) (hj : 2*h^3 ≤ J.length)
    (hb : ∀ B ∈ J, collision p B ≤ R) :
    energy (law p J) ≤ 1/(p:ℝ)+10*R/h := by
  have hreal : 0 < (h:ℝ) := by positivity
  have hpow : 1 ≤ (h:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ h by omega))
  have plen : 2*(h:ℝ)^3 ≤ (J.length:ℝ) := by exact_mod_cast hj
  have hplen : 0 < J.length := by
    have : 0 < 2*h^3 := by positivity
    omega
  refine long_bound (a := R/(h:ℝ)^3) (by positivity) (by positivity) ?_ hv hb hplen ?_
  · intro μ f hμ hf he hd
    obtain ⟨d,hd',hrd,hen⟩ := loss_step hμ hf hh hp.pos
      (ZMod.minOrder_of_prime hp) (by positivity) he hr hd
    have hle : 1/(↑(min p (1+h*d)):ℝ) ≤ 1/(p:ℝ)+6*R/h := by
      have hdreal : 0 < (d:ℝ) := by positivity
      rcases le_total p (1+h*d) with h1|h1
      · rw [min_eq_left h1]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h1]
        refine le_add_of_nonneg_of_le (by positivity) ?_
        have le1 : 1/(↑(1+h*d):ℝ) ≤ 1/((h:ℝ)*d) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith
        apply le1.trans
        field_simp
        linarith
    have e : 3*(h:ℝ)^2 * (R/(h:ℝ)^3) = 3*R/h := by field_simp
    rw [e] at hen
    have hrh : 0 ≤ R/(h:ℝ) := by positivity
    simp only [div_eq_mul_inv] at hrh hen hle ⊢
    linarith only [hrh,hen,hle]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<(h:ℝ)^3),mul_comm R]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

lemma growth_for_coins {p h : ℕ} (hh : 2 ≤ h) (hp : p.Prime) (hph : h ≤ p)
    (hmin : AddMonoid.minOrder (ZMod q) = p)
    {J : List (Finset ℕ)} (hv : valid J) (hj : h^3 ≤ J.length)
    (hb : ∀ B ∈ J, collision q B ≤ 1/2) :
    energy (law q J) ≤ 3/(h:ℝ) := by
  have hreal : 0 < (h:ℝ) := by positivity
  have hpow : 4 ≤ (h:ℝ)^3 := by
    have h2 : (2:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 3]
  have plen : (h:ℝ)^3 ≤ (J.length:ℝ) := by exact_mod_cast hj
  have hplen : 0 < J.length := lt_of_lt_of_le (by positivity) hj
  refine long_bound (a := 2/(3*(h:ℝ)^3)) (by positivity) (by positivity) ?_ hv hb hplen ?_
  · intro μ f hμ hf he hd
    obtain ⟨d,hd',_,hen⟩ := loss_step hμ hf hh hp.pos hmin (by positivity) he le_rfl hd
    have hle : 1/(↑(min p (1+h*d)):ℝ) ≤ 1/(h:ℝ) :=
      one_div_le_one_div_of_le hreal (Nat.cast_le.mpr
        (le_min hph (by have := Nat.mul_le_mul_left h hd'; rw [mul_one] at this; omega)))
    have e : 3*(h:ℝ)^2 * (2/(3*(h:ℝ)^3)) = 2/(h:ℝ) := by field_simp
    rw [e] at hen
    simp only [div_eq_mul_inv] at hen hle ⊢
    linarith only [hen,hle]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<3*(h:ℝ)^3)]
    linarith

end ESS.Energy
end
end

section
-- Energy.lean
open Finset
noncomputable section
namespace ESS
namespace Energy

lemma cost_floor {p : ℕ} {L : List (Finset ℕ)} {R : ℝ}
    (hb : ∀ B ∈ L, R ≤ collision p B) :
    (L.length:ℝ)*R ≤ cost p L := by
  induction L with
  | nil => simp [cost]
  | cons B T ih =>
    have h1 := hb B List.mem_cons_self
    have h2 := ih (fun A ha => hb A (List.mem_cons_of_mem _ ha))
    rw [show cost p (B::T) = collision p B + cost p T by simp [cost],
      List.length_cons,Nat.cast_succ]
    linarith

lemma cost_positive {p : ℕ} [NeZero p] {L : List (Finset ℕ)}
    (hv : valid L) (hl : 0 < L.length) : 0 < cost p L := by
  cases L with
  | nil => simp at hl
  | cons B T =>
    have h1 := law_prob (q:=p) (valid_one (hv _ List.mem_cons_self))
    have ht : 0 ≤ cost p T := by
      suffices (T.length:ℝ)*0 ≤ cost p T by simpa using this
      exact cost_floor (fun A _ => by rw [← law_energy]; exact energy_nn _)
    have h2 : 0 < energy (law p [B]) := by
      by_contra! he
      have hz (x : ZMod p) : law p [B] x = 0 := by
        have hx : (law p [B] x)^2 ≤ energy (law p [B]) :=
          single_le_sum (f:= fun x => (law p [B] x)^2)
            (fun _ _ => sq_nonneg _) (mem_univ x)
        nlinarith [h1.nn x]
      have := h1.tot
      simp [hz] at this
    rw [law_energy] at h2
    rw [show cost p (B::T) = collision p B + cost p T by simp [cost]]
    exact add_pos_of_pos_of_nonneg h2 ht

lemma split_blocks {k p h : ℕ} [NeZero p] {L : List (Finset ℕ)}
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hlen : L.length = k)
    (hc : 0 < cost p L) :
    ∃ U V : List (Finset ℕ), (U++V).Perm L ∧ 2*(2*h^3) ≤ V.length ∧
      ∀ B ∈ V, collision p B ≤ 2*cost p L/k := by
  classical
  let R := 2*cost p L/k
  let P := fun B : Finset ℕ => decide (R < collision p B)
  let U := L.filter P
  let V := L.filter (fun B => !P B)
  have hp : (U++V).Perm L := List.filter_append_perm P L
  refine ⟨U,V,hp,?_,?_⟩
  · have hu : (U.length:ℝ)*R ≤ cost p U := by
      apply cost_floor
      intro B hB
      have j : R < collision p B := of_decide_eq_true (List.mem_filter.mp hB).2
      exact j.le
    have hv : 0 ≤ cost p V := by
      suffices (V.length:ℝ)*0 ≤ cost p V by simpa using this
      exact cost_floor (fun A _ => by rw [← law_energy]; exact energy_nn _)
    have e : cost p U + cost p V = cost p L := by
      simpa [cost] using (hp.map (collision p)).sum_eq
    have hku : 2*(U.length:ℝ) ≤ k := by
      have h1 : (U.length:ℝ)*R ≤ cost p L := by linarith
      have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
      unfold R at h1
      rw [← mul_div_assoc,div_le_iff₀ hk0] at h1
      apply le_of_mul_le_mul_right _ hc
      linarith
    have hnat : 2*U.length ≤ k := by exact_mod_cast hku
    have he := hp.length_eq
    rw [List.length_append,hlen] at he
    omega
  · intro B hB
    have h : (!P B) = true := (List.mem_filter.mp hB).2
    simpa [P,R] using h

lemma primepow_min {p : ℕ} (hp : p.Prime) (r : ℕ) :
    AddMonoid.minOrder (ZMod (p^(r+1))) = p := by
  have hn : 1 < p^(r+1) := one_lt_pow₀ hp.one_lt (by omega)
  have he : (p^(r+1)).minFac = p :=
    Nat.prime_eq_prime_of_dvd_pow (Nat.minFac_prime (ne_of_gt hn)) hp (Nat.minFac_dvd _)
  rw [ZMod.minOrder (by omega) (ne_of_gt hn),he]

end Energy

open Energy

theorem walk_blocks {h k p : ℕ} {L : List (Finset ℕ)}
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hlen : L.length = k)
    (hv : valid L) (hp : p.Prime) (hc : cost p L ≤ (k:ℝ)/16) (z : ℕ) :
    walk L (fun u => if u%p = z%p then (1:ℝ) else 0) ≤
      1/(p:ℝ) + 20*cost p L/((k:ℝ)*h) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have k0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have cp := cost_positive (p:=p) hv (by rw [hlen,hk]; positivity)
  obtain ⟨U,V,hu,hvlen,hr⟩ := split_blocks hh hk hlen cp
  have hr2 : 2*cost p L/(k:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ k0]
    linarith
  have hrp : 0 < 2*cost p L/(k:ℝ) := by positivity
  rw [law_nat,show 20*cost p L/((k:ℝ)*h) =
      10*(2*cost p L/(k:ℝ))/h by field_simp; ring]
  exact with_groups hu hv hvlen hr (fun _ a b c => growth_for_blocks hh hp hr2 hrp a b c) _

theorem walk_coins {h p r : ℕ} {l : List ℕ}
    (hh : 2 ≤ h) (hp : p.Prime) (hph : h ≤ p)
    (hlen : 2*h^3 ≤ (l.filter fun x => x % p^(r+1) != 0).length) (z : ℕ) :
    walk (l.map coin) (fun u => if u % p^(r+1) = z % p^(r+1) then (1:ℝ) else 0)
    ≤ 3/(h:ℝ) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let P := fun x : ℕ => x % p^(r+1) == 0
  let U := (l.filter P).map coin
  let V := (l.filter (fun x => !P x)).map coin
  have hperm : (U++V).Perm (l.map coin) := by
    simpa [U,V] using (List.filter_append_perm P l).map coin
  have hlength : 2*h^3 ≤ V.length := by
    rw [show V.length = (l.filter fun x => !P x).length by simp [V]]
    exact hlen
  have hv : valid (l.map coin) := by
    intro B hB
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hB
    exact ⟨0,by simp [coin]⟩
  have hgood (B : Finset ℕ) (hB : B ∈ V) : collision (p^(r+1)) B ≤ 1/2 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hB
    apply le_of_eq
    apply coin_collision
    simpa [P] using (List.mem_filter.mp hx).2
  rw [law_nat]
  exact with_groups hperm hv hlength hgood
    (fun _ a b c => growth_for_coins hh hp hph (primepow_min hp r) a b c) _

end ESS
end
end

section
-- Risk.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A J X Y : Finset ℕ} {a b h k p y m t : ℕ} {L : List (Finset ℕ)}

def bottom (X : Finset ℕ) (p t : ℕ) : Finset ℕ :=
  X.filter (fun x => x.factorization p ≤ t)
def rare (X : Finset ℕ) (p h : ℕ) : Finset ℕ :=
  X.filter (fun x => (bottom X p (x.factorization p)).card ≤ 2*h^3+2)

theorem rare_card (X : Finset ℕ) (p h : ℕ) : (rare X p h).card ≤ 2*h^3+2 := by
  by_cases he : (rare X p h).Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image _ (fun u : ℕ => u.factorization p) he
    exact le_trans (card_le_card (show rare X p h ⊆ bottom X p (x.factorization p) from
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hmax z hz⟩)) (mem_filter.mp hx).2
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    omega

def penalty (X : Finset ℕ) (p h x : ℕ) : ℝ := if x ∈ rare X p h then 1 else 0

theorem penalty_nn (X : Finset ℕ) (p h x : ℕ) : 0 ≤ penalty X p h x := by
  unfold penalty
  split <;> norm_num

theorem penalty_mean (hh : 2 ≤ h) (hx : 2*(2*h^3+2)*h ≤ X.card) (p : ℕ) :
    𝔼 x ∈ X, penalty X p h x ≤ 1/(2*(h:ℝ)) := by
  have h0 : (0:ℝ) < h := by positivity
  have hxp : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card from lt_of_lt_of_le (by positivity) hx)
  have hb : (X.filter (fun x => x ∈ rare X p h)).card ≤ 2*h^3+2 :=
    le_trans (card_le_card (fun _ hz => (mem_filter.mp hz).2)) (rare_card X p h)
  simp only [expect_eq_sum_div_card,penalty,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ hxp (by positivity),one_mul]
  exact_mod_cast (show (X.filter (fun x => x ∈ rare X p h)).card * (2*h) ≤ X.card by
    rw [show 2*(2*h^3+2)*h = (2*h^3+2)*(2*h) from by ring] at hx
    exact (Nat.mul_le_mul_right _ hb).trans hx)

theorem count_coins (hx : X ⊆ A \ J) (hpos : ∀ v ∈ A, 0 < v)
    (hp : p.Prime) (hbig : 2*h^3+2 < (bottom X p t).card) :
    2*h^3 ≤ ((body A J a b).toList.filter fun v => v % p^(t+1) != 0).length := by
  let S := bottom X p t
  let D := (S.erase b).erase a
  have hh : 2*h^3 ≤ D.card := by
    change 2*h^3+2 < S.card at hbig
    unfold D
    have h₁ := pred_card_le_card_erase (s:=S) (a:=b)
    have h₂ := pred_card_le_card_erase (s:=S.erase b) (a:=a)
    omega
  let l := (body A J a b).toList.filter fun v => v % p^(t+1) != 0
  have hd : D ⊆ l.toFinset := by
    intro v hv
    obtain ⟨hna,hv'⟩ := mem_erase.mp hv
    obtain ⟨hnb,hv''⟩ := mem_erase.mp hv'
    obtain ⟨hX,hlev⟩ := mem_filter.mp hv''
    have hvA := hx hX
    have hv0 := hpos v (mem_sdiff.mp hvA).1
    have hn : v % p^(t+1) ≠ 0 := by
      intro he
      have := (hp.pow_dvd_iff_le_factorization hv0.ne').mp (Nat.dvd_of_mod_eq_zero he)
      omega
    have hb : v ∈ body A J a b := mem_erase.mpr ⟨hna,mem_erase.mpr ⟨hnb,hvA⟩⟩
    simpa [l, hb] using hn
  exact hh.trans ((card_le_card hd).trans (List.toFinset_card_le l))

theorem many_coins (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (hp : p.Prime) (ha : a ∈ X) (hb : b ∈ Y)
    (ha' : a ∉ rare X p h) (hb' : b ∉ rare Y p h) :
    2*h^3 ≤ ((body A J a b).toList.filter
      fun v => v % p^(rankVal a b p + 1) != 0).length := by
  unfold rankVal
  rcases le_total (a.factorization p) (b.factorization p) with hle|hle
  · rw [min_eq_left hle]
    exact count_coins hs.left hpos hp (lt_of_not_ge fun h => ha' (mem_filter.mpr ⟨ha,h⟩))
  · rw [min_eq_right hle]
    exact count_coins hs.right hpos hp (lt_of_not_ge fun h => hb' (mem_filter.mpr ⟨hb,h⟩))

def risk (A J : Finset ℕ) (L : List (Finset ℕ)) (p a b : ℕ) : ℝ :=
  walk (draw A J L a b) (hit a b p)

theorem risk_one (hs : Setup A J X Y L k m y) (p a b : ℕ) :
    risk A J L p a b ≤ 1 :=
  walk_le_const (valid_draw _ _ _ _ hs.blk.2.1) (hit_le a b p)

theorem risk_coin (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (hh : 2 ≤ h) (hp : p.Prime) (hph : h ≤ p) (ha : a ∈ X) (hb : b ∈ Y) :
    risk A J L p a b ≤ penalty X p h a + penalty Y p h b + 12/(h:ℝ) := by
  have h0 : (0:ℝ) ≤ 12/(h:ℝ) := by positivity
  by_cases hx : a ∈ rare X p h
  · have hx' : penalty X p h a = 1 := ite_eq_left hx
    linarith [risk_one hs p a b,penalty_nn Y p h b]
  by_cases hy : b ∈ rare Y p h
  · have hy' : penalty Y p h b = 1 := ite_eq_left hy
    linarith [risk_one hs p a b,penalty_nn X p h a]
  have hπ := many_coins hs hpos hp ha hb hx hy
  have ha0 := hpos a (mem_sdiff.mp (hs.left ha)).1
  have hb0 := hpos b (mem_sdiff.mp (hs.right hb)).1
  have hhit := hit_peak (p:=p) ha0 hb0 (dvd_refl _) (valid_coins _)
    hs.blk.2.1 (by positivity : (0:ℝ) ≤ 3/(h:ℝ)) (walk_coins hh hp hph hπ)
  rw [walk_app_comm] at hhit
  change risk A J L p a b ≤ _ at hhit
  rw [show (4:ℝ)*(3/(h:ℝ))=12/h from by ring] at hhit
  exact hhit.trans (le_add_of_nonneg_left (add_nonneg (penalty_nn ..) (penalty_nn ..)))

def fee (k h p : ℕ) (L : List (Finset ℕ)) : ℝ :=
  (if p < h then (1:ℝ) else 0) + 4 / (p:ℝ) + (208 / ((k:ℝ)*h)) * cost p L

theorem mean_risk (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) (hp : p.Prime) :
    𝔼 a ∈ X, 𝔼 b ∈ Y, risk A J L p a b ≤ fee k h p L := by
  have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have hh0 : 0 < (h:ℝ) := by positivity
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx : X.Nonempty := card_pos.mp (hs.cx.symm ▸ hm0)
  have hy : Y.Nonempty := card_pos.mp (hs.cy.symm ▸ hm0)
  have hc0 := cost_nn p L
  have h0 : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
  have ht0 : (0:ℝ) ≤ 208 / ((k:ℝ)*h) * cost p L := by positivity
  unfold fee
  split
  · refine expect_le hx fun a _ => expect_le hy fun b _ => ?_
    linarith [risk_one hs p a b]
  next hph =>
  have hpp := le_of_not_gt hph
  by_cases hc : cost p L ≤ (k:ℝ)/16
  · refine expect_le hx fun a ha => expect_le hy fun b hb => ?_
    have ha0 := hpos a (mem_sdiff.mp (hs.left ha)).1
    have hb0 := hpos b (mem_sdiff.mp (hs.right hb)).1
    have hhit := hit_peak (p:=p) (q:=p) ha0 hb0
      (dvd_pow_self p (by omega)) hs.blk.2.1 (valid_coins (body A J a b).toList)
      (by positivity : (0:ℝ) ≤ 1/(p:ℝ)+20*cost p L/((k:ℝ)*h))
      (walk_blocks hh hk hs.blk.1 hs.blk.2.1 hp hc)
    refine hhit.trans ?_
    have hnn : 0 ≤ cost p L / ((k:ℝ)*h) := by positivity
    simp only [div_eq_mul_inv] at hnn ⊢
    linarith only [hnn]
  · have hx' := penalty_mean hh (X:=X) (by rw [hs.cx]; exact hm) p
    have hy' := penalty_mean hh (X:=Y) (by rw [hs.cy]; exact hm) p
    have h1 : 13/(h:ℝ) ≤ (208/((k:ℝ)*h))*cost p L := by
      field_simp
      linarith
    have hr := expect_le_expect (s:=X) (fun a ha =>
      expect_le_expect (s:=Y) (fun b hb => risk_coin hs hpos hh hp hpp ha hb))
    simp only [expect_add_distrib,expect_const hx,expect_const hy] at hr
    have hc' : 1/(2*(h:ℝ)) + 1/(2*(h:ℝ)) + 12/(h:ℝ) = 13/(h:ℝ) := by ring
    linarith only [h0,h1,hx',hy',hr,hc']

end
end ESS
end

section
-- MHRisk.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

variable {g r : ℕ}

def bottom (a : ℕ → ℕ) (X : Finset ℕ) (p r : ℕ) : Finset ℕ :=
  X.filter (fun i => (a i).factorization p ≤ r)
def rare (a : ℕ → ℕ) (X : Finset ℕ) (p h : ℕ) : Finset ℕ :=
  X.filter (fun i => (bottom a X p ((a i).factorization p)).card ≤ 2*h^3+2)

theorem rare_card (a : ℕ → ℕ) (X : Finset ℕ) (p h : ℕ) : (rare a X p h).card ≤ 2*h^3+2 := by
  by_cases he : (rare a X p h).Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image _ (fun u : ℕ => (a u).factorization p) he
    exact le_trans (card_le_card (show rare a X p h ⊆ bottom a X p ((a x).factorization p) from
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hmax z hz⟩)) (mem_filter.mp hx).2
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    omega

def penalty (a : ℕ → ℕ) (X : Finset ℕ) (p h x : ℕ) : ℝ := if x ∈ rare a X p h then 1 else 0

theorem penalty_nn (a : ℕ → ℕ) (X : Finset ℕ) (p h x : ℕ) : 0 ≤ penalty a X p h x := by
  unfold penalty
  split <;> norm_num

theorem penalty_mean (a : ℕ → ℕ) (hh : 2 ≤ h) (hx : 2*(2*h^3+2)*h ≤ X.card) (p : ℕ) :
    𝔼 x ∈ X, penalty a X p h x ≤ 1/(2*(h:ℝ)) := by
  have h0 : (0:ℝ) < h := by positivity
  have hxp : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card from lt_of_lt_of_le (by positivity) hx)
  have hb : (X.filter (fun x => x ∈ rare a X p h)).card ≤ 2*h^3+2 :=
    le_trans (card_le_card (fun _ hz => (mem_filter.mp hz).2)) (rare_card a X p h)
  simp only [expect_eq_sum_div_card,penalty,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ hxp (by positivity),one_mul]
  exact_mod_cast (show (X.filter (fun x => x ∈ rare a X p h)).card * (2*h) ≤ X.card by
    rw [show 2*(2*h^3+2)*h = (2*h^3+2)*(2*h) from by ring] at hx
    exact (Nat.mul_le_mul_right _ hb).trans hx)

theorem count_coins (hx : X ⊆ A \ J) (hpos : ∀ v ∈ A, 0 < a v)
    (hp : p.Prime) (hbig : 2*h^3+2 < (bottom a X p r).card) :
    2*h^3 ≤ (((body A J i j).toList.map a).filter fun v => v % p^(r+1) != 0).length := by
  let S := bottom a X p r
  let D := (S.erase j).erase i
  have hh : 2*h^3 ≤ D.card := by
    change 2*h^3+2 < S.card at hbig
    unfold D
    have h₁ := pred_card_le_card_erase (s:=S) (a:=j)
    have h₂ := pred_card_le_card_erase (s:=S.erase j) (a:=i)
    omega
  let l := (body A J i j).toList.filter fun v => a v % p^(r+1) != 0
  have hd : D ⊆ l.toFinset := by
    intro v hv
    obtain ⟨hna,hv'⟩ := mem_erase.mp hv
    obtain ⟨hnb,hv''⟩ := mem_erase.mp hv'
    obtain ⟨hX,hlev⟩ := mem_filter.mp hv''
    have hvA := hx hX
    have hv0 := hpos v (mem_sdiff.mp hvA).1
    have hn : a v % p^(r+1) ≠ 0 := by
      intro he
      have := (hp.pow_dvd_iff_le_factorization hv0.ne').mp (Nat.dvd_of_mod_eq_zero he)
      omega
    have hb : v ∈ body A J i j := mem_erase.mpr ⟨hna,mem_erase.mpr ⟨hnb,hvA⟩⟩
    simpa [l, hb] using hn
  rw [List.filter_map,List.length_map]
  exact hh.trans ((card_le_card hd).trans (List.toFinset_card_le l))

theorem many_coins (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hp : p.Prime) (hi : i ∈ X) (hj : j ∈ Y)
    (hi' : i ∉ rare a X p h) (hj' : j ∉ rare a Y p h) :
    2*h^3 ≤ (((body A J i j).toList.map a).filter
      fun v => v % p^(rankVal (a i) (a j) p + 1) != 0).length := by
  unfold rankVal
  rcases le_total ((a i).factorization p) ((a j).factorization p) with hle|hle
  · rw [min_eq_left hle]
    exact count_coins hs.left hpos hp (lt_of_not_ge fun h => hi' (mem_filter.mpr ⟨hi,h⟩))
  · rw [min_eq_right hle]
    exact count_coins hs.right hpos hp (lt_of_not_ge fun h => hj' (mem_filter.mpr ⟨hj,h⟩))

def risk (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) (J : Finset ℕ) (g : ℕ)
    (L : List (Finset ℕ)) (p i j : ℕ) : ℝ :=
  walk (draw A a t J g L i j) (hit (a i) (a j) p)

theorem risk_one (hs : Setup A a J X Y g L k m y) (t p i j : ℕ) :
    risk A a t J g L p i j ≤ 1 :=
  walk_le_const (valid_draw _ _ _ _ _ _ _ hs.blk.2.1) (hit_le _ _ p)

theorem risk_coin (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hh : 2 ≤ h) (hp : p.Prime) (hph : h ≤ p) (hi : i ∈ X) (hj : j ∈ Y) :
    risk A a t J g L p i j ≤ penalty a X p h i + penalty a Y p h j + 12/(h:ℝ) := by
  have h0 : (0:ℝ) ≤ 12/(h:ℝ) := by positivity
  by_cases hx : i ∈ rare a X p h
  · have hx' : penalty a X p h i = 1 := ite_eq_left hx
    linarith [risk_one hs t p i j,penalty_nn a Y p h j]
  by_cases hy : j ∈ rare a Y p h
  · have hy' : penalty a Y p h j = 1 := ite_eq_left hy
    linarith [risk_one hs t p i j,penalty_nn a X p h i]
  have hπ := many_coins hs hpos hp hi hj hx hy
  have hi0 := hpos i (mem_sdiff.mp (hs.left hi)).1
  have hj0 := hpos j (mem_sdiff.mp (hs.right hj)).1
  have hv : valid (L ++ [{t+a g}]) := valid_app.mpr ⟨hs.blk.2.1,by simp [valid]⟩
  have hhit := hit_peak (p:=p) hi0 hj0 (dvd_refl _) (valid_coins _)
    hv (by positivity : (0:ℝ) ≤ 3/(h:ℝ)) (walk_coins hh hp hph hπ)
  rw [walk_app_comm] at hhit
  change risk A a t J g L p i j ≤ _ at hhit
  rw [show (4:ℝ)*(3/(h:ℝ))=12/h from by ring] at hhit
  exact hhit.trans (le_add_of_nonneg_left (add_nonneg (penalty_nn ..) (penalty_nn ..)))

theorem mean_risk (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) (hp : p.Prime) :
    𝔼 i ∈ X, 𝔼 j ∈ Y, risk A a t J g L p i j ≤ fee k h p L := by
  have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have hh0 : 0 < (h:ℝ) := by positivity
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx : X.Nonempty := card_pos.mp (hs.cx.symm ▸ hm0)
  have hy : Y.Nonempty := card_pos.mp (hs.cy.symm ▸ hm0)
  have hc0 := cost_nn p L
  have h0 : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
  have ht0 : 0 ≤ 208 / ((k:ℝ)*h) * cost p L := by positivity
  unfold fee
  split
  · refine expect_le hx fun i _ => expect_le hy fun j _ => ?_
    linarith [risk_one hs t p i j]
  next hph =>
  have hpp := le_of_not_gt hph
  by_cases hc : cost p L ≤ (k:ℝ)/16
  · refine expect_le hx fun i hi => expect_le hy fun j hj => ?_
    have hi0 := hpos i (mem_sdiff.mp (hs.left hi)).1
    have hj0 := hpos j (mem_sdiff.mp (hs.right hj)).1
    have hv : valid ([{t+a g}] ++ (((body A J i j).toList.map a).map coin)) :=
      valid_app.mpr ⟨by simp [valid],valid_coins _⟩
    have hhit := hit_peak (p:=p) (q:=p) hi0 hj0
      (dvd_pow_self p (by omega)) hs.blk.2.1 hv
      (by positivity : (0:ℝ) ≤ 1/(p:ℝ)+20*cost p L/((k:ℝ)*h))
      (walk_blocks hh hk hs.blk.1 hs.blk.2.1 hp hc)
    unfold risk draw
    rw [List.append_assoc]
    refine hhit.trans ?_
    have hnn : 0 ≤ cost p L / ((k:ℝ)*h) := by positivity
    simp only [div_eq_mul_inv] at hnn ⊢
    linarith only [hnn]
  · have hx' := penalty_mean a hh (X:=X) (by rw [hs.cx]; exact hm) p
    have hy' := penalty_mean a hh (X:=Y) (by rw [hs.cy]; exact hm) p
    have h1 : 13/(h:ℝ) ≤ (208/((k:ℝ)*h))*cost p L := by
      field_simp
      linarith
    have hr := expect_le_expect (s:=X) (fun i hi =>
      expect_le_expect (s:=Y) (fun j hj => risk_coin (t:=t) hs hpos hh hp hpp hi hj))
    simp only [expect_add_distrib,expect_const hx,expect_const hy] at hr
    have hc' : 1/(2*(h:ℝ)) + 1/(2*(h:ℝ)) + 12/(h:ℝ) = 13/(h:ℝ) := by ring
    linarith only [h0,h1,hx',hy',hr,hc']

end
end ESS.Multi.MH
end

section
-- SmallPrime.lean
open Finset Real
namespace ESS

theorem primes_card (y : ℕ) : (Nat.primesLE y).card ≤ y := by
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  exact (card_filter_le _ _).trans (by simp)

theorem small_weight {h y : ℕ} :
    (∑ p ∈ Nat.primesLE y, Real.log (p:ℝ) * (if p < h then (1:ℝ) else 0)) ≤
      h * Real.log (h:ℝ) := by
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  let T := (Nat.primesLE y).filter fun p => p < h
  have hs : T ⊆ range h := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have hc : T.card ≤ h := (card_le_card hs).trans_eq (card_range h)
  have hx : ∑ p ∈ T, log (p:ℝ) ≤ ∑ _ ∈ T, log (h:ℝ) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact logNat_mono (Nat.prime_of_mem_primesLE h1).pos h2.le
  rw [sum_const,nsmul_eq_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (logNat_nn h))

private theorem multiples_lower {p m : ℕ} (hp : 0 < p) (hm : p ≤ m) :
    (m:ℝ) * (4 / (p:ℝ)) ≤
      8 * (((Ioc 0 m).filter fun j => p ∣ j).card:ℝ) := by
  let U := (Ioc 0 (m/p)).image fun j => j*p
  have sub : U ⊆ (Ioc 0 m).filter fun j => p ∣ j := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hj1 hp,
      (Nat.le_div_iff_mul_le hp).mp hj2⟩,dvd_mul_left _ _⟩
  have card : U.card = m/p := by
    have inj : Function.Injective (fun j : ℕ => j*p) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right hp h
    simp [U,card_image_of_injective _ inj]
  have lower := card_le_card sub
  rw [card] at lower
  have hm' : m ≤ 2 * (m/p) * p := by
    have h1 := Nat.mod_lt m hp
    have h2 := Nat.mod_add_div m p
    have h3 := Nat.mul_le_mul_left p (Nat.div_pos hm hp)
    rw [Nat.mul_one] at h3
    rw [Nat.mul_assoc,Nat.mul_comm (m/p) p, Nat.two_mul]
    omega
  have hm'' : (m:ℝ) ≤ 2 * ((m/p:ℕ):ℝ) * p := by exact_mod_cast hm'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (by norm_num : (0:ℝ)≤8))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<p)]
  linarith

private theorem prime_weight_at {m y : ℕ} (hm : 0 < m) (hy : y ≤ m) :
    (∑ p ∈ Nat.primesLE y, log (p:ℝ) * (4 / (p:ℝ))) ≤ 8 * log (m:ℝ) := by
  let f := fun p j : ℕ => if p ∣ j then log (p:ℝ) else 0
  have inner (j : ℕ) (hj : j ∈ Ioc 0 m) :
      ∑ p ∈ Nat.primesLE y, f p j ≤ log (m:ℝ) := by
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    simp only [f,← sum_filter]
    exact (prod_limit (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
      hj1 (fun _ hp => (mem_filter.mp hp).2)).trans (logNat_mono hj1 hj2)
  have outer (p : ℕ) (hp : p ∈ Nat.primesLE y) :
      (m:ℝ) * (log (p:ℝ) * (4/(p:ℝ))) ≤ 8 * ∑ j ∈ Ioc 0 m, f p j := by
    have lo := multiples_lower (Nat.prime_of_mem_primesLE hp).pos ((Nat.le_of_mem_primesLE hp).trans hy)
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right lo (logNat_nn p)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<m)
  rw [mul_sum]
  refine (sum_le_sum outer).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum inner) (by norm_num : (0:ℝ)≤8)).trans ?_
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  exact le_of_eq (by ring)

theorem prime_weight {n y : ℕ} (hn : 2 ≤ n) (hy : y ≤ n^2) :
    (∑ p ∈ Nat.primesLE y, Real.log (p:ℝ) * (4 / (p:ℝ))) ≤ 16 * Real.log (n:ℝ) := by
  refine (prime_weight_at (by positivity) hy).trans ?_
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

end ESS
end

section
-- Average.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A J X Y : Finset ℕ} {a b h k p y m N u : ℕ} {L : List (Finset ℕ)} {B : ℝ}

def Smooth (A : Finset ℕ) (y : ℕ) : Prop :=
  ∀ u ∈ A.subsetSum, u ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ u → p ≤ y

def Quad (B : ℝ) : Prop :=
  ∀ a b u : ℕ, 0 < a → 0 < b → 0 < u →
    ht a b u ≤ B * (1 + ∑ p ∈ factors a b u, Real.log (p:ℝ))

theorem allowed (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (ha : a ∈ X) (hb : b ∈ Y)
    (hu : reachable (draw A J L a b) u) (hu0 : u ≠ 0) :
    factors a b u ⊆ Nat.primesLE y := by
  obtain ⟨ha',han⟩ := mem_sdiff.mp (hs.left ha)
  obtain ⟨hb',hbn⟩ := mem_sdiff.mp (hs.right hb)
  have hz := reachable_draw hs.sub han hbn hs.blk hu
  have h₁ := feasible_mono (erase_subset _ _) hz
  have h₂ := feasible_mono (erase_subset _ _) h₁
  have hab : a ≠ b := fun h => disjoint_left.mp hs.sep (h ▸ ha) hb
  have h₃ := feasible_remove (mem_erase.mpr ⟨hab,ha'⟩) hz
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  apply Nat.mem_primesLE.mpr
  refine ⟨?_,hp'⟩
  rcases four_powers (q:=p) (hpos _ ha') (hpos _ hb') hp (dvd_pow_self p (by omega))
    with h|h|h|h
  · exact sm _ h₂ hu0 _ hp' h
  · exact sm _ (feasible_mono (erase_subset _ _) h₃) (by omega) _ hp' h
  · exact sm _ (feasible_remove hb' h₁) (by omega) _ hp' h
  · exact sm _ (feasible_remove hb' h₃) (by omega) _ hp' (by rwa [add_assoc])

theorem one_point (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (ha : a ∈ X) (hb : b ∈ Y)
    (hq : Quad B) (hb0 : 1 ≤ B) (hu : reachable (draw A J L a b) u) :
    ht a b u ≤ B * (1 + ∑ p ∈ Nat.primesLE y, log (p:ℝ) * hit a b p u) := by
  by_cases hu0 : u = 0
  · have hn : 0 ≤ ∑ p ∈ Nat.primesLE y, log (p:ℝ) * hit a b p u :=
      sum_nonneg fun p _ => mul_nonneg (logNat_nn p) (by unfold hit; split <;> norm_num)
    rw [ht, ite_eq_left hu0]
    exact mul_nonneg (by linarith) (by linarith)
  have hd := allowed hs hpos sm ha hb hu hu0
  have he : ((Nat.primesLE y).filter fun p => p ∈ factors a b u) = factors a b u := by
    ext t
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hd h
  simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter,he]
  exact hq a b u (hpos _ (mem_sdiff.mp (hs.left ha)).1)
    (hpos _ (mem_sdiff.mp (hs.right hb)).1) (Nat.pos_of_ne_zero hu0)

theorem one_pair (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (ha : a ∈ X) (hb : b ∈ Y)
    (hq : Quad B) (hb0 : 1 ≤ B) :
    walk (draw A J L a b) (ht a b) ≤
      B * (1 + ∑ p ∈ Nat.primesLE y, log (p:ℝ) * risk A J L p a b) := by
  have aux := walk_le_on (L := draw A J L a b) (f := ht a b)
    (g := fun u => B * (1 + ∑ p ∈ Nat.primesLE y, log (p:ℝ) * hit a b p u))
    (fun _ hu => one_point hs hpos sm ha hb hq hb0 hu)
  simpa only [walk_mul,walk_add,walk_const (valid_draw A J a b hs.blk.2.1),walk_sum,risk] using aux

def avgHt (A J X Y : Finset ℕ) (L : List (Finset ℕ)) : ℝ :=
  𝔼 a ∈ X, 𝔼 b ∈ Y, walk (draw A J L a b) (ht a b)

theorem avg_le_fee (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) :
    avgHt A J X Y L ≤ B * (1+∑ p ∈ Nat.primesLE y, log (p:ℝ) * fee k h p L) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx : X.Nonempty := card_pos.mp (by rw [hs.cx]; exact hm0)
  have hy : Y.Nonempty := card_pos.mp (by rw [hs.cy]; exact hm0)
  have hav := expect_le_expect (s:=X) (fun a ha =>
    expect_le_expect (s:=Y) (fun b hb => one_pair hs hpos sm ha hb hq hb0))
  simp only [← mul_expect, expect_add_distrib, expect_sum_comm,expect_const hx,expect_const hy] at hav
  refine hav.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by linarith))
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (mean_risk hs hpos hh hk hm (Nat.prime_of_mem_primesLE hp)) (logNat_nn p)

theorem fees (hs : Setup A J X Y L k m y) (hn : 2 ≤ A.card)
    (hnN : A.card ≤ N) (hN : ∀ v ∈ A, v ≤ N) (hy : y ≤ A.card^2)
    (hh : 2 ≤ h) (hk : k = 8*h^3) :
    (∑ p ∈ Nat.primesLE y, log (p:ℝ) * fee k h p L) ≤
      h * log (h:ℝ) + 16 * log (A.card:ℝ) + 832/(h:ℝ) * log (N:ℝ) := by
  let T := A.card * N
  have hT : y ≤ T := by rw [sq] at hy; exact hy.trans (Nat.mul_le_mul_left _ hnN)
  have hb := total_budget (P:=Nat.primesLE y) (T:=T)
    (fun _ hp => Nat.prime_of_mem_primesLE hp) (fun _ hp => (Nat.le_of_mem_primesLE hp).trans hT)
    hs.blk.2.1 (fun D hd => ⟨(primes_card y).trans (hs.blk.2.2.2 D hd).1,fun u hu =>
      sub_le_total hN (feasible_mono hs.sub ((hs.blk.2.2.2 D hd).2 hu))⟩)
  rw [hs.blk.1] at hb
  have hT' : log (T:ℝ) ≤ 2*log (N:ℝ) := by
    have hna : 0 < A.card := by omega
    have hn' : 0 < N := by omega
    unfold T
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [logNat_mono hna hnN]
  have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have hh0 : 0 < (h:ℝ) := by positivity
  have hf : (∑ p ∈ Nat.primesLE y, log (p:ℝ) * (208 / ((k:ℝ)*h) * cost p L)) ≤
      832 / (h:ℝ) * log (N:ℝ) := by
    simp only [← mul_assoc]
    conv_lhs =>
      arg 2
      ext p
      rw [mul_comm _ (208 / _),mul_assoc]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 208 / ((k:ℝ)*h))).trans ?_
    field_simp
    linarith
  simp only [fee,mul_add,sum_add_distrib]
  exact add_le_add (add_le_add small_weight (prime_weight hn hy)) hf

end
end ESS
end

section
-- AnyPrime.lean
open Finset Real
namespace ESS

theorem any_small {P : Finset ℕ} {h : ℕ} :
    (∑ p ∈ P, Real.log (p:ℝ) * (if p < h then (1:ℝ) else 0)) ≤ h * Real.log (h:ℝ) := by
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  let T := P.filter fun p => p < h
  have hs : T ⊆ range h := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have hc : T.card ≤ h := (card_le_card hs).trans_eq (card_range h)
  have hx : ∑ p ∈ T, log (p:ℝ) ≤ ∑ _ ∈ T, log (h:ℝ) := by
    apply sum_le_sum
    intro p hp
    rcases Nat.eq_zero_or_pos p with he|hpos
    · subst p
      simpa using logNat_nn h
    exact logNat_mono hpos (mem_filter.mp hp).2.le
  rw [sum_const,nsmul_eq_mul] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (logNat_nn h))

private theorem weight_large_one {n p : ℕ} (hn : 2 ≤ n) (hp : n^2 < p) :
    log (p:ℝ) * (4 / (p:ℝ)) ≤ (8 * log (n:ℝ) + 4) / (n:ℝ)^2 := by
  have npos : (0:ℝ) < n := by positivity
  have plen : (n:ℝ)^2 < p := by exact_mod_cast hp
  have ppos : (0:ℝ) < p := lt_trans (by positivity) plen
  have hlog : log (p:ℝ) ≤ 2*log (n:ℝ)+(p:ℝ)/(n:ℝ)^2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<(p:ℝ)/(n:ℝ)^2 by positivity)
    rw [log_div ppos.ne' (by positivity),log_pow] at hh
    push_cast at hh
    linarith
  calc
    _ ≤ (2*log (n:ℝ)+(p:ℝ)/(n:ℝ)^2) * (4 / (p:ℝ)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 2*log (n:ℝ)*(4/(p:ℝ))+4/(n:ℝ)^2 := by field_simp
    _ ≤ 2*log (n:ℝ)*(4/(n:ℝ)^2)+4/(n:ℝ)^2 := by
      have hl := logNat_nn n
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) plen.le)
        (by positivity)) le_rfl
    _ = _ := by ring

theorem any_weight {P : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hP : ∀ p ∈ P, p.Prime) (hc : P.card ≤ n^2) :
    (∑ p ∈ P, Real.log (p:ℝ) * (4 / (p:ℝ))) ≤ 32 * (1 + Real.log (n:ℝ)) := by
  let U := P.filter fun p => p ≤ n^2
  let V := P.filter fun p => ¬p ≤ n^2
  have hu : U ⊆ Nat.primesLE (n^2) := by
    intro p hp
    obtain ⟨h,hle⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle,hP p h⟩
  have hl := logNat_nn n
  have left : (∑ p ∈ U, log (p:ℝ)*(4/(p:ℝ))) ≤ 16 * log (n:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hu ?_) (prime_weight hn le_rfl)
    intro p _ _
    exact mul_nonneg (logNat_nn p) (by positivity)
  have hV : (V.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast ((card_filter_le _ _).trans hc : V.card ≤ n^2)
  have right : (∑ p ∈ V, log (p:ℝ)*(4/(p:ℝ))) ≤ 8*log (n:ℝ)+4 := by
    have e : (∑ p ∈ V, log (p:ℝ)*(4/(p:ℝ))) ≤ ∑ _ ∈ V, (8*log (n:ℝ)+4)/(n:ℝ)^2 :=
      sum_le_sum (fun _ hp => weight_large_one hn (lt_of_not_ge (mem_filter.mp hp).2))
    rw [sum_const,nsmul_eq_mul] at e
    refine e.trans ((mul_le_mul_of_nonneg_right hV (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  rw [← sum_filter_add_sum_filter_not (s:=P) (fun p => p ≤ n^2)]
  exact (add_le_add left right).trans (by linarith)

end ESS
end

section
-- CountAverage.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A J X Y : Finset ℕ} {a b h k p y m N u : ℕ} {L : List (Finset ℕ)} {B : ℝ}


private theorem count_support_prime {A : Finset ℕ} (p : ℕ) (hp : p ∈ support A) :
    p.Prime := by
  obtain ⟨_,_,h,_,_⟩ := mem_support.mp hp
  exact h

private theorem count_support_upper {A : Finset ℕ} {N : ℕ} (hN : ∀ v ∈ A, v ≤ N)
    (p : ℕ) (hp : p ∈ support A) : p ≤ A.card*N := by
  obtain ⟨u,hu,_,hd,hu0⟩ := mem_support.mp hp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hd).trans (sub_le_total hN hu)

theorem count_allowed (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (ha : a ∈ X) (hb : b ∈ Y)
    (hu : reachable (draw A J L a b) u) (hu0 : u ≠ 0) :
    factors a b u ⊆ support A := by
  obtain ⟨ha',han⟩ := mem_sdiff.mp (hs.left ha)
  obtain ⟨hb',hbn⟩ := mem_sdiff.mp (hs.right hb)
  have hz := reachable_draw hs.sub han hbn hs.blk hu
  have h₁ := feasible_mono (erase_subset _ _) hz
  have h₂ := feasible_mono (erase_subset _ _) h₁
  have hab : a ≠ b := fun h => disjoint_left.mp hs.sep (h ▸ ha) hb
  have h₃ := feasible_remove (mem_erase.mpr ⟨hab,ha'⟩) hz
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  apply mem_support.mpr
  rcases four_powers (q:=p) (hpos _ ha') (hpos _ hb') hp (dvd_pow_self p (by omega))
    with h|h|h|h
  · exact ⟨_,h₂,hp',h,hu0⟩
  · exact ⟨_,feasible_mono (erase_subset _ _) h₃,hp',h,by omega⟩
  · exact ⟨_,feasible_remove hb' h₁,hp',h,by omega⟩
  · exact ⟨_,feasible_remove hb' h₃,hp',by rwa [add_assoc],by omega⟩

theorem count_one_point (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (ha : a ∈ X) (hb : b ∈ Y)
    (hq : Quad B) (hb0 : 1 ≤ B) (hu : reachable (draw A J L a b) u) :
    ht a b u ≤ B * (1 + ∑ p ∈ support A, log (p:ℝ) * hit a b p u) := by
  by_cases hu0 : u = 0
  · have hn : 0 ≤ ∑ p ∈ support A, log (p:ℝ) * hit a b p u :=
      sum_nonneg fun p _ => mul_nonneg (logNat_nn p) (by unfold hit; split <;> norm_num)
    rw [ht, ite_eq_left hu0]
    exact mul_nonneg (by linarith) (by linarith)
  have hd := count_allowed hs hpos ha hb hu hu0
  have he : ((support A).filter fun p => p ∈ factors a b u) = factors a b u := by
    ext t
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hd h
  simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter,he]
  exact hq a b u (hpos _ (mem_sdiff.mp (hs.left ha)).1)
    (hpos _ (mem_sdiff.mp (hs.right hb)).1) (Nat.pos_of_ne_zero hu0)

theorem count_one_pair (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (ha : a ∈ X) (hb : b ∈ Y)
    (hq : Quad B) (hb0 : 1 ≤ B) :
    walk (draw A J L a b) (ht a b) ≤
      B * (1 + ∑ p ∈ support A, log (p:ℝ) * risk A J L p a b) := by
  have aux := walk_le_on (L := draw A J L a b) (f := ht a b)
    (g := fun u => B * (1 + ∑ p ∈ support A, log (p:ℝ) * hit a b p u))
    (fun _ hu => count_one_point hs hpos ha hb hq hb0 hu)
  simpa only [walk_mul,walk_add,walk_const (valid_draw A J a b hs.blk.2.1),walk_sum,risk] using aux

theorem count_avg_le_fee (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) :
    avgHt A J X Y L ≤ B * (1+∑ p ∈ support A, log (p:ℝ) * fee k h p L) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx : X.Nonempty := card_pos.mp (by rw [hs.cx]; exact hm0)
  have hy : Y.Nonempty := card_pos.mp (by rw [hs.cy]; exact hm0)
  have hav := expect_le_expect (s:=X) (fun a ha =>
    expect_le_expect (s:=Y) (fun b hb => count_one_pair hs hpos ha hb hq hb0))
  simp only [← mul_expect, expect_add_distrib, expect_sum_comm,expect_const hx,expect_const hy] at hav
  refine hav.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by linarith))
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (mean_risk hs hpos hh hk hm (count_support_prime p hp)) (logNat_nn p)

theorem count_fees (hs : Setup A J X Y L k m y) (hsup : (support A).card ≤ y) (hn : 2 ≤ A.card)
    (hnN : A.card ≤ N) (hN : ∀ v ∈ A, v ≤ N) (hy : y ≤ A.card^2)
    (hh : 2 ≤ h) (hk : k = 8*h^3) :
    (∑ p ∈ support A, log (p:ℝ) * fee k h p L) ≤
      h * log (h:ℝ) + 32 * (1+log (A.card:ℝ)) + 832/(h:ℝ) * log (N:ℝ) := by
  let T := A.card * N
  have hb := total_budget (P:=support A) (T:=T)
    count_support_prime (count_support_upper hN)
    hs.blk.2.1 (fun D hd => ⟨hsup.trans (hs.blk.2.2.2 D hd).1,fun u hu =>
      sub_le_total hN (feasible_mono hs.sub ((hs.blk.2.2.2 D hd).2 hu))⟩)
  rw [hs.blk.1] at hb
  have hT' : log (T:ℝ) ≤ 2*log (N:ℝ) := by
    have hna : 0 < A.card := by omega
    have hn' : 0 < N := by omega
    unfold T
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [logNat_mono hna hnN]
  have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have hh0 : 0 < (h:ℝ) := by positivity
  have hf : (∑ p ∈ support A, log (p:ℝ) * (208 / ((k:ℝ)*h) * cost p L)) ≤
      832 / (h:ℝ) * log (N:ℝ) := by
    simp only [← mul_assoc]
    conv_lhs =>
      arg 2
      ext p
      rw [mul_comm _ (208 / _),mul_assoc]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 208 / ((k:ℝ)*h))).trans ?_
    field_simp
    linarith
  simp only [fee,mul_add,sum_add_distrib]
  have w := any_weight hn count_support_prime (hsup.trans hy)
  rw [mul_add] at w
  exact add_le_add (add_le_add any_small w) hf

theorem count_avg_bound (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (hsup : (support A).card ≤ y) (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) (hn : 2 ≤ A.card)
    (hnN : A.card ≤ N) (hN : ∀ v ∈ A, v ≤ N) (hy : y ≤ A.card^2) :
    avgHt A J X Y L ≤ B * (1 + (h * log (h:ℝ) + 32 * (1+log (A.card:ℝ)) +
      832/(h:ℝ) * log (N:ℝ))) := by
  refine (count_avg_le_fee hs hpos hq hb0 hh hk hm).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (count_fees hs hsup hn hnN hN hy hh hk) 1) (by linarith)

end
end ESS
end

section
-- MHUpper.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

variable {g : ℕ}

lemma sum_bound (hn : t ≤ N) (hN : ∀ i ∈ A, a i ≤ N) (hu : u ∈ sums A a t) :
    u ≤ (A.card+1)*N := by
  obtain ⟨S,hS,_,rfl⟩ := mem_sums.mp hu
  rw [Nat.succ_mul,add_comm]
  exact Nat.add_le_add ((sum_le_sum_of_subset hS).trans (total_le_card hN)) hn

lemma prime_mem (p : ℕ) (hp : p ∈ primes A a t) : p.Prime := by
  obtain ⟨_,_,h,_,_⟩ := mem_primes.mp hp
  exact h

lemma prime_bound (hn : t ≤ N) (hN : ∀ i ∈ A, a i ≤ N) (p : ℕ) (hp : p ∈ primes A a t) :
    p ≤ (A.card+1)*N := by
  obtain ⟨u,hu,_,hd,hu0⟩ := mem_primes.mp hp
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hd).trans (sum_bound hn hN hu)

lemma allowed (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hi : i ∈ X) (hj : j ∈ Y) (hu : reachable (draw A a t J g L i j) u) (hu0 : u ≠ 0) :
    factors (a i) (a j) u ⊆ primes A a t := by
  obtain ⟨hi',hin⟩ := mem_sdiff.mp (hs.left hi)
  obtain ⟨hj',hjn⟩ := mem_sdiff.mp (hs.right hj)
  have hz := reach_draw hs hin hjn hu
  have h₁ := sums_mono (erase_subset _ _) hz
  have h₂ := sums_mono (erase_subset _ _) h₁
  have hij : i ≠ j := fun h => disjoint_left.mp hs.sep (h ▸ hi) hj
  have h₃ := sums_add (mem_erase.mpr ⟨hij,hi'⟩) hz
  intro p hp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  apply mem_primes.mpr
  rcases four_powers (q:=p) (hpos _ hi') (hpos _ hj') hp (dvd_pow_self p (by omega))
    with h|h|h|h
  · exact ⟨_,h₂,hp',h,hu0⟩
  · exact ⟨_,sums_mono (erase_subset _ _) h₃,hp',h,by omega⟩
  · exact ⟨_,sums_add hj' h₁,hp',h,by omega⟩
  · exact ⟨_,sums_add hj' h₃,hp',by rwa [add_assoc],by omega⟩

lemma one_point (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hi : i ∈ X) (hj : j ∈ Y) (hq : Quad B) (hb0 : 1 ≤ B)
    (hu : reachable (draw A a t J g L i j) u) :
    ht (a i) (a j) u ≤ B * (1 + ∑ p ∈ primes A a t, log (p:ℝ) * hit (a i) (a j) p u) := by
  by_cases hu0 : u = 0
  · have hn : 0 ≤ ∑ p ∈ primes A a t, log (p:ℝ) * hit (a i) (a j) p u :=
      sum_nonneg fun p _ => mul_nonneg (logNat_nn p) (by unfold hit; split <;> norm_num)
    rw [ht, ite_eq_left hu0]
    exact mul_nonneg (by linarith) (by linarith)
  have hd := allowed hs hpos hi hj hu hu0
  have he : ((primes A a t).filter fun p => p ∈ factors (a i) (a j) u) = factors (a i) (a j) u := by
    ext r
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hd h
  simp only [hit,mul_ite,mul_one,mul_zero,← sum_filter,he]
  exact hq (a i) (a j) u (hpos _ (mem_sdiff.mp (hs.left hi)).1)
    (hpos _ (mem_sdiff.mp (hs.right hj)).1) (Nat.pos_of_ne_zero hu0)

lemma one_pair (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hi : i ∈ X) (hj : j ∈ Y) (hq : Quad B) (hb0 : 1 ≤ B) :
    walk (draw A a t J g L i j) (ht (a i) (a j)) ≤
      B * (1 + ∑ p ∈ primes A a t, log (p:ℝ) * risk A a t J g L p i j) := by
  have aux := walk_le_on (L := draw A a t J g L i j) (f := ht (a i) (a j))
    (g := fun u => B * (1 + ∑ p ∈ primes A a t, log (p:ℝ) * hit (a i) (a j) p u))
    (fun _ hu => one_point hs hpos hi hj hq hb0 hu)
  simpa only [walk_mul,walk_add,walk_const (valid_draw A a t J g i j hs.blk.2.1),walk_sum,risk] using aux

def avg (A : Finset ℕ) (a : ℕ → ℕ) (t : ℕ) (J X Y : Finset ℕ) (g : ℕ)
    (L : List (Finset ℕ)) : ℝ :=
  𝔼 i ∈ X, 𝔼 j ∈ Y, walk (draw A a t J g L i j) (ht (a i) (a j))

lemma avg_le_fee (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) :
    avg A a t J X Y g L ≤ B * (1+∑ p ∈ primes A a t, log (p:ℝ) * fee k h p L) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx : X.Nonempty := card_pos.mp (by rw [hs.cx]; exact hm0)
  have hy : Y.Nonempty := card_pos.mp (by rw [hs.cy]; exact hm0)
  have hav := expect_le_expect (s:=X) (fun i hi =>
    expect_le_expect (s:=Y) (fun j hj => one_pair (t:=t) hs hpos hi hj hq hb0))
  simp only [← mul_expect, expect_add_distrib, expect_sum_comm,expect_const hx,expect_const hy] at hav
  refine hav.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by linarith))
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (mean_risk hs hpos hh hk hm (prime_mem p hp)) (logNat_nn p)

lemma fees (hs : Setup A a J X Y g L k m y) (hsup : (primes A a t).card ≤ y)
    (hn : 2 ≤ A.card) (hpN : 0 < N) (htN : t ≤ N) (hN : ∀ v ∈ A, a v ≤ N)
    (hy : y ≤ A.card^2) (hh : 2 ≤ h) (hk : k = 8*h^3) :
    (∑ p ∈ primes A a t, log (p:ℝ) * fee k h p L) ≤
      h * log (h:ℝ) + 32 * (1+log (A.card:ℝ)) +
        832/(h:ℝ) * (log (N:ℝ) + log (A.card:ℝ)) := by
  let T := (A.card+1) * N
  have hd (D : Finset ℕ) (hD : D ∈ L) (u : ℕ) (hu : u ∈ D) : u ≤ T := by
    have hx := fs_mono ((erase_subset g J).trans hs.sub) ((hs.blk.2.2.2 D hD).2 hu)
    exact ((fs_le hx).trans (total_le_card hN)).trans (Nat.mul_le_mul_right N (Nat.le_succ _))
  have hb := total_budget (P:=primes A a t) (T:=T)
    prime_mem (prime_bound htN hN) hs.blk.2.1 (fun D hD =>
      ⟨hsup.trans (hs.blk.2.2.2 D hD).1,hd D hD⟩)
  rw [hs.blk.1] at hb
  have hT' : log (T:ℝ) ≤ 2*(log (N:ℝ)+log (A.card:ℝ)) := by
    have hh1 : A.card+1 ≤ A.card^2 := by nlinarith
    have hh2 := logNat_mono (Nat.succ_pos _) hh1
    rw [Nat.cast_pow,log_pow] at hh2
    push_cast at hh2
    unfold T
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    push_cast
    linarith [logNat_nn N]
  have hk0 : 0 < (k:ℝ) := by rw [hk]; positivity
  have hh0 : 0 < (h:ℝ) := by positivity
  have hf : (∑ p ∈ primes A a t, log (p:ℝ) * (208 / ((k:ℝ)*h) * cost p L)) ≤
      832 / (h:ℝ) * (log (N:ℝ)+log (A.card:ℝ)) := by
    simp only [← mul_assoc]
    conv_lhs =>
      arg 2
      ext p
      rw [mul_comm _ (208 / _),mul_assoc]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 208 / ((k:ℝ)*h))).trans ?_
    field_simp
    linarith
  simp only [fee,mul_add,sum_add_distrib]
  have w := any_weight hn prime_mem (hsup.trans hy)
  rw [mul_add] at w
  rw [mul_add] at hf
  exact add_le_add (add_le_add any_small w) hf

lemma avg_bound (hs : Setup A a J X Y g L k m y) (hpos : ∀ v ∈ A, 0 < a v)
    (hsup : (primes A a t).card ≤ y) (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m) (hn : 2 ≤ A.card)
    (hpN : 0 < N) (htN : t ≤ N) (hN : ∀ v ∈ A, a v ≤ N) (hy : y ≤ A.card^2) :
    avg A a t J X Y g L ≤ B * (1 + (h * log (h:ℝ) + 32 * (1+log (A.card:ℝ)) +
      832/(h:ℝ) * (log (N:ℝ)+log (A.card:ℝ)))) := by
  refine (avg_le_fee hs hpos hq hb0 hh hk hm).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (fees hs hsup hn hpN htN hN hy hh hk) 1) (by linarith)

end
end ESS.Multi.MH
end

section
-- MHLower.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

variable {J₁ J₂ : Finset ℕ} {g₁ g₂ b : ℕ}

lemma two_samples (hs : Setup A a J₁ X Y g₁ L k m y)
    (hs' : Setup A a J₂ X Y g₂ R k m y) (hj : Disjoint J₁ J₂)
    (hpos : ∀ v ∈ A, 0<a v) (hm : 2 ≤ m) (hi : i ∈ X) (hb : j ∈ Y) :
    covers (A.image a) (a i) (a j) (draw A a t J₁ g₁ L i j) (draw A a t J₂ g₂ R i j) := by
  refine ⟨valid_draw _ _ _ _ _ _ _ hs.blk.2.1,
    valid_draw _ _ _ _ _ _ _ hs'.blk.2.1,?_,?_⟩
  · obtain ⟨v,hv,hvi⟩ := Finset.exists_mem_ne (s := X) (by rw [hs.cx]; omega) i
    obtain ⟨hvA,hvj⟩ := mem_sdiff.mp (hs.left hv)
    have hvb : v ≠ j := fun e => disjoint_left.mp hs.sep (e ▸ hv) hb
    exact ⟨a v,hpos v hvA,coin_mem_draw hvA hvj hvi hvb a t g₁ L⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    by_cases he : v=i
    · exact Or.inl (congrArg a he)
    by_cases he' : v=j
    · exact Or.inr (Or.inl (congrArg a he'))
    refine Or.inr (Or.inr ?_)
    by_cases hj' : v ∈ J₁
    · exact Or.inr (coin_mem_draw hv (disjoint_left.mp hj hj') he he' a t g₂ R)
    exact Or.inl (coin_mem_draw hv hj' he he' a t g₁ L)

lemma save_shift (hpr : prim A a t) (hp : p.Prime) (hall : ∀ i ∈ A, p ∣ a i)
    (hl : valid L) (hz : ∀ u, reachable L u → u ∈ sums A a t) :
    wt x p ≤ walk L (fun u => saved x b u p) := by
  rw [← walk_const hl (wt x p)]
  apply walk_le_on
  intro u hu
  obtain ⟨S,hS,_,he⟩ := mem_sums.mp (hz u hu)
  have hnot : ¬ p ∣ u := by
    intro hd
    rw [← he] at hd
    have hdiv : p ∣ ∑ i ∈ S, a i := dvd_sum (fun i hi => hall _ (hS hi))
    have ht := (Nat.dvd_add_iff_left hdiv).mpr hd
    obtain ⟨i,hi,hnd⟩ := hpr p hp ht
    exact hnd (hall _ hi)
  have hu' : u ≠ 0 := fun h => hnot (by rw [h]; exact dvd_zero _)
  rw [saved_when hu' hnot]

lemma base_lower (hx : 0 < x) (hpos : ∀ i ∈ A, 0 < a i) (hpr : prim A a t)
    (hc : covers (A.image a) x b L R) (hz : ∀ u, reachable L u → u ∈ sums A a t) :
    log (x:ℝ) ≤ 2 * (walk L (ht x b) + walk R (ht x b)) := by
  obtain ⟨hl,hr,⟨w,hw,hwm⟩,hv⟩ := hc
  rw [← sum_wt hx]
  have aux (p : ℕ) (hp : p ∈ x.primeFactors) :
      wt x p ≤ 2 * walk L (fun u => saved x b u p) + 2 * walk R (fun u => saved x b u p) := by
    have pl : 0 ≤ walk L (fun u => saved x b u p) := const_le_walk hl fun u => saved_nn ..
    have pr : 0 ≤ walk R (fun u => saved x b u p) := const_le_walk hr fun u => saved_nn ..
    by_cases hall : ∀ i ∈ A, p ∣ a i
    · linarith [save_shift (x:=x) (b:=b) hpr (Nat.mem_primeFactors.mp hp).1 hall hl hz]
    push Not at hall
    obtain ⟨i,hi,hni⟩ := hall
    rcases hv (a i) (mem_image_of_mem _ hi) with e|e|h|h
    · exact (hni (e.symm ▸ (Nat.mem_primeFactors.mp hp).2.1)).elim
    · subst b
      linarith [saved_b x hni hw hl hwm]
    · linarith [saved_coin x b (hpos i hi) hni hl h]
    · linarith [saved_coin x b (hpos i hi) hni hr h]
  have hh := Finset.sum_le_sum aux
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  linarith [sum_saved_le hx b L, sum_saved_le hx b R]

lemma paired_lower (hx : 0 < x) (hpos : ∀ i ∈ A, 0 < a i) (hpr : prim A a t)
    (hc : covers (A.image a) x b L R) (hz : ∀ u, reachable L u → u ∈ sums A a t)
    (hN : N ∈ insert t (A.image a)) (hn : 0 < N) :
    log (N:ℝ) ≤ 4 * (walk L (ht x b) + walk R (ht x b)) := by
  have hx' := base_lower hx hpos hpr hc hz
  obtain ⟨hl,hr,⟨w,hw,hwm⟩,hv⟩ := hc
  have pl : 0 ≤ walk L (ht x b) := const_le_walk hl (ht_nn hx b)
  have pr : 0 ≤ walk R (ht x b) := const_le_walk hr (ht_nn hx b)
  rcases mem_insert.mp hN with he|he
  · subst N
    have hmax : log (t:ℝ) - log (x:ℝ) ≤ walk L (ht x b) := by
      rw [← walk_const hl (log (t:ℝ) - log (x:ℝ))]
      apply walk_le_on
      intro u hu
      obtain ⟨S,_,_,hs⟩ := mem_sums.mp (hz u hu)
      exact ht_max hx (by omega) hn (by omega)
    linarith
  rcases hv N he with h|h|h|h
  · linarith [max_lower (b := b) hx hn hl hw hwm (Or.inl h)]
  · linarith [max_lower (b := b) hx hn hl hw hwm (Or.inr (Or.inl h))]
  · linarith [max_lower (b := b) hx hn hl hn h (Or.inr (Or.inr rfl))]
  · linarith [max_lower (b := b) hx hn hr hn h (Or.inr (Or.inr rfl))]

lemma avg_lower (hs : Setup A a J₁ X Y g₁ L k m y)
    (hs' : Setup A a J₂ X Y g₂ R k m y) (hj : Disjoint J₁ J₂)
    (hpos : ∀ i ∈ A, 0<a i) (hm : 2 ≤ m)
    (hpr : prim A a t) (hN : N ∈ insert t (A.image a)) (hn : 0 < N) :
    log (N:ℝ) ≤ 4 * (avg A a t J₁ X Y g₁ L + avg A a t J₂ X Y g₂ R) := by
  have hx : X.Nonempty := card_pos.mp (by rw [hs.cx]; omega)
  have hy : Y.Nonempty := card_pos.mp (by rw [hs.cy]; omega)
  have aux (i : ℕ) (hi : i ∈ X) (j : ℕ) (hb : j ∈ Y) :
      log (N:ℝ) ≤ 4 * (walk (draw A a t J₁ g₁ L i j) (ht (a i) (a j)) +
        walk (draw A a t J₂ g₂ R i j) (ht (a i) (a j))) := by
    have hix := mem_sdiff.mp (hs.left hi)
    have hjy := mem_sdiff.mp (hs.right hb)
    refine paired_lower (hpos _ hix.1) hpos hpr
      (two_samples hs hs' hj hpos hm hi hb) ?_ hN hn
    intro u hu
    exact sums_mono ((erase_subset i (A.erase j)).trans (erase_subset j A))
      (reach_draw hs hix.2 hjy.2 hu)
  have av := le_expect hx (fun i hi => le_expect hy (fun j hb => aux i hi j hb))
  simpa only [← mul_expect,expect_add_distrib,avg] using av

end
end ESS.Multi.MH
end

section
-- Normalize.lean
open Finset
namespace ESS

def large (A : Finset ℕ) (D : ℕ) : Prop :=
  ∃ u ∈ A.subsetSum, u ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ A.card^2 < D * p

def Target : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
    ∃ u ∈ A.subsetSum, u ≠ 0 ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ c * (A.card:ℝ)^2 < p

theorem two_le (A : Finset ℕ) (hn : 2 ≤ A.card) (hp : ∀ a ∈ A, 0 < a) :
    ∃ u ∈ A.subsetSum, u ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u := by
  obtain ⟨a,ha,h1⟩ : ∃ a ∈ A, a ≠ 1 := by
    by_contra! h
    have hs : A ⊆ {1} := fun x hx => mem_singleton.mpr (h x hx)
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  exact ⟨a,subset_subsetSum ha,(hp a ha).ne',a.minFac,Nat.minFac_prime h1,Nat.minFac_dvd a⟩

theorem normalized_set (A : Finset ℕ) (hn : 2 ≤ A.card) (hp : ∀ a ∈ A, 0 < a) :
    ∃ (d : ℕ) (J : Finset ℕ), 0 < d ∧ J.card = A.card ∧
      (∀ a ∈ J, 0 < a) ∧ primitive J ∧ J.image (fun j => d*j) = A := by
  let d := A.gcd id
  have hd (x : ℕ) (hx : x ∈ A) : d ∣ x := Finset.gcd_dvd (f:=id) hx
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hd0 := Nat.pos_of_dvd_of_pos (hd x hx) (hp x hx)
  let J := A.image (fun a => a / d)
  have back : J.image (fun j => d*j) = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      rwa [Nat.mul_div_cancel' (hd b hb)]
    · intro ha
      exact mem_image.mpr ⟨a/d,mem_image_of_mem _ ha,Nat.mul_div_cancel' (hd a ha)⟩
  have inj : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h
  have hcard := congrArg Finset.card back
  rw [card_image_of_injective _ inj] at hcard
  refine ⟨d,J,hd0,hcard,?_,?_,back⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact Nat.div_pos (Nat.le_of_dvd (hp b hb) (hd b hb)) hd0
  · intro p hpr
    by_contra! h
    have he : d*p ∣ d := by
      apply Finset.dvd_gcd
      intro a ha
      change d*p ∣ a
      have hm : p ∣ a/d := h _ (mem_image_of_mem _ ha)
      exact (Nat.mul_div_cancel' (hd a ha)) ▸ mul_dvd_mul_left d hm
    have hle := Nat.le_of_dvd hd0 he
    have hlt := Nat.mul_lt_mul_of_pos_left hpr.one_lt hd0
    rw [Nat.mul_one] at hlt
    exact (not_lt.mpr hle) hlt

theorem large_scale {J A : Finset ℕ} {d D : ℕ} (hd : 0 < d)
    (hback : J.image (fun j => d*j) = A) (hl : large J D) : large A D := by
  have inj : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  obtain ⟨u,hu,hu0,p,hp,hpu,hsize⟩ := hl
  have hcard := congrArg Finset.card hback
  rw [card_image_of_injective _ inj] at hcard
  refine ⟨d*u,?_,mul_ne_zero hd.ne' hu0,p,hp,dvd_mul_of_dvd_right hpu d,?_⟩
  · obtain ⟨K,hK,rfl⟩ := mem_subsetSum_iff.mp hu
    apply mem_subsetSum_iff.mpr
    refine ⟨K.image (fun j => d*j),?_,?_⟩
    · rw [← hback]
      exact image_subset_image hK
    · rw [sum_image inj.injOn,mul_sum]
  · rwa [← hcard]

theorem normalize {D n₀ : ℕ} (hh : ∀ A : Finset ℕ, n₀ ≤ A.card →
    (∀ a ∈ A, 0 < a) → primitive A → large A D) : Target := by
  let M := D+n₀^2+1
  have hM : 0 < M := by unfold M; omega
  refine ⟨1/(M:ℝ),by positivity,?_⟩
  intro A hn hp
  have hlarge : large A M := by
    by_cases ht : n₀ ≤ A.card
    · obtain ⟨d,J,hd,hc,hj,hr,hb⟩ := normalized_set A hn hp
      have hjl := hh J (hc.symm ▸ ht) hj hr
      obtain ⟨u,hu,hu0,p,hpr,hpu,hs⟩ := large_scale hd hb hjl
      exact ⟨u,hu,hu0,p,hpr,hpu,hs.trans_le
        (Nat.mul_le_mul_right p (show D ≤ M by unfold M; omega))⟩
    · obtain ⟨u,hu,hu0,p,hpr,hpu⟩ := two_le A hn hp
      have hsq := Nat.pow_le_pow_left (show A.card ≤ n₀ by omega) 2
      have hlt : A.card^2 < M := by unfold M; omega
      exact ⟨u,hu,hu0,p,hpr,hpu,hlt.trans_le (Nat.le_mul_of_pos_right M hpr.pos)⟩
  obtain ⟨u,hu,hu0,p,hpr,hpu,hs⟩ := hlarge
  refine ⟨u,hu,hu0,p,hpr,hpu,?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity : (0:ℝ)<M),mul_comm (p:ℝ)]
  exact_mod_cast hs

end ESS
end

section
-- Olson.lean
open Finset
open scoped Pointwise
noncomputable section
namespace ESS.Olson

variable {p : ℕ}

/-- Number of elements leaving S after shifting by x. -/
def miss (S : Finset (ZMod p)) (x : ZMod p) := (S.filter fun a => x + a ∉ S).card

def hit (S : Finset (ZMod p)) (x : ZMod p) := (S.filter fun a => x + a ∈ S).card

lemma hit_miss (S : Finset (ZMod p)) (x : ZMod p) : hit S x + miss S x = S.card :=
  card_filter_add_card_filter_not (s := S) (fun a => x + a ∈ S)

lemma miss_add (S : Finset (ZMod p)) (x y : ZMod p) :
    miss S (x + y) ≤ miss S x + miss S y := by
  let R := S.filter fun a => (x + y) + a ∉ S
  have ht := card_filter_add_card_filter_not (s := R) (fun a => y + a ∈ S)
  change R.card ≤ _
  rw [← ht]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun a => y + a)
    · intro a ha
      obtain ⟨har,hay⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hay, by simpa only [add_assoc] using (mem_filter.mp har).2⟩
    · intro a _ b _ h
      exact add_left_cancel h
  · apply card_le_card
    intro a ha
    obtain ⟨har,hay⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp har).1, hay⟩

lemma total_hit (S T : Finset (ZMod p)) :
    ∑ x ∈ T, hit S x ≤ S.card * S.card := by
  unfold hit
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _a ∈ S, S.card := by
      refine sum_le_sum ?_
      intro a _
      rw [← card_filter]
      apply card_le_card_of_injOn (fun x => x + a)
      · intro x hx
        exact (mem_filter.mp hx).2
      · intro x _ y _ h
        exact add_right_cancel h
    _ = _ := by simp

lemma enlarge {B : Finset (ZMod p)} {x : ZMod p} (hx : x ∉ B) :
    B.subsetSum.card + miss B.subsetSum x ≤ (insert x B).subsetSum.card := by
  let W := B.subsetSum.filter (fun a => x + a ∉ B.subsetSum)
  have hd : Disjoint B.subsetSum (x +ᵥ W) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hy'
    exact (mem_filter.mp ha).2 hy
  change B.subsetSum.card + W.card ≤ _
  rw [← card_vadd_finset x W, ← card_union_of_disjoint hd]
  apply card_le_card
  refine union_subset (subsetSum_mono (subset_insert x B)) ?_
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_vadd_finset.mp hy
  exact vadd_finset_subsetSum_subset_subsetSum_insert hx
    (mem_vadd_finset.mpr ⟨a, (mem_filter.mp ha).1, rfl⟩)

lemma cheap_moves (hp : p.Prime) (S X : Finset (ZMod p)) (h0 : 0 ∉ X)
    (d : ℕ) (hd : d ≤ X.card) (hm : ∀ x ∈ X, 8 * miss S x ≤ d) (k : ℕ) :
    ∃ T : Finset (ZMod p), T.Nonempty ∧ min p (k * d + 1) ≤ T.card ∧
      ∀ y ∈ T, 8 * miss S y ≤ k * d := by
  induction k with
  | zero =>
    refine ⟨{0}, by simp, by simp, ?_⟩
    simp [miss]
  | succ k ih =>
    obtain ⟨T,hT,hc,hb⟩ := ih
    refine ⟨T + insert 0 X, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hT
      exact ⟨a + 0, mem_add.mpr ⟨a, ha, 0, mem_insert_self .., rfl⟩⟩
    · apply le_trans _ (ZMod.cauchy_davenport hp hT (insert_nonempty 0 X))
      rw [card_insert_of_notMem h0, Nat.succ_mul]
      omega
    · intro y hy
      obtain ⟨a,ha,b,hb',rfl⟩ := mem_add.mp hy
      have hf : 8 * miss S b ≤ d := by
        rcases mem_insert.mp hb' with rfl | h
        · have he : S.filter (fun a => (0 : ZMod p) + a ∉ S) = ∅ := by ext; simp
          simp only [miss, he, card_empty, Nat.mul_zero, Nat.zero_le]
        exact hm _ h
      rw [Nat.succ_mul k d]
      have := hb _ ha
      have := miss_add S a b
      omega

lemma growth (hp : p.Prime) (S X : Finset (ZMod p)) (h0 : 0 ∉ X)
    (d : ℕ) (hd : d ≤ X.card) (hd0 : 0 < d) (hds : d ≤ S.card)
    (hs : 2 * S.card ≤ p) : ∃ x ∈ X, d ≤ 8 * miss S x := by
  by_contra! bad
  let k := 2 * S.card / d + 1
  have hk : 2 * S.card ≤ k * d ∧ k * d ≤ 3 * S.card := by
    unfold k
    rw [Nat.succ_mul (2 * S.card / d) d, Nat.mul_comm (2 * S.card / d) d]
    have h1 := Nat.div_add_mod (2 * S.card) d
    have h2 := Nat.mod_lt (2 * S.card) hd0
    omega
  obtain ⟨T,_,hT,hb⟩ := cheap_moves hp S X h0 d hd (fun x hx => (bad x hx).le) k
  have htc : 2 * S.card ≤ T.card := by omega
  have aux : 2 * S.card * (5 * S.card) ≤ 8 * (S.card * S.card) := by
    calc
      _ ≤ T.card * (5 * S.card) := Nat.mul_le_mul_right _ htc
      _ = ∑ _x ∈ T, 5 * S.card := by simp
      _ ≤ ∑ x ∈ T, 8 * hit S x := by
        refine sum_le_sum ?_
        intro x hx
        have := hb x hx
        have := hit_miss S x
        omega
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (total_hit S T)
  have hpos : 0 < S.card * S.card := Nat.mul_pos (by omega) (by omega)
  nlinarith only [hpos, aux]


/-- Growth of subset sums up to half of the ambient prime-order group. -/
lemma small_sums (hp : p.Prime) (A : Finset (ZMod p)) (h0 : 0 ∉ A)
    (hs : 2 * A.subsetSum.card ≤ p) (d : ℕ) (hn : 3 * d ≤ A.card) :
    d * d ≤ 4 * p := by
  by_cases hz : d = 0
  · simp [hz]
  have hd : 0 < d := by omega
  have loop (k : ℕ) (hk : k ≤ d) :
      ∃ B ⊆ A, B.card = d + k ∧ k * d ≤ 8 * B.subsetSum.card := by
    induction k with
    | zero =>
      obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (show d ≤ A.card by omega)
      exact ⟨B, hB, by simpa using hc, by simp⟩
    | succ k ih =>
      obtain ⟨B,hB,hc,hr⟩ := ih (by omega)
      have hsz := card_sdiff_add_card_eq_card hB
      have hsb := card_le_card (subsetSum_mono hB)
      have hb : B.card ≤ B.subsetSum.card := card_le_card subset_subsetSum
      have hxa0 : d ≤ (A \ B).card := by
        have hs0 : (A \ B).card + (d + k) = A.card := by rw [← hc]; exact hsz
        omega
      have hds0 : d ≤ B.subsetSum.card := le_trans (hc.symm ▸ Nat.le_add_right d k) hb
      have h2s : 2 * B.subsetSum.card ≤ p := le_trans (Nat.mul_le_mul_left _ hsb) hs
      obtain ⟨x,hx,hg⟩ := growth hp B.subsetSum (A \ B)
        (fun hz => h0 (mem_sdiff.mp hz).1) d hxa0 hd hds0 h2s
      obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
      refine ⟨insert x B, insert_subset hxa hB, ?_, ?_⟩
      · rw [card_insert_of_notMem hxb]
        omega
      · rw [Nat.succ_mul k d]
        have := enlarge hxb
        omega
  obtain ⟨B,hB,_,hb⟩ := loop d le_rfl
  have := card_le_card (subsetSum_mono hB)
  omega

/-- A zero-free set cannot have two disjoint halves with too many sums. -/
lemma zero_free_bound (hp : p.Prime) (A : Finset (ZMod p))
    (h : ∀ B ⊆ A, B.Nonempty → (∑ b ∈ B, b) ≠ 0) :
    (A.card + 1) ^ 2 ≤ 4096 * p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  rcases A.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,card_empty]
    simp only [Nat.zero_add, one_pow]
    omega
  have h0 : (0 : ZMod p) ∉ A := by
    intro hz
    exact h {0} (singleton_subset_iff.mpr hz) (singleton_nonempty 0) (by simp)
  let X := A.erase a
  have hX : X.card + 1 = A.card := card_erase_add_one ha
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq (show X.card / 2 ≤ X.card by omega)
  let C := X \ B
  have hC : C ⊆ X := sdiff_subset
  have hsize : C.card + B.card = X.card := card_sdiff_add_card_eq_card hB
  have hdis : Disjoint B C := disjoint_sdiff
  have h : Disjoint (a +ᵥ B.subsetSum) (-C.subsetSum) := by
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨x,hx,rfl⟩ := mem_vadd_finset.mp h1
    obtain ⟨y,hy,heq⟩ := mem_neg.mp h2
    obtain ⟨D,hD,rfl⟩ := mem_subsetSum_iff.mp hx
    obtain ⟨E,hE,rfl⟩ := mem_subsetSum_iff.mp hy
    have hDE : D ∪ E ⊆ X := union_subset (hD.trans hB) (hE.trans hC)
    have hua : D ∪ E ⊆ A := hDE.trans (erase_subset _ _)
    have hna : a ∉ D ∪ E := fun hm => notMem_erase a A (hDE hm)
    have hde : Disjoint D E := hdis.mono hD hE
    apply h (insert a (D ∪ E)) (insert_subset ha hua) (insert_nonempty ..)
    rw [sum_insert hna, sum_union hde, ← add_assoc]
    change -(∑ i ∈ E, i) = a + ∑ i ∈ D, i at heq
    rw [← heq, neg_add_cancel]
  have hc' := card_le_univ ((a +ᵥ B.subsetSum) ∪ (-C.subsetSum))
  rw [card_union_of_disjoint h, card_vadd_finset, card_neg, ZMod.card] at hc'
  let d := X.card / 6
  have h4 : d * d ≤ 4 * p := by
    by_cases hs : 2 * B.subsetSum.card ≤ p
    · exact small_sums hp B (fun hz => h0 (mem_of_mem_erase (hB hz))) hs d (by unfold d; omega)
    · exact small_sums hp C (fun hz => h0 (mem_of_mem_erase (hC hz))) (by omega) d
        (by unfold d; omega)
  have hb : A.card + 1 ≤ 6 * d + 7 := by unfold d; omega
  have hsq := Nat.mul_le_mul hb hb
  have hdle : d ≤ d*d+1 := by nlinarith
  nlinarith only [hsq,h4,hp2,hdle]

end ESS.Olson

namespace ESS

/-- Olson-type bound for distinct residues of a set without positive subset
sums divisible by p. Zero as an integer is permitted in A. -/
theorem zero_subset (A : Finset ℕ) (p : ℕ) (hp : Nat.Prime p)
    (h : ∀ u ∈ A.subsetSum, u ≠ 0 → ¬p ∣ u) :
    (A.image (fun a => a % p)).card ^ 2 ≤ 4096 * p := by
  let R := A.image (fun n : ℕ => (n : ZMod p))
  let X := R.erase 0
  have rep : ∀ x : ZMod p, ∃ n : ℕ, x ∈ X → n ∈ A ∧ (n : ZMod p) = x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨a,ha,ha'⟩ := mem_image.mp (show x ∈ R from mem_of_mem_erase hx)
      exact ⟨a,fun _ => ⟨ha,ha'⟩⟩
    · exact ⟨0,fun hb => False.elim (hx hb)⟩
  let f := fun x => (rep x).choose
  have hf : ∀ x ∈ X, f x ∈ A ∧ (f x : ZMod p) = x := fun x => (rep x).choose_spec
  have hn : ∀ S ⊆ X, S.Nonempty → (∑ s ∈ S, s) ≠ 0 := by
    intro S hS hne heq
    let T := S.image f
    have ht : T ⊆ A := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact (hf x (hS hx)).1
    have hi : Set.InjOn f ↑S := by
      intro x hx y hy hxy
      rw [← (hf x (hS hx)).2, ← (hf y (hS hy)).2, hxy]
    have hc : ((∑ t ∈ T, t : ℕ) : ZMod p) = 0 := by
      unfold T
      rw [sum_image hi, Nat.cast_sum]
      refine Eq.trans (sum_congr rfl ?_) heq
      intro x hx
      exact (hf x (hS hx)).2
    have htpos : 0 < ∑ t ∈ T, t := by
      obtain ⟨x,hx⟩ := hne
      have hnz : f x ≠ 0 := by
        intro hz
        have hne : x ≠ 0 := (mem_erase.mp (hS hx)).1
        apply hne
        rw [← (hf x (hS hx)).2, hz, Nat.cast_zero]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨f x, mem_image_of_mem f hx, Nat.pos_of_ne_zero hnz⟩
    exact h _ (mem_subsetSum_iff.mpr ⟨T,ht,rfl⟩) htpos.ne'
      ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  have hs : (A.image (fun a => a % p)).card ≤ X.card + 1 := by
    have hmod : A.image (fun a => a % p) = R.image ZMod.val := by
      unfold R
      rw [image_image]
      simp only [Function.comp_def, ZMod.val_natCast]
    rw [hmod]
    refine le_trans card_image_le ?_
    have hr : R ⊆ insert 0 X := by
      intro a ha
      by_cases he : a = 0
      · simp [he]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he,ha⟩)
    have h0 : (0 : ZMod p) ∉ X := notMem_erase 0 R
    have := card_le_card hr
    rwa [card_insert_of_notMem h0] at this
  exact le_trans (Nat.pow_le_pow_left hs 2) (Olson.zero_free_bound hp X hn)

end ESS
end
end

section
-- Sieve.lean
open Finset Real Filter Topology

noncomputable section
namespace ESS
namespace Sieve

/-- The logarithmic weight in a fixed interval of primes at quadratic scale. -/
lemma theta_window (n : ℝ) (hn : 128 ≤ n) :
    n^2/1000000 - 8*n*(1+log n) ≤
      Chebyshev.theta (n^2/16384) - Chebyshev.theta (n^2/1000000) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hn2 : (16384 : ℝ) ≤ n^2 := by nlinarith
  have hx : 1 ≤ n^2/16384 := by linarith
  have ltwo : 1/2 ≤ log (2:ℝ) := by
    have := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at this
    linarith
  have lfour : log (4:ℝ) ≤ 3 := by
    linarith [log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num)]
  have hln : 0 ≤ log n := log_nonneg hn1
  have hlg : log (n^2/16384) ≤ 2*log n := by
    have := log_le_log (show 0 < n^2/16384 by linarith)
      (show n^2/16384 ≤ n^2 by linarith)
    simpa only [log_pow, Nat.cast_ofNat] using this
  have hlg' : log (n^2/16384 + 2) ≤ 2 * log n := by
    have := log_le_log (show 0 < n^2/16384 + 2 by linarith)
      (show n^2/16384 + 2 ≤ n^2 by linarith)
    simpa only [log_pow, Nat.cast_ofNat] using this
  have hsqrt : √(n^2/16384) ≤ n :=
    sqrt_le_iff.mpr ⟨hn0.le,by linarith⟩
  have he : 2 * √(n^2/16384) * log (n^2/16384) ≤ 2*n*(2*log n) :=
    mul_le_mul (by linarith) hlg (log_nonneg hx) (by positivity)
  have hmain := mul_le_mul_of_nonneg_left ltwo (sub_nonneg.mpr hx)
  have hhi := mul_le_mul_of_nonneg_right lfour (show 0 ≤ n^2/1000000 by positivity)
  have hl := Chebyshev.theta_ge' hx
  have hu := Chebyshev.theta_le_log4_mul_x (show 0 ≤ n^2/1000000 by positivity)
  have hnlog : log n ≤ n * log n := le_mul_of_one_le_left hln hn1
  linarith only [hmain, hhi, hl, hu, he, hlg', hn2, hn, hln, hnlog]

lemma big_window (C : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    0 < n ∧ 2 * n * (C * (1 + log (n:ℝ))) <
      Chebyshev.theta ((n:ℝ)^2/16384) - Chebyshev.theta ((n:ℝ)^2/1000000) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have ht2 : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have ht3 : Tendsto (fun n : ℕ => (2*C+8)*((1+log (n:ℝ)) / n)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero, mul_zero] using (ht1.add ht2).const_mul (2*C+8)
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (eventually_ge_atTop (128:ℝ)),
    ht3.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000000))] with n hn hg
  change 128 ≤ (n:ℝ) at hn
  change (2*C+8)*((1+log (n:ℝ)) / n) < 1/1000000 at hg
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hn0] at hg
  have hmul := mul_lt_mul_of_pos_right hg hn0
  exact ⟨by exact_mod_cast hn0, lt_of_lt_of_le (by linarith only [hmul]) (theta_window _ hn)⟩


variable {A P : Finset ℕ} {p T : ℕ}

/-- Count ordered pairs having equal residues but different integer representatives. -/
def off (p x y : ℕ) : ℝ := if x = y then 0 else agree p x y

lemma off_nonneg (p x y : ℕ) : 0 ≤ off p x y := by
  simp only [off, agree]
  split_ifs <;> norm_num

lemma many_pairs (A : Finset ℕ) (p : ℕ)
    (h : 2 * (A.image (fun a => a % p)).card ≤ A.card) :
    (A.card:ℝ) ≤ 2 * ∑ x ∈ A, ∑ y ∈ A, off p x y := by
  classical
  let good (x : ℕ) := ∃ y ∈ A, x ≠ y ∧ x % p = y % p
  let U := A.filter good
  let V := A.filter (fun x => ¬good x)
  have hV : V.card ≤ (A.image (fun a => a % p)).card := by
    apply card_le_card_of_injOn (fun a => a % p)
    · intro x hx
      exact mem_image_of_mem _ (mem_filter.mp hx).1
    · intro x hx y hy he
      by_contra hne
      exact (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,hne,he⟩
  have hs : U.card + V.card = A.card := card_filter_add_card_filter_not (s:=A) good
  have ha : (A.card:ℝ) ≤ 2 * (U.card:ℝ) := by
    exact_mod_cast (show A.card ≤ 2 * U.card by omega)
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ = ∑ _x ∈ U, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ U, ∑ y ∈ A, off p x y := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨y,hy,hne,he⟩ := (mem_filter.mp hx).2
      have hl := single_le_sum (s:=A) (f:=fun z => off p x z)
        (fun z _ => off_nonneg p x z) hy
      simpa only [off, ite_eq_right hne, agree, ite_eq_left he] using hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => sum_nonneg (fun y _ => off_nonneg p x y))

lemma sum_off_le (hp : ∀ p ∈ P, p.Prime) (hT : ∀ a ∈ A, a ≤ T) :
    (∑ p ∈ P, log (p:ℝ) * (∑ x ∈ A, ∑ y ∈ A, off p x y)) ≤
      A.card * (A.card * log (T:ℝ)) := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P, log (p:ℝ) * off p x y := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, log (T:ℝ) := by
      refine sum_le_sum (fun x hx => sum_le_sum (fun y hy => ?_))
      by_cases he : x = y
      · simpa [off,he] using logNat_nn T
      simp only [off, ite_eq_right he]
      exact diff_budget hp he (hT x hx) (hT y hy)
    _ = _ := by simp

lemma few_primes (hp : ∀ p ∈ P, p.Prime) (hT : ∀ a ∈ A, a ≤ T)
    (hn : 0 < A.card)
    (hs : ∀ p ∈ P, (A.image (fun a => a % p)).card ^ 2 ≤ 4096*p)
    (hb : ∀ p ∈ P, 16384 * p ≤ A.card^2) :
    ∑ p ∈ P, log (p:ℝ) ≤ 2 * A.card * log (T:ℝ) := by
  have hd (p : ℕ) (hq : p ∈ P) :
      2 * (A.image (fun a => a % p)).card ≤ A.card := by
    have hsq : (2 * (A.image (fun a => a % p)).card)^2 ≤ A.card^2 := by
      rw [mul_pow]
      have := hs p hq
      have := hb p hq
      norm_num
      omega
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) by exact_mod_cast hn)
  calc
    _ = ∑ p ∈ P, log (p:ℝ) * A.card := by rw [mul_comm,sum_mul]
    _ ≤ ∑ p ∈ P, 2 * (log (p:ℝ) * (∑ x ∈ A, ∑ y ∈ A, off p x y)) := by
      refine sum_le_sum ?_
      intro p hq
      have := mul_le_mul_of_nonneg_left (many_pairs A p (hd p hq)) (logNat_nn p)
      linarith only [this]
    _ ≤ 2 * (A.card * (A.card * log (T:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_off_le hp hT) (by norm_num)
    _ = _ := by ring

end Sieve

/-- A finite sieve at a fixed quadratic scale, assuming polynomial height. -/
theorem sieve_end (C : ℝ) : ∃ n₀ : ℕ, ∀ A : Finset ℕ, n₀ ≤ A.card →
    (∀ a ∈ A, 0 < a) →
    (∀ a ∈ A, Real.log (a:ℝ) ≤ C * (1 + Real.log (A.card:ℝ))) →
    ∃ u ∈ A.subsetSum, u ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ A.card^2 < 1000000 * p := by
  obtain ⟨n₀,hn₀⟩ := Sieve.big_window C
  refine ⟨n₀,?_⟩
  intro A hA _ hlog
  obtain ⟨hn,hlow⟩ := hn₀ A.card hA
  let n := A.card
  let X : ℝ := (n:ℝ)^2 / 16384
  let Y : ℝ := (n:ℝ)^2 / 1000000
  let P := (Nat.primesLE ⌊X⌋₊) \ (Nat.primesLE ⌊Y⌋₊)
  have hxy : Y ≤ X := by
    unfold Y X
    linarith [sq_nonneg (n:ℝ)]
  have hX : 0 ≤ X := by unfold X; positivity
  have hweight : (∑ p ∈ P, log (p:ℝ)) = Chebyshev.theta X - Chebyshev.theta Y := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    apply sum_sdiff_eq_sub
    intro p hp
    obtain ⟨hb,hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hb.trans (Nat.floor_mono hxy), hpr⟩
  have hpr (p : ℕ) (hq : p ∈ P) := (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).2
  have hmax (p : ℕ) (hq : p ∈ P) : 16384*p ≤ A.card^2 := by
    have hp : (p:ℝ) ≤ X := (Nat.le_floor_iff hX).mp (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).1
    unfold X n at hp
    exact_mod_cast (show 16384*(p:ℝ) ≤ (A.card:ℝ)^2 by linarith)
  have hmin (p : ℕ) (hq : p ∈ P) : A.card^2 < 1000000*p := by
    have hp : Y < (p:ℝ) := lt_of_not_ge (fun h =>
      (mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hpr p hq⟩))
    unfold Y n at hp
    exact_mod_cast (show (A.card:ℝ)^2 < 1000000*(p:ℝ) by linarith)
  by_contra bad
  have hs (p : ℕ) (hq : p ∈ P) : (A.image (fun a => a % p)).card ^ 2 ≤ 4096*p :=
    zero_subset A p (hpr p hq) (fun u hu hne hd =>
      bad ⟨u,hu,hne,p,hpr p hq,hd,hmin p hq⟩)
  have hne := card_pos.mp hn
  let T := A.max' hne
  have hT (a : ℕ) (ha : a ∈ A) : a ≤ T := le_max' A a ha
  have hupper := Sieve.few_primes hpr hT hn hs hmax
  have hTlog := hlog T (A.max'_mem hne)
  have hest := hupper.trans (mul_le_mul_of_nonneg_left hTlog (by positivity))
  rw [hweight] at hest
  exact (not_lt_of_ge hest) hlow

end ESS
end
end

section
-- CountSieve.lean
open Finset Real Filter Topology
noncomputable section
namespace ESS

lemma support_scale {J A : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hback : J.image (fun j => d*j) = A) : support J ⊆ support A := by
  have inj : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  intro p hp
  obtain ⟨u,hu,hpr,hpu,hu0⟩ := mem_support.mp hp
  refine mem_support.mpr ⟨d*u,?_,hpr,dvd_mul_of_dvd_right hpu d,mul_ne_zero hd.ne' hu0⟩
  obtain ⟨K,hK,rfl⟩ := mem_subsetSum_iff.mp hu
  apply mem_subsetSum_iff.mpr
  refine ⟨K.image (fun j => d*j),?_,?_⟩
  · rw [← hback]
    exact image_subset_image hK
  · rw [sum_image inj.injOn,mul_sum]

theorem count_normalize {D n₀ : ℕ} (hh : ∀ A : Finset ℕ, n₀ ≤ A.card →
    (∀ a ∈ A, 0 < a) → primitive A →
    (Nat.primesLE (A.card^2)).card < D * (support A).card) : CountTarget := by
  let M := D + (Nat.primesLE (n₀^2)).card + 1
  have hM : 0 < M := by unfold M; omega
  refine ⟨1/(M:ℝ),by positivity,?_⟩
  intro A hn hp
  have hd : (Nat.primesLE (A.card^2)).card < M * (support A).card := by
    by_cases ht : n₀ ≤ A.card
    · obtain ⟨d,J,hd,hc,hj,hr,hb⟩ := normalized_set A hn hp
      have hl := hh J (hc.symm ▸ ht) hj hr
      rw [hc] at hl
      exact hl.trans_le (Nat.mul_le_mul (by unfold M; omega) (card_le_card (support_scale hd hb)))
    · obtain ⟨u,hu,hu0,p,hpr,hpu⟩ := two_le A hn hp
      have hsup : 0 < (support A).card :=
        card_pos.mpr ⟨p, mem_support.mpr ⟨u,hu,hpr,hpu,hu0⟩⟩
      have hsub : Nat.primesLE (A.card^2) ⊆ Nat.primesLE (n₀^2) := by
        intro q hq
        obtain ⟨he,hq'⟩ := Nat.mem_primesLE.mp hq
        exact Nat.mem_primesLE.mpr ⟨he.trans (Nat.pow_le_pow_left (by omega) 2),hq'⟩
      have hl : (Nat.primesLE (A.card^2)).card < M := by
        have := card_le_card hsub
        unfold M
        omega
      exact hl.trans_le (Nat.le_mul_of_pos_right M hsup)
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity : (0:ℝ)<M),mul_comm ((support A).card:ℝ)]
  exact_mod_cast hd

namespace CountSieve

lemma pi_sq (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.primesLE (n^2)).card:ℝ) * log (n:ℝ) ≤ 4 * (n:ℝ)^2 := by
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog := log_pos hn1
  have hn2 : 1 < ((n^2:ℕ):ℝ) := by push_cast; nlinarith
  have hpi := Chebyshev.pi_le_log4_mul_div hn2
  rw [Nat.floor_natCast,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg n)] at hpi
  rw [Nat.primesLE_card_eq_primeCounting]
  have h1 := (le_div_iff₀ hlog).mp (sub_le_iff_le_add.mpr hpi)
  have hlog4 : log (4:ℝ) ≤ 3 := by linarith [log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num)]
  have h2 := mul_le_mul_of_nonneg_right hlog4 (sq_nonneg (n:ℝ))
  have h3 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith))
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [h1,h2,h3,hn1]

/-- The contributions of missing and represented primes up to n²/16384. -/
lemma theta_split (A : Finset ℕ) (hA : 0 < A.card) :
    Chebyshev.theta ((A.card:ℝ)^2/16384) ≤
      2 * A.card * log (A.max' (card_pos.mp hA) : ℝ) +
        (support A).card * (2 * log (A.card:ℝ)) := by
  let X : ℝ := (A.card:ℝ)^2 / 16384
  let P := Nat.primesLE ⌊X⌋₊
  let R := P ∩ support A
  let Q := P \ R
  have hX : 0 ≤ X := by unfold X; positivity
  have ph (p : ℕ) (hp : p ∈ P) : (p:ℝ) ≤ X :=
    (Nat.le_floor_iff hX).mp (Nat.mem_primesLE.mp hp).1
  have pP (p : ℕ) (hp : p ∈ Q) := (mem_sdiff.mp hp).1
  have hpr (p : ℕ) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (pP p hp)).2
  have hmax (p : ℕ) (hp : p ∈ Q) : 16384*p ≤ A.card^2 := by
    have := ph p (pP p hp)
    unfold X at this
    exact_mod_cast (show 16384*(p:ℝ) ≤ (A.card:ℝ)^2 by linarith)
  have hs (p : ℕ) (hp : p ∈ Q) : (A.image (fun a => a % p)).card ^ 2 ≤ 4096*p := by
    apply zero_subset A p (hpr p hp)
    intro u hu hne hd
    exact (mem_sdiff.mp hp).2 (mem_inter.mpr ⟨pP p hp,
      mem_support.mpr ⟨u,hu,hpr p hp,hd,hne⟩⟩)
  have hT (a : ℕ) (ha : a ∈ A) : a ≤ A.max' (card_pos.mp hA) := le_max' A a ha
  have hmiss := Sieve.few_primes hpr hT hA hs hmax
  have hR : R ⊆ P := inter_subset_left
  rw [Chebyshev.theta_eq_sum_primesLE, ← sum_sdiff hR]
  apply add_le_add hmiss
  calc
    _ ≤ ∑ _p ∈ R, 2 * log (A.card:ℝ) := by
      refine sum_le_sum ?_
      intro p hp
      have hpos : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp (hR hp)).2.pos
      have hbound := ph p (hR hp)
      unfold X at hbound
      have hl := log_le_log hpos (show (p:ℝ) ≤ (A.card:ℝ)^2 by linarith)
      simpa only [log_pow, Nat.cast_ofNat] using hl
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hr : R.card ≤ (support A).card := card_le_card inter_subset_right
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
        (mul_nonneg (by norm_num) (logNat_nn _))


lemma threshold (C : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    2 ≤ n ∧ 2 * n * (C * (1 + log (n:ℝ))) + (n:ℝ)^2/2000000 <
      Chebyshev.theta ((n:ℝ)^2/16384) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have ht2 : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have ht3 : Tendsto (fun n : ℕ => (2*C+8)*((1+log (n:ℝ)) / n)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero, mul_zero] using (ht1.add ht2).const_mul (2*C+8)
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (eventually_ge_atTop (128:ℝ)),
    ht3.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2000000))] with n hn hg
  change 128 ≤ (n:ℝ) at hn
  change (2*C+8)*((1+log (n:ℝ)) / n) < 1/2000000 at hg
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ hn0] at hg
  have hmul := mul_lt_mul_of_pos_right hg hn0
  have hwin := Sieve.theta_window _ hn
  have hsmall := Chebyshev.theta_nonneg ((n:ℝ)^2/1000000)
  refine ⟨by exact_mod_cast (show (2:ℝ) ≤ n by linarith), ?_⟩
  linarith only [hmul,hwin,hsmall]

end CountSieve

/-- A positive proportion of all primes up to n² occur among the subset sums. -/
theorem count_end (C : ℝ) : ∃ D n₀ : ℕ, 0 < D ∧ ∀ A : Finset ℕ, n₀ ≤ A.card →
    (∀ a ∈ A, 0 < a) →
    (∀ a ∈ A, Real.log (a:ℝ) ≤ C * (1 + Real.log (A.card:ℝ))) →
    (Nat.primesLE (A.card^2)).card < D * (support A).card := by
  obtain ⟨n₀, hn₀⟩ := CountSieve.threshold C
  refine ⟨16000000,n₀,by norm_num,?_⟩
  intro A hA _ hlog
  obtain ⟨hn,hlow⟩ := hn₀ A.card hA
  have hpos : 0 < A.card := by omega
  have hT := hlog _ (A.max'_mem (card_pos.mp hpos))
  have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*(A.card:ℝ) by positivity)
  have hsplit := CountSieve.theta_split A hpos
  have hpi := CountSieve.pi_sq _ hn
  have hl : 0 < log (A.card:ℝ) := log_pos (by exact_mod_cast (show 1 < A.card by omega))
  have hreal : ((Nat.primesLE (A.card^2)).card:ℝ) < 16000000 * (support A).card := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [hlow, hsplit, hT', hpi]
  exact_mod_cast hreal

end ESS
end
end

section
-- Closure.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section

variable {A J X Y : Finset ℕ} {h k y m N : ℕ} {L : List (Finset ℕ)} {B : ℝ}

theorem avg_bound (hs : Setup A J X Y L k m y) (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (hq : Quad B) (hb0 : 1 ≤ B)
    (hh : 2 ≤ h) (hk : k = 8*h^3) (hm : 2*(2*h^3+2)*h ≤ m)
    (hn : 2 ≤ A.card) (hnN : A.card ≤ N) (hN : ∀ v ∈ A, v ≤ N) (hy : y ≤ A.card^2) :
    avgHt A J X Y L ≤
      B * (1 + (h * log (h:ℝ) + 16 * log (A.card:ℝ) + 832/(h:ℝ) * log (N:ℝ))) :=
  (avg_le_fee hs hpos sm hq hb0 hh hk hm).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (fees hs hn hnN hN hy hh hk) _) (by linarith))

theorem big_pair_lower {J₁ J₂ : Finset ℕ} {R : List (Finset ℕ)}
    (hs : Setup A J₁ X Y L k m y) (hs' : Setup A J₂ X Y R k m y)
    (hj : Disjoint J₁ J₂) (hpos : ∀ v ∈ A, 0<v) (hm : 2 ≤ m)
    (hpr : primitive A) (hN : N ∈ A) :
    log (N:ℝ) ≤ 4 * (avgHt A J₁ X Y L + avgHt A J₂ X Y R) := by
  have hx : X.Nonempty := card_pos.mp (by rw [hs.cx]; omega)
  have hy : Y.Nonempty := card_pos.mp (by rw [hs.cy]; omega)
  have aux (a : ℕ) (ha : a ∈ X) (b : ℕ) :
      log (N:ℝ) ≤ 4 * (walk (draw A J₁ L a b) (ht a b) + walk (draw A J₂ R a b) (ht a b)) :=
    paired_lower (hpos _ (mem_sdiff.mp (hs.left ha)).1) hpos hpr
      (two_samples hs hs' hj hpos hm ha) hN
  have av := le_expect hx (fun a ha => le_expect hy (fun b _ => aux a ha b))
  simpa only [← mul_expect,expect_add_distrib,avgHt] using av

theorem absorb {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hh : 2 ≤ h) (hb : 1 ≤ B)
    (hbig : 14000 * B ≤ (h:ℝ))
    (he : x ≤ 8 * (B * (1 + (h * log (h:ℝ) + 16 * t + 832/(h:ℝ) * x)))) :
    x ≤ 16 * B * (17 + h * log (h:ℝ)) * (1+t) := by
  have hp : (0:ℝ) < h := by positivity
  have hb0 : 0 ≤ B := by linarith
  have hl : 0 ≤ (h:ℝ) * log (h:ℝ) := mul_nonneg hp.le (logNat_nn _)
  have he1 : 8 * B * (832 / (h:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have he2 := mul_le_mul_of_nonneg_right he1 hx
  have h' : x ≤ 16 * B * (1 + (h:ℝ)*log (h:ℝ) + 16*t) := by linarith
  refine h'.trans ?_
  rw [mul_assoc (16*B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [mul_nonneg hl ht]

theorem height_small (hpos : ∀ v ∈ A, 0 < v)
    (sm : Smooth A y) (hq : Quad B) (hb0 : 1 ≤ B) (hpr : primitive A)
    (hh : 2 ≤ h) (hbig : 14000 * B ≤ (h:ℝ)) (hk : k = 8*h^3)
    (hm : 2*(2*h^3+2)*h ≤ m) (hn : 2 ≤ A.card)
    (hsize : 2*(k*m)+2*m ≤ A.card) (hy : 2*y ≤ m^2) :
    ∀ a ∈ A, log (a:ℝ) ≤ 16 * B * (17 + h * log (h:ℝ)) * (1+log (A.card:ℝ)) := by
  obtain ⟨J₁,J₂,X,Y,L,R,hs,hs',hj⟩ := setup_exists hpos hsize hy
  have ha : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' ha
  have hmax : ∀ v ∈ A, v ≤ M := fun v hv => le_max' A v hv
  have hmn : A.card ≤ M := by
    have hsub : A ⊆ Icc 1 M := fun a ha => mem_Icc.mpr ⟨hpos a ha,hmax a ha⟩
    simpa using card_le_card hsub
  have hym : y ≤ A.card^2 := (show y ≤ m^2 by omega).trans
    (Nat.pow_le_pow_left (by omega) 2)
  have hm2 : 2 ≤ m := le_trans (by
    have ht : 0 < (2*h^3+2)*h := by positivity
    rw [mul_assoc]
    omega) hm
  have hlow := big_pair_lower hs hs' hj hpos hm2 hpr (max'_mem A ha)
  have h1 := avg_bound hs hpos sm hq hb0 hh hk hm hn hmn hmax hym
  have h2 := avg_bound hs' hpos sm hq hb0 hh hk hm hn hmn hmax hym
  intro a hmem
  refine (logNat_mono (hpos a hmem) (hmax a hmem)).trans ?_
  apply absorb (logNat_nn M) (logNat_nn _) hh hb0 hbig
  change log (M:ℝ) ≤ _ at hlow
  linarith only [hlow,h1,h2]

theorem sizes {n d D : ℕ} (hd : d = 2*k+2) (hD : 8*d^2 ≤ D) (hn : d ≤ n) :
    2*(k*(n/d))+2*(n/d) ≤ n ∧ 2*(n^2/D) ≤ (n/d)^2 := by
  have hd0 : 0 < d := by omega
  have hm : 1 ≤ n / d := Nat.le_div_iff_mul_le hd0 |>.mpr (by simpa using hn)
  have hlo := Nat.div_mul_le_self n d
  have hhi : n ≤ 2 * (n/d) * d := by
    have ht := Nat.div_add_mod n d
    have hr := Nat.mod_lt n hd0
    have h1 := Nat.mul_le_mul_right d hm
    rw [Nat.mul_comm d] at ht
    rw [mul_assoc]
    omega
  constructor
  · rw [show 2 * (k * (n / d)) + 2 * (n / d) = n / d * d by
      conv_rhs => arg 2; rw [hd]
      ring]
    exact hlo
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*d^2 by positivity)
    calc
      2 * (n^2 / D) * (4*d^2) = n^2 / D * (8*d^2) := by ring
      _ ≤ n^2 / D * D := Nat.mul_le_mul_left _ hD
      _ ≤ n^2 := Nat.div_mul_le_self _ _
      _ ≤ (2 * (n/d) * d)^2 := Nat.pow_le_pow_left hhi 2
      _ = (n/d)^2 * (4*d^2) := by ring

theorem target_of_quad (hquad : QuadBound) : Target := by
  obtain ⟨B,hB,hq⟩ := hquad
  obtain ⟨h,hh⟩ := exists_nat_gt (14000 * B)
  have hh2 : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  let k := 8*h^3
  let d := 2*k+2
  let D := 1000000+8*d^2
  let m₀ := 2*(2*h^3+2)*h
  obtain ⟨n₀,hend⟩ := sieve_end (16 * B * (17 + h * log (h:ℝ)))
  apply normalize (D:=D) (n₀:=n₀+2+d+m₀*d)
  intro A hn hp hpr
  by_contra hno
  have hd : 0 < d := by unfold d; omega
  have hD : 0 < D := by unfold D; omega
  have hm := (Nat.le_div_iff_mul_le hd).mpr (by omega : m₀*d ≤ A.card)
  have sm : Smooth A (A.card^2/D) := by
    intro u hu hu0 p hp' hpd
    rw [Nat.le_div_iff_mul_le hD, mul_comm]
    exact le_of_not_gt fun h => hno ⟨u,hu,hu0,p,hp',hpd,h⟩
  obtain ⟨hs,hy⟩ := sizes (k:=k) (d:=d) (D:=D) rfl (by unfold D; omega) (by omega : d ≤ A.card)
  have ht := height_small hp sm hq hB hpr hh2 hh.le (k:=k) rfl hm (by omega) hs hy
  obtain ⟨u,hu,hu0,p,hp',hpd,hl⟩ := hend A (by omega) hp ht
  exact hno ⟨u,hu,hu0,p,hp',hpd,hl.trans_le (Nat.mul_le_mul_right p (by unfold D; omega))⟩

end
end ESS
end

section
-- CountClosure.lean
open Finset Real
open scoped BigOperators
namespace ESS
noncomputable section
variable {A J X Y : Finset ℕ} {h k y m N : ℕ} {L : List (Finset ℕ)} {B : ℝ}

theorem support_height (hpos : ∀ v ∈ A, 0 < v)
    (sm : (support A).card ≤ y) (hq : Quad B) (hb0 : 1 ≤ B) (hpr : primitive A)
    (hh : 2 ≤ h) (hbig : 14000 * B ≤ (h:ℝ)) (hk : k = 8*h^3)
    (hm : 2*(2*h^3+2)*h ≤ m) (hn : 2 ≤ A.card)
    (hsize : 2*(k*m)+2*m ≤ A.card) (hy : 2*y ≤ m^2) :
    ∀ a ∈ A, log (a:ℝ) ≤ 48 * B * (17 + h * log (h:ℝ)) * (1+log (A.card:ℝ)) := by
  obtain ⟨J₁,J₂,X,Y,L,R,hs,hs',hj⟩ := setup_exists hpos hsize hy
  have ha : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' ha
  have hmax : ∀ v ∈ A, v ≤ M := fun v hv => le_max' A v hv
  have hmn : A.card ≤ M := by
    have hsub : A ⊆ Icc 1 M := fun a ha => mem_Icc.mpr ⟨hpos a ha,hmax a ha⟩
    simpa using card_le_card hsub
  have hym : y ≤ A.card^2 := (show y ≤ m^2 by omega).trans
    (Nat.pow_le_pow_left (by omega) 2)
  have hm2 : 2 ≤ m := le_trans (by
    have ht : 0 < (2*h^3+2)*h := by positivity
    rw [mul_assoc]
    omega) hm
  have hlow := big_pair_lower hs hs' hj hpos hm2 hpr (max'_mem A ha)
  have h1 := count_avg_bound hs hpos sm hq hb0 hh hk hm hn hmn hmax hym
  have h2 := count_avg_bound hs' hpos sm hq hb0 hh hk hm hn hmn hmax hym
  intro a hmem
  refine (logNat_mono (hpos a hmem) (hmax a hmem)).trans ?_
  have ht := logNat_nn A.card
  refine (absorb (t:=2*(1+log (A.card:ℝ))) (logNat_nn M) (by linarith) hh hb0 hbig ?_).trans ?_
  · change log (M:ℝ) ≤ _ at hlow
    linarith only [hlow,h1,h2]
  · have hB0 : 0 ≤ B := by linarith
    have he0 : 0 ≤ 17 + (h:ℝ)*log (h:ℝ) := by have := logNat_nn h; positivity
    rw [show (48:ℝ) = 16*3 by norm_num]
    have aux := mul_le_mul_of_nonneg_left
      (show 1+2*(1+log (A.card:ℝ)) ≤ 3*(1+log (A.card:ℝ)) by linarith)
      (by positivity : 0 ≤ 16*B*(17+(h:ℝ)*log (h:ℝ)))
    linarith only [aux]

theorem count_of_quad (hquad : QuadBound) : CountTarget := by
  obtain ⟨B,hB,hq⟩ := hquad
  obtain ⟨h,hh⟩ := exists_nat_gt (14000 * B)
  have hh2 : 2 ≤ h := by exact_mod_cast (show (2:ℝ) ≤ h by linarith)
  let k := 8*h^3
  let d := 2*k+2
  let m₀ := 2*(2*h^3+2)*h
  obtain ⟨D₀,n₀,_,hend⟩ := count_end (48 * B * (17 + h * log (h:ℝ)))
  let D := D₀+8*d^2
  apply count_normalize (D:=D) (n₀:=n₀+2+d+m₀*d)
  intro A hn hp hpr
  by_contra hno
  have hd : 0 < d := by unfold d; omega
  have hD : 0 < D := by unfold D; positivity
  have hm := (Nat.le_div_iff_mul_le hd).mpr (by omega : m₀*d ≤ A.card)
  have sm : (support A).card ≤ A.card^2/D := by
    rw [Nat.le_div_iff_mul_le hD, mul_comm]
    exact (le_of_not_gt hno).trans (primes_card _)
  obtain ⟨hs,hy⟩ := sizes (k:=k) (d:=d) (D:=D) rfl (by unfold D; omega) (by omega : d ≤ A.card)
  have ht := support_height hp sm hq hB hpr hh2 hh.le (k:=k) rfl hm (by omega) hs hy
  exact hno ((hend A (by omega) hp ht).trans_le (Nat.mul_le_mul_right _ (by unfold D; omega)))

end
end ESS
end

section
-- MHHeight.lean
open Finset Real
open scoped BigOperators
namespace ESS.Multi.MH
noncomputable section

variable {A I J X Y : Finset ℕ} {a : ℕ → ℕ} {i j p t x u v d k m y N h : ℕ}
  {L R : List (Finset ℕ)} {B : ℝ}

lemma height_bound (hpos : ∀ i ∈ A, 0 < a i) (hmu : mult A a d) (hd : 1 ≤ d)
    (hsup : (primes A a t).card ≤ y) (hq : Quad B) (hb : 1 ≤ B)
    (hpr : prim A a t) (hh : 2 ≤ h) (hbig : 14000*B ≤ (h:ℝ)) (hk : k = 8*h^3)
    (hm : 2*(2*h^3+2)*h ≤ m) (hn : 2 ≤ A.card)
    (hsize : 2*(k*m+1)+2*m ≤ A.card) (hy : 2*d*y ≤ m^2) :
    ∀ i ∈ A, log (a i:ℝ) ≤ 64 * B * (17 + h * log (h:ℝ)) * (1+log (A.card:ℝ)) := by
  obtain ⟨J₁,J₂,X,Y,g₁,g₂,L,R,hs,hs',hj⟩ := setup_exists hpos hmu hd hsize hy
  let V := insert t (A.image a)
  have hv : V.Nonempty := ⟨t,mem_insert_self _ _⟩
  let M := V.max' hv
  have hmax : ∀ i ∈ A, a i ≤ M := fun i hi =>
    le_max' V _ (mem_insert_of_mem (mem_image_of_mem a hi))
  have htM : t ≤ M := le_max' V t (mem_insert_self _ _)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hpM : 0 < M := (hpos _ hi).trans_le (hmax _ hi)
  have hym : y ≤ A.card^2 := (Nat.le_mul_of_pos_left y (show 0 < 2*d by omega)).trans
    (hy.trans (Nat.pow_le_pow_left (by omega) 2))
  have hm2 : 2 ≤ m := le_trans (by
    have ht : 0 < (2*h^3+2)*h := by positivity
    rw [mul_assoc]
    omega) hm
  have hlow := avg_lower hs hs' hj hpos hm2 hpr (max'_mem V hv) hpM
  have h1 := avg_bound hs hpos hsup hq hb hh hk hm hn hpM htM hmax hym
  have h2 := avg_bound hs' hpos hsup hq hb hh hk hm hn hpM htM hmax hym
  have ht := logNat_nn A.card
  have hM := logNat_nn M
  have he : log (M:ℝ) + log (A.card:ℝ) ≤
      8 * (B * (1 + (h * log (h:ℝ) + 16 * (3*(1+log (A.card:ℝ))) +
        832/(h:ℝ) * (log (M:ℝ)+log (A.card:ℝ))))) := by
    change log (M:ℝ) ≤ _ at hlow
    have hprod := mul_le_mul_of_nonneg_right hb ht
    linarith only [hlow,h1,h2,hprod,hb,ht]
  have hfinal := absorb (add_nonneg hM ht) (by linarith) hh hb hbig he
  intro j hj'
  refine (logNat_mono (hpos j hj') (hmax _ hj')).trans ?_
  have hB0 : 0 ≤ B := by linarith
  have e0 : 0 ≤ 17 + (h:ℝ)*log (h:ℝ) := by have := logNat_nn h; positivity
  linarith only [hfinal,ht,mul_nonneg (mul_nonneg hB0 e0) ht]

lemma total_range (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    n ≤ total n d ∧ total n d * d ≤ 2*n^2 := by
  constructor
  · calc
      n = ∑ _i ∈ range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.le_add_left 1 (i / d)
  · unfold total
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ range n, 2*n := by
        apply sum_le_sum
        intro i hi
        rw [add_mul,one_mul]
        have hi' := mem_range.mp hi
        have := Nat.div_mul_le_self i d
        omega
      _ = _ := by simp; ring

lemma pi_bound {T : ℕ} (ht : 2 ≤ T) :
    ((Nat.primesLE T).card:ℝ)*log (T:ℝ) ≤ 8*(T:ℝ) := by
  have ht' : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have hpi := Chebyshev.pi_le_log4_mul_div ht'
  rw [Nat.floor_natCast] at hpi
  have hlog : 0 < log (Real.sqrt (T:ℝ)) := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    exact half_pos (log_pos ht')
  have h1 := (le_div_iff₀ hlog).mp (sub_le_iff_le_add.mpr hpi)
  have hlog4 : log (4:ℝ) ≤ 3 := by linarith [log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num)]
  have h2 := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg (α:=ℝ) T)
  have h3 := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < Real.sqrt (T:ℝ) by positivity)) (Real.sqrt_nonneg (T:ℝ))
  rw [Real.log_sqrt (Nat.cast_nonneg T)] at h1 h3
  rw [Nat.primesLE_card_eq_primeCounting]
  linarith only [h1,h2,h3,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) T),Real.sqrt_nonneg (T:ℝ)]

lemma sparse (D : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (Nat.primesLE n).card * D ≤ n := by
  obtain ⟨r,hr⟩ := exists_nat_gt (Real.exp (8*D))
  refine ⟨r+2,?_⟩
  intro n hn
  have hnp : 0 < n := by omega
  have hlog : 8*(D:ℝ) ≤ log (n:ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact hr.le.trans (Nat.cast_le.mpr (by omega))
  have hpi := pi_bound (T:=n) (by omega)
  have hm := mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ ((Nat.primesLE n).card:ℝ))
  exact_mod_cast (show ((Nat.primesLE n).card:ℝ)*D ≤ n by linarith only [hpi,hm])

lemma choose_sizes {n b : ℕ} (hb : b = 2*k+4) (hn : b ≤ n)
    (hy : y * (16*b^2) ≤ total n d) (hd : 1 ≤ d) (hdn : d ≤ n) :
    2*(k*(n/b)+1)+2*(n/b) ≤ n ∧ 2*d*y ≤ (n/b)^2 := by
  have hb0 : 0 < b := by omega
  have hm : 1 ≤ n/b := (Nat.le_div_iff_mul_le hb0).mpr (by simpa using hn)
  have hlo := Nat.div_mul_le_self n b
  have hhi : n ≤ 2*(n/b)*b := by
    have ht := Nat.div_add_mod n b
    have hr := Nat.mod_lt n hb0
    have h1 := Nat.mul_le_mul_right b hm
    rw [Nat.mul_comm b] at ht
    rw [mul_assoc]
    omega
  constructor
  · have he : (n/b)*b = 2*(k*(n/b)) + 4*(n/b) := by
      conv_lhs => arg 2; rw [hb]
      ring
    omega
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*b^2 by positivity)
    calc
      2*d*y*(8*b^2) = (y*(16*b^2))*d := by ring
      _ ≤ total n d*d := Nat.mul_le_mul_right d hy
      _ ≤ 2*n^2 := (total_range n d hd hdn).2
      _ ≤ 2*(2*(n/b)*b)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hhi 2)
      _ = (n/b)^2*(8*b^2) := by ring

end
end ESS.Multi.MH

namespace ESS.Multi

theorem height (h : ESS.QuadBound) : ESS.Multi.Height := by
  obtain ⟨B,hB,hq⟩ := h
  obtain ⟨r,hr⟩ := exists_nat_gt (14000 * B)
  have hr2 : 2 ≤ r := by exact_mod_cast (show (2:ℝ) ≤ r by linarith)
  let k := 8*r^3
  let b := 2*k+4
  let m₀ := 2*(2*r^3+2)*r
  have hb : 0 < b := by unfold b; omega
  obtain ⟨n₀,hn₀⟩ := MH.sparse (16*b^2)
  refine ⟨64 * B * (17 + r * log (r:ℝ)),?_,n₀+2+b+m₀*b,?_⟩
  · have := logNat_nn r
    positivity
  intro A a t d hn hd hdn hpos hmu hpr hsup
  have hm := (Nat.le_div_iff_mul_le hb).mpr (by omega : m₀*b ≤ A.card)
  have ht := (MH.total_range A.card d hd hdn).1
  have hy := hn₀ (total A.card d) (by omega)
  obtain ⟨hs,hy'⟩ := MH.choose_sizes (k:=k) (b:=b) rfl (by omega : b ≤ A.card) hy hd hdn
  exact MH.height_bound hpos hmu hd hsup hq hB hpr hr2 hr.le (k:=k) rfl hm (by omega) hs hy'

end ESS.Multi
end

section
-- SharpSieveInput.lean
open Finset
namespace ESS

/-- The nonempty-subset conclusion of Balandraud's addition theorem,
in the form of Theorem 4 with α = 1. -/
def BalandraudAddition : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : Finset (ZMod p), (∀ b ∈ B, -b ∉ B) →
    min p (B.card * (B.card + 1) / 2) ≤
      ((B.powerset.filter (·.Nonempty)).image (fun S => ∑ x ∈ S, x)).card

namespace SharpSieve

lemma zero_free_image (A : Finset ℕ) (p : ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (h : ∀ u ∈ A.subsetSum, u ≠ 0 → ¬p ∣ u) :
    ∀ S ⊆ A.image (fun a : ℕ => (a : ZMod p)), S.Nonempty → (∑ s ∈ S, s) ≠ 0 := by
  let X := A.image (fun a : ℕ => (a : ZMod p))
  have rep : ∀ x : ZMod p, ∃ n : ℕ, x ∈ X → n ∈ A ∧ (n : ZMod p) = x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨a,ha,ha'⟩ := mem_image.mp hx
      exact ⟨a,fun _ => ⟨ha,ha'⟩⟩
    · exact ⟨0,fun hb => False.elim (hx hb)⟩
  let f := fun x => (rep x).choose
  have hf : ∀ x ∈ X, f x ∈ A ∧ (f x : ZMod p) = x := fun x => (rep x).choose_spec
  intro S hS hne heq
  let T := S.image f
  have ht : T ⊆ A := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (hf x (hS hx)).1
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy hxy
    rw [← (hf x (hS hx)).2, ← (hf y (hS hy)).2, hxy]
  have hc : ((∑ t ∈ T, t : ℕ) : ZMod p) = 0 := by
    unfold T
    rw [sum_image hi, Nat.cast_sum]
    refine Eq.trans (sum_congr rfl ?_) heq
    intro x hx
    exact (hf x (hS hx)).2
  have htpos : 0 < ∑ t ∈ T, t := by
    obtain ⟨x,hx⟩ := hne
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨f x, mem_image_of_mem f hx, hpos _ (hf x (hS hx)).1⟩
  exact h _ (mem_subsetSum_iff.mpr ⟨T,ht,rfl⟩) htpos.ne'
    ((ZMod.natCast_eq_zero_iff _ _).mp hc)

lemma sharp_zero_free (hB : BalandraudAddition) (p : ℕ) (hp : p.Prime)
    (B : Finset (ZMod p)) (h : ∀ S ⊆ B, S.Nonempty → (∑ s ∈ S, s) ≠ 0) :
    tri B.card < p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hz : (0 : ZMod p) ∉ B := by
    intro h0
    exact h {0} (singleton_subset_iff.mpr h0) (singleton_nonempty 0) (by simp)
  by_cases hp2 : p = 2
  · have hc := card_lt_univ_of_notMem hz
    rw [ZMod.card] at hc
    have he : B.card = 0 ∨ B.card = 1 := by omega
    unfold tri
    rcases he with he | he <;> rw [he] <;> omega
  have hn : ∀ b ∈ B, -b ∉ B := by
    intro b hb hneg
    have hne : b ≠ -b := by
      intro he
      let _ : Fact p.Prime := ⟨hp⟩
      have h2 : (2 : ZMod p) ≠ 0 := by
        have hnp : ¬p ∣ 2 := by
          intro hd
          have := Nat.le_of_dvd (show 0 < (2:ℕ) by omega) hd
          have := hp.two_le
          omega
        simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnp
      have hbb : (2 : ZMod p) * b = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr he
      have hbe := (mul_eq_zero.mp hbb).resolve_left h2
      exact hz (hbe ▸ hb)
    apply h {b,-b} (insert_subset hb (singleton_subset_iff.mpr hneg)) (insert_nonempty ..)
    rw [sum_insert (by simpa using hne), sum_singleton, add_neg_cancel]
  have hns : (0 : ZMod p) ∉
      ((B.powerset.filter (·.Nonempty)).image (fun S => ∑ x ∈ S, x)) := by
    intro h0
    obtain ⟨S,hS,hs⟩ := mem_image.mp h0
    obtain ⟨hsb,hne⟩ := mem_filter.mp hS
    exact h S (mem_powerset.mp hsb) hne hs
  have hc := card_lt_univ_of_notMem hns
  rw [ZMod.card] at hc
  have hmin := lt_of_le_of_lt (hB p hp B hn) hc
  unfold tri
  omega

end SharpSieve

theorem balandraud_of_addition (hB : BalandraudAddition) : Balandraud := by
  intro A p hp hpos h
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let B := A.image (fun a : ℕ => (a : ZMod p))
  have he : A.image (fun a => a % p) = B.image ZMod.val := by
    unfold B
    rw [image_image]
    simp only [Function.comp_def, ZMod.val_natCast]
  rw [he, card_image_of_injective _ (ZMod.val_injective p)]
  exact SharpSieve.sharp_zero_free hB p hp B (SharpSieve.zero_free_image A p hpos h)

end ESS
end

section
-- BalProof.lean
/-
Adapted from tunaovul/balandraud-addition-palomar, commit
684851b893f410154f48696428acfe9ec54c9fa5, Apache License 2.0.
See ../加法/源文件/LICENSE and the original Statement.lean and Proof.lean there.
For this project, the two files are combined, module wrappers removed and
imports narrowed. Balandraud.Addition is the original namespace.
-/













set_option autoImplicit false
set_option relaxedAutoImplicit false




/-!
# Balandraud's addition theorem in `ZMod p`

Let `p` be a prime and `A ⊆ ZMod p` a set with `A ∩ (-A) = ∅`: no `a ∈ A` has `-a ∈ A`, so in
particular `0 ∉ A`. Then:
1. the sums of the nonempty subsets of `A` take at least `min(p, |A|(|A|+1)/2)` values
   (`statement_nonempty`, about `nsums A`);
2. the sums of all subsets of `A`, the empty sum `0` included, take at least
   `min(p, 1 + |A|(|A|+1)/2)` values (`statement`, about `sums A`).

The second form is stronger when `0` is the sum of a nonempty subset of `A`.

Since `|A|(|A|+1)` is even, `/ 2` is exact. For `p = 2` the condition forces `A = ∅` (every
element of `ZMod 2` is its own negative), and both bounds are trivial. The bounds are sharp: for
odd `p` and `d(d+1)/2 < p`, the set `A = {1, …, d}` satisfies the condition, its nonempty subset
sums are `1, …, d(d+1)/2`, and equality holds in both forms.

Selfridge's conjecture, `Balandraud.statement` (formalized in a separate entry), is a corollary.

## References

* É. Balandraud, *An addition theorem and maximal zero-sum free sets in ℤ/pℤ*,
  Israel J. Math. 188 (2012), 405–429, main theorem; erratum, Israel J. Math. 192 (2012),
  1009–1010.
* É. Balandraud, *Addition theorems in 𝔽_p via the polynomial method*, arXiv:1702.06419,
  Theorem 2 (the sums of the subsets with at least `α` elements, for every `α`).
-/


open Finset

namespace Balandraud.Addition

/-- `Σ*(A)`: the sums of the nonempty subsets of `A`. -/
def nsums {p : ℕ} (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A.powerset.filter (·.Nonempty)).image (fun S => ∑ x ∈ S, x)

/-- `Σ(A)`: the sums of all subsets of `A`, the empty sum `0` included. -/
def sums {p : ℕ} (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.powerset.image (fun S => ∑ x ∈ S, x)

/-- Balandraud's addition theorem for the sums of the nonempty subsets. -/
def statement_nonempty : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (A.card * (A.card + 1) / 2) ≤ (nsums A).card

/-- Balandraud's addition theorem for the sums of all subsets, the empty sum included. -/
def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (1 + A.card * (A.card + 1) / 2) ≤ (sums A).card

end Balandraud.Addition



/-!
# Balandraud's addition theorem

For a prime `p`, a set `A ⊆ ZMod p` with `A ∩ (-A) = ∅` and every `α ≤ |A|`, the sums of the
subsets of `A` with at least `α` elements take at least `min(p, |A|(|A|+1)/2 - α(α+1)/2 + 1)`
values (`card_sumsGE`; arXiv:1702.06419, Theorem 2). The case `α = 1` is `addition_nonempty`
(`statement_nonempty`) and the case `α = 0` is `addition` (`statement`); these two cases are the
main theorem of Balandraud's 2012 paper.

The proof follows the 2017 paper: the Combinatorial Nullstellensatz (Mathlib) on a grid built
from `A`, and a reverse Nullstellensatz on a model grid of integers for the key coefficient. No
coefficient is computed. With `d = |A|`, `L = ∑ X_i` and `V` a product of linear forms
`X_j ± X_i`:

* `RevCN`: a reverse Nullstellensatz (a polynomial of degree `≤ ∑ k_i` that vanishes at all
  but one point of a grid with sides `k_i + 1` has a nonzero `k`-coefficient) and the "same
  leading form" lemmas;
* `Grid`: bookkeeping, `deg V`, and decoding of grid points where `V ≠ 0`;
* `ClaimU`: on the integer model grid, the sum of the positive coordinates is at most `n`, with
  equality at exactly one point;
* `Model`: hence the key coefficient of `L^n · V` is nonzero mod `p`, for every `n < p`;
* `Main`: if the sums of the subsets of `A` with at least `α` elements took at most `n` values,
  then `(∏_c (L - c)) · L^(n - |C|) · V`, over the set `C` of values `∑ a/2 - t`, would vanish on
  a grid of points `±a/2`, `a ∈ A`, on which the Nullstellensatz forbids it. `card_sumsGE` takes
  `n = |A|(|A|+1)/2 - α(α+1)/2` when this is `< p`, and otherwise `n = p - 1` with a larger `α`.

The file has six parts (`Defs`, `RevCN`, `ClaimU`, `Grid`, `Model`, `Main`). The parts `Defs`,
`RevCN`, `ClaimU` and `Grid` generalize those of the proof of Selfridge's conjecture
(`Balandraud/Proof.lean` in the companion entry) to every `α ≥ 0` (there `α ≥ 1`), and `Model`
and `Main` allow any number `n < p` of linear factors `L - c` (there `n = p - 1`). The theorems `addition_nonempty` and `addition` at the end derive the two
statements.
-/


/- ## Part `Defs`: shared definitions and interface statements

The grid, the polynomials `L` and `V`, the `Prop`-valued statements through which the other
parts depend on one another, and the sets `sumsGE α A`. Positions are `i : Fin d`, 0-based.
Parameters `d α δ n : ℕ` satisfy `α < d`, `δ ≤ α` and `2n + α(α+1) + 2δ = d(d+1)` (`Params`);
`α = 0` is allowed. `n` is the number of linear factors `L - c` of the auxiliary polynomial:
`n = p - 1` when `|A|(|A|+1)/2 - α(α+1)/2 ≥ p`, and `n = |A|(|A|+1)/2 - α(α+1)/2` (with `δ = 0`)
otherwise. -/

namespace Balandraud.Addition

open Finset MvPolynomial

noncomputable section

/-- Parameter conditions, stated without ℕ-subtraction. -/
structure Params (d α δ n : ℕ) : Prop where
  lt : α < d
  le : δ ≤ α
  eq : 2 * n + α * (α + 1) + 2 * δ = d * (d + 1)

/-- The triangular number `d(d+1)/2`. -/
def tri (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Lower bound `ℓ` at 0-based position `i < α`: `α + 1 - i` if `i < δ`, else `α - i`. -/
def ell (α δ i : ℕ) : ℕ := if i < δ then α + 1 - i else α - i

/-- Signed index set at 0-based position `i`: `[-d, -ℓ_i]` for `i < α`,
`[-d, -1] ∪ [1, i + 1]` for `i ≥ α`. -/
def I (d α δ i : ℕ) : Finset ℤ :=
  if i < α then Finset.Icc (-(d : ℤ)) (-(ell α δ i : ℤ))
  else Finset.Icc (-(d : ℤ)) (-1) ∪ Finset.Icc 1 ((i : ℤ) + 1)

/-- Exponent at position `i`: `|I_i| - 1`. -/
def kk (d α δ i : ℕ) : ℕ := if i < α then d - ell α δ i else d + i

/-- The exponent vector as a finitely supported function. -/
def kvec (d α δ : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => kk d α δ i

/-- Number of linear factors of `V`. -/
def EE (d α : ℕ) : ℕ := ∑ j : Fin d, if α ≤ j.val then 2 * j.val else j.val

/-- The extremal model point. -/
def ustar (α δ i : ℕ) : ℤ :=
  if i < α then -(ell α δ i : ℤ) else if i = α then (α : ℤ) + 1 - δ else (i : ℤ) + 1

/-- Sum of the positive entries. -/
def posSum {d : ℕ} (u : Fin d → ℤ) : ℤ := ∑ i, max (u i) 0

/-- `emb : ℤ → F` is good: odd, and injective on `[-d, d] ∖ {0}`. -/
structure Good (d : ℕ) {F : Type*} [AddGroup F] (emb : ℤ → F) : Prop where
  odd : ∀ u, emb (-u) = -emb u
  inj : ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → |u| ≤ d → |v| ≤ d → emb u = emb v → u = v

section Poly

variable (d α : ℕ) (F : Type*) [CommRing F]

/-- `L = X_0 + ⋯ + X_{d-1}`. -/
def Lsum : MvPolynomial (Fin d) F := ∑ i, X i

/-- `V = ∏_{i<j} (X_j - X_i) · ∏_{i<j, α ≤ j} (X_j + X_i)` (0-based `j`). -/
def V : MvPolynomial (Fin d) F :=
  ∏ j : Fin d, ∏ i ∈ Finset.univ.filter (· < j),
    ((X j - X i) * (if α ≤ j.val then X j + X i else 1))

end Poly

/- ### Trivial facts about the definitions -/

lemma ell_pos {α δ i : ℕ} (hi : i < α) : 1 ≤ ell α δ i := by
  unfold ell; split_ifs <;> omega

lemma ell_le {α δ i : ℕ} : ell α δ i ≤ α + 1 := by
  unfold ell; split_ifs <;> omega

lemma mem_I {d α δ i : ℕ} {u : ℤ} :
    u ∈ I d α δ i ↔
      -(d : ℤ) ≤ u ∧ if i < α then u ≤ -(ell α δ i : ℤ) else (u ≠ 0 ∧ u ≤ (i : ℤ) + 1) := by
  unfold I
  split_ifs with h
  · simp [Finset.mem_Icc]
  · simp only [Finset.mem_union, Finset.mem_Icc]
    omega

lemma kvec_apply (d α δ : ℕ) (i : Fin d) : kvec d α δ i = kk d α δ i := rfl

lemma kvec_degree (d α δ : ℕ) : Finsupp.degree (kvec d α δ) = ∑ i : Fin d, kk d α δ i := by
  rw [Finsupp.degree_eq_sum]
  rfl

/-- Elements of the index sets are nonzero and of absolute value at most `d`. -/
lemma natAbs_mem_Icc {d α δ : ℕ} {i : Fin d} {u : ℤ} (hu : u ∈ I d α δ i) :
    u.natAbs ∈ Finset.Icc 1 d := by
  rw [mem_I] at hu
  have hi := i.isLt
  rw [Finset.mem_Icc]
  split_ifs at hu with h
  · have := ell_pos (α := α) (δ := δ) h
    omega
  · omega

/-- If `i ↦ |u i|` is injective on a point of the index grid, then `i ↦ (u i).natAbs` is a
bijection from the positions onto `{1, …, d}`: sums over positions reindex to sums over values. -/
lemma sum_natAbs_eq {M : Type*} [AddCommMonoid M] {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|))
    (f : ℕ → M) : ∑ i, f (u i).natAbs = ∑ v ∈ Finset.Icc 1 d, f v := by
  have hinj' : Function.Injective (fun i => (u i).natAbs) := by
    intro i j h
    apply hinj
    simp only at h ⊢
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h]
  have himg : Finset.univ.image (fun i => (u i).natAbs) = Finset.Icc 1 d := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact natAbs_mem_Icc (hu i)
    · rw [Finset.card_image_of_injective _ hinj']
      simp
  rw [← himg, Finset.sum_image (fun i _ j _ h => hinj' h)]

/- ### Interface statements -/

/-- **Reverse Nullstellensatz** on `Fin d`, over `ZMod p`. -/
def RevCNStmt (p d : ℕ) : Prop :=
  ∀ (B : Fin d → Finset (ZMod p)) (k : Fin d → ℕ) (Q : MvPolynomial (Fin d) (ZMod p))
    (b : Fin d → ZMod p),
    (∀ i, (B i).card = k i + 1) → Q.totalDegree ≤ ∑ i, k i → (∀ i, b i ∈ B i) →
    eval b Q ≠ 0 → (∀ x : Fin d → ZMod p, (∀ i, x i ∈ B i) → x ≠ b → eval x Q = 0) →
    Q.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0

/-- **Same leading form**: degree bound and coefficient identity. -/
def LeadFormStmt (p d : ℕ) : Prop :=
  ∀ (c : ZMod p) (N : ℕ) (W : MvPolynomial (Fin d) (ZMod p)) (k : Fin d →₀ ℕ), 1 ≤ N →
    (((Lsum d (ZMod p) - C c) ^ N - 1) * W).totalDegree ≤ N + W.totalDegree ∧
    (W.totalDegree + N ≤ k.degree →
      (((Lsum d (ZMod p) - C c) ^ N - 1) * W).coeff k = (Lsum d (ZMod p) ^ N * W).coeff k)

/-- **Claim U**: pure `ℤ` combinatorics, plus admissibility of `u*`. -/
def ClaimUStmt (d α δ n : ℕ) : Prop :=
  (∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) → Function.Injective (fun i => |u i|) →
    posSum u ≤ n ∧ (posSum u = n → u = fun i : Fin d => ustar α δ i) ∧
    ∑ i, u i + (tri d : ℤ) = 2 * posSum u) ∧
  (∀ i : Fin d, ustar α δ i ∈ I d α δ i) ∧
  Function.Injective (fun i : Fin d => |ustar α δ i|) ∧
  posSum (fun i : Fin d => ustar α δ i) = n

/-- **Bookkeeping**: `∑ k_i = n + E` and `deg V ≤ E`. -/
def BookStmt (p d α δ n : ℕ) : Prop :=
  ∑ i : Fin d, kk d α δ i = n + EE d α ∧ (V d α (ZMod p)).totalDegree ≤ EE d α

/-- **Decoding** for a good embedding into `ZMod p`: grid cardinalities, decoding of grid
points where `V ≠ 0`, and the converse. -/
def DecodeStmt (p d α δ : ℕ) : Prop :=
  ∀ emb : ℤ → ZMod p, Good d emb →
    (∀ i : Fin d, ((I d α δ i).image emb).card = kk d α δ i + 1) ∧
    (∀ x : Fin d → ZMod p, (∀ i : Fin d, x i ∈ (I d α δ i).image emb) →
      eval x (V d α (ZMod p)) ≠ 0 →
      ∃ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) ∧ (∀ i, x i = emb (u i)) ∧
        Function.Injective (fun i => |u i|)) ∧
    (∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) → Function.Injective (fun i => |u i|) →
      eval (fun i => emb (u i)) (V d α (ZMod p)) ≠ 0)

/-- **Key coefficient**: `coeff_k (L^n · V) ≠ 0`, for a general number `n` of linear factors. -/
def KeyCoeffStmt (p d α δ n : ℕ) : Prop :=
  (Lsum d (ZMod p) ^ n * V d α (ZMod p)).coeff (kvec d α δ) ≠ 0

/-- `Σ_α(A)`: the sums of the subsets of `A` with at least `α` elements. -/
def sumsGE {p : ℕ} (α : ℕ) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A.powerset.filter (fun S => α ≤ S.card)).image (fun S => ∑ x ∈ S, x)

end

end Balandraud.Addition

/- ## Part `RevCN`: reverse Nullstellensatz and same leading form

* The grid polynomial `gridPoly B b = ∏ i, ∏ c ∈ B i \ {b i}, (X i - C c)`: its top coefficient,
  its degree and its values on the grid.
* `revCN`: the reverse Combinatorial Nullstellensatz, from Mathlib's
  `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`.
* `leadForm`: `((L - c)^N - 1) * W` and `L^N * W` have the same coefficients in degree
  `≥ N + deg W`; `leadProd` is the same for `(∏ j ∈ s, (L - c j)) * W` and `L^|s| * W`.

The helper lemmas are stated over an arbitrary commutative ring / field and index type. -/

namespace Balandraud.Addition

open Finset MvPolynomial

/- ### Bridges between `totalDegree`, `Finsupp.sum` and `Finsupp.degree` -/

section Bridge

variable {σ : Type*} {R : Type*} [CommRing R]

/-- A coefficient above the total degree vanishes (`Finsupp.degree` form). -/
lemma coeff_eq_zero_of_totalDegree_lt_degree {f : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : f.totalDegree < m.degree) : f.coeff m = 0 :=
  coeff_eq_zero_of_totalDegree_lt h

/-- A nonzero coefficient bounds the total degree from below (`Finsupp.degree` form). -/
lemma degree_le_totalDegree_of_coeff_ne_zero {f : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : f.coeff m ≠ 0) : m.degree ≤ f.totalDegree :=
  le_totalDegree (mem_support_iff.2 h)

end Bridge

/- ### Products of linear factors `X (v j) - C (c j)` -/

section LinearFactors

variable {σ : Type*} {R : Type*} [CommRing R] [Nontrivial R]

lemma totalDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (v : ι → σ) (c : ι → R) :
    (∏ j ∈ s, (X (v j) - C (c j))).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s, (X (v j) - C (c j) : MvPolynomial σ R).totalDegree
      ≤ ∑ _j ∈ s, 1 :=
        Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
    _ = s.card := by simp

lemma coeff_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → σ) (c : ι → R) :
    (∏ j ∈ s, (X (v j) - C (c j))).coeff (∑ j ∈ s, Finsupp.single (v j) (1 : ℕ)) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdeg : Finsupp.degree (Finsupp.single (v a) (1 : ℕ) + ∑ j ∈ s, Finsupp.single (v j) 1)
        = 1 + s.card := by
      simp [map_add, map_sum, Finsupp.degree_single]
    rw [Finset.sum_insert ha, Finset.prod_insert ha, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
      ih, coeff_eq_zero_of_totalDegree_lt_degree, mul_zero, sub_zero]
    refine (totalDegree_prod_X_sub_C_le s v c).trans_lt ?_
    rw [hdeg]
    omega

end LinearFactors

/- ### The grid polynomial -/

section Grid

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F] [DecidableEq F]

/-- `∏ i, ∏ c ∈ B i \ {b i}, (X i - C c)`, written as one product over a sigma finset. -/
noncomputable def gridPoly (B : σ → Finset F) (b : σ → F) : MvPolynomial σ F :=
  ∏ x ∈ (Finset.univ : Finset σ).sigma (fun i => (B i).erase (b i)), (X x.1 - C x.2)

lemma gridPoly_coeff [DecidableEq σ] (B : σ → Finset F) (b : σ → F) (k : σ → ℕ)
    (hB : ∀ i, (B i).card = k i + 1) (hb : ∀ i, b i ∈ B i) :
    (gridPoly B b).coeff (Finsupp.equivFunOnFinite.symm k) = 1 := by
  have hexp : (∑ x ∈ (Finset.univ : Finset σ).sigma (fun i => (B i).erase (b i)),
      Finsupp.single x.1 (1 : ℕ)) = Finsupp.equivFunOnFinite.symm k := by
    ext j
    rw [Finsupp.finsetSum_apply, Finset.sum_sigma, Finset.sum_eq_single j]
    · show ∑ _c ∈ (B j).erase (b j), (Finsupp.single j (1 : ℕ)) j = k j
      rw [Finset.sum_const, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (hb j), hB j, Nat.add_sub_cancel]
    · intro i _ hij
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [← hexp]
  exact coeff_prod_X_sub_C (ι := Σ _ : σ, F) _ (fun x => x.1) (fun x => x.2)

lemma gridPoly_totalDegree (B : σ → Finset F) (b : σ → F) (k : σ → ℕ)
    (hB : ∀ i, (B i).card = k i + 1) (hb : ∀ i, b i ∈ B i) :
    (gridPoly B b).totalDegree ≤ ∑ i, k i := by
  refine (totalDegree_prod_X_sub_C_le (ι := Σ _ : σ, F) _ (fun x => x.1) (fun x => x.2)).trans_eq ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_erase_of_mem (hb i), hB i, Nat.add_sub_cancel]

lemma gridPoly_eval_self (B : σ → Finset F) (b : σ → F) : eval b (gridPoly B b) ≠ 0 := by
  rw [gridPoly, _root_.map_prod]
  refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
  rw [Finset.mem_sigma, Finset.mem_erase] at hx
  simpa [sub_eq_zero] using hx.2.1.symm

lemma gridPoly_eval_of_ne (B : σ → Finset F) (b : σ → F) {x : σ → F} (hx : ∀ i, x i ∈ B i)
    (hne : x ≠ b) : eval x (gridPoly B b) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [gridPoly, _root_.map_prod]
  refine Finset.prod_eq_zero (i := (⟨i, x i⟩ : Σ _ : σ, F)) ?_ ?_
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨hi, hx i⟩⟩
  · simp

/-- **Reverse Combinatorial Nullstellensatz** over any field and finite index type. -/
theorem revCN_field [DecidableEq σ] (B : σ → Finset F) (k : σ → ℕ) (Q : MvPolynomial σ F) (b : σ → F)
    (hB : ∀ i, (B i).card = k i + 1) (hQ : Q.totalDegree ≤ ∑ i, k i) (hb : ∀ i, b i ∈ B i)
    (hQb : eval b Q ≠ 0) (hvan : ∀ x : σ → F, (∀ i, x i ∈ B i) → x ≠ b → eval x Q = 0) :
    Q.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0 := by
  intro hcoeff
  have hkdeg : (Finsupp.equivFunOnFinite.symm k).degree = ∑ i, k i := by
    rw [Finsupp.degree_eq_sum]
    rfl
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial σ F,
      R = C (eval b (gridPoly B b)) * Q - C (eval b Q) * gridPoly B b := ⟨_, rfl⟩
  have hRcoeff : R.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0 := by
    rw [hR, coeff_sub, coeff_C_mul, coeff_C_mul, hcoeff, gridPoly_coeff B b k hB hb, mul_zero,
      zero_sub, mul_one]
    exact neg_ne_zero.2 hQb
  have hRdeg : R.totalDegree = (Finsupp.equivFunOnFinite.symm k).degree := by
    apply le_antisymm
    · rw [hkdeg, hR]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact hQ
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact gridPoly_totalDegree B b k hB hb
    · exact degree_le_totalDegree_of_coeff_ne_zero hRcoeff
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero R
    (Finsupp.equivFunOnFinite.symm k) hRcoeff hRdeg B (fun i => by
      show k i < _
      rw [hB i]
      exact Nat.lt_succ_self _)
  apply hne
  by_cases hsb : s = b
  · rw [hsb, hR]
    simp only [map_sub, map_mul, eval_C]
    ring
  · rw [hR]
    simp only [map_sub, map_mul, eval_C, hvan s hs hsb, gridPoly_eval_of_ne B b hs hsb, mul_zero,
      sub_zero]

end Grid

/- ### Same leading form -/

section LeadForm

variable {σ : Type*} {R : Type*} [CommRing R]

/-- `(L - c)^(N+1) - L^(N+1)` has total degree at most `N` when `L` has total degree at most `1`. -/
lemma totalDegree_sub_C_pow_sub_pow_le {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : R)
    (N : ℕ) : ((L - C c) ^ (N + 1) - L ^ (N + 1)).totalDegree ≤ N := by
  induction N with
  | zero =>
    rw [show (L - C c) ^ (0 + 1) - L ^ (0 + 1) = C (-c) by rw [map_neg]; ring, totalDegree_C]
  | succ N ih =>
    have h : (L - C c) ^ (N + 1 + 1) - L ^ (N + 1 + 1) =
        (L - C c) * ((L - C c) ^ (N + 1) - L ^ (N + 1)) - C c * L ^ (N + 1) := by ring
    rw [h]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_sub_C_le L c
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_pow _ _).trans ?_
      calc (N + 1) * L.totalDegree ≤ (N + 1) * 1 := Nat.mul_le_mul_left _ hL
        _ = N + 1 := mul_one _

/-- **Same leading form** for any polynomial `L` of total degree at most `1`. -/
theorem leadForm_aux {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : R) (N : ℕ)
    (W : MvPolynomial σ R) (k : σ →₀ ℕ) (hN : 1 ≤ N) :
    (((L - C c) ^ N - 1) * W).totalDegree ≤ N + W.totalDegree ∧
    (W.totalDegree + N ≤ k.degree →
      (((L - C c) ^ N - 1) * W).coeff k = (L ^ N * W).coeff k) := by
  constructor
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_sub_C_le L c
    calc N * (L - C c).totalDegree ≤ N * 1 := Nat.mul_le_mul_left _ (this.trans hL)
      _ = N := mul_one _
  · intro hk
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hD := totalDegree_sub_C_pow_sub_pow_le hL c M
    have hdiff : ((L - C c) ^ (M + 1) - 1) * W - L ^ (M + 1) * W =
        (((L - C c) ^ (M + 1) - L ^ (M + 1)) - 1) * W := by ring
    have hdeg : (((L - C c) ^ (M + 1) - 1) * W - L ^ (M + 1) * W).totalDegree < k.degree := by
      rw [hdiff]
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have h1 : (((L - C c) ^ (M + 1) - L ^ (M + 1)) - 1).totalDegree ≤ M :=
        (totalDegree_sub _ _).trans (max_le hD (by simp))
      omega
    have h0 := coeff_eq_zero_of_totalDegree_lt_degree hdeg
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0

lemma Lsum_totalDegree_le (d : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (Lsum d R).totalDegree ≤ 1 := by
  unfold Lsum
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le

/-- A product of `|s|` factors `L - c j` has total degree at most `|s|`. -/
lemma totalDegree_prod_sub_C_le {ι : Type*} {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1)
    (s : Finset ι) (c : ι → R) : (∏ j ∈ s, (L - C (c j))).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s, (L - C (c j) : MvPolynomial σ R).totalDegree ≤ ∑ _j ∈ s, 1 :=
        Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans hL
    _ = s.card := by simp

/-- **Same leading form, product version**: `(∏ j ∈ s, (L - c j)) * W` and `L ^ |s| * W` have the same
coefficients in degree `≥ |s| + deg W`. -/
theorem leadProd {ι : Type*} {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : ι → R)
    (s : Finset ι) : ∀ (W : MvPolynomial σ R) (k : σ →₀ ℕ), W.totalDegree + s.card ≤ k.degree →
      ((∏ j ∈ s, (L - C (c j))) * W).coeff k = (L ^ s.card * W).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W k _
    simp
  | insert a s ha ih =>
    intro W k hk
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [Finset.prod_insert ha]
    have h1 : ((L - C (c a)) * ∏ j ∈ s, (L - C (c j))) * W =
        (∏ j ∈ s, (L - C (c j))) * (L * W) - C (c a) * ((∏ j ∈ s, (L - C (c j))) * W) := by ring
    have hdeg : ((∏ j ∈ s, (L - C (c j))) * W).totalDegree < k.degree := by
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have := totalDegree_prod_sub_C_le hL s c
      omega
    have hLW : (L * W).totalDegree + s.card ≤ k.degree := by
      have := totalDegree_mul L W
      omega
    rw [h1, coeff_sub, coeff_C_mul, coeff_eq_zero_of_totalDegree_lt_degree hdeg, mul_zero, sub_zero,
      ih (L * W) k hLW]
    congr 1
    ring_nf

end LeadForm

/- ### The two interface theorems -/

theorem revCN (p d : ℕ) [Fact p.Prime] : RevCNStmt p d := by
  intro B k Q b hB hQ hb hQb hvan
  exact revCN_field B k Q b hB hQ hb hQb hvan

theorem leadForm (p d : ℕ) [Fact p.Prime] : LeadFormStmt p d := by
  intro c N W k hN
  exact leadForm_aux (Lsum_totalDegree_le d (ZMod p)) c N W k hN

end Balandraud.Addition

/- ## Part `ClaimU`: uniqueness of the extremal model point

Pure `ℤ` / `Finset` combinatorics on the signed index grid `I d α δ i`. For a grid point `u`
whose absolute values are pairwise distinct (hence a permutation of `1..d`):
(a) `posSum u ≤ n`; (b) equality holds only at `u = ustar`; (c) `∑ u i + tri d = 2 * posSum u`.
`ustar` is itself such a point, with `posSum ustar = n`. -/

namespace Balandraud.Addition
open Finset

/- ### Closed forms -/

private lemma two_tri (d : ℕ) : 2 * tri d = d * (d + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self d)

private lemma sum_Icc_cast (d : ℕ) : 2 * ∑ v ∈ Icc 1 d, (v : ℤ) = (d : ℤ) * (d + 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

private lemma sum_g_range (α : ℕ) : ∀ d, α ≤ d →
    2 * ∑ i ∈ range d, (if α ≤ i then (i : ℤ) + 1 else 0) + (α : ℤ) * (α + 1)
      = (d : ℤ) * (d + 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    have h0 : ∑ i ∈ range α, (if α ≤ i then (i : ℤ) + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.1 hi; omega)
    rw [h0]
    ring
  | succ k hk ih =>
    rw [sum_range_succ, ite_eq_left hk]
    push_cast
    linear_combination ih

private lemma sum_g {d α : ℕ} (hαd : α ≤ d) :
    2 * ∑ i : Fin d, (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0) + (α : ℤ) * (α + 1)
      = (d : ℤ) * (d + 1) := by
  rw [show (∑ i : Fin d, (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0))
      = ∑ i ∈ range d, (if α ≤ i then (i : ℤ) + 1 else 0) from
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if α ≤ i then (i : ℤ) + 1 else 0) d]
  exact sum_g_range α d hαd

private lemma ell_cast {α δ i : ℕ} (hi : i < α) :
    (ell α δ i : ℤ) = (α : ℤ) - i + (if i < δ then 1 else 0) := by
  unfold ell
  split_ifs <;> omega

private lemma sum_ell_range (α δ : ℕ) : ∀ k, k ≤ α →
    2 * ∑ i ∈ range k, (ell α δ i : ℤ)
      = 2 * (k : ℤ) * α - (k : ℤ) * (k - 1) + 2 * ((min k δ : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hm : ((min (k + 1) δ : ℕ) : ℤ) = ((min k δ : ℕ) : ℤ) + (if k < δ then 1 else 0) := by
      split_ifs <;> omega
    rw [sum_range_succ, mul_add, ih (by omega), ell_cast (by omega), hm]
    push_cast
    ring

private lemma sum_ell {d α δ : ℕ} (h : δ ≤ α) (hαd : α ≤ d) :
    2 * ∑ i : Fin d, (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)
      = (α : ℤ) * (α + 1) + 2 * δ := by
  rw [show (∑ i : Fin d, (if (i : ℕ) < α then (ell α δ i : ℤ) else 0))
      = ∑ i ∈ range d, (if i < α then (ell α δ i : ℤ) else 0) from
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < α then (ell α δ i : ℤ) else 0) d]
  have h1 : ∑ i ∈ range d, (if i < α then (ell α δ i : ℤ) else 0)
      = ∑ i ∈ range α, (ell α δ i : ℤ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h1, sum_ell_range α δ α le_rfl, min_eq_right h]
  ring

/- ### Facts about grid points -/

private lemma mem_I_facts {d α δ : ℕ} {i : Fin d} {x : ℤ} (hx : x ∈ I d α δ i) :
    x ≠ 0 ∧ -(d : ℤ) ≤ x ∧ x ≤ ((i : ℕ) : ℤ) + 1 ∧
      ((i : ℕ) < α → x ≤ -(ell α δ i : ℤ)) := by
  rw [mem_I] at hx
  obtain ⟨h1, h2⟩ := hx
  by_cases hi : (i : ℕ) < α
  · rw [ite_eq_left hi] at h2
    have := ell_pos (α := α) (δ := δ) hi
    exact ⟨by omega, h1, by omega, fun _ => h2⟩
  · rw [ite_eq_right hi] at h2
    exact ⟨h2.1, h1, h2.2, fun h => absurd h hi⟩

private lemma sum_natAbs_tri {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    2 * ∑ i, ((u i).natAbs : ℤ) = (d : ℤ) * (d + 1) := by
  have h : ∑ i, ((u i).natAbs : ℤ) = ∑ v ∈ Icc 1 d, (v : ℤ) :=
    sum_natAbs_eq hu hinj (fun v => (v : ℤ))
  rw [h]
  exact sum_Icc_cast d

/-- Claim U (c): `∑ u i + tri d = 2 * posSum u`. -/
private lemma partC {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    ∑ i, u i + (tri d : ℤ) = 2 * posSum u := by
  have h1 := sum_natAbs_tri hu hinj
  have h2 : (2 : ℤ) * (tri d : ℤ) = (d : ℤ) * (d + 1) := by exact_mod_cast two_tri d
  have h3 : 2 * posSum u = ∑ i, u i + ∑ i, ((u i).natAbs : ℤ) := by
    show 2 * ∑ i, max (u i) 0 = ∑ i, u i + ∑ i, ((u i).natAbs : ℤ)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    omega
  linarith

/-- Claim U (a), and the first half of (b): at equality all positions `≥ α` are positive and all
positions `< α` sit at their upper end `-ℓ_i`. -/
private lemma partAB {d α δ n : ℕ} (h : Params d α δ n) {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    posSum u ≤ n ∧ (posSum u = n →
      (∀ i : Fin d, α ≤ (i : ℕ) → 0 < u i) ∧
      ∀ i : Fin d, (i : ℕ) < α → u i = -(ell α δ i : ℤ)) := by
  have hT := sum_natAbs_tri hu hinj
  have hL := sum_ell (d := d) h.le h.lt.le
  have hn : (2 : ℤ) * n + (α : ℤ) * (α + 1) + 2 * δ = (d : ℤ) * (d + 1) := by
    exact_mod_cast h.eq
  have hpt : ∀ i ∈ (univ : Finset (Fin d)), max (u i) 0
      ≤ ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) := by
    intro i _
    obtain ⟨_, _, _, h4⟩ := mem_I_facts (hu i)
    split_ifs with hi
    · have := h4 hi
      omega
    · omega
  have hsum : ∑ i : Fin d,
      (((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)) = n := by
    rw [sum_sub_distrib]
    linarith
  have hle : ∑ i, max (u i) 0 ≤ (n : ℤ) := (sum_le_sum hpt).trans hsum.le
  refine ⟨hle, fun he => ?_⟩
  have heq : ∑ i, max (u i) 0 = ∑ i : Fin d,
      (((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)) := by
    rw [hsum]
    exact he
  have hall := (sum_eq_sum_iff_of_le hpt).1 heq
  constructor
  · intro i hi
    have key : max (u i) 0
        = ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) :=
      hall i (mem_univ i)
    rw [ite_eq_right (by omega)] at key
    obtain ⟨h0, _⟩ := mem_I_facts (hu i)
    omega
  · intro i hi
    have key : max (u i) 0
        = ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) :=
      hall i (mem_univ i)
    rw [ite_eq_left hi] at key
    obtain ⟨_, _, _, h4⟩ := mem_I_facts (hu i)
    have := h4 hi
    omega

/- ### The extremal point -/

private lemma ustar_low {α δ i : ℕ} (h : i < α) : ustar α δ i = -(ell α δ i : ℤ) := by
  unfold ustar
  rw [ite_eq_left h]

private lemma ustar_mid (α δ : ℕ) : ustar α δ α = (α : ℤ) + 1 - δ := by
  unfold ustar
  rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]

private lemma ustar_high {α δ i : ℕ} (h : α < i) : ustar α δ i = (i : ℤ) + 1 := by
  unfold ustar
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Key fact: every value in `[1, α + 1]` other than `α + 1 - δ` is some `ℓ_j`, `j < α`. -/
private lemma exists_ell_eq {α δ : ℕ} (hδ : δ ≤ α) {v : ℤ} (h1 : 1 ≤ v) (h2 : v ≤ (α : ℤ) + 1)
    (hne : v ≠ (α : ℤ) + 1 - δ) : ∃ j, j < α ∧ (ell α δ j : ℤ) = v := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, v = w := ⟨v.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  by_cases hw : w + δ ≤ α
  · refine ⟨α - w, by omega, ?_⟩
    unfold ell
    split_ifs <;> omega
  · refine ⟨α + 1 - w, by omega, ?_⟩
    unfold ell
    split_ifs <;> omega

/-- Claim U, second half of (b): the positions `≥ α` are forced, by strong induction on the
position. -/
private lemma uniq_high {d α δ : ℕ} (hαd : α < d) (hδ : δ ≤ α) {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i)
    (hinj : ∀ i j : Fin d, (u i).natAbs = (u j).natAbs → i = j)
    (hpos : ∀ i : Fin d, α ≤ (i : ℕ) → 0 < u i)
    (hlow : ∀ i : Fin d, (i : ℕ) < α → u i = -(ell α δ i : ℤ)) :
    ∀ k, ∀ i : Fin d, (i : ℕ) = k → α ≤ k → u i = ustar α δ i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik hk
    subst hik
    have hv := hpos i hk
    obtain ⟨_, _, hle, _⟩ := mem_I_facts (hu i)
    have hkey : u i ≤ (α : ℤ) + 1 → u i = (α : ℤ) + 1 - δ := by
      intro h2
      by_contra hne
      obtain ⟨j, hj, hjv⟩ := exists_ell_eq hδ (by omega) h2 hne
      have hjd : j < d := by omega
      have hj' : u ⟨j, hjd⟩ = -(ell α δ j : ℤ) := hlow ⟨j, hjd⟩ hj
      have hij : (⟨j, hjd⟩ : Fin d) = i := hinj _ _ (by rw [hj']; omega)
      have hji : j = (i : ℕ) := congrArg Fin.val hij
      omega
    rcases Nat.eq_or_lt_of_le hk with hkα | hkα
    · rw [← hkα, ustar_mid]
      exact hkey (by omega)
    · have hα : u ⟨α, hαd⟩ = (α : ℤ) + 1 - δ :=
        (ih α hkα ⟨α, hαd⟩ rfl le_rfl).trans (ustar_mid α δ)
      have hne : u i ≠ (α : ℤ) + 1 - δ := by
        intro he
        have hiα : i = ⟨α, hαd⟩ := hinj _ _ (by rw [he, hα])
        have hiα' : (i : ℕ) = α := congrArg Fin.val hiα
        omega
      have hge : (α : ℤ) + 2 ≤ u i := by
        by_contra hlt
        exact hne (hkey (by omega))
      have hi1 : u i = ((i : ℕ) : ℤ) + 1 := by
        by_contra hne2
        obtain ⟨w, hw⟩ : ∃ w : ℕ, u i = (w : ℤ) + 1 :=
          ⟨(u i - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
        have hwk : w < (i : ℕ) := by omega
        have hwα : α < w := by omega
        have hwd : w < d := by have := i.isLt; omega
        have hw' : u ⟨w, hwd⟩ = (w : ℤ) + 1 :=
          (ih w hwk ⟨w, hwd⟩ rfl (by omega)).trans (ustar_high hwα)
        have hiw : i = ⟨w, hwd⟩ := hinj _ _ (by rw [hw, hw'])
        have hiw' : (i : ℕ) = w := congrArg Fin.val hiw
        omega
      rw [ustar_high hkα]
      exact hi1

private lemma ustar_mem {d α δ n : ℕ} (h : Params d α δ n) (i : Fin d) :
    ustar α δ i ∈ I d α δ i := by
  rw [mem_I]
  have h1 := h.lt
  have h2 := h.le
  have h3 := i.isLt
  have h4 := ell_le (α := α) (δ := δ) (i := i)
  unfold ustar
  split_ifs <;> omega

private lemma ustar_inj {d α δ n : ℕ} (h : Params d α δ n) :
    Function.Injective (fun i : Fin d => |ustar α δ i|) := by
  intro i j hij
  have h2 := h.le
  simp only [abs_eq_abs] at hij
  apply Fin.ext
  unfold ustar ell at hij
  split_ifs at hij <;> omega

private lemma posSum_ustar {d α δ n : ℕ} (h : Params d α δ n) :
    posSum (fun i : Fin d => ustar α δ i) = n := by
  have hm := sum_g (d := d) (α := α) h.lt.le
  have hn : (2 : ℤ) * n + (α : ℤ) * (α + 1) + 2 * δ = (d : ℤ) * (d + 1) := by
    exact_mod_cast h.eq
  have hδ : ∑ i : Fin d, (if (i : ℕ) = α then (δ : ℤ) else 0) = δ := by
    rw [show (∑ i : Fin d, (if (i : ℕ) = α then (δ : ℤ) else 0))
        = ∑ i ∈ range d, (if i = α then (δ : ℤ) else 0) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => if i = α then (δ : ℤ) else 0) d]
    rw [sum_ite_eq', ite_eq_left (mem_range.2 h.lt)]
  have hpt : ∀ i : Fin d, max (ustar α δ i) 0
      = (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0)
        - (if (i : ℕ) = α then (δ : ℤ) else 0) := by
    intro i
    have h2 := h.le
    unfold ustar
    split_ifs <;> omega
  have hs : ∑ i : Fin d, max (ustar α δ i) 0
      = ∑ i : Fin d, ((if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0)
        - (if (i : ℕ) = α then (δ : ℤ) else 0)) :=
    sum_congr rfl fun i _ => hpt i
  show ∑ i : Fin d, max (ustar α δ i) 0 = (n : ℤ)
  rw [hs, sum_sub_distrib, hδ]
  linarith

/- ### Claim U -/

theorem claimU {d α δ n : ℕ} (h : Params d α δ n) : ClaimUStmt d α δ n := by
  unfold ClaimUStmt
  refine ⟨fun u hu hinj => ?_, ustar_mem h, ustar_inj h, posSum_ustar h⟩
  obtain ⟨hle, hb⟩ := partAB h hu hinj
  refine ⟨hle, fun he => ?_, partC hu hinj⟩
  obtain ⟨hpos, hlow⟩ := hb he
  have hinj' : ∀ i j : Fin d, (u i).natAbs = (u j).natAbs → i = j := by
    intro i j hij
    have habs : |u i| = |u j| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hij]
    exact hinj habs
  funext i
  show u i = ustar α δ i
  by_cases hi : (i : ℕ) < α
  · rw [hlow i hi, ustar_low hi]
  · exact uniq_high h.lt h.le hu hinj' hpos hlow i i rfl (by omega)

end Balandraud.Addition

/- ## Part `Grid`: bookkeeping, degree of `V`, decoding

`book`: `∑ k_i = n + E` and `deg V ≤ E`. `decode`: for a good embedding, the grids `emb '' I_i`
have `k_i + 1` elements, grid points where `V` does not vanish decode to integer vectors with
injective absolute values, and conversely. -/

namespace Balandraud.Addition

open Finset MvPolynomial

/- ### Bookkeeping sums -/

/-- `2 * ∑_{i<m} i + m = m²`. -/
private lemma two_sum_range_id (m : ℕ) : 2 * ∑ i ∈ range m, i + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

/-- Doubled closed form of `∑_{i<m} ℓ_i` for `m ≤ α`. -/
private lemma two_sum_ell (α δ : ℕ) :
    ∀ m, m ≤ α → 2 * ∑ i ∈ range m, ell α δ i + m * m = m * (2 * α + 1) + 2 * min m δ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have he : ell α δ m + m = α + (if m < δ then 1 else 0) := by
      unfold ell; split_ifs <;> omega
    have hmin : min (m + 1) δ = min m δ + (if m < δ then 1 else 0) := by
      split_ifs <;> omega
    split_ifs at he hmin <;> nlinarith [ih', he, hmin]

/-- Pointwise bookkeeping identity. -/
private lemma kk_pointwise {d α δ : ℕ} (hα : α < d) (i : ℕ) :
    kk d α δ i + (if i < α then ell α δ i else 0) + i =
      d + (if α ≤ i then 2 * i else i) := by
  have hl := ell_le (α := α) (δ := δ) (i := i)
  unfold kk
  split_ifs <;> omega

private lemma sum_kk {d α δ n : ℕ} (h : Params d α δ n) :
    ∑ i : Fin d, kk d α δ i = n + EE d α := by
  unfold EE
  rw [Fin.sum_univ_eq_sum_range (fun i => kk d α δ i) d,
    Fin.sum_univ_eq_sum_range (fun i => if α ≤ i then 2 * i else i) d]
  have h1 : ∑ i ∈ range d, kk d α δ i + ∑ i ∈ range d, (if i < α then ell α δ i else 0)
      + ∑ i ∈ range d, i = d * d + ∑ i ∈ range d, (if α ≤ i then 2 * i else i) := by
    have := Finset.sum_congr (s₁ := range d) rfl (fun i _ => kk_pointwise (δ := δ) h.lt i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      using this
  have h2 : ∑ i ∈ range d, (if i < α then ell α δ i else 0) = ∑ i ∈ range α, ell α δ i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := h.lt
    omega
  have h3 := two_sum_ell α δ α le_rfl
  rw [min_eq_right h.le] at h3
  have h4 := two_sum_range_id d
  have h5 := h.eq
  nlinarith [h1, h2, h3, h4, h5]

/- ### Degree of `V` -/

private lemma totalDegree_V_le (p : ℕ) [Fact p.Prime] (d α : ℕ) :
    (V d α (ZMod p)).totalDegree ≤ EE d α := by
  unfold V EE
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have hcard : (Finset.univ.filter (· < j)).card = j.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hfac : ∀ i : Fin d,
      ((X j - X i : MvPolynomial (Fin d) (ZMod p)) *
        (if α ≤ j.val then X j + X i else 1)).totalDegree ≤ if α ≤ j.val then 2 else 1 := by
    intro i
    have hsub : (X j - X i : MvPolynomial (Fin d) (ZMod p)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    have hadd : (X j + X i : MvPolynomial (Fin d) (ZMod p)).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp [totalDegree_X])
    split_ifs
    · exact (totalDegree_mul _ _).trans (by omega)
    · rw [mul_one]; exact hsub
  refine (Finset.sum_le_sum fun i _ => hfac i).trans ?_
  rw [Finset.sum_const, hcard, smul_eq_mul]
  split_ifs <;> omega

theorem book (p : ℕ) [Fact p.Prime] {d α δ n : ℕ} (h : Params d α δ n) : BookStmt p d α δ n :=
  ⟨sum_kk h, totalDegree_V_le p d α⟩

/- ### Decoding -/

/-- Evaluation of `V` at a point. -/
private lemma eval_V (d α : ℕ) {F : Type*} [CommRing F] (x : Fin d → F) :
    eval x (V d α F) = ∏ j : Fin d, ∏ i ∈ Finset.univ.filter (· < j),
      ((x j - x i) * (if α ≤ j.val then x j + x i else 1)) := by
  unfold V
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma ne_zero_abs_le {d α δ : ℕ} {i : Fin d} {u : ℤ} (hu : u ∈ I d α δ i) :
    u ≠ 0 ∧ |u| ≤ (d : ℤ) := by
  have h := Finset.mem_Icc.1 (natAbs_mem_Icc hu)
  rw [Int.abs_eq_natAbs]
  omega

private lemma card_I {d α : ℕ} (δ : ℕ) (hα : α < d) (i : Fin d) :
    (I d α δ i).card = kk d α δ i + 1 := by
  have hi := i.isLt
  have hl := ell_le (α := α) (δ := δ) (i := i.val)
  unfold I kk
  split_ifs with h
  · rw [Int.card_Icc]; omega
  · have hd : Disjoint (Finset.Icc (-(d : ℤ)) (-1)) (Finset.Icc 1 ((i.val : ℤ) + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_Icc] at ha hb
      omega
    rw [Finset.card_union_of_disjoint hd, Int.card_Icc, Int.card_Icc]
    omega

theorem decode (p : ℕ) [Fact p.Prime] {d α : ℕ} (δ : ℕ) (hα : α < d) : DecodeStmt p d α δ := by
  intro emb hg
  refine ⟨?_, ?_, ?_⟩
  · -- cardinalities
    intro i
    rw [Finset.card_image_of_injOn, card_I δ hα i]
    intro u hu v hv huv
    obtain ⟨hu0, hud⟩ := ne_zero_abs_le (Finset.mem_coe.1 hu)
    obtain ⟨hv0, hvd⟩ := ne_zero_abs_le (Finset.mem_coe.1 hv)
    exact hg.inj u v hu0 hv0 hud hvd huv
  · -- decoding
    intro x hx hV
    choose u hu hxu using fun i => Finset.mem_image.1 (hx i)
    refine ⟨u, hu, fun i => (hxu i).symm, ?_⟩
    rw [eval_V] at hV
    have hfac : ∀ i j : Fin d, i < j →
        (x j - x i) * (if α ≤ j.val then x j + x i else 1) ≠ 0 := by
      intro i j hij
      have h1 := Finset.prod_ne_zero_iff.1 hV j (Finset.mem_univ j)
      exact Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩)
    have key : ∀ i j : Fin d, i < j → |u i| ≠ |u j| := by
      intro i j hij habs
      have hij' : i.val < j.val := hij
      have hf := hfac i j hij
      rw [← hxu i, ← hxu j] at hf
      rcases abs_eq_abs.1 habs with h | h
      · apply hf
        rw [h]
        simp
      · have hj : α ≤ j.val := by
          by_contra hlt
          rw [not_le] at hlt
          have hui := mem_I.1 (hu i)
          have huj := mem_I.1 (hu j)
          rw [ite_eq_left (show i.val < α by omega)] at hui
          rw [ite_eq_left hlt] at huj
          have h1 := ell_pos (α := α) (δ := δ) hlt
          have h2 := ell_pos (α := α) (δ := δ) (show i.val < α by omega)
          omega
        apply hf
        rw [ite_eq_left hj, h, hg.odd]
        simp
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · -- converse
    intro u hu hinj
    rw [eval_V]
    refine Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i hi => ?_
    have hij : i < j := (Finset.mem_filter.1 hi).2
    have hne : |u i| ≠ |u j| := fun h => (ne_of_lt hij) (@hinj i j h)
    obtain ⟨hi0, hid⟩ := ne_zero_abs_le (hu i)
    obtain ⟨hj0, hjd⟩ := ne_zero_abs_le (hu j)
    have h1 : emb (u j) - emb (u i) ≠ 0 := by
      intro h
      have := hg.inj _ _ hj0 hi0 hjd hid (sub_eq_zero.1 h)
      exact hne (by rw [this])
    have h2 : emb (u j) + emb (u i) ≠ 0 := by
      intro h
      have h' : emb (u j) = emb (-u i) := by
        rw [hg.odd]
        exact eq_neg_of_add_eq_zero_left h
      have := hg.inj _ _ hj0 (neg_ne_zero.2 hi0) hjd (by rwa [abs_neg]) h'
      exact hne (by rw [this, abs_neg])
    split_ifs
    · exact mul_ne_zero h1 h2
    · simpa using h1

end Balandraud.Addition

/- ## Part `Model`: the model evaluation and the key coefficient

For a general number `n < p` of linear factors. Model embedding `Int.cast : ℤ → ZMod p` (good
when `2d < p`), `Q = ∏_{j < n} (L + d(d+1)/2 - 2j) · V`. At a decoded grid point `u` the `j`-th
factor is `2 (S(u) - j)` with `0 ≤ S(u) ≤ n < p`, where `S(u) = posSum u`, so `Q` is nonzero
exactly at the image of `u*` (where `S = n`). The reverse Nullstellensatz gives
`coeff_k Q ≠ 0`, and `Q` has the same `k`-coefficient as `L^n · V`. -/

namespace Balandraud.Addition
open Finset MvPolynomial

/-- The constants of the model polynomial: `2j - d(d+1)/2`. -/
def modelC (p d : ℕ) (j : ℕ) : ZMod p := ((2 * (j : ℤ) - (tri d : ℤ) : ℤ) : ZMod p)

/-- Evaluation of a linear factor of the model polynomial at an integer point. -/
lemma eval_factor {p d : ℕ} (u : Fin d → ℤ) (j : ℕ) :
    eval (fun i => ((u i : ℤ) : ZMod p)) (Lsum d (ZMod p) - C (modelC p d j)) =
      ((∑ i, u i + (tri d : ℤ) - 2 * (j : ℤ) : ℤ) : ZMod p) := by
  simp only [modelC, Lsum, map_sub, map_sum, eval_X, eval_C]
  push_cast
  ring

theorem keyCoeff {p d α δ n : ℕ} [Fact p.Prime] (hP : Params d α δ n) (hn : n < p)
    (h2d : 2 * d < p) : KeyCoeffStmt p d α δ n := by
  have hαd : α < d := hP.lt
  have hp3 : 3 ≤ p := by omega
  -- the model embedding is good
  have hgood : Good d (fun u : ℤ => (u : ZMod p)) := by
    refine ⟨fun u => by simp, ?_⟩
    intro u v _ _ hu hv h
    have h0 : ((u - v : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub]
      exact sub_eq_zero.2 h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hlt : |u - v| < (p : ℤ) := by
      rw [abs_le] at hu hv
      rw [abs_lt]
      constructor <;> omega
    have h3 : u - v = 0 := Int.eq_zero_of_abs_lt_dvd h0 hlt
    omega
  obtain ⟨hcard, hdec, hconv⟩ := decode p δ hαd _ hgood
  obtain ⟨hUall, hUmem, hUinj, hUpos⟩ := claimU hP
  obtain ⟨hBsum, hBdeg⟩ := book p hP
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin d) (ZMod p),
      Q = (∏ j ∈ range n, (Lsum d (ZMod p) - C (modelC p d j))) * V d α (ZMod p) := ⟨_, rfl⟩
  have hevalQ : ∀ x : Fin d → ZMod p, eval x Q =
      (∏ j ∈ range n, eval x (Lsum d (ZMod p) - C (modelC p d j))) * eval x (V d α (ZMod p)) := by
    intro x
    rw [hQ, map_mul, map_prod]
  -- a factor at a decoded point is `2 (S - j)`
  have hbase : ∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) →
      Function.Injective (fun i => |u i|) → ∀ j : ℕ,
      eval (fun i => ((u i : ℤ) : ZMod p)) (Lsum d (ZMod p) - C (modelC p d j)) =
        ((2 * (posSum u - (j : ℤ)) : ℤ) : ZMod p) := by
    intro u hu hinj j
    rw [eval_factor]
    congr 1
    have h3 := (hUall u hu hinj).2.2
    linarith
  have hdegQ : Q.totalDegree ≤ ∑ i : Fin d, kk d α δ i := by
    rw [hQ, hBsum]
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_prod_sub_C_le (Lsum_totalDegree_le d (ZMod p)) (range n) (modelC p d)
    rw [Finset.card_range] at h1
    omega
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h2
    have h3 := Int.le_of_dvd (by norm_num) h2
    omega
  have hbmem : ∀ i : Fin d, ((ustar α δ i : ℤ) : ZMod p) ∈
      (I d α δ i).image (fun u : ℤ => (u : ZMod p)) :=
    fun i => Finset.mem_image_of_mem _ (hUmem i)
  have hbne : eval (fun i : Fin d => ((ustar α δ i : ℤ) : ZMod p)) Q ≠ 0 := by
    rw [hevalQ]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) (hconv _ hUmem hUinj)
    rw [hbase _ hUmem hUinj, hUpos, Int.cast_mul]
    refine mul_ne_zero h2ne ?_
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h2
    have hj' := Finset.mem_range.1 hj
    have h3 := Int.le_of_dvd (by omega) h2
    omega
  have hvanish : ∀ x : Fin d → ZMod p,
      (∀ i : Fin d, x i ∈ (I d α δ i).image (fun u : ℤ => (u : ZMod p))) →
      x ≠ (fun i : Fin d => ((ustar α δ i : ℤ) : ZMod p)) → eval x Q = 0 := by
    intro x hx hxb
    rw [hevalQ]
    by_cases hV : eval x (V d α (ZMod p)) = 0
    · rw [hV, mul_zero]
    · obtain ⟨u, hu, hxu, hinj⟩ := hdec x hx hV
      have hxu' : x = fun i => ((u i : ℤ) : ZMod p) := funext hxu
      obtain ⟨hle, heq, -⟩ := hUall u hu hinj
      have h0 : 0 ≤ posSum u := Finset.sum_nonneg (fun i _ => le_max_right _ _)
      have hne : posSum u ≠ (n : ℤ) := by
        intro h
        apply hxb
        rw [hxu', heq h]
      have hmem : (posSum u).toNat ∈ range n := by
        rw [Finset.mem_range]
        omega
      have hzero : posSum u - (((posSum u).toNat : ℕ) : ℤ) = 0 := by omega
      rw [Finset.prod_eq_zero hmem, zero_mul]
      rw [hxu', hbase u hu hinj, hzero, mul_zero, Int.cast_zero]
  have hkey : Q.coeff (kvec d α δ) ≠ 0 :=
    revCN_field (fun i : Fin d => (I d α δ i).image (fun u : ℤ => (u : ZMod p)))
      (fun i : Fin d => kk d α δ i) Q
      (fun i => ((ustar α δ i : ℤ) : ZMod p)) hcard hdegQ hbmem hbne hvanish
  have h2 := leadProd (Lsum_totalDegree_le d (ZMod p)) (modelC p d) (range n) (V d α (ZMod p))
    (kvec d α δ) (by rw [kvec_degree, hBsum, Finset.card_range]; omega)
  rw [Finset.card_range] at h2
  unfold KeyCoeffStmt
  rw [← h2, ← hQ]
  exact hkey

end Balandraud.Addition

/- ## Part `Main`: parameters, the main argument, the theorem for every `α`

* `exists_params`: if `2p ≤ d(d+1)` then parameters `α, δ` with `Params d α δ (p - 1)` exist.
* `two_card_lt`: a set `A` in `ZMod p` with `A ∩ (-A) = ∅` has `2|A| < p`.
* `core`: for `Params d α δ n` with `n < p`, the sums of the subsets of `A` with at least `α`
  elements take more than `n` values (Combinatorial Nullstellensatz on the grid built from `A`).
* `card_sumsGE`: the theorem for every `α ≤ |A|`. -/

namespace Balandraud.Addition
open Finset MvPolynomial

/- ### Parameters -/

lemma exists_params {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (hd : 2 * p ≤ d * (d + 1)) :
    ∃ α δ, Params d α δ (p - 1) := by
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = d * (d + 1) - 2 * (p - 1) := ⟨_, rfl⟩
  have hTge : 2 ≤ T₂ := by omega
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hd
      omega
    · exact h
  have hP1 : 1 * (1 + 1) ≤ T₂ := by omega
  have key : ∃ α, 1 ≤ α ∧ α ≤ d ∧ α * (α + 1) ≤ T₂ ∧
      (α < d → ¬ (α + 1) * (α + 1 + 1) ≤ T₂) :=
    ⟨Nat.findGreatest (fun a => a * (a + 1) ≤ T₂) d,
      Nat.le_findGreatest (P := fun a => a * (a + 1) ≤ T₂) hd1 hP1,
      Nat.findGreatest_le d,
      Nat.findGreatest_spec (P := fun a => a * (a + 1) ≤ T₂) hd1 hP1,
      fun h => Nat.findGreatest_is_greatest (P := fun a => a * (a + 1) ≤ T₂)
        (Nat.lt_succ_self _) h⟩
  obtain ⟨α, h1α, hαd, hspec, hmax⟩ := key
  have hαne : α ≠ d := by
    intro h
    subst h
    omega
  have hαlt : α < d := by omega
  have hmax' := hmax hαlt
  have hid : (α + 1) * (α + 1 + 1) = α * (α + 1) + 2 * (α + 1) := by ring
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self d
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self α
  refine ⟨α, r - (p - 1) - q, hαlt, ?_, ?_⟩
  · omega
  · omega

/- ### `2|A| < p` -/

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

lemma two_card_lt {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : ∀ a ∈ A, -a ∉ A) : 2 * A.card < p := by
  have hdisj : Disjoint A (A.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 ha'
    have hnb : -b ∈ A := by rw [hba]; exact ha
    exact hA b hb hnb
  have hA0 : (0 : ZMod p) ∉ A := fun h => hA 0 h (by rw [neg_zero]; exact h)
  have h0 : (0 : ZMod p) ∉ A ∪ A.image Neg.neg := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hA0 h
    · obtain ⟨b, hb, hb0⟩ := Finset.mem_image.1 h
      rw [neg_eq_zero] at hb0
      rw [hb0] at hb
      exact hA0 hb
  have hcard : (insert 0 (A ∪ A.image Neg.neg)).card = 2 * A.card + 1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective]
    omega
  have hle := Finset.card_le_univ (insert 0 (A ∪ A.image Neg.neg))
  rw [hcard, ZMod.card p] at hle
  omega

/- ### The embedding `u ↦ sign u · s_{|u|} / 2` -/

section Emb

variable {p : ℕ} {d : ℕ}

/-- Total version of an enumeration `s : Fin d → ZMod p`. -/
def tot (s : Fin d → ZMod p) (v : ℕ) : ZMod p := if h : v < d then s ⟨v, h⟩ else 0

/-- `emb u = sign u · s_{|u|} / 2` (positions 0-based: `s_{|u|}` is `tot s (|u| - 1)`). -/
def emb (s : Fin d → ZMod p) (u : ℤ) : ZMod p :=
  ((Int.sign u : ℤ) : ZMod p) * (tot s (u.natAbs - 1) * 2⁻¹)

lemma tot_val (s : Fin d → ZMod p) (i : Fin d) : tot s i.val = s i := by
  unfold tot
  rw [dite_eq_left i.isLt]

lemma tot_inj (s : Fin d → ZMod p) (hs : Function.Injective s) {a b : ℕ} (ha : a < d)
    (hb : b < d) (h : tot s a = tot s b) : a = b := by
  unfold tot at h
  rw [dite_eq_left ha, dite_eq_left hb] at h
  exact congrArg Fin.val (hs h)

lemma tot_mem (s : Fin d → ZMod p) (A : Finset (ZMod p)) (hsA : ∀ i, s i ∈ A) {a : ℕ}
    (ha : a < d) : tot s a ∈ A := by
  unfold tot
  rw [dite_eq_left ha]
  exact hsA _

lemma emb_odd (s : Fin d → ZMod p) (u : ℤ) : emb s (-u) = -emb s u := by
  unfold emb
  rw [Int.sign_neg, Int.natAbs_neg]
  push_cast
  ring

lemma emb_pos (s : Fin d → ZMod p) {u : ℤ} (hu : 0 < u) :
    emb s u = tot s (u.natAbs - 1) * 2⁻¹ := by
  unfold emb
  rw [Int.sign_eq_one_of_pos hu]
  simp

lemma emb_neg (s : Fin d → ZMod p) {u : ℤ} (hu : u < 0) :
    emb s u = -(tot s (u.natAbs - 1) * 2⁻¹) := by
  unfold emb
  rw [Int.sign_eq_neg_one_of_neg hu]
  simp

/-- Reindexing `∑_{v=1}^{d} s_v` as a sum over positions. -/
lemma sum_tot (s : Fin d → ZMod p) (c : ZMod p) :
    ∑ v ∈ Finset.Icc 1 d, tot s (v - 1) * c = ∑ i : Fin d, s i * c := by
  have h1 : ∑ i : Fin d, s i * c = ∑ i : Fin d, (fun v => tot s v * c) i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tot_val]
  rw [h1, Fin.sum_univ_eq_sum_range (fun v => tot s v * c) d]
  symm
  refine Finset.sum_nbij' (fun v => v + 1) (fun v => v - 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_range]
    omega
  · intro a _
    simp
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show a - 1 + 1 = a
    omega
  · intro a _
    simp

lemma emb_good [Fact p.Prime] (hp2 : p ≠ 2) (s : Fin d → ZMod p) (hs : Function.Injective s)
    (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A) (hsA : ∀ i, s i ∈ A) : Good d (emb s) := by
  have h2i : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (two_ne_zero_zmod hp2)
  refine ⟨emb_odd s, ?_⟩
  intro u v hu hv hud hvd h
  rw [abs_le] at hud hvd
  have hua : u.natAbs - 1 < d := by omega
  have hva : v.natAbs - 1 < d := by omega
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · rw [emb_neg s hu', emb_neg s hv'] at h
    have h' := mul_right_cancel₀ h2i (neg_injective h)
    have := tot_inj s hs hua hva h'
    omega
  · exfalso
    rw [emb_neg s hu', emb_pos s hv'] at h
    have h' : -(tot s (u.natAbs - 1)) = tot s (v.natAbs - 1) := by
      apply mul_right_cancel₀ h2i
      rw [neg_mul]
      exact h
    have hmem : -(tot s (u.natAbs - 1)) ∈ A := by
      rw [h']
      exact tot_mem s A hsA hva
    exact hA _ (tot_mem s A hsA hua) hmem
  · exfalso
    rw [emb_pos s hu', emb_neg s hv'] at h
    have h' : tot s (u.natAbs - 1) = -(tot s (v.natAbs - 1)) := by
      apply mul_right_cancel₀ h2i
      rw [neg_mul]
      exact h
    have hmem : -(tot s (v.natAbs - 1)) ∈ A := by
      rw [← h']
      exact tot_mem s A hsA hua
    exact hA _ (tot_mem s A hsA hva) hmem
  · rw [emb_pos s hu', emb_pos s hv'] at h
    have h' := mul_right_cancel₀ h2i h
    have := tot_inj s hs hua hva h'
    omega

end Emb

/- ### The Combinatorial Nullstellensatz on the grid built from `A` -/

lemma core_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d α δ n : ℕ} (hP : Params d α δ n)
    (hK : KeyCoeffStmt p d α δ n) (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A)
    (s : Fin d → ZMod p) (hs : Function.Injective s) (hsA : ∀ i, s i ∈ A) :
    n < (sumsGE α A).card := by
  by_contra hcon
  rw [not_lt] at hcon
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hgood : Good d (emb s) := emb_good hp2 s hs A hA hsA
  obtain ⟨hDc, hDd, -⟩ := decode p δ hP.lt (emb s) hgood
  obtain ⟨hB1, hB2⟩ := book p hP
  unfold KeyCoeffStmt at hK
  obtain ⟨ma, hma⟩ : ∃ ma : ZMod p, ma = ∑ i, s i * 2⁻¹ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Finset (ZMod p), C₀ = (sumsGE α A).image (fun t => ma - t) :=
    ⟨_, rfl⟩
  have hC₀card : C₀.card ≤ n := by
    rw [hC₀]
    exact Finset.card_image_le.trans hcon
  obtain ⟨W, hW⟩ : ∃ W : MvPolynomial (Fin d) (ZMod p),
      W = Lsum d (ZMod p) ^ (n - C₀.card) * V d α (ZMod p) := ⟨_, rfl⟩
  have hLdeg := Lsum_totalDegree_le d (ZMod p)
  have hWdeg : W.totalDegree ≤ (n - C₀.card) + EE d α := by
    rw [hW]
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (Lsum d (ZMod p)) (n - C₀.card)
    have h3 : (n - C₀.card) * (Lsum d (ZMod p)).totalDegree ≤ (n - C₀.card) * 1 :=
      Nat.mul_le_mul_left _ hLdeg
    omega
  have hdegk : Finsupp.degree (kvec d α δ) = n + EE d α := by rw [kvec_degree, hB1]
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin d) (ZMod p),
      P = (∏ c ∈ C₀, (Lsum d (ZMod p) - C c)) * W := ⟨_, rfl⟩
  have hlead := leadProd hLdeg (fun c : ZMod p => c) C₀ W (kvec d α δ) (by rw [hdegk]; omega)
  rw [← hPdef] at hlead
  have hcoeff : P.coeff (kvec d α δ) ≠ 0 := by
    rw [hlead, hW, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC₀card]
    exact hK
  have hdeg : P.totalDegree = Finsupp.degree (kvec d α δ) := by
    apply le_antisymm
    · rw [hdegk, hPdef]
      refine (totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_prod_sub_C_le hLdeg C₀ (fun c : ZMod p => c)
      omega
    · exact MvPolynomial.le_totalDegree (mem_support_iff.2 hcoeff)
  have hgrid : ∀ i : Fin d, kvec d α δ i < ((I d α δ i).image (emb s)).card := by
    intro i
    rw [kvec_apply, hDc i]
    omega
  obtain ⟨x, hx, hxP⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero P
    (kvec d α δ) hcoeff hdeg (fun i => (I d α δ i).image (emb s)) hgrid
  have hevalL : eval x (Lsum d (ZMod p)) = ∑ i, x i := by
    simp [Lsum, map_sum]
  have hevalP : eval x P = (∏ c ∈ C₀, (∑ i, x i - c)) * eval x W := by
    rw [hPdef, map_mul, map_prod]
    simp only [map_sub, eval_C, hevalL]
  rw [hevalP] at hxP
  have hprod : ∏ c ∈ C₀, (∑ i, x i - c) ≠ 0 := left_ne_zero_of_mul hxP
  have hV : eval x (V d α (ZMod p)) ≠ 0 := by
    have hW0 : eval x W ≠ 0 := right_ne_zero_of_mul hxP
    rw [hW, map_mul] at hW0
    exact right_ne_zero_of_mul hW0
  obtain ⟨u, hu, hxu, hinj⟩ := hDd x hx hV
  -- positions decode to a bijection onto `{1, …, d}`
  have hIcc : ∀ i : Fin d, 1 ≤ (u i).natAbs ∧ (u i).natAbs ≤ d := by
    intro i
    have := natAbs_mem_Icc (hu i)
    rwa [Finset.mem_Icc] at this
  have hlt : ∀ i : Fin d, (u i).natAbs - 1 < d := by
    intro i
    have := hIcc i
    omega
  have hre : ∑ i, tot s ((u i).natAbs - 1) * 2⁻¹ = ma := by
    rw [hma, ← sum_tot s 2⁻¹]
    exact sum_natAbs_eq hu hinj (fun v => tot s (v - 1) * 2⁻¹)
  have hterm : ∀ i : Fin d, x i - tot s ((u i).natAbs - 1) * 2⁻¹ =
      if u i < 0 then -(tot s ((u i).natAbs - 1)) else 0 := by
    intro i
    have hne : u i ≠ 0 := by
      have := hIcc i
      omega
    rw [hxu i]
    split_ifs with hneg
    · rw [emb_neg s hneg]
      have h22 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (-(tot s ((u i).natAbs - 1))) * h22
    · have hpos : 0 < u i := by omega
      rw [emb_pos s hpos, sub_self]
  have hsumT : ∑ i ∈ Finset.univ.filter (fun i : Fin d => u i < 0),
      tot s ((u i).natAbs - 1) = ma - ∑ i, x i := by
    have h1 : ∑ i, (x i - tot s ((u i).natAbs - 1) * 2⁻¹) = ∑ i, x i - ma := by
      rw [Finset.sum_sub_distrib, hre]
    have h3 : ∑ i, (if u i < 0 then -(tot s ((u i).natAbs - 1)) else 0) = ∑ i, x i - ma :=
      (Finset.sum_congr rfl fun i _ => (hterm i).symm).trans h1
    rw [← Finset.sum_filter, Finset.sum_neg_distrib] at h3
    linear_combination -h3
  -- the subset of `A` at the negative positions
  have hinjT : Set.InjOn (fun i : Fin d => tot s ((u i).natAbs - 1))
      (Finset.univ.filter (fun i : Fin d => u i < 0) : Finset (Fin d)) := by
    intro i _ j _ hij
    have hij' : tot s ((u i).natAbs - 1) = tot s ((u j).natAbs - 1) := hij
    have h1 := tot_inj s hs (hlt i) (hlt j) hij'
    have hi := hIcc i
    have hj := hIcc j
    have h2' : (u i).natAbs = (u j).natAbs := by omega
    apply hinj
    show |u i| = |u j|
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h2']
  obtain ⟨T, hT⟩ : ∃ T, T = (Finset.univ.filter (fun i : Fin d => u i < 0)).image
      (fun i => tot s ((u i).natAbs - 1)) := ⟨_, rfl⟩
  have hsub : T ⊆ A := by
    intro y hy
    rw [hT] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact tot_mem s A hsA (hlt i)
  have hnegα : ∀ i : Fin d, i.val < α → u i < 0 := by
    intro i hi
    have h := mem_I.1 (hu i)
    rw [ite_eq_left hi] at h
    have := ell_pos (α := α) (δ := δ) hi
    omega
  have hcardα : (Finset.univ.filter (fun i : Fin d => i < (⟨α, hP.lt⟩ : Fin d))).card = α := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hTcard : α ≤ T.card := by
    rw [hT, Finset.card_image_of_injOn hinjT, ← hcardα]
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hnegα i (Fin.lt_def.1 hi.2)⟩
  have hmemS : ∑ y ∈ T, y ∈ sumsGE α A := by
    unfold sumsGE
    exact Finset.mem_image.2
      ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hTcard⟩, rfl⟩
  have hTsum : ∑ y ∈ T, y = ma - ∑ i, x i := by
    rw [hT, Finset.sum_image hinjT]
    exact hsumT
  have hmemC : ∑ i, x i ∈ C₀ := by
    rw [hC₀]
    refine Finset.mem_image.2 ⟨∑ y ∈ T, y, hmemS, ?_⟩
    rw [hTsum]
    ring
  exact hprod (Finset.prod_eq_zero hmemC (sub_self _))

/-- **Core**: for parameters `Params d α δ n` with `n < p`, the sums of the subsets of `A` with at
least `α` elements take more than `n` values. -/
theorem core {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d α δ n : ℕ} (hP : Params d α δ n) (hn : n < p)
    (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A) (hcard : A.card = d) :
    n < (sumsGE α A).card := by
  subst hcard
  have h2d : 2 * A.card < p := two_card_lt hA
  exact core_aux hp2 hP (keyCoeff hP hn h2d) A hA (fun i => (A.equivFin.symm i : ZMod p))
    (fun i j h => A.equivFin.symm.injective (Subtype.ext h)) (fun i => (A.equivFin.symm i).2)

/- ### The theorem for every `α` -/

lemma neg_eq_self_zmod_two : ∀ b : ZMod 2, -b = b := by decide

lemma sumsGE_anti {p : ℕ} {α β : ℕ} (h : α ≤ β) (A : Finset (ZMod p)) :
    sumsGE β A ⊆ sumsGE α A := by
  unfold sumsGE
  refine Finset.image_subset_image fun S hS => ?_
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, h.trans hS.2⟩

/-- **Balandraud's addition theorem** (arXiv:1702.06419, Theorem 2), division-free form: if
`A ∩ (-A) = ∅`, `α ≤ |A|` and `N = |A|(|A|+1)/2 - α(α+1)/2`, then the sums of the subsets of `A`
with at least `α` elements take at least `min(p, N + 1)` values. -/
theorem card_sumsGE {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A)
    {α N : ℕ} (hα : α ≤ A.card) (hN : 2 * N + α * (α + 1) = A.card * (A.card + 1)) :
    min p (N + 1) ≤ (sumsGE α A).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2le : 2 ≤ p := hp.two_le
  rcases Nat.lt_or_ge α A.card with hlt | hge
  · have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
      apply hA a ha
      rw [neg_eq_self_zmod_two a]
      exact ha
    rcases Nat.lt_or_ge N p with hNp | hNp
    · have hP : Params A.card α 0 N := ⟨hlt, Nat.zero_le _, by omega⟩
      have hc := core hp2 hP hNp A hA rfl
      exact (min_le_right _ _).trans (Nat.succ_le_of_lt hc)
    · have hd2 : 2 * p ≤ A.card * (A.card + 1) := by omega
      obtain ⟨α', δ', hP'⟩ := exists_params hp2le hd2
      have hlt' : p - 1 < p := by omega
      have hc := core hp2 hP' hlt' A hA rfl
      have hαα' : α ≤ α' := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 := hP'.eq
        have h2 := hP'.le
        have h3 : (α' + 1) * (α' + 2) ≤ α * (α + 1) := Nat.mul_le_mul hcon (by omega)
        have h4 : (α' + 1) * (α' + 2) = α' * (α' + 1) + 2 * α' + 2 := by ring
        omega
      have hsub := Finset.card_le_card (sumsGE_anti hαα' A)
      exact (min_le_left _ _).trans (by omega)
  · have hαeq : α = A.card := le_antisymm hα hge
    have hN0 : N = 0 := by
      subst hαeq
      omega
    have hmem : ∑ x ∈ A, x ∈ sumsGE α A := by
      unfold sumsGE
      exact Finset.mem_image.2
        ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl A), hα⟩, rfl⟩
    have hpos : 1 ≤ (sumsGE α A).card := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hN0]
    exact (min_le_right _ _).trans hpos

end Balandraud.Addition

/- ## The two statements -/

namespace Balandraud.Addition

theorem addition_nonempty : statement_nonempty := by
  intro p hp A hA
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]
    simp
  · have hns : nsums A = sumsGE 1 A := by
      unfold nsums sumsGE
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.one_le_card]
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self A.card
    have h2 : 1 * (1 + 1) ≤ A.card * (A.card + 1) := Nat.mul_le_mul hpos (by omega)
    have key := card_sumsGE hp A hA (α := 1) (N := r - 1) hpos (by omega)
    have hdiv : A.card * (A.card + 1) / 2 = r := by omega
    have hr1 : r - 1 + 1 = r := by omega
    rw [hns, hdiv]
    rwa [hr1] at key

theorem addition : statement := by
  intro p hp A hA
  have hs : sums A = sumsGE 0 A := by
    unfold sums sumsGE
    congr 1
    ext S
    simp
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self A.card
  have key := card_sumsGE hp A hA (α := 0) (N := r) (Nat.zero_le _) (by omega)
  have hdiv : A.card * (A.card + 1) / 2 = r := by omega
  rw [hs, hdiv, add_comm]
  exact key

end Balandraud.Addition
end

section
-- BalFinal.lean
namespace ESS

theorem bal_proved : BalandraudAddition :=
  _root_.Balandraud.Addition.addition_nonempty

theorem bal_all (p : ℕ) (hp : p.Prime) (B : Finset (ZMod p))
    (hn : ∀ b ∈ B, -b ∉ B) :
    min p (ESS.tri B.card + 1) ≤ B.subsetSum.card := by
  rw [Nat.add_comm (ESS.tri B.card) 1]
  exact _root_.Balandraud.Addition.addition p hp B hn

end ESS
end

section
-- MWidth.lean
open Real Filter
namespace ESS.Multi

noncomputable def width (X : ℕ) : ℝ :=
  Real.sqrt ((X : ℝ) * Real.sqrt X * log X)

def Supply : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ x₀ : ℕ, ∀ X : ℕ, x₀ ≤ X →
    Chebyshev.theta (X : ℝ) - Chebyshev.theta ((X : ℝ) - width X) ≤ 3 * width X ∧
    D * width X / 2 ≤ Chebyshev.theta (X : ℝ) - Chebyshev.theta ((X : ℝ) - D * width X)

end ESS.Multi
end

section
-- MSupply.lean
open Real Filter
namespace ESS.Multi

private lemma width_bounds (X : ℕ) (hlog : 1 ≤ log (X : ℝ)) :
    let y := (X : ℝ) ^ (1 / 8 : ℝ)
    y ^ 6 ≤ width X ∧ width X ≤ 2 * y ^ 7 := by
  let y := (X : ℝ) ^ (1 / 8 : ℝ)
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have ey : (X : ℝ) * √(X : ℝ) = y ^ 12 := by
    unfold y
    rw [← Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]
    rw [show (1 / 8 : ℝ) * ((12:ℕ):ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num)
      (by norm_num), Real.rpow_one]
  have hlog' : log (X : ℝ) ≤ 4 * y ^ 2 := by
    refine (Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 4 by norm_num)).trans_eq ?_
    unfold y
    rw [← Real.rpow_mul_natCast hx, show (1/8:ℝ) * ((2:ℕ):ℝ) = 1/4 by norm_num]
    ring
  change y ^ 6 ≤ width X ∧ width X ≤ 2 * y ^ 7
  unfold width
  rw [ey]
  constructor
  · apply Real.le_sqrt_of_sq_le
    calc
      (y^6)^2 = y^12 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  · apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      y^12 * log (X:ℝ) ≤ y^12 * (4*y^2) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = (2*y^7)^2 := by ring

private lemma theta_err {C K : ℝ}
    (hK : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ K * Real.sqrt x)
    {x : ℝ} (hx : 1 ≤ x)
    (h : |Chebyshev.psi x - x| ≤ C * x ^ (5 / 8 : ℝ)) :
    |Chebyshev.theta x - x| ≤ (C + |K|) * x ^ (5 / 8 : ℝ) := by
  have hs : √x ≤ x ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hk : Chebyshev.psi x - Chebyshev.theta x ≤ |K| * x ^ (5 / 8 : ℝ) :=
    (hK x).trans (mul_le_mul (le_abs_self K) hs (Real.sqrt_nonneg x) (abs_nonneg _))
  have h0 : 0 ≤ |K| * x ^ (5 / 8 : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith only [hl, hk],
    by linarith only [hu, Chebyshev.theta_le_psi x, h0]⟩

lemma supply (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
    |Chebyshev.psi x - x| ≤ C * Real.rpow x (5 / 8 : ℝ)) : Supply := by
  obtain ⟨C, hC, hc⟩ := h
  obtain ⟨K, hk⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨A, ha⟩ := eventually_atTop.1 hc
  intro D hD
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    obtain ⟨n,hn⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn.le.trans (Nat.cast_le.mpr hm)
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 8)).comp hn
  apply eventually_atTop.1
  filter_upwards [hn.eventually (eventually_ge_atTop 2),
    hn.eventually (eventually_ge_atTop (2*A)),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1),
    hy.eventually (eventually_ge_atTop (4*D)),
    hy.eventually (eventually_ge_atTop (4*(C+|K|)))] with X hx2 hxA hxlog hyD hyC
  let y := (X:ℝ) ^ (1 / 8 : ℝ)
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx _
  have hw := width_bounds X hxlog
  have hw0 : 0 ≤ width X := Real.sqrt_nonneg _
  have hwD : width X ≤ D * width X := by
    exact le_mul_of_one_le_left hw0 hD
  have hu : D * width X ≤ (X : ℝ) / 2 := by
    calc
      D * width X ≤ D * (2*y^7) := mul_le_mul_of_nonneg_left hw.2 (by linarith)
      _ = (4*D)*y^7/2 := by ring
      _ ≤ y*y^7/2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hyD (by positivity)) (by norm_num)
      _ = y^8/2 := by ring
      _ = (X:ℝ)/2 := by
        unfold y
        rw [← Real.rpow_mul_natCast hx]
        norm_num
  have he : ∀ z : ℝ, (X : ℝ)/2 ≤ z → z ≤ (X : ℝ) →
      |Chebyshev.theta z - z| ≤ width X / 4 := by
    intro z hz hzx
    have hz1 : 1 ≤ z := by linarith only [hx2,hz]
    have hza : A ≤ z := by linarith only [hxA,hz]
    calc
      _ ≤ (C + |K|) * z ^ (5 / 8 : ℝ) := theta_err hk hz1 (ha z hza)
      _ ≤ (C + |K|) * (X:ℝ) ^ (5 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hzx (by norm_num)) (by positivity)
      _ = (4*(C+|K|)) * y^5 / 4 := by
        unfold y
        rw [← Real.rpow_mul_natCast hx, show (1/8:ℝ) * ((5:ℕ):ℝ) = 5/8 by norm_num]
        ring
      _ ≤ y * y^5 / 4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hyC (by positivity)) (by norm_num)
      _ = y^6 / 4 := by ring
      _ ≤ width X / 4 := div_le_div_of_nonneg_right hw.1 (by norm_num)
  obtain ⟨hl0, hu0⟩ := abs_le.mp (he (X:ℝ) (by linarith) le_rfl)
  obtain ⟨hl1, _⟩ := abs_le.mp (he ((X:ℝ) - width X) (by linarith) (by linarith))
  obtain ⟨_, hu2⟩ := abs_le.mp (he ((X:ℝ) - D * width X) (by linarith) (by linarith))
  exact ⟨by linarith only [hl1, hu0, hw0], by linarith only [hl0, hu2, hwD]⟩


end ESS.Multi
end

section
-- MOptimal.lean
open Finset
namespace ESS.Multi

private lemma optimal_cover (d n x : ℕ) (hx : x ≤ total n d) :
    ∃ I ⊆ range n, (∑ i ∈ I, (i / d + 1)) = x := by
  induction n generalizing x with
  | zero =>
    have hzero : x = 0 := by simpa [total] using hx
    exact ⟨∅,empty_subset _,by simp [hzero]⟩
  | succ n ih =>
    rw [range_add_one]
    by_cases h : x ≤ total n d
    · obtain ⟨I,hI,hxI⟩ := ih _ h
      exact ⟨I,hI.trans (subset_insert n _),hxI⟩
    · have htotal : n ≤ total n d := by
        calc
          n = ∑ _i ∈ range n, 1 := by simp
          _ ≤ _ := sum_le_sum fun i _ => Nat.le_add_left 1 (i / d)
      have he : total (n + 1) d = total n d + (n / d + 1) := by
        unfold total
        rw [sum_range_succ]
      have hstep := Nat.div_le_self n d
      obtain ⟨I,hI,hxI⟩ := ih (x - (n / d + 1)) (by omega)
      have hni : n ∉ I := fun hi => (Nat.lt_irrefl n) (mem_range.mp (hI hi))
      refine ⟨insert n I,insert_subset_insert n hI,?_⟩
      rw [sum_insert hni,hxI]
      omega

theorem optimal (n d : ℕ) (hd : 0 < d) :
    mult (range n) (fun i => i / d + 1) d ∧
    sums (range n) (fun i => i / d + 1) 0 = Icc 1 (total n d) ∧
    primes (range n) (fun i => i / d + 1) 0 = Nat.primesLE (total n d) := by
  have hs : sums (range n) (fun i => i / d + 1) 0 = Icc 1 (total n d) := by
    ext x
    rw [mem_sums,mem_Icc]
    constructor
    · rintro ⟨I,hI,hne,rfl⟩
      rw [zero_add]
      exact ⟨sum_pos (fun i _ => Nat.succ_pos (i / d)) hne,
        sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => Nat.zero_le _)⟩
    · rintro ⟨h1,hx⟩
      obtain ⟨I,hI,hxI⟩ := optimal_cover d n x hx
      refine ⟨I,hI,nonempty_iff_ne_empty.mpr ?_,by rw [zero_add,hxI]⟩
      rintro rfl
      rw [sum_empty] at hxI
      omega
  refine ⟨?_,hs,?_⟩
  · intro v
    refine le_trans ?_ (card_range d).le
    apply card_le_card_of_injOn (fun i => i % d)
    · intro i _
      exact mem_range.mpr (Nat.mod_lt i hd)
    · intro i hi j hj he
      change i % d = j % d at he
      have eq : i / d = j / d :=
        Nat.add_right_cancel ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      calc
        i = d * (i / d) + i % d := (Nat.div_add_mod i d).symm
        _ = d * (j / d) + j % d := by rw [eq,he]
        _ = j := Nat.div_add_mod j d
  · ext p
    rw [mem_primes,hs,Nat.mem_primesLE]
    constructor
    · rintro ⟨x,hx,hp,hdv,hx0⟩
      exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hdv).trans (mem_Icc.mp hx).2,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨p,mem_Icc.mpr ⟨hp.pos,hle⟩,hp,dvd_refl p,hp.ne_zero⟩

end ESS.Multi
end

section
-- MPrime.lean
open Finset Real Chebyshev
namespace ESS.Multi
noncomputable section

def gap (X : ℕ) (P : Finset ℕ) := Nat.primesLE X \ P

def loss (X : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ gap X P, log (p:ℝ)*((X:ℝ)-p)

def near (X : ℕ) (P : Finset ℕ) (C : ℝ) : Prop :=
  ((Nat.primesLE X).card : ℝ) ≤ (P.card:ℝ) + C * (width X / log (X:ℝ)) ∧
    ∃ p ∈ P, (X:ℝ) ≤ (p:ℝ) + C * width X

def Strong : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (A : Finset ℕ) (a : ℕ → ℕ) (t d : ℕ),
    n₀ ≤ A.card → 1 ≤ d → d ≤ A.card → (∀ i ∈ A, 0 < a i) → mult A a d →
      near (total A.card d) (primes A a t) C

lemma width_sq (X : ℕ) : width X ^ 2 = (X:ℝ) * Real.sqrt X * log X :=
  Real.sq_sqrt (mul_nonneg (by positivity) (logNat_nn X))

lemma width_pos {X : ℕ} (hX : 2 ≤ X) : 0 < width X := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have := Real.log_pos hx
  unfold width
  positivity

lemma sqrt_width {X : ℕ} (hX : 2 ≤ X) :
    Real.sqrt X ≤ 2 * (width X / log (X:ℝ)) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hl := Real.log_pos hx
  have hs : 0 < Real.sqrt X := by positivity
  have h : log X ≤ 4 * Real.sqrt X := by
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by positivity)] at this
    linarith
  rw [← mul_div_assoc,le_div_iff₀ hl]
  have hw := width_pos hX
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity),mul_pow,width_sq]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (X:ℝ) * log X by positivity)]

variable {X : ℕ} {P : Finset ℕ} {K D : ℝ}

def window (X : ℕ) (w : ℝ) := Nat.primesLE X \ Nat.primesLE ⌊(X:ℝ)-w⌋₊

lemma win_log (X : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (∑ p ∈ window X w, log (p:ℝ)) = theta (X:ℝ) - theta ((X:ℝ)-w) := by
  have h : ⌊(X:ℝ)-w⌋₊ ≤ X := by
    simpa using Nat.floor_mono (show (X:ℝ)-w ≤ X by linarith)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE, window,
    sum_sdiff_eq_sub (Nat.primesLE_mono h)]

lemma gap_log (hX : 2 ≤ X) (hl : loss X P ≤ K * width X ^ 2)
    (hw : theta (X:ℝ) - theta ((X:ℝ) - width X) ≤ 3 * width X) :
    ∑ p ∈ gap X P, log (p:ℝ) ≤ (K+3)*width X := by
  have hwp := width_pos hX
  let F := gap X P \ window X (width X)
  have hf (p : ℕ) (hp : p ∈ F) : log (p:ℝ) * width X ≤ log (p:ℝ) * ((X:ℝ)-p) := by
    obtain ⟨hg,ho⟩ := mem_sdiff.mp hp
    have hu := (mem_sdiff.mp hg).1
    have ha : p ∈ Nat.primesLE ⌊(X:ℝ)-width X⌋₊ := by
      by_contra hh
      exact ho (mem_sdiff.mpr ⟨hu,hh⟩)
    have he := (Nat.le_floor_iff' (Nat.prime_of_mem_primesLE hu).ne_zero).mp (Nat.le_of_mem_primesLE ha)
    exact mul_le_mul_of_nonneg_left (by linarith) (logNat_nn _)
  have hsum : (∑ p ∈ F, log (p:ℝ))*width X ≤ loss X P := by
    rw [sum_mul]
    refine (sum_le_sum hf).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
    intro p hp _
    exact mul_nonneg (logNat_nn _) (sub_nonneg.mpr
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)))
  have hfar : (∑ p ∈ F, log (p:ℝ)) ≤ K * width X := by
    apply le_of_mul_le_mul_right _ hwp
    rw [mul_assoc,← sq]
    exact hsum.trans hl
  have hs : gap X P ⊆ F ∪ window X (width X) := by
    intro p hp
    by_cases h : p ∈ window X (width X)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have ha := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => logNat_nn i)
  have hd : Disjoint F (window X (width X)) := sdiff_disjoint
  rw [sum_union hd,win_log X hwp.le] at ha
  linarith

lemma gap_card (hX : 2 ≤ X) (hs : ∑ p ∈ gap X P, log (p:ℝ) ≤ (K+3)*width X) :
    ((Nat.primesLE X).card:ℝ) ≤ (P.card:ℝ)+(2*K+8)*(width X/log (X:ℝ)) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hl := Real.log_pos hx
  let B := Icc 1 ⌊Real.sqrt X⌋₊
  let F := gap X P \ B
  have hb : (B.card:ℝ) ≤ 2 * (width X / log (X:ℝ)) := by
    apply le_trans _ (sqrt_width hX)
    simpa [B,Nat.card_Icc] using Nat.floor_le (Real.sqrt_nonneg (X:ℝ))
  have hq (p : ℕ) (hp : p ∈ F) : log (X:ℝ) ≤ 2*log (p:ℝ) := by
    obtain ⟨hg,hb'⟩ := mem_sdiff.mp hp
    have hu := (mem_sdiff.mp hg).1
    have h : Real.sqrt X < (p:ℝ) := by
      by_contra! hh
      exact hb' (mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hu).pos,Nat.le_floor hh⟩)
    have hlog := Real.log_le_log (show 0 < Real.sqrt X by positivity) h.le
    rw [Real.log_sqrt (by positivity)] at hlog
    linarith
  have hf : (F.card:ℝ) ≤ (2*K+6)*(width X/log (X:ℝ)) := by
    have h := sum_le_sum hq
    rw [sum_const,nsmul_eq_mul,← mul_sum] at h
    have hs' : ∑ p ∈ F, log (p:ℝ) ≤ (K+3)*width X :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => logNat_nn i)).trans hs
    rw [← mul_div_assoc,le_div_iff₀ hl]
    linarith
  have h1 : (Nat.primesLE X).card ≤ (gap X P).card + P.card := card_le_card_sdiff_add_card
  have h2 : (gap X P).card ≤ F.card + B.card := card_le_card_sdiff_add_card
  have h3 : ((Nat.primesLE X).card:ℝ) ≤ F.card + (B.card:ℝ) + P.card := by
    exact_mod_cast (show (Nat.primesLE X).card ≤ F.card+B.card+P.card by omega)
  linarith only [h3,hb,hf]

lemma from_loss (hs : Supply) (hK : 0 ≤ K) :
    ∃ x₀ : ℕ, ∀ X : ℕ, x₀ ≤ X → ∀ P : Finset ℕ, loss X P ≤ K * width X ^ 2 →
      near X P (2*K+8) := by
  let D := 2*K+8
  have hd : 1 ≤ D := by unfold D; linarith
  obtain ⟨x₀,h⟩ := hs D hd
  refine ⟨max 2 x₀,?_⟩
  intro X hx P hl
  obtain ⟨hX,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hu,hlo⟩ := h X hx'
  have hw := width_pos hX
  have hm := gap_log hX hl hu
  refine ⟨gap_card hX hm,?_⟩
  by_contra! hc
  have hsub : window X (D * width X) ⊆ gap X P := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
    refine mem_sdiff.mpr ⟨hp1,?_⟩
    intro hpr
    have h' : (p:ℝ) + D*width X < X := hc p hpr
    exact hp2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith),Nat.prime_of_mem_primesLE hp1⟩)
  have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => logNat_nn i)
  rw [win_log X (mul_nonneg (by linarith : 0 ≤ D) hw.le)] at hle
  dsimp [D] at hlo hle
  linarith only [hm,hle,hlo,hw]

end
end ESS.Multi
end

section
-- MArith.lean
open Finset
namespace ESS.Multi

lemma two_tri (l : ℕ) : 2 * tri l = l * (l+1) := by
  unfold tri
  rcases Nat.even_or_odd l with ⟨k,h⟩ | ⟨k,h⟩
  · rw [h,← two_mul, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have e : l+1 = 2*(k+1) := by omega
    rw [e, mul_left_comm l, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma tri_next (l : ℕ) : tri (l+1) = tri l + (l+1) := by
  nlinarith [two_tri l, two_tri (l+1)]

lemma tangent (l b : ℕ) : (l+1)*b ≤ tri b + tri l := by
  rcases le_or_gt b l with h|h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    have hq : b*b + l*l + l ≥ 2*b*l+b := by rw [hr]; nlinarith
    nlinarith [two_tri l, two_tri b]
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
    have hq : b*b + l*l + l ≥ 2*b*l+b := by rw [hr]; nlinarith
    nlinarith [two_tri l, two_tri b]

lemma total_spec (n d : ℕ) (hd : 0 < d) :
    total n d + d * tri (n/d) = (n/d+1)*n := by
  induction n with
  | zero => simp [total,tri]
  | succ n ih =>
    have ht : total (n+1) d = total n d + (n/d+1) := by simp only [total, sum_range_succ]
    have hlo : n/d ≤ (n+1)/d := Nat.div_le_div_right (by omega)
    have hx : n < (n/d+1)*d := by
      have hm := Nat.mod_add_div n d
      have h' := Nat.mod_lt n hd
      nlinarith
    by_cases h : n+1 < (n/d+1)*d
    · have hu := (Nat.div_lt_iff_lt_mul hd).mpr h
      have he : (n+1)/d = n/d := by omega
      rw [ht,he]
      nlinarith
    · have he : n+1 = (n/d+1)*d := by omega
      have hq : (n+1)/d = n/d+1 := by rw [he, Nat.mul_div_cancel _ hd]
      rw [ht,hq,tri_next]
      nlinarith

lemma total_bounds (n d : ℕ) (hd : 0 < d) :
    n ≤ total n d ∧ n^2 ≤ 2*d*total n d ∧ (n/d+1)^2 ≤ 8*total n d+1 := by
  have hu : n ≤ total n d := by
    calc
      n = ∑ _i ∈ range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le (i / d))
  have ht := total_spec n d hd
  have he := congrArg (fun j : ℕ => d*j) (two_tri (n/d))
  have hn : d*(n/d) ≤ n := Nat.mul_div_le n d
  have hk : (n/d+1)*n ≤ 2 * total n d := by nlinarith [Nat.mul_le_mul_right (n/d+1) hn]
  have hq : n ≤ d*(n/d+1) := by
    nlinarith [Nat.mod_add_div n d, Nat.mod_lt n hd]
  have hnq : n/d ≤ n := Nat.div_le_self n d
  refine ⟨hu,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_left d hk, Nat.mul_le_mul_right n hq]
  · nlinarith [Nat.mul_le_mul_right (n/d+1) hnq]

lemma total_one (n : ℕ) : total n 1 = tri n := by
  have := total_spec n 1 (by decide)
  rw [Nat.div_one, one_mul] at this
  nlinarith [two_tri n]

end ESS.Multi
end

section
-- MClass.lean
open Finset
open scoped Pointwise
namespace ESS.Multi
noncomputable section

variable {p : ℕ} [NeZero p]

def fiber (A : Finset ℕ) (f : ℕ → ZMod p) (s : ZMod p) : Finset ℕ := A.filter (fun i => f i = s)
def mass (A : Finset ℕ) (f : ℕ → ZMod p) (d : ℕ) :=
  ∑ s ∈ (univ : Finset (ZMod p)).erase 0, min d (fiber A f s).card

lemma pick_row (A : Finset ℕ) (f : ℕ → ZMod p) (d : ℕ) :
    ∃ B ⊆ A, (∀ i ∈ B, f i ≠ 0) ∧ Set.InjOn f ↑B ∧
      mass A f (d+1) = B.card + mass (A \ B) f d := by
  let K := (A.image f).erase 0
  have rep (s : ZMod p) : ∃ i : ℕ, s ∈ K → i ∈ A ∧ f i = s := by
    by_cases hs : s ∈ K
    · obtain ⟨i,h1,h2⟩ := mem_image.mp (mem_of_mem_erase hs)
      exact ⟨i,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,fun h => False.elim (hs h)⟩
  let r (s : ZMod p) := (rep s).choose
  have hr (s : ZMod p) (hs : s ∈ K) : r s ∈ A ∧ f (r s) = s := (rep s).choose_spec hs
  let B := K.image r
  have hb : B ⊆ A := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (hr s hs).1
  have hu (i : ℕ) (hi : i ∈ B) : f i ∈ K ∧ r (f i) = i := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    rw [(hr s hs).2]
    exact ⟨hs,rfl⟩
  have hin : Set.InjOn f ↑B := by
    intro i hi j hj hij
    rw [← (hu i hi).2,hij,(hu j hj).2]
  refine ⟨B,hb,fun i hi => (mem_erase.mp (hu i hi).1).1,hin,?_⟩
  have he : (∑ s ∈ (univ : Finset (ZMod p)).erase 0, (fiber B f s).card) = B.card := by
    have h := sum_fiberwise_of_maps_to (s:=B) (t:=(univ : Finset (ZMod p)).erase 0)
      (g:=f) (fun i hi => mem_erase.mpr ⟨(mem_erase.mp (hu i hi).1).1,mem_univ _⟩)
      (fun _ => (1:ℕ))
    simpa [fiber] using h
  unfold mass
  rw [← he,← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  by_cases hk : s ∈ K
  · have heq : fiber B f s = {r s} := by
      ext i
      simp only [fiber,mem_filter,mem_singleton]
      refine ⟨fun h => by rw [← h.2,(hu i h.1).2],?_⟩
      rintro rfl
      exact ⟨mem_image_of_mem r hk,(hr s hk).2⟩
    have hsub : fiber B f s ⊆ fiber A f s :=
      fun i hi => mem_filter.mpr ⟨hb (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    have hpart : fiber (A \ B) f s = fiber A f s \ fiber B f s := by
      ext i
      simp only [fiber,mem_filter,mem_sdiff]
      tauto
    have hle := card_le_card hsub
    rw [hpart,card_sdiff_of_subset hsub,heq,card_singleton]
    rw [heq,card_singleton] at hle
    omega
  · have hem (I : Finset ℕ) (hi : I ⊆ A) : fiber I f s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact hk (mem_erase.mpr ⟨(mem_erase.mp hs).1,mem_image.mpr ⟨i,hi h1,h2⟩⟩)
    rw [hem A Subset.rfl,hem B hb,hem _ sdiff_subset]
    simp

end
end ESS.Multi
end

section
-- MLayers.lean
open Finset
open scoped Pointwise
namespace ESS.Multi
noncomputable section

def AllAddition : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ B : Finset (ZMod p), (∀ b ∈ B, -b ∉ B) →
    min p (tri B.card + 1) ≤ B.subsetSum.card

variable {p : ℕ}

def pool {α : Type} [DecidableEq α] (A : Finset α) (g : α → ZMod p) (k : ℕ) :=
  (A.powerset.filter (fun S => k ≤ S.card)).image (fun S => ∑ i ∈ S, g i)

lemma empty_mem (A : Finset ℕ) (g : ℕ → ZMod p) : 0 ∈ pool A g 0 :=
  mem_image.mpr ⟨∅,by simp,by simp⟩

lemma row_sum {A B : Finset ℕ} (hb : B ⊆ A) (g : ℕ → ZMod p)
    (hi : Set.InjOn g ↑B) (k : ℕ) :
    pool (B.image g) id k + pool (A \ B) g 0 ⊆ pool A g k := by
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
  have hsb := mem_powerset.mp (mem_filter.mp hS).1
  have hya := mem_powerset.mp (mem_filter.mp hY).1
  let X := B.filter (fun i => g i ∈ S)
  have hxb : X ⊆ B := filter_subset _ _
  have he : X.image g = S := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsb h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  have hd : Disjoint X Y := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hya hy)).2 (hxb hx))
  have hk := (mem_filter.mp hS).2
  rw [← he,card_image_iff.mpr (hi.mono hxb)] at hk
  refine mem_image.mpr ⟨X ∪ Y,mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (hxb.trans hb) (hya.trans sdiff_subset)),hk.trans (card_le_card subset_union_left)⟩,?_⟩
  rw [sum_union hd,← he,sum_image (hi.mono hxb)]
  rfl

lemma row_bound (hp : p.Prime) (hp2 : 2 < p) (ha : AllAddition) (hb : BalandraudAddition)
    {B : Finset ℕ} {g : ℕ → ZMod p} (hn : ∀ i ∈ B, g i ^ 2 ≠ 0)
    (hi : Set.InjOn (fun i => g i ^ 2) ↑B) {k : ℕ} (hk : k ≤ 1)
    (hs : (pool (B.image g) id k).card < p) :
    tri B.card + 1 ≤ (pool (B.image g) id k).card + k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hnp : ¬ p ∣ 2 := fun h => hp2.not_ge (Nat.le_of_dvd (by decide) h)
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnp
  have hh : Set.InjOn g ↑B := fun i hi' j hj e => hi hi' hj (congrArg (· ^ 2) e)
  have hx : ∀ b ∈ B.image g, -b ∉ B.image g := by
    intro b h h'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,he⟩ := mem_image.mp h'
    have heq : j = i := hi hj hi' (by simp only [he,neg_sq])
    subst j
    have hz : (2:ZMod p) * g i = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he
    exact hn i hi' (by simp [(mul_eq_zero.mp hz).resolve_left h2])
  have hcard := card_image_iff.mpr hh
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · have he : pool (B.image g) id 0 = (B.image g).subsetSum := by
      ext x
      simp [pool,mem_subsetSum_iff]
    rw [he] at hs ⊢
    have h := ha p hp _ hx
    rw [hcard] at h
    omega
  · have he : pool (B.image g) id 1 =
        (((B.image g).powerset.filter (·.Nonempty)).image (fun S => ∑ x ∈ S, x)) := by
      simp only [pool,Nat.one_le_iff_ne_zero,card_ne_zero,id_eq]
    rw [he] at hs ⊢
    have h := hb p hp _ hx
    rw [hcard] at h
    unfold tri
    omega

variable [NeZero p]

lemma grow (hp : p.Prime) (hp2 : 2 < p) (ha : AllAddition) (hb : BalandraudAddition)
    (l d : ℕ) (A : Finset ℕ) (g : ℕ → ZMod p) (k : ℕ) (hk : k ≤ 1)
    (hs : (pool A g k).card < p) :
    (l+1)*mass A (fun i => g i ^ 2) d + 1 ≤ (pool A g k).card + d*tri l + k := by
  induction d generalizing A k with
  | zero =>
    simp only [mass,zero_min,sum_const_zero,mul_zero,zero_add,zero_mul,add_zero]
    by_cases h : k = 0
    · subst k
      exact (card_pos.mpr ⟨0,empty_mem A g⟩).trans_le (Nat.le_add_right _ _)
    · omega
  | succ d ih =>
    obtain ⟨B,hsub,hn,hi,he⟩ := pick_row A (fun i => g i ^ 2) d
    rw [he, Nat.mul_add, Nat.succ_mul d (tri l)]
    rcases B.eq_empty_or_nonempty with rfl|hne
    · simp only [card_empty,mul_zero,zero_add,sdiff_empty]
      have := ih A k hk hs
      omega
    let U := pool (B.image g) id k
    let V := pool (A \ B) g 0
    obtain ⟨i,hi'⟩ := hne
    have hu : U.Nonempty := by
      refine ⟨_,mem_image.mpr ⟨{g i},mem_filter.mpr ⟨mem_powerset.mpr
        (singleton_subset_iff.mpr (mem_image_of_mem g hi')),by simpa using hk⟩,rfl⟩⟩
    have hv : V.Nonempty := ⟨_,empty_mem _ _⟩
    have hin : Set.InjOn g ↑B := fun i hx j hy e => hi hx hy (congrArg (· ^ 2) e)
    have hcd : min p (U.card + V.card - 1) ≤ (pool A g k).card :=
      (ZMod.cauchy_davenport hp hu hv).trans (card_le_card (row_sum hsub g hin k))
    have iu := hu.card_pos
    have iv := hv.card_pos
    have h1 : tri B.card + 1 ≤ U.card + k := row_bound hp hp2 ha hb hn hi hk (by change U.card < p; omega)
    have h0 : (l+1)*mass (A \ B) (fun i => g i ^ 2) d + 1 ≤ V.card + d*tri l + 0 :=
      ih _ 0 (by decide) (by change V.card < p; omega)
    have := tangent l B.card
    omega

lemma mass_le (hp : p.Prime) (hp2 : 2 < p) (ha : AllAddition) (hb : BalandraudAddition)
    (l d : ℕ) {A : Finset ℕ} {a : ℕ → ℕ} {t : ℕ} (hpos : ∀ i ∈ A, 0 < a i)
    (hmiss : p ∉ primes A a t) :
    (l+1)*mass A (fun i => (a i : ZMod p)^2) d ≤ p + d*tri l := by
  have hn : -(t:ZMod p) ∉ pool A (fun i => (a i : ZMod p)) 1 := by
    intro h
    obtain ⟨I,hI,he⟩ := mem_image.mp h
    have hia := mem_powerset.mp (mem_filter.mp hI).1
    have hne := card_pos.mp (mem_filter.mp hI).2
    have hsum : 0 < ∑ i ∈ I, a i := sum_pos (fun i hi => hpos i (hia hi)) hne
    refine hmiss (mem_primes.mpr ⟨_,mem_sums.mpr ⟨I,hia,hne,rfl⟩,hp,
      (ZMod.natCast_eq_zero_iff _ p).mp ?_,by omega⟩)
    rw [Nat.cast_add,Nat.cast_sum,he,add_neg_cancel]
  have hc := card_lt_univ_of_notMem hn
  rw [ZMod.card] at hc
  have h := grow hp hp2 ha hb l d _ _ 1 le_rfl hc
  omega

end
end ESS.Multi
end

section
-- MCharge.lean
open Finset Real
namespace ESS.Multi
noncomputable section

def cross (A : Finset ℕ) (a : ℕ → ℕ) (p i : ℕ) : ℕ :=
  (A.filter (fun j => a i ≠ a j ∧ a i ^ 2 % p = a j ^ 2 % p)).card

def zeros (A : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  (A.filter (fun j => a j ^ 2 % p = 0)).card

def charge (A : Finset ℕ) (a : ℕ → ℕ) (p d : ℕ) : ℕ :=
  d * zeros A a p + ∑ i ∈ A, cross A a p i

variable {A : Finset ℕ} {a : ℕ → ℕ} {p d t : ℕ}

lemma truncated (hm : mult A a d) [NeZero p] :
    d*A.card ≤ d*mass A (fun i => (a i : ZMod p)^2) d + charge A a p d := by
  let f := fun i => (a i : ZMod p)^2
  have hz : zeros A a p = (fiber A f 0).card := by
    have h (i : ℕ) : a i ^ 2 % p = 0 ↔ f i = 0 := by
      rw [← ZMod.val_natCast,Nat.cast_pow]
      exact ⟨fun h => ZMod.val_injective p (by simpa [f] using h),fun h => by change (f i).val = 0; simp [h]⟩
    simp only [zeros,fiber,h]
  have h1 (s : ZMod p) :
      d*(fiber A f s).card ≤ d * min d (fiber A f s).card + ∑ i ∈ fiber A f s, cross A a p i := by
    let F := fiber A f s
    by_cases hc : F.card ≤ d
    · rw [min_eq_right hc]
      exact Nat.le_add_right _ _
    have hh (i : ℕ) (hi : i ∈ F) : F.card - d ≤ cross A a p i := by
      let L := A.filter (fun j => a j = a i)
      let R := A.filter (fun j => a i ≠ a j ∧ a i ^ 2 % p = a j ^ 2 % p)
      have hsub : F ⊆ L ∪ R := by
        intro j hj
        obtain ⟨hj',he⟩ := mem_filter.mp hj
        by_cases he' : a j = a i
        · exact mem_union_left _ (mem_filter.mpr ⟨hj',he'⟩)
        have hf : f i = f j := (mem_filter.mp hi).2.trans he.symm
        have hmod := congrArg ZMod.val hf
        simp only [f,← Nat.cast_pow,ZMod.val_natCast] at hmod
        exact mem_union_right _ (mem_filter.mpr ⟨hj',Ne.symm he',hmod⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have hm' : L.card ≤ d := hm (a i)
      change F.card - d ≤ R.card
      omega
    have hsum := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hsum
    change d*F.card ≤ d * min d F.card + ∑ i ∈ F, cross A a p i
    rw [min_eq_left (le_of_not_ge hc)]
    have hx := (Nat.mul_le_mul_right (F.card-d) (le_of_not_ge hc)).trans hsum
    rw [Nat.mul_sub] at hx
    omega
  have htot : (∑ s : ZMod p, (fiber A f s).card) = A.card := by
    simpa [fiber] using sum_fiberwise A f (fun _ => (1:ℕ))
  have hcost : (∑ s : ZMod p, ∑ i ∈ fiber A f s, cross A a p i) = ∑ i ∈ A, cross A a p i :=
    sum_fiberwise A f (cross A a p)
  have hs := sum_le_sum (s := (univ : Finset (ZMod p)).erase 0) (fun s _ => h1 s)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hs
  rw [← sum_erase_add _ _ (mem_univ 0)] at htot hcost
  unfold charge mass
  rw [hz,← htot,mul_add,← hcost]
  change _ ≤ d * (∑ s ∈ (univ : Finset (ZMod p)).erase 0, min d (fiber A f s).card) + _
  omega

lemma charge_dist (hp : p.Prime) (hp2 : 2 < p) (ha : AllAddition) (hb : BalandraudAddition)
    (hd : 0 < d) (hm : mult A a d) (hpos : ∀ i ∈ A, 0 < a i) (hmiss : p ∉ primes A a t) :
    d * (total A.card d - p) ≤ (A.card/d+1) * charge A a p d := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h := mass_le hp hp2 ha hb (A.card/d) d hpos hmiss
  have ht := congrArg (fun x : ℕ => d*x) (total_spec A.card d hd)
  have hx := Nat.mul_le_mul_left (A.card/d+1) (truncated (p:=p) hm)
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith [Nat.mul_le_mul_left d h]

end
end ESS.Multi
end

section
-- MCost.lean
open Finset Real
namespace ESS.Multi
noncomputable section

variable {A P : Finset ℕ} {a : ℕ → ℕ} {d t : ℕ} {L : ℝ}

lemma charge_sum (hp : ∀ p ∈ P, Nat.Prime p) (hpos : ∀ i ∈ A, 0 < a i)
    (hh : ∀ i ∈ A, log (a i:ℝ) ≤ L) (hL : 0 ≤ L) :
    (∑ p ∈ P, log (p:ℝ) * (charge A a p d : ℝ)) ≤
      ((d:ℝ)*A.card + (A.card:ℝ)^2)*(2*L) := by
  have hsq (i : ℕ) (hi : i ∈ A) : log ((a i ^ 2 : ℕ):ℝ) ≤ 2*L := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    linarith [hh i hi]
  have hz (p : ℕ) : (zeros A a p : ℝ) = ∑ i ∈ A, agree p (a i ^ 2) 0 := by
    simp only [zeros,agree,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun B : Finset ℕ => (B.card:ℝ))
    ext i
    simp only [mem_filter]
    rw [Nat.zero_mod]
  have hzz : ∑ p ∈ P, log (p:ℝ) * (zeros A a p:ℝ) ≤ A.card * (2*L) := by
    simp only [hz,mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g:=fun _ => 2*L) ?_).trans_eq (by simp)
    intro i hi
    exact (diff_budget hp (pow_ne_zero 2 (hpos i hi).ne') le_rfl (Nat.zero_le _)).trans (hsq i hi)
  have hc (p i : ℕ) : (cross A a p i:ℝ) =
      ∑ j ∈ A, if a i ≠ a j then agree p (a i^2) (a j^2) else 0 := by
    simp only [cross,agree,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hcc (i : ℕ) (hi : i ∈ A) :
      ∑ p ∈ P, log (p:ℝ) * (cross A a p i:ℝ) ≤ A.card * (2*L) := by
    simp only [hc,mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g:=fun _ => 2*L) ?_).trans_eq (by simp)
    intro j hj
    by_cases he : a i = a j
    · simp [he,hL]
    simp only [ite_eq_left he]
    have hne : a i ^ 2 ≠ a j ^ 2 := by
      rcases lt_or_gt_of_ne he with e|e <;> nlinarith
    rcases le_total (a i ^ 2) (a j ^ 2) with h|h
    · exact (diff_budget hp hne h le_rfl).trans (hsq j hj)
    · exact (diff_budget hp hne le_rfl h).trans (hsq i hi)
  have hn := sum_le_sum hcc
  rw [sum_const,nsmul_eq_mul,sum_comm] at hn
  have hcz := mul_le_mul_of_nonneg_left hzz (Nat.cast_nonneg (α:=ℝ) d)
  rw [mul_sum] at hcz
  simp only [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,mul_add,mul_sum,sum_add_distrib]
  simp only [mul_left_comm (d:ℝ) (log _) _] at hcz
  linarith only [hn,hcz]

lemma dist_sum (hp : ∀ p ∈ P, Nat.Prime p) (h2 : ∀ p ∈ P, 2 < p)
    (hu : ∀ p ∈ P, p ≤ total A.card d) (hmiss : ∀ p ∈ P, p ∉ primes A a t)
    (ha : AllAddition) (hb : BalandraudAddition) (hd : 0 < d) (hm : mult A a d)
    (hpos : ∀ i ∈ A, 0 < a i) (hh : ∀ i ∈ A, log (a i:ℝ) ≤ L) (hL : 0 ≤ L) :
    (∑ p ∈ P, log (p:ℝ) * ((total A.card d:ℝ)-p)) ≤
      ((A.card/d+1:ℕ):ℝ)*(3*(total A.card d:ℝ))*(2*L) := by
  have aux (p : ℕ) (hq : p ∈ P) :
      (d:ℝ)*(log (p:ℝ)*((total A.card d:ℝ)-p)) ≤
        ((A.card/d+1:ℕ):ℝ)*(log (p:ℝ)*charge A a p d) := by
    have he := charge_dist (hp p hq) (h2 p hq) ha hb hd hm hpos (hmiss p hq)
    have hr := Nat.cast_le (α:=ℝ) |>.mpr he
    rw [Nat.cast_mul,Nat.cast_sub (hu p hq),Nat.cast_mul] at hr
    rw [mul_left_comm,mul_left_comm _ (log _) (charge _ _ _ _:ℝ)]
    exact mul_le_mul_of_nonneg_left hr (logNat_nn p)
  have hs := sum_le_sum aux
  rw [← mul_sum,← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by exact_mod_cast hd)
  have hnn := total_bounds A.card d hd
  have hnm : (d:ℝ)*A.card+(A.card:ℝ)^2 ≤ d*(3*(total A.card d:ℝ)) := by
    exact_mod_cast (show d*A.card+A.card^2 ≤ d*(3*total A.card d) by
      nlinarith [hnn.2.1, Nat.mul_le_mul_left d hnn.1])
  refine hs.trans ((mul_le_mul_of_nonneg_left (charge_sum hp hpos hh hL) (by positivity)).trans ?_)
  calc
    _ ≤ ((A.card/d+1:ℕ):ℝ)*(d*(3*(total A.card d:ℝ))*(2*L)) := by gcongr
    _ = _ := by ring

end
end ESS.Multi
end

section
-- MNorm.lean
open Finset
namespace ESS.Multi
variable {A : Finset ℕ} {a : ℕ → ℕ} {d : ℕ}

lemma normalize_multi (hA : A.Nonempty) (hp : ∀ i ∈ A, 0 < a i) (hm : mult A a d) (t : ℕ) :
    ∃ (b : ℕ → ℕ) (u : ℕ), (∀ i ∈ A, 0 < b i) ∧ mult A b d ∧ prim A b u ∧
      primes A b u ⊆ primes A a t := by
  let G := Nat.gcd t (A.gcd a)
  have ht : G ∣ t := Nat.gcd_dvd_left _ _
  have ha (i : ℕ) (hi : i ∈ A) : G ∣ a i :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hi)
  obtain ⟨j,hj⟩ := hA
  have hg := Nat.pos_of_dvd_of_pos (ha j hj) (hp j hj)
  let b := fun i => a i/G
  let u := t/G
  have hb (i : ℕ) (hi : i ∈ A) : G * b i = a i := Nat.mul_div_cancel' (ha i hi)
  have hu : G * u = t := Nat.mul_div_cancel' ht
  refine ⟨b,u,fun i hi => Nat.div_pos (Nat.le_of_dvd (hp i hi) (ha i hi)) hg,?_,?_,?_⟩
  · intro v
    apply le_trans _ (hm (G*v))
    apply card_le_card
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by rw [← he,hb i hi]⟩
  · intro p hpr hpu
    by_contra! h
    have he : G*p ∣ G := by
      apply Nat.dvd_gcd
      · exact hu ▸ mul_dvd_mul_left G hpu
      · apply Finset.dvd_gcd
        intro i hi
        exact (hb i hi) ▸ mul_dvd_mul_left G (h i hi)
    have hlt := Nat.mul_lt_mul_of_pos_left hpr.one_lt hg
    rw [Nat.mul_one] at hlt
    exact hlt.not_ge (Nat.le_of_dvd hg he)
  · intro p h
    obtain ⟨x,hx,hpr,hpx,hx0⟩ := mem_primes.mp h
    refine mem_primes.mpr ⟨G*x,?_,hpr,dvd_mul_of_dvd_right hpx G,mul_ne_zero hg.ne' hx0⟩
    obtain ⟨I,hI,hne,rfl⟩ := mem_sums.mp hx
    refine mem_sums.mpr ⟨I,hI,hne,?_⟩
    rw [mul_add,hu,mul_sum]
    exact congrArg (t + ·) (sum_congr rfl fun i hi => (hb i (hI hi)).symm)

end ESS.Multi
end

section
-- MEnd.lean
open Finset Real Filter
namespace ESS.Multi
noncomputable section

variable {A P : Finset ℕ} {a : ℕ → ℕ} {d t X : ℕ} {C : ℝ}

lemma all_loss (ha : AllAddition) (hb : BalandraudAddition) (hd : 0 < d) (hm : mult A a d)
    (hpos : ∀ i ∈ A, 0 < a i) (hn : 2 ≤ A.card) (hc : 0 < C)
    (hh : ∀ i ∈ A, log (a i:ℝ) ≤ C * (1 + log (A.card:ℝ)))
    (hl : 1 ≤ log (total A.card d:ℝ)) :
    loss (total A.card d) (primes A a t) ≤ (36*C+1) * width (total A.card d) ^ 2 := by
  let X := total A.card d
  let S := gap X (primes A a t)
  let V := S.erase 2
  have hV (p : ℕ) (hp : p ∈ V) : p ≤ X ∧ p.Prime ∧ 2 < p ∧ p ∉ primes A a t := by
    obtain ⟨h,h'⟩ := mem_erase.mp hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h'
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    exact ⟨h3,h4,lt_of_le_of_ne h4.two_le (Ne.symm h),h2⟩
  obtain ⟨ht,_,hk⟩ := total_bounds A.card d hd
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from le_trans (by omega) ht)
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hx
  have hw : (X:ℝ) ≤ width X ^ 2 := by
    rw [width_sq]
    exact (le_mul_of_one_le_right (by positivity) hs).trans (le_mul_of_one_le_right (by positivity) hl)
  have hq : ((A.card/d+1:ℕ):ℝ) ≤ 3*Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have he : ((A.card/d+1:ℕ):ℝ)^2 ≤ 8*(X:ℝ)+1 := by exact_mod_cast hk
    linarith only [he,hx]
  have hlog : log (A.card:ℝ) ≤ log (X:ℝ) := logNat_mono (by omega) ht
  have hh' (i : ℕ) (hi : i ∈ A) : log (a i:ℝ) ≤ C * (2*log (X:ℝ)) := by
    apply le_trans (hh i hi)
    exact mul_le_mul_of_nonneg_left (by change 1 ≤ log (X:ℝ) at hl; linarith) hc.le
  let f := fun p : ℕ => log (p:ℝ) * ((X:ℝ)-p)
  have hvl : ∑ p ∈ V, f p ≤ 36*C*width X^2 := by
    have hlg := logNat_nn X
    have h := dist_sum (P:=V) (fun p hp => (hV p hp).2.1) (fun p hp => (hV p hp).2.2.1)
      (fun p hp => (hV p hp).1) (fun p hp => (hV p hp).2.2.2) ha hb hd hm hpos hh' (by positivity)
    refine h.trans ?_
    calc
      _ ≤ 3*Real.sqrt X*(3*(X:ℝ))*(2*(C*(2*log (X:ℝ)))) := by gcongr
      _ = _ := by rw [width_sq]; ring
  have hsum : ∑ p ∈ S, f p ≤ (∑ p ∈ V, f p) + (X:ℝ) := by
    by_cases h : 2 ∈ S
    · rw [← sum_erase_add S f h]
      apply add_le_add le_rfl
      have h2 : log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      dsimp [f]
      norm_num
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (log_nonneg (by norm_num))).trans
        (mul_le_of_le_one_left (by positivity) h2)
    · simp only [V,erase_eq_of_notMem h]
      exact le_add_of_nonneg_right (by positivity)
  change ∑ p ∈ S, f p ≤ (36*C+1)*width X^2
  linarith only [hsum,hvl,hw]

lemma near_mono (h : near X P C) {Q : Finset ℕ} (hs : P ⊆ Q) : near X Q C := by
  obtain ⟨hc,p,hp,hu⟩ := h
  exact ⟨hc.trans (add_le_add_left (Nat.cast_le.mpr (card_le_card hs)) _),p,hs hp,hu⟩

lemma near_large (hc : 0 ≤ C) (hp : ∀ p ∈ P, Nat.Prime p) (hbig : (Nat.primesLE X).card < P.card) :
    near X P C := by
  have hw : 0 ≤ width X := Real.sqrt_nonneg _
  refine ⟨(Nat.cast_le.mpr hbig.le).trans
    (le_add_of_nonneg_right (mul_nonneg hc (div_nonneg hw (logNat_nn X)))),?_⟩
  by_contra! h
  have hs : P ⊆ Nat.primesLE X := by
    intro p hq
    refine Nat.mem_primesLE.mpr ⟨?_,hp p hq⟩
    exact Nat.cast_le (α:=ℝ) |>.mp ((le_add_of_nonneg_right (mul_nonneg hc hw)).trans (h p hq).le)
  exact hbig.not_ge (card_le_card hs)

theorem strong (ha : AllAddition) (hb : BalandraudAddition) (hs : Supply) (ht : Height) : Strong := by
  obtain ⟨C,hc,n₀,hh⟩ := ht
  obtain ⟨x₀,hx⟩ := from_loss hs (by positivity : 0 ≤ 36*C+1)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    obtain ⟨n,hn⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn.le.trans (Nat.cast_le.mpr hm)
  have he : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  obtain ⟨m,hm⟩ := eventually_atTop.1 (he.eventually (eventually_ge_atTop 1))
  refine ⟨2*(36*C+1)+8,by positivity,2+n₀+x₀+m,?_⟩
  intro A a t d hA hd hd' hp hmul
  by_cases h : (primes A a t).card ≤ (Nat.primesLE (total A.card d)).card
  · obtain ⟨b,u,hb',hm',hu,hsub⟩ :=
      normalize_multi (card_pos.mp (by omega)) hp hmul t
    have hH := hh A b u d (by omega) hd hd' hb' hm' hu ((card_le_card hsub).trans h)
    have hn := (total_bounds A.card d hd).1
    exact near_mono (hx _ (by omega) _ (all_loss ha hb hd hm' hb' (by omega) hc hH
      (hm _ (by omega)))) hsub
  · refine near_large (by positivity) ?_ (lt_of_not_ge h)
    intro p hp'
    obtain ⟨_,_,hq,_⟩ := mem_primes.mp hp'
    exact hq

end
end ESS.Multi
end

section
-- MUniform.lean
open Finset Real
namespace ESS.Multi
noncomputable section

/-- Uniform bounds for every n ≥ 2. The constant is independent of d, t, A and a. -/
def Conclusion : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (a : ℕ → ℕ) (t d : ℕ),
    2 ≤ A.card → 1 ≤ d → d ≤ A.card → (∀ i ∈ A, 0 < a i) → mult A a d →
      near (total A.card d) (primes A a t) C

lemma enlarge {X : ℕ} {P : Finset ℕ} {C D : ℝ} (h : near X P C) (he : C ≤ D) : near X P D := by
  obtain ⟨hc,p,hp,hl⟩ := h
  have hw : 0 ≤ width X := Real.sqrt_nonneg _
  exact ⟨hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (div_nonneg hw (logNat_nn X)))),
    p,hp,hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hw))⟩

lemma small_uniform {X m : ℕ} {P : Finset ℕ} (hp : P.Nonempty) (hX : 2 ≤ X) (hm : X ≤ m) :
    near X P (4*((m:ℝ)+1)) := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hw := width_pos hX
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by linarith)
  have h0 := hs.trans (sqrt_width hX)
  have hl : (1:ℝ)/2 ≤ log X := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hx]
  have hr : 1 ≤ 4 * width X := by
    have h1 := h0
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < log (X:ℝ))] at h1
    linarith
  have h2 : (X:ℝ) ≤ m := Nat.cast_le.mpr hm
  have h3 : ((Nat.primesLE X).card : ℝ) ≤ (m:ℝ)+1 := by
    have hsub : Nat.primesLE X ⊆ range (m+1) :=
      fun _ h => mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primesLE h).trans hm))
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    exact_mod_cast hcard
  obtain ⟨p,hp⟩ := hp
  refine ⟨?_,p,hp,?_⟩
  · apply h3.trans
    have h := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2*((m:ℝ)+1) by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) P.card,Nat.cast_nonneg (α:=ℝ) m]
  · have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)+1 by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem uniform (h : Strong) : Conclusion := by
  obtain ⟨C,hc,n₀,hh⟩ := h
  let m := (n₀+1)*n₀
  refine ⟨C + 4*((m:ℝ)+1),by positivity,?_⟩
  intro A a t d hn hd hd' hp hm
  by_cases he : n₀ ≤ A.card
  · exact enlarge (hh A a t d he hd hd' hp hm) (le_add_of_nonneg_right (by positivity))
  have hne : (primes A a t).Nonempty := by
    let u := t+∑ i ∈ A, a i
    have hsum : A.card ≤ ∑ i ∈ A, a i := by
      simpa using (sum_le_sum (s:=A) (f:=fun _ => (1:ℕ)) (g:=a) hp)
    have hu : 2 ≤ u := by dsimp [u]; omega
    have hs : u ∈ sums A a t := mem_sums.mpr ⟨A,Subset.rfl,card_pos.mp (by omega),rfl⟩
    exact ⟨u.minFac,mem_primes.mpr ⟨u,hs,Nat.minFac_prime (by omega),Nat.minFac_dvd u,by omega⟩⟩
  have hx := (total_bounds A.card d hd).1
  have hu : total A.card d ≤ m := by
    refine (Nat.le_add_right _ (d*tri (A.card/d))).trans ?_
    rw [total_spec _ _ hd]
    exact Nat.mul_le_mul (Nat.succ_le_succ ((Nat.div_le_self _ _).trans (by omega))) (by omega)
  exact enlarge (small_uniform hne (hn.trans hx) hu) (le_add_of_nonneg_left hc.le)

end
end ESS.Multi
end

section
-- PrimeNumberTheoremAnd.Auxiliary.lean
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/


/-!
### Auxiliary lemmas
-/

namespace Complex
-- see https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/Differentiability.20of.20the.20natural.20map.20.E2.84.9D.20.E2.86.92.20.E2.84.82/near/418095234

lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

lemma deriv_ofReal (x : ℝ) : deriv ofReal x = 1 :=
  (hasDerivAt_ofReal x).deriv

lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

lemma Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp

open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]

lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end

section
-- PrimeNumberTheoremAnd.MellinCalculus.lean
open scoped ContDiff

set_option lang.lemmaCmd true

-- TODO: move near `MeasureTheory.setIntegral_prod`
theorem MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t

-- How to deal with this coercion?... Ans: (f ·)
--- noncomputable def funCoe (f : ℝ → ℝ) : ℝ → ℂ := fun x ↦ f x

open Complex Topology Filter Real MeasureTheory Set

variable {𝕂 : Type*} [RCLike 𝕂]

lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha

lemma MeasureTheory.integral_comp_mul_right_I0i_haar_real
    (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y :=
  MeasureTheory.integral_comp_mul_right_I0i_haar f ha

lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring

-- TODO: generalize to `RCLike`
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp

lemma MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]

lemma MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]

theorem Complex.ofReal_rpow {x : ℝ} (h : x > 0) (y : ℝ) :
    (((x : ℝ) ^ (y : ℝ)) : ℝ) = (x : ℂ) ^ (y : ℂ) := by
  rw [rpow_def_of_pos h, ofReal_exp, ofReal_mul, Complex.ofReal_log h.le,
    Complex.cpow_def_of_ne_zero]
  simp only [ne_eq, ofReal_eq_zero, ne_of_gt h, not_false_eq_true]

@[simp]
lemma Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]

@[simp]
lemma Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp

lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]

lemma Function.support_of_along_fiber_subset_subset {α β M : Type*} [Zero M]
    {f : α × β → M} {s : Set α} {t : Set β}
    (hx : ∀ (y : β), (fun x ↦ f (x, y)).support ⊆ s)
    (hy : ∀ (x : α), (fun y ↦ f (x, y)).support ⊆ t) :
    f.support ⊆ s ×ˢ t := by
  intro ⟨x, y⟩ hxy
  constructor
  · exact hx y (by simp only [Function.mem_support, ne_eq] at hxy ⊢; exact hxy)
  · exact hy x (by simp only [Function.mem_support, ne_eq] at hxy ⊢; exact hxy)

lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this

lemma IntervalIntegral.integral_eq_integral_of_support_subset_Icc {a b : ℝ} {μ : Measure ℝ}
    [NullSingletonClass μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : f.support ⊆ Icc a b) :
    ∫ x in a..b, f x ∂μ = ∫ x, f x ∂μ := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, indicator_eq_self.2 h]
  · by_cases hab2 : b = a
    · rw [hab2] at h ⊢
      simp only [intervalIntegral.integral_same]
      simp only [Icc_self] at h
      have : ∫ (x : ℝ), f x ∂μ = ∫ (x : ℝ) in {a}, f x ∂μ := by
        rw [ ← integral_indicator (by simp), indicator_eq_self.2 h]
      rw [this, integral_singleton]; simp [Measure.real]
    · rw [Icc_eq_empty_iff.mpr <| by exact fun x ↦ hab2 <| le_antisymm hab x, subset_empty_iff,
          Function.support_eq_empty_iff] at h; simp [h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]

lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx

lemma Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h, (mem_Ioo.mp hc).2]

lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc; replace hc := mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]

lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp

lemma deriv.comp_ofReal' {e : ℂ → ℂ} (hf : Differentiable ℂ e) :
    deriv (fun x : ℝ ↦ e x) = fun (x : ℝ) ↦ deriv e x :=
  funext fun _ ↦ deriv.comp_ofReal (hf.differentiableAt)


/-- *Need differentiability, and decay at `0` and `∞`* -/












lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf


lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf

/-
In this section, we define the Mellin transform (already in Mathlib, thanks to David Loeffler),
prove its inversion formula, and
derive a number of important properties of some special functions and bumpfunctions.

Def: (Already in Mathlib)
Let $f$ be a function from $\mathbb{R}_{>0}$ to $\mathbb{C}$. We define the Mellin transform of
$f$ to be the function $\mathcal{M}(f)$ from $\mathbb{C}$ to $\mathbb{C}$ defined by
$$\mathcal{M}(f)(s) = \int_0^\infty f(x)x^{s-1}dx.$$

[Note: My preferred way to think about this is that we are integrating over the multiplicative
group $\mathbb{R}_{>0}$, multiplying by a (not necessarily unitary!) character $|\cdot|^s$, and
integrating with respect to the invariant Haar measure $dx/x$. This is very useful in the kinds
of calculations carried out below. But may be more difficult to formalize as things now stand. So
we might have clunkier calculations, which ``magically'' turn out just right - of course they're
explained by the aforementioned structure...]

-/


local notation (name := mellintransform) "𝓜" => mellin


/-
Finally, we need Mellin Convolutions and properties thereof.
-/








noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y

/-
Let us start with a simple property of the Mellin convolution.
-/






















lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]

open Pointwise in
lemma support_MellinConvolution_subsets {f g : ℝ → 𝕂} {A B : Set ℝ} (hf : f.support ⊆ A)
    (hg : g.support ⊆ B) : (MellinConvolution f g).support ⊆ A * B := by
  rw [Function.support_subset_iff'] at hf hg ⊢
  intro x hx
  unfold MellinConvolution
  simp only [Set.mem_mul, not_exists, not_and] at hx
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (by measurability)]
  intro y hy
  simp only [mem_Ioi] at hy
  simp only [Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, map_eq_zero]
  left
  by_cases hyA : y ∈ A
  · right
    apply hg
    intro hxyB
    apply hx _ hyA _ hxyB
    field_simp
  · left
    apply hf _ hyA

open Pointwise in
lemma support_MellinConvolution (f g : ℝ → 𝕂) :
    (MellinConvolution f g).support ⊆ f.support * g.support :=
  support_MellinConvolution_subsets subset_rfl subset_rfl

/-
The Mellin transform of a convolution is the product of the Mellin transforms.
-/
set_option backward.isDefEq.respectTransparency false in



































lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    𝓜 (MellinConvolution f g) s = 𝓜 f s * 𝓜 g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring



lemma mem_within_strip (σ₁ σ₂ : ℝ) :
    {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} ∈
      𝓟 {s | σ₁ ≤ s.re ∧ s.re ≤ σ₂} :=
  mem_principal_self _

set_option backward.isDefEq.respectTransparency false in
lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]

/-
The $\nu$ function has Mellin transform $\mathcal{M}(\nu)(s)$ which is entire and decays (at
least) like $1/|s|$.

[Of course it decays faster than any power of $|s|$, but it turns out that we will just need one
power.]
-/

-- filter-free version:



















lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖𝓜 (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖𝓜 (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩



/-
We can make a delta spike out of this bumpfunction, as follows.
-/








noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε

/-
This spike still has mass one:
-/












lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]



lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]

lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h

lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν

@[fun_prop]
lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le

lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν

/-
The Mellin transform of the delta spike is easy to compute.
-/
set_option backward.isDefEq.respectTransparency false in







theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    𝓜 (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf



/-
In particular, for $s=1$, we have that the Mellin transform of $\nu_\epsilon$ is $1+O(\epsilon)$.
-/










lemma MellinOfDeltaSpikeAt1 (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) :
    𝓜 (fun x ↦ (DeltaSpike ν ε x : ℂ)) 1 = 𝓜 (fun x ↦ (ν x : ℂ)) ε := by
  convert MellinOfDeltaSpike ν εpos 1; simp [mul_one]






































lemma MellinOfDeltaSpikeAt1_asymp {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1) :
    (fun (ε : ℝ) ↦ (𝓜 (fun x ↦ (ν x : ℂ)) ε) - 1) =O[𝓝[>]0] id := by
  have diff : DifferentiableWithinAt ℝ
      (fun (ε : ℝ) ↦ 𝓜 (fun x ↦ (ν x : ℂ)) ε - 1) (Ioi 0) 0 := by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have := diffν.continuous; continuity
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a := 1 / 2) (b := 2)
      rwa [ν.support_ofReal]
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a := 1 / 2) (b := 2) (ha := (by norm_num))
      rwa [ν.support_ofReal]
  have := ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right, sub_zero] at this
  convert! this using 1
  simp only [mellin, zero_sub, cpow_neg_one, smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t : ℝ) in Ioi 0, (↑t)⁻¹ * ↑(ν t) : ℂ)
      = ∫ (t : ℝ) in Ioi 0, ((ν t / t : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast; ring)
    _ = ((∫ t in Ioi 0, ν t / t : ℝ) : ℂ) := integral_ofReal
    _ = 1 := by rw [mass_one, ofReal_one]



/-
Let $1_{(0,1]}$ be the function from $\mathbb{R}_{>0}$ to $\mathbb{C}$ defined by
$$1_{(0,1]}(x) = \begin{cases}
1 & \text{ if }x\leq 1\\
0 & \text{ if }x>1
\end{cases}.$$
This has Mellin transform:
[Note: this already exists in mathlib]
-/







lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    𝓜 ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  convert (hasMellin_one_Ioc h).right
  congr



/-
What will be essential for us is properties of the smooth version of $1_{(0,1]}$, obtained as the
 Mellin convolution of $1_{(0,1]}$ with $\nu_\epsilon$.
-/




















noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)

-- This lemma might not be necessary, but the RHS is supported on [0, infinity), which makes
-- results like `support_MellinConvolution_subsets` easier to apply.
lemma Smooth1_def_ite {ν : ℝ → ℝ} {ε x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x = MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)
      (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x := by
  unfold Smooth1
  rw [MellinConvolutionSymmetric _ _ xpos]
  conv => lhs; rw [MellinConvolutionSymmetric _ _ xpos]
  unfold MellinConvolution
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi]
  simp +contextual only [mem_Ioi, true_and, ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id,
    id_eq, mul_ite, mul_zero]
  intro y ypos
  rw [eq_comm, ite_eq_right (by push Not; positivity)]

/-% ** Wrong delimiters on purpose, no need to include this in blueprint
\begin{lemma}[Smooth1Properties_estimate]\label{Smooth1Properties_estimate}
\lean{Smooth1Properties_estimate}\leanok
For $\epsilon>0$,
$$
  \log2>\frac{1-2^{-\epsilon}}\epsilon
$$
\end{lemma}
%-/

lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc



/-
In particular, we have the following two properties.
-/

lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos












































lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le



lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]

lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> try linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1






























lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2


lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity

lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity
















lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos


lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp



























lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity



/-
Combining the above, we have the following three Main Lemmata of this section on the Mellin
transform of $\widetilde{1_{\epsilon}}$.
-/





















































lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)

  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]

  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_ofPred_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      erw [this]; conv => lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]

  have : 𝓜 (MellinConvolution g f') s = 𝓜 g s * 𝓜 f' s := by
    rw [mul_comm, ← MellinConvolutionTransform f' g s
      (by convert int_F using 1; simp only [f', F, f]; field_simp)]
    dsimp [mellin]; rw [setIntegral_congr_fun (by simp)]
    intro x hx; simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]

  convert! this using 1
  · congr; funext x; convert! integral_ofReal.symm
    simp only [MellinConvolution, RCLike.ofReal_div, ite_mul, one_mul, zero_mul, @apply_ite ℝ ℂ,
      algebraMap.coe_zero, g]; rfl
  · rw [MellinOf1 s hs, MellinOfDeltaSpike ν εpos s]
    simp












lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖𝓜 (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring















lemma MellinOfSmooth1c {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    (fun ε ↦ 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) =O[𝓝[>]0] id := by
  have h := MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s := 1) (by norm_num)]
  simp only [inv_one, mul_one, one_mul, id_eq, Real.norm_eq_abs]
  exact hε

















lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [_root_.abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, _root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, ite_eq_left this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]




lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (𝓜 (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx
end

section
-- PrimeNumberTheoremAnd.Sobolev.lean
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[ext] structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv x = _root_.deriv f x := rfl

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  ext x ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  ext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end

section
-- PrimeNumberTheoremAnd.Fourier.lean
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp)

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  change _ = ((-u : ℝ) : ℂ) * _ -- `scomp` introduces ℝ-smul on ℂ, which we undo
  simp ; ring

lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

/-- If, eventually in `T`, the integrand `f T` is bounded on `uIoc lo hi` by `B T`
and `B T * |hi - lo| → 0`, then the interval integral `∫ x in lo..hi, f T x → 0`. -/
lemma tendsto_intervalIntegral_zero_of_uniform_norm_bound
    {f : ℝ → ℝ → ℂ} {lo hi : ℝ} {B : ℝ → ℝ}
    (hB : Filter.Tendsto (fun T : ℝ => B T * |hi - lo|) Filter.atTop (nhds 0))
    (hf : ∀ᶠ T in Filter.atTop, ∀ x ∈ Set.uIoc lo hi, ‖f T x‖ ≤ B T) :
    Filter.Tendsto (fun T : ℝ => ∫ x in lo..hi, f T x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
  filter_upwards [hf] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hT x hx)

/-- The decay `K * (log (T + 2) / (T + 2)) → 0` as `T → ∞`, for any constant `K`. -/
lemma tendsto_const_mul_log_add_two_div_add_two_atTop (K : ℝ) :
    Filter.Tendsto (fun T : ℝ => K * (Real.log (T + 2) / (T + 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hshift : Filter.Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2))
      Filter.atTop (nhds 0) := by
    have := h0.comp (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    simpa [Function.comp_def] using this
  simpa using hshift.const_mul K

/-- Fourier-transform decay from an integrable derivative: for integrable,
differentiable `g` with integrable derivative, `‖𝓕 g w‖ ≤ (∫ ‖deriv g x‖) / (2π·|w|)`. -/
lemma norm_fourier_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul :
      𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w := by
    have h := congrFun (Real.fourier_deriv hg hdiff hg') w
    simpa [smul_eq_mul, mul_assoc] using h
  have h_fourier :
      ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
      (deriv g) w
  have hleft :
      ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
        ‖(2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w‖ := by
    have htwopi : ‖(2 * ↑Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    have hwc : ‖(w : ℂ)‖ = |w| := by rw [norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, htwopi, norm_I, hwc]
    ring
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  have hpos : 0 < (2 * Real.pi) * |w| := by
    positivity
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

/-- The oscillatory-integral form of the decay bound: for `0 < T`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / T`. -/
lemma norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = T := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    have hneg : -T / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hT) htwopi_pos
    rw [abs_of_neg hneg]
    field_simp [Real.pi_ne_zero]
  rw [hden]

/-- The `|T|` variant of the oscillatory-integral decay bound: for `T ≠ 0`,
`‖∫ g y · exp(T·i·y)‖ ≤ (∫ ‖deriv g x‖) / |T|`. -/
lemma norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]
end

section
-- PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Basic.lean
open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end

section
-- PrimeNumberTheoremAnd.Rectangle.lean
open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

/-
This files gathers definitions and basic properties about rectangles.
-/

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]

end Rectangle

/-
The border of a rectangle is the union of its four sides.
-/
/-- A `RectangleBorder` has corners `z` and `w`. -/




def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp


@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

/-- The axis-parallel complex rectangle with opposite corners `z` and `w` is complex product of
  two intervals, which is also the convex hull of the four corners. Golfed from mathlib4\#9598. -/
lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

/-- If the four corners of a rectangle are contained in a convex set `U`, then the whole
  rectangle is. Golfed from mathlib4\#9598. -/
lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm


theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩

lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩

lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

set_option linter.style.multiGoal false in
lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith

lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

/-- Note: try using `by simp` for `h`. -/
lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by apply RectSubRect' <;> tauto, rectangle_disjoint_singleton hp⟩

lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by apply RectSubRect' <;> tauto),
    rectangleBorder_disjoint_singleton hp⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith

lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε
end

section
-- PrimeNumberTheoremAnd.ResidueCalcOnRectangles.lean
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]

/-- A `RectangleIntegral` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`. -/









noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- A `RectangleIntegral'` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`, divided by `2 * π * I`. -/
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

/- An UpperUIntegral is the integral of a function over a |\_| shape. -/






noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))

/- A LowerUIntegral is the integral of a function over a |-| shape. -/







noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))

/-
It is very convenient to define integrals along vertical lines
in the complex plane, as follows.
-/








noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

/-
We also have a version with a factor of $1/(2\pi i)$. -/
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]










lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel

/-- A function is `HolomorphicOn` a set if it is complex
  differentiable on that set. -/
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s














theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩









theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

/-- Given `x₀ a x₁ : ℝ`, and `y₀ y₁ : ℝ` and a function
`f : ℂ → ℂ` so that both `(t : ℝ) ↦ f(t + y₀ * I)` and
`(t : ℝ) ↦ f(t + y₁ * I)` are integrable over both
`t ∈ Icc x₀ a` and `t ∈ Icc a x₁`, we have that
`RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I)` is the sum of
`RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I)` and
`RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I)`. -/
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel

lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module

lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

set_option linter.style.multiGoal false in
lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination' (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈

/-
The next lemma allows to zoom a big rectangle down to a small
square, centered at a pole.
-/
/-- Given `f` holomorphic on a rectangle `z` and `w` except at
a point `p`, the integral of `f` over the rectangle with
corners `z` and `w` is the same as the integral of `f` over a
small square centered at `p`. -/


















lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]

theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = arctan (x₂ / y) - arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option backward.isDefEq.respectTransparency false in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (arctan (x₂ / y) - arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (arctan (y₂ / -x) - arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]










lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]






















lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

/-! ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/

/-- Every pole of `f` in `s` is at most simple: the meromorphic order is `≥ -1` everywhere on `s`
(no poles of order `≤ -2`).

**Temporary scaffold.** The placeholder `residue` below (and Mathlib's current residue-theorem API)
is only correct for simple poles, so this hypothesis is added to Lemma 5.1 / Proposition 5.2 and
their sub-lemmas to make them provable with the present API. It holds in the intended applications
(e.g. `ζ'/ζ`, whose poles are all simple) and is to be removed once Mathlib gains general
higher-order residue support. -/
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

/-- **Placeholder definition — valid only for simple poles.** The residue of `f` at `z₀`, defined
as the simple-pole limit `lim_{z → z₀} (z - z₀) · f z` (matching the convention of
`Phi_circ.residue` / `Phi_star.residue`). At a point of analyticity this is `0` and at a simple
pole it is the usual residue, but at a higher-order or essential singularity the limit diverges
and this returns a junk value.

A general complex residue (and the residue theorem) is planned for Mathlib but not yet available,
so results stated in terms of this `residue` are likely **not provable in full generality** with
the current API. This is a deliberate stopgap, to be replaced with the robust notion once the
Mathlib residue-theorem API lands. -/
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

/-- The sum of residues of `f` over a region `S`, as a `tsum` over `S`. Points of analyticity
contribute `0`, so this is effectively the sum over the poles of `f` in `S`; when finitely many
poles lie in `S` the `tsum` equals the finite sum of their residues, regardless of `|S|`. (With
infinitely many poles, summability must be assumed for the value to be meaningful.) -/
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z

lemma residue_eq_of_tendsto {f : ℂ → ℂ} {p c : ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq

lemma residue_analyticAt_eq_zero {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    residue f p = 0 := by
  apply residue_eq_of_tendsto
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - p) (nhdsWithin p {p}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf' : Filter.Tendsto f (nhdsWithin p {p}ᶜ) (nhds (f p)) :=
    hf.continuousAt.continuousWithinAt.tendsto
  simpa using hsub.mul hf'

lemma simplePole_sub_residue_isBigO_one {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring

-- If two functions `f g : ℂ → ℂ` agree on a `codiscreteWithin R` full set, and `φ : ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`, then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))

-- Under `HasSimplePolesOn f U`, every point with strictly negative meromorphic order has order
-- exactly -1: the simple-pole hypothesis gives `(-1 : ℤ) ≤ order`, negativity gives `order < 0`,
-- so the only integer fitting both is -1.
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]

-- At a simple pole `p` of `f` inside `U`, the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form), so their `(z - p) * ·` limits coincide.
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)

-- Non-constancy of horizontal paths `x ↦ x + h * I`.
private lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)

-- Non-constancy of vertical paths `y ↦ r + y * I`.
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)

-- Helper for horizontal integral congruence on codiscrete set
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps

-- Helper for vertical integral congruence on codiscrete set
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps

-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]

private lemma principalPart_meromorphicOn {R : Set ℂ} {polesFin : Finset ℂ} {c : ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))

private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic

private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le

private lemma holoPart_holomorphicOn {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt

-- Since no poles lie on the boundary of the rectangle, the principal part is continuous
-- on the boundary and therefore integrable.
private lemma principalPart_borderIntegrable {f : ℂ → ℂ} {z w : ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

private lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩

private lemma sum_div_rectangleBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

-- The integral of a sum of simple pole terms `c p / (s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.
private lemma rectangleIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)

-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.
private lemma toMeromorphicNFOn_add_integral {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]

/-- The Residue Theorem on a rectangle for functions with simple poles. -/
lemma RectangleIntegral'_eq_sumResiduesIn {f : ℂ → ℂ} {z w : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm

lemma residue_eq_zero_of_not_pole_of_meromorphicAt {F : ℂ → ℂ} {s : ℂ}
    (hs_mero : MeromorphicAt F s) (hs_not_pole : 0 ≤ meromorphicOrderAt F s) :
    residue F s = 0 := by
  apply residue_eq_of_tendsto
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc

lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]
end

section
-- PrimeNumberTheoremAnd.EulerMaclaurin.lean
/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory


variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

@[fun_prop]
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

section
-- PrimeNumberTheoremAnd.ZetaBounds.lean
set_option lang.lemmaCmd true

open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]

lemma one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
  convert div_cpow_eq_cpow_neg 1 x s using 1; simp

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

lemma div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
  rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp

lemma div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ s / y ^ s = (y / x) ^ (-s) := by
  convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]

local notation (name := riemannzeta) "ζ" => riemannZeta
local notation (name := derivriemannzeta) "ζ'" => deriv riemannZeta

/-
We record here some prelimiaries about the zeta function and general
holomorphic functions.
-/














theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  -- Step 1.  `(s-p) f s` is bounded on some punctured nbhd `V`.
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  -- From now on work inside `W = V₀ ∩ U`,   still a nbhd of `p`.
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  -- Step 2.  Extend the product across `p`; obtain holomorphic `g`.
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  -- Step 4.  Relate `f` to `q` and pass the bound.
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩




theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz

theorem differentiableAt_deriv_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
    DifferentiableAt ℂ ζ' s := by
  exact (analyticAt_riemannZeta s_ne_one).deriv.differentiableAt














theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (ζ - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn ζ (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
  simp


-- Main theorem: if functions agree on a punctured set, their derivatives agree there too
theorem deriv_eqOn_of_eqOn_punctured (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht

/- New two theorems to be proven -/

theorem analytic_deriv_bounded_near_point
    (f : ℂ → ℂ) {U : Set ℂ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U) (hf : HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have U_in_filter : U ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hU hp
  have T := (analyticOn_iff_differentiableOn hU).mpr hf
  have T2 : ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3 : ContinuousOn (fun x ↦ ((deriv f) x)) U := by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4 := T3.continuousAt U_in_filter
  have T5 : (deriv f) =O[𝓝 p] (1 : ℂ → ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left

theorem derivative_const_plus_product {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp

lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field

-- Alternative cleaner proof using more direct approach
theorem deriv_f_minus_A_inv_sub_clean (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring














theorem nonZeroOfBddAbove {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ s ∈ V \ {p}, f s ≠ 0 := by

  -- Step 1: Rewrite f as the sum of two parts
  have h_decomp : ∀ s, f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹ := by
    intro s
    ring
  -- Get a bound for the first summand
  obtain ⟨M, hM⟩ := f_near_p
  -- Step 2: The second summand A * (s - p)⁻¹ goes to ∞ as s → p
  -- We need to find a neighborhood where |A * (s - p)⁻¹| > M + 1
  have A_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr A_ne_zero
  -- Choose δ such that for |s - p| < δ, we have |A * (s - p)⁻¹| > M + 1
  let δ := ‖A‖ / (‖M‖ + 1)
  have δ_pos : 0 < δ := by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  -- Find an open neighborhood V contained in both U and the δ-ball around p
  obtain ⟨V, hV_open, hV_mem, hV_sub⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ := by
    -- rw [mem_nhds_iff] at U_in_nhds
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp U_in_nhds
    let V := W ∩ Metric.ball p δ
    have VNp : V ∈ 𝓝 p := (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V, IsOpen.inter hW_open Metric.isOpen_ball, mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V, mem_nhds_iff.mpr ⟨V, subset_refl V, hV_open, hV_mem⟩, hV_open
  -- Show f ≠ 0 on V
  intro s hs
  have hs_in_U : s ∈ U := hV_sub hs.1 |>.1
  have hs_near_p : dist s p < δ := hV_sub hs.1 |>.2
  have hs_ne_p : s ≠ p := hs.2
  -- Step 3: Therefore the sum of the two terms has large norm
  rw [h_decomp s]
  -- The first summand is bounded
  have bound_first : ‖f s - A * (s - p)⁻¹‖ ≤ M := by
    apply hM
    exact ⟨s, ⟨hs_in_U, hs_ne_p⟩, rfl⟩
  -- The second summand has large norm
  have large_second : ‖M‖ + 1 < ‖A * (s - p)⁻¹‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm, ← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  -- Step 4: Therefore the sum is nonzero near p
  by_contra h_zero
  -- If f s = 0, then the two summands are negatives of each other
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero, norm_neg] at bound_first
  -- But this contradicts our bounds
  have : ‖M‖ + 1 < ‖M‖ := (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this

/- The set should be open so that f'(p) = O(1) for all p ∈ U -/

theorem logDerivResidue' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_is_open : IsOpen U)
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by


  have simpleHolo : HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero]; exact hx
    · rintro s ⟨_, hs⟩ ; exact hs

  have f_minus_pole_is_holomorphic : HolomorphicOn (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}) := by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo

  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := existsDifferentiableOn_of_bddAbove
    U_in_nhds f_minus_pole_is_holomorphic f_near_p

      /- TODO: Assert that the derivatives match too -/

  let h := (fun _ ↦ A) + g * (fun (s : ℂ) ↦ (s - p))


  have linear_is_holomorphic : HolomorphicOn (fun (s : ℂ ) ↦ (s - p)) U := by
    exact DifferentiableOn.sub_const differentiableOn_id p

  have h_is_holomorphic : HolomorphicOn h U := by
    have T := DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T

  have h_continuous : ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic

  have deriv_h_identity : ∀x ∈ (U \ {p}), (deriv h) x = f x + (deriv f x) * (x - p) := by
    intro x x_in_u_not_p
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2

    have weird : U ∈ 𝓝 x := by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)

    rw [derivative_const_plus_product, ← g_is_f_minus_pole x_in_u_not_p,
      ← deriv_eqOn_of_eqOn_punctured _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      deriv_f_minus_A_inv_sub_clean]
    · simp only [Pi.sub_apply]
      have := sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity : ∀x ∈ (U \ {p}), h x = (f x) * (x - p)  := by
    intro x x_in_u_not_p
    have hyp_x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h, Pi.add_apply, Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}) := by
    simp only [Set.mem_sdiff, mem_singleton_iff, ne_eq, and_imp, Function.comp_apply, Pi.sub_apply,
      DifferentiableOn.sub_iff_right, differentiableOn_const, DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p, h_identity _ x_in_u x_not_p]

    /- This is just an identity at this point -/
    field [sub_ne_zero.mpr x_not_p, non_zero x (x_in_u) x_not_p]
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have : ContinuousAt h⁻¹ p := by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h, A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left

  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
          analytic_deriv_bounded_near_point h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic


  have h_log_deriv_bounded :
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
      have T := Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T

  have u_not_p_in_filter : U \ {p} ∈ 𝓝[≠] p := by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T := Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded





















theorem logDerivResidue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    by
      let ⟨U', ⟨a,b,c⟩⟩ := mem_nhds_iff.mp U_in_nhds
      have W : (U' \ {p}) ⊆ U' := by
        exact Set.sdiff_subset

      have T : (U' \ {p}) ⊆ (U \ {p}) := by
        exact Set.sdiff_subset_sdiff a (subset_refl _)


      refine logDerivResidue' b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))










lemma BddAbove_to_IsBigO {f : ℂ → ℂ} {p : ℂ}
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (bdd : BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
  dsimp [BddAbove, upperBounds] at bdd
  rcases bdd with ⟨C, hC⟩

  have h : ∀ x ∈ U \ {p}, ‖f x‖ ≤ C := by
    intro x hx
    have fx_is_norm : ‖f x‖ ∈ norm ∘ f ''(U \ {p}) := by
      exact ⟨x, hx, rfl⟩
    exact hC fx_is_norm

  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, and_imp, mem_compl_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at h ⊢
  filter_upwards [hU] using h


theorem logDerivResidue'' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply IsBigO_to_BddAbove
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p

/-
Let's also record that if a function $f$ has a simple pole at $p$ with residue $A$, and $g$ is
holomorphic near $p$, then the residue of $f \cdot g$ is $A \cdot g(p)$.
-/

























theorem ResidueMult {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (g_holc : HolomorphicOn g U) (U_in_nhds : U ∈ 𝓝 p) {A : ℂ}
    (f_near_p : (f - (fun s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (fun s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  -- Add and subtract a term
  have : (f * g - fun s ↦ A * g p * (s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹) * g + fun s ↦ (A * (g s - g p) / (s - p)) := by
    ext; simp; ring
  -- Apply to goal
  rw[this]
  have p_in_U : p ∈ U := mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  · rw[← mul_one (1 : ℂ → ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    -- Show g is bounded near p
    have g_cont : ContinuousAt g p := by
      -- g is holomorphic on U, p ∈ U, so g is continuous at p
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    -- Use continuity to get boundedness
    have := g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  · -- Show that (fun s ↦ A * (g s - g p) / (s - p)) =O[𝓝[≠] p] 1

    suffices (fun s ↦ A * ((s - p)⁻¹ * (g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left

    -- g is differentiable at p since it's holomorphic on U
    have g_diff : HasDerivAt g (deriv g p) p :=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt

    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have : (fun x' ↦ deriv g p * (x' - p)) =O[𝓝 p] fun x' ↦ x' - p := by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1 := g_diff.add this
    have h2 : (fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p := by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    · simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa


/-
As a corollary, the log derivative of the Riemann zeta function has a simple pole at $s=1$:
-/









theorem riemannZetaLogDerivResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-(ζ' / ζ) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := riemannZetaResidue
  have hU' : BddAbove (norm ∘ (ζ - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := nonZeroOfBddAbove U_in_nhds one_ne_zero hU'
  let W := V ∩ interior U
  have hW : ∀ s ∈ W \ {1}, ζ s ≠ 0 := by
    intro s hs
    have s_in_V_diff : s ∈ V \ {1} := ⟨hs.1.1, hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn ζ (W \ {1}) := by
    intro y hy
    simp only [Set.mem_sdiff, mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds : W ∈ 𝓝 1 := by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have := logDerivResidue'' hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (ζ - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv ζ a / ζ a) - (a - 1)⁻¹‖ = ‖(deriv ζ a / ζ a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv ζ a / ζ a) - (a - 1)⁻¹‖
         = ‖-((deriv ζ a / ζ a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv ζ a / ζ a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW


theorem riemannZetaLogDerivResidueBigO :
    (-ζ' / ζ - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := riemannZetaLogDerivResidue
  convert BddAbove_to_IsBigO hU bdd using 2
  rw [neg_div]












noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/
local notation (name := riemannzeta0) "ζ₀" => riemannZeta0

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : ζ₀ N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
















lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring


lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

set_option backward.isDefEq.respectTransparency false in












lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory in
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos



















lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma Finset.Ioc_eq_Icc (M N : ℕ) : Finset.Ioc N M = Finset.Icc (N + 1) M := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Icc]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
  ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor













lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

open MeasureTheory in











lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]












lemma ZetaBnd_aux1 (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (hσ : σ ∈ Ioc 0 2) (ht : 2 ≤ |t|) :
    ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ 2 * |t| * N ^ (-σ) / σ := by
  rw [norm_mul, mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le, Complex.norm_mul, norm_real, Real.norm_eq_abs, norm_I,
    mul_one]
  linarith [hσ.2]

/-
Big-Oh version of Lemma \ref{ZetaBnd_aux1}.
-/











lemma ZetaBnd_aux1p (N : ℕ) (Npos : 1 ≤ N) {σ : ℝ} (hσ : σ ∈ Ioc 0 2) :
    (fun (t : ℝ) ↦
      ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖)
    =O[Filter.principal {t | 2 ≤ |t|}] fun t ↦ |t| * N ^ (-σ) / σ := by
  rw [Asymptotics.IsBigO_def]
  use 2
  rw [Asymptotics.isBigOWith_principal]
  intro t ht
  simp only [mem_ofPred_eq] at ht
  rw [norm_norm, norm_mul, mul_div_assoc, norm_mul]
  have : 2 * (‖|t|‖ * ‖↑N ^ (-σ) / σ‖) = (2 * |t|) * ((N : ℝ) ^ (-σ) / σ) := by
    simp only [Real.norm_eq_abs, _root_.abs_abs, norm_div]
    have : σ ≠ 0 := by linarith [hσ.1]
    field_simp
    rw [abs_of_pos hσ.1]
    have : 0 < (N : ℝ) ^ (-σ) := by
      refine Real.rpow_pos_of_pos ?_ _
      positivity
    rw [abs_of_pos this]
    ring
  rw [this]
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [norm_real, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg hσ.1.le, Real.norm_eq_abs]
  linarith [hσ.2]

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (ζ₀ N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1










lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (ζ₀ N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn ζ {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt








lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity











lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    ζ₀ N s = riemannZeta s := by
  let f := riemannZeta
  let g := ζ₀ N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

lemma DerivZeta0EqDerivZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re)
    (s_ne_one : s ≠ 1) :
    deriv (ζ₀ N) s = ζ' s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have {x : ℂ} (hx : x ∈ U) : ζ₀ N x = ζ x := by
    simp only [mem_ofPred_eq, U] at hx; exact Zeta0EqZeta (N := N) N_pos hx.2 hx.1
  refine deriv_eqOn isOpen_aux ?_ (by simp [s_ne_one, reS_pos])
  intro x hx
  have hζ := HolomorphicOn_riemannZeta.mono (by aesop)|>.hasDerivAt (s := U) <|
    isOpen_aux.mem_nhds hx
  exact hζ.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)

lemma le_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a ≤ b → b ≤ c → c ≤ d → a ≤ d :=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd

lemma lt_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a < b → b < c → c < d → a < d :=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd

lemma norm_add₅_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  apply le_trans <| norm_add_le (a + b + c + d) e
  simp only [add_le_add_iff_right]; apply norm_add₄_le

lemma norm_add₆_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E)
    (f : E) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  apply le_trans <| norm_add_le (a + b + c + d + e) f
  simp only [add_le_add_iff_right]; apply norm_add₅_le

lemma mul_le_mul₃ {α : Type*} {a b c d e f : α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) (c0 : 0 ≤ c) (b0 : 0 ≤ b)
    (e0 : 0 ≤ e) : a * c * e ≤ b * d * f := by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂




















lemma ZetaBnd_aux2 {n : ℕ} {t A σ : ℝ} (Apos : 0 < A) (σpos : 0 < σ) (n_le_t : n ≤ |t|)
    (σ_ge : (1 : ℝ) - A / Real.log |t| ≤ σ) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * Real.exp A := by
  set s := σ + t * I
  by_cases n0 : n = 0
  · simp_rw [n0, CharP.cast_eq_zero, inv_zero, zero_mul]
    rw [Complex.zero_cpow ?_]
    · simp
    · exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0 : 0 < n := Nat.pos_of_ne_zero n0
  have n_gt_0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n_gt_0
  have n_ge_1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _ = |((n : ℝ) ^ (-σ))| := ?_
    _ ≤ Real.exp (Real.log n * -σ) := Real.abs_rpow_le_exp_log_mul (n : ℝ) (-σ)
    _ ≤ Real.exp (Real.log n *  -(1 - A / Real.log t)) := ?_
    _ ≤ Real.exp (- Real.log n + A) := Real.exp_le_exp_of_le ?_
    _ ≤ _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log n_gt_0']
  · have : ‖(n : ℂ) ^ (-s)‖ = n ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this, abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _]; simp [s]
  · apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub, neg_le_sub_iff_le_add, add_comm, ← Real.log_abs]; linarith
  · simp only [neg_sub, le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm, ← mul_assoc, ← Real.log_abs]; rhs; rw [← one_mul A]
    gcongr
    by_cases ht1 : |t| = 1
    · simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    · convert! Real.log_le_log n_gt_0' n_le_t using 1; rw [mul_one]
    · exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)

lemma logt_gt_one {t : ℝ} (t_ge : 3 ≤ t) : 1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

lemma UpperBnd_aux {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (σ_ge : 1 - A / Real.log |t| ≤ σ) :
    let N := ⌊|t|⌋₊;
    0 < N ∧ N ≤ |t| ∧ 1 < Real.log |t| ∧ 1 - A < σ ∧ 0 < σ ∧ σ + t * I ≠ 1 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  have logt_gt := logt_gt_one t_gt.le
  have σ_gt : 1 - A < σ := by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a := 1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos, N_le_t, logt_gt, σ_gt, by linarith [hA.2], ?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im] at t_gt
  norm_num [t_gt.2]

lemma UpperBnd_aux2 {A σ t : ℝ} (t_ge : 3 < |t|) (σ_ge : 1 - A / Real.log |t| ≤ σ) :
      |t| ^ (1 - σ) ≤ Real.exp A := by
  have : |t| ^ (1 - σ) ≤ |t| ^ (A / Real.log |t|) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs; lhs; rw [← Real.exp_log (by linarith : 0 < |t|)]
  rw [div_eq_mul_inv, Real.rpow_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, mul_comm,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  apply Real.log_ne_zero.mpr; split_ands <;> linarith

lemma riemannZeta0_zero_aux (N : ℕ) (Npos : 0 < N) :
    ∑ x ∈ Finset.Ico 0 N, ((x : ℝ))⁻¹ = ∑ x ∈ Finset.Ico 1 N, ((x : ℝ))⁻¹ := by
  have : Finset.Ico 1 N ⊆ Finset.Ico 0 N := by
    intro x hx
    simp only [Finset.mem_Ico, Nat.Ico_zero_eq_range, Finset.mem_range] at hx ⊢
    exact hx.2
  rw [← Finset.sum_sdiff (s₁ := Finset.Ico 1 N) (s₂ := Finset.Ico 0 N) this]
  have : Finset.Ico 0 N \ Finset.Ico 1 N = Finset.range 1 := by
    ext a
    simp only [Nat.Ico_zero_eq_range, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and,
      not_lt, Finset.range_one, Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega, fun ha ↦ ⟨by simp [ha, Npos], by omega⟩⟩
  rw [this]; simp

lemma UpperBnd_aux3 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), (n : ℂ) ^ (-(σ + t * I))‖ ≤
      Real.exp A * C * Real.log |t| := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have (n : ℕ) (hn : n ∈ Finset.range (N + 1)) := ZetaBnd_aux2 (n := n) hA.1 σPos ?_ σ_ge
  · replace := norm_sum_le_of_le (Finset.range (N + 1)) this
    rw [← Finset.sum_mul, mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have : 1 + Real.log (N : ℝ) ≤ C * Real.log |t| := by
      by_cases hN : N = 1
      · simp only [hN, Nat.cast_one, Real.log_one, add_zero]
        have : 2 * 1 ≤ C * Real.log |t| := mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      · rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
          ← one_mul <| Real.log (N: ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    · simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.range_eq_Ico]
      rw [riemannZeta0_zero_aux (N + 1) (by linarith)]; congr! 1
  · simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega : n ≤ N) : (n : ℝ) ≤ N)]

lemma Nat.self_div_floor_bound {t : ℝ} (t_ge : 1 ≤ |t|) : let N := ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  constructor
  · apply le_div_iff₀ (by simp [Npos]) |>.mpr; simp [N_le_t]
  · apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N + 1 by linarith [(by exact_mod_cast (by omega) : 1 ≤ (N : ℝ))]
    apply Nat.lt_floor_add_one

lemma UpperBnd_aux5 {σ t : ℝ} (t_ge : 3 < |t|) (σ_le : σ ≤ 2) : (|t| / ⌊|t|⌋₊) ^ σ ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := Nat.self_div_floor_bound (by linarith)
  calc _ ≤ ((|t| / ↑⌊|t|⌋₊) ^ (2 : ℝ)) := by gcongr
       _ ≤ (2 : ℝ) ^ (2 : ℝ) := by gcongr
       _ = 4 := by norm_num

lemma UpperBnd_aux6 {σ t : ℝ} (t_ge : 3 < |t|) (hσ : σ ∈ Ioc (1 / 2) 2)
    (neOne : σ + t * I ≠ 1) (Npos : 0 < ⌊|t|⌋₊) (N_le_t : ⌊|t|⌋₊ ≤ |t|) :
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ + t * I)‖ ≤ |t| ^ (1 - σ) * 2 ∧
    ⌊|t|⌋₊ ^ (-σ) / 2 ≤ |t| ^ (1 - σ) ∧ ⌊|t|⌋₊ ^ (-σ) / σ ≤ 8 * |t| ^ (-σ) := by
  have bnd := UpperBnd_aux5 t_ge hσ.2
  have bnd' : (|t| / ⌊|t|⌋₊) ^ σ ≤ 2 * |t| := by linarith
  split_ands
  · apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc]; rhs; rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [div_rpow_eq_rpow_div_neg (by positivity) (by positivity), neg_sub]
    refine le_trans₄ ?_ bnd' ?_
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    · apply (mul_le_mul_iff_right₀ (by norm_num)).mpr; simpa using abs_im_le_norm (1 - (σ + t * I))
  · apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_eq_mul_div, mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [← Real.rpow_neg (by linarith), div_rpow_neg_eq_rpow_div (by positivity) (by positivity)]
  · apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc, mul_comm, mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1] : 4 ≤ σ * 8)
    convert! bnd using 1; exact div_rpow_neg_eq_rpow_div (by positivity) (by positivity)

lemma ZetaUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * (5 + 8 * 2); -- the 2 comes from ZetaBnd_aux1
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s‖ + ‖(N : ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N : ℂ) ^ (-s) / 2‖
    + ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
    ≤ C * Real.log |t| := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, σPos, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      ‖s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ = Real.exp A * 2 * Real.log |t| + N ^ (1 - σ) / ‖(1 - s)‖ + N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + |t| ^ (1 - σ) * 2 +
        |t| ^ (1 - σ) + 2 * |t| * (8 * |t| ^ (-σ)) := ?_
    _ = Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * |t| ^ (1 - σ) := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * 1 := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * Real.log |t| := ?_
    _ = _ := by ring
  · simp only [add_le_add_iff_right, one_div_cpow_eq_cpow_neg]
    convert UpperBnd_aux3 (C := 2) hA hσ.1 t_gt le_rfl using 1
  · simp only [add_le_add_iff_left]; exact ZetaBnd_aux1 N (by linarith) ⟨σPos, hσ.2⟩ (by linarith)
  · simp only [norm_div, RCLike.norm_ofNat, s]
    congr <;> (convert norm_natCast_cpow_of_pos Npos _; simp)
  · have ⟨h₁, h₂, h₃⟩ := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t
    gcongr
    rw [mul_div_assoc]
    gcongr
  · ring_nf; conv => lhs; rhs; lhs; rw [mul_comm |t|]
    rw [← Real.rpow_add_one (by positivity)]; ring_nf
  · simp only [Real.log_abs, add_le_add_iff_left, mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| UpperBnd_aux2 t_gt hσ.1
  · simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le




































lemma ZetaUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2), ‖ζ (σ + t * I)‖ ≤ C * Real.log |t| := by
  let A := (1 / 2 : ℝ)
  let C := Real.exp A * (5 + 8 * 2) -- the 2 comes from ZetaBnd_aux1
  refine ⟨A, ⟨by norm_num, by norm_num⟩, C, (by positivity), ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, _, _, _, σPos, neOne⟩ := UpperBnd_aux ⟨by norm_num, by norm_num⟩ t_gt σ_ge
  rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! ZetaUpperBnd' ⟨by norm_num, le_rfl⟩ t_gt ⟨σ_ge, σ_le⟩ using 1; simp

lemma norm_complex_log_ofNat (n : ℕ) : ‖(n : ℂ).log‖ = (n : ℝ).log := by
  have := Complex.ofReal_log (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [(by simp : ((n : ℝ) : ℂ) = (n : ℂ))] at this
  rw [← this, Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n

lemma Real.log_natCast_monotone : Monotone (fun (n : ℕ) ↦ Real.log n) := by
  intro n m hnm
  cases n
  · simp only [CharP.cast_eq_zero, Real.log_zero, Real.log_natCast_nonneg]
  · apply Real.log_le_log <;> simp only [Nat.cast_add, Nat.cast_one]
    · exact Nat.cast_add_one_pos _
    · exact_mod_cast hnm

lemma Finset.Icc0_eq (N : ℕ) : Finset.Icc 0 N = {0} ∪ Finset.Icc 1 N := by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  · simp only [Finset.mem_Icc, le_refl, zero_le, and_self, Finset.mem_union, Finset.mem_singleton,
    nonpos_iff_eq_zero, one_ne_zero, and_true, or_false]
  · simp only [Finset.mem_Icc, le_add_iff_nonneg_left, zero_le, true_and, Finset.mem_union,
    Finset.mem_singleton, add_eq_zero, one_ne_zero, and_false, false_or]

lemma harmonic_eq_sum_Icc0_aux (N : ℕ) :
    ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = ∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹ := by
  rw [Finset.Icc0_eq, Finset.sum_union]
  · simp only [Finset.sum_singleton, CharP.cast_eq_zero, inv_zero, zero_add]
  · simp only [Finset.disjoint_singleton_left, Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero,
    zero_le, and_true, not_false_eq_true]

lemma harmonic_eq_sum_Icc0 (N : ℕ) : ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc0_aux, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma DerivUpperBnd_aux1 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖
      ≤ Real.exp A * C * (Real.log |t|) ^ 2 := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have logN_pos : 0 ≤ Real.log N := Real.log_nonneg (by norm_cast)
  have fact0 {n : ℕ} (hn : n ≤ N) : n ≤ |t| := by linarith [(by exact_mod_cast hn : (n : ℝ) ≤ N)]
  have fact1 {n : ℕ} (hn : n ≤ N) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * A.exp := ZetaBnd_aux2 hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n : ℕ} (hn : n ≤ N) : Real.log n ≤ Real.log |t| := by
    cases n
    · simp only [CharP.cast_eq_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n : ℕ) (hn : n ≤ N) :
    ‖-1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖ ≤ (n : ℝ)⁻¹ * Real.exp A * (Real.log |t|) := by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul, norm_div, norm_neg, norm_one, one_div, natCast_log, ← norm_inv, cpow_neg]
    congr; exact norm_complex_log_ofNat n
  have := norm_sum_le_of_le (Finset.range (N + 1))
    (by simp only [Finset.mem_range, Nat.lt_succ_iff]; exact fact3)
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ A.exp, mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two, ← mul_assoc, Finset.range_eq_Ico, ← Finset.Icc_eq_Ico, harmonic_eq_sum_Icc0]
  apply le_trans (mul_le_mul (h₁ := harmonic_le_one_add_log (n := N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
      ← one_mul <| Real.log (N: ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t

lemma DerivUpperBnd_aux2 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 →
    1 / 2 < σ → ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ ≤ A.exp * 2 * (1 / 3) := by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div, norm_neg, norm_pow, norm_natCast_cpow_of_pos Npos _,
    sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf : N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ * 1 / ‖1 - (↑σ + ↑t * I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  · rw [mul_one]; exact le_trans h (by gcongr; exact UpperBnd_aux2 t_gt hσ.1)
  · rw [inv_eq_one_div, div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num), one_mul]
    apply le_trans t_gt.le ?_
    rw [← abs_neg]; convert! abs_im_le_norm (1 - (σ + t * I)); simp
  · exact mul_nonneg (Real.exp_nonneg _) (by norm_num)

theorem DerivUpperBnd_aux3 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * ↑N ^ (1 - s) / (1 - s)‖ ≤ A.exp * 2 * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
    convert le_trans h ?_ using 1
    · simp [s, norm_natCast_cpow_of_pos Npos _, N]
    · gcongr; exact UpperBnd_aux2 t_gt hσ.1
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t

theorem DerivUpperBnd_aux4 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * (N : ℂ) ^ (-s) / 2‖ ≤ A.exp * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm, RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert le_trans h (UpperBnd_aux2 t_gt hσ.1) using 1
    simp [s, norm_natCast_cpow_of_pos Npos _, N]
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t

theorem DerivUpperBnd_aux5 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → 1 / 2 < σ →
    ‖1 * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1)‖ ≤
    1 / 3 * (2 * |t| * ↑N ^ (-σ) / σ) := by
  intro N s Npos σ_gt
  have neZero : s ≠ 0 := by
    contrapose! σ_gt
    simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re, add_im, mul_im, zero_add, zero_im, s] at σ_gt
    linarith
  have : 1 = 1 / s * s := by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc, norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simp only [s, norm_div, norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ + t * I); simp
  · have hσ : σ ∈ Ioc 0 2 := ⟨(by linarith), hσ.2⟩
    simp only [s]
    have := ZetaBnd_aux1 N (by omega) hσ (by linarith)
    simp only [div_cpow_eq_cpow_neg] at this
    convert! this using 1; congr; funext x; ring_nf

theorem DerivUpperBnd_aux6 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    0 < N → ↑N ≤ |t| → ↑σ + ↑t * I ≠ 1 → 1 / 2 < σ →
    2 * |t| * ↑N ^ (-σ) / σ ≤ 2 * (8 * A.exp) := by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a := |t|) (by positivity) |>.mpr h) ?_
  rw [← mul_assoc, mul_comm _ 8, mul_assoc]
  gcongr
  convert! UpperBnd_aux2 t_gt hσ.1 using 1
  rw [mul_comm, ← Real.rpow_add_one (by positivity)]; ring_nf

lemma DerivUpperBnd_aux7_1 {x σ t : ℝ} (hx : 1 ≤ x) :
    let s := ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have : ‖(x.log : ℂ)‖ = x.log := Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real, this, Complex.norm_cpow_eq_rpow_re_of_pos xpos, ← Real.norm_eq_abs, ← ofReal_ofNat,
    ← ofReal_inv, ← ofReal_add, ← ofReal_sub, ← ofReal_intCast, one_div]

lemma DerivUpperBnd_aux7_2 {x σ : ℝ} (hx : 1 ≤ x) :
    |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log ≤ x ^ (-σ - 1) * x.log := by
  rw [← one_mul (x ^ (-σ - 1) * Real.log x), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (ZetaSum_aux1_3 x) (by norm_num)

lemma DerivUpperBnd_aux7_3 {x σ : ℝ} (xpos : 0 < x) (σnz : σ ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -σ) (Or.inl xpos.ne.symm)
  have h2 := h1.const_mul (1 / σ^2)
  have cancel : 1 / σ^2 * σ = 1 / σ := by field_simp
  rw [neg_mul, mul_neg, ← mul_assoc, cancel] at h2
  have h3 := Real.hasDerivAt_log xpos.ne.symm
  have h4 := HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel := Real.rpow_add xpos (-σ) (-1)
  have : -σ + -1 = -σ - 1 := by rfl
  rw [← Real.rpow_neg_one x, mul_assoc (1 / σ) (x ^ (-σ)), ← cancel, this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp; ring

lemma DerivUpperBnd_aux7_3' {a σ : ℝ} (apos : 0 < a) (σnz : σ ≠ 0) :
    ∀ x ∈ Ici a, HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  intro x hx
  simp at hx
  exact DerivUpperBnd_aux7_3 (by linarith) σnz

lemma DerivUpperBnd_aux7_nonneg {a σ : ℝ} (ha : 1 ≤ a) :
    ∀ x ∈ Ioi a, 0 ≤ x ^ (-σ - 1) * Real.log x := by
  intro x hx
  simp at hx
  bound

lemma DerivUpperBnd_aux7_tendsto {σ : ℝ} (σpos : 0 < σ) :
    Tendsto (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t)) atTop (nhds 0) := by
  have h1 := tendsto_rpow_neg_atTop σpos
  have h2 := h1.const_mul (1 / σ^2)
  have h3 : Tendsto (fun t : ℝ ↦ t ^ (-σ) * Real.log t) atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply div_rpow_eq_rpow_neg _ _ _ hx
  have h4 := h3.const_mul (1 / σ)
  have h5 := (h2.add h4).neg
  convert h5 using 1
  · ext; ring
  simp


open MeasureTheory in
lemma DerivUpperBnd_aux7_4 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ x ^ (-σ - 1) * Real.log x) (Ioi a) volume := by
  apply integrableOn_Ioi_deriv_of_nonneg' (l := 0)
  · exact DerivUpperBnd_aux7_3' (by linarith) (by linarith)
  · exact DerivUpperBnd_aux7_nonneg ha
  · exact DerivUpperBnd_aux7_tendsto σpos

open MeasureTheory in
lemma DerivUpperBnd_aux7_5 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ |(↑⌊x⌋ + (1 : ℝ) / 2 - x)| * x ^ (-σ - 1) * Real.log x)
      (Ioi a) volume := by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c := 1 / 2) <| DerivUpperBnd_aux7_4 σpos ha
  · exact Measurable.aestronglyMeasurable <| Measurable.abs measurable_floor_add_half_sub
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs, _root_.abs_abs]
  exact  ZetaSum_aux1_3 x

open MeasureTheory in
lemma DerivUpperBnd_aux7_integral_eq {a σ : ℝ} (ha : 1 ≤ a) (σpos : 0 < σ) :
    ∫ (x : ℝ) in Ioi a, x ^ (-σ - 1) * Real.log x =
      1 / σ^2 * a ^ (-σ) + 1 / σ * a ^ (-σ) * Real.log a := by
  convert integral_Ioi_of_hasDerivAt_of_nonneg'
    (DerivUpperBnd_aux7_3' (by linarith) (by linarith))
    (DerivUpperBnd_aux7_nonneg ha) (DerivUpperBnd_aux7_tendsto σpos) using 1
  ring

open MeasureTheory in































theorem DerivUpperBnd_aux7 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ ≤
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  have σpos : 0 < σ := lt_trans (by norm_num) σ_gt
  rw [norm_mul, (by ring : 6 * |t| * ↑N ^ (-σ) / σ * Real.log |t| = (2 * |t|) * (3 * ↑N ^ (-σ) / σ * Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x : ℝ) in Ioi (N : ℝ), ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x : ℝ) in Ioi (N : ℝ), |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ ≤ ∫ (x : ℝ) in Ioi (N : ℝ), x ^ (-σ - 1) * x.log := by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        exact DerivUpperBnd_aux7_2 (lt_of_le_of_lt (mod_cast Npos) hx).le
      · apply DerivUpperBnd_aux7_5 σpos (mod_cast Npos)
      apply DerivUpperBnd_aux7_4 σpos (mod_cast Npos)
    _ = 1 / σ^2 * N ^ (-σ) + 1 / σ * N ^ (-σ) * Real.log N :=
      DerivUpperBnd_aux7_integral_eq (mod_cast Npos) σpos
    _ ≤ 3 * ↑N ^ (-σ) / σ * |t|.log := by
      have h2 : 1 / σ * ↑N ^ (-σ) * Real.log ↑N ≤ ↑N ^ (-σ) / σ * Real.log |t| := calc
        _ = ↑N ^ (-σ) / σ * Real.log N := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have : 2 ≤ 2 * Real.log |t| := by
        nth_rewrite 1  [← mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact logt_gt_one t_gt.le |>.le
      have h1 : 1 / σ^2 * ↑N ^ (-σ) ≤ 2 * ↑N ^ (-σ) / σ * Real.log |t| := calc
        1 / σ^2 * ↑N ^ (-σ) = (↑N ^ (-σ) / σ) * (1 / σ) := by ring
        _ ≤ ↑N ^ (-σ) / σ * (2 * Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _ = _ := by ring
      convert! add_le_add h1 h2 using 1
      ring


lemma ZetaDerivUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * 59;
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n)‖ +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖
        ≤ C * Real.log |t| ^ 2 := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, _, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux1 hA hσ.1 t_gt (by simp : (2 : ℝ) ≤ 2)
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux2 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux3 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux4 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * |t| * N ^ (-σ) / σ) +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux5 t_gt hσ Npos σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖ := by
        gcongr; exact DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * |t| * N ^ (-σ) / σ) * (Real.log |t|) := by
        gcongr; exact DerivUpperBnd_aux7 t_gt hσ Npos N_le_t neOne σ_gt
    _ ≤ Real.exp A * 2 * (Real.log |t|) ^ 2 +
      Real.exp A * 2 * (1 / 3) +
      Real.exp A * 2 * (Real.log |t|) +
      Real.exp A * (Real.log |t|) +
      1 / 3 * (2 * (8 * Real.exp A)) +
      (6 * (8 * Real.exp A)) * (Real.log |t|) := by
        gcongr; convert mul_le_mul_of_nonneg_left (DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt) (by norm_num : (0 : ℝ) ≤ 3) using 1 <;> ring
    _ ≤ _ := by
      simp only [C]
      ring_nf
      rw [(by ring : A.exp * |t|.log ^ 2 * 59 = A.exp * |t|.log ^ 2 * 6 + A.exp * |t|.log ^ 2 * 51 +
        A.exp * |t|.log ^ 2 * 2)]
      nth_rewrite 1 [← mul_one A.exp]
      gcongr
      swap
      · nth_rewrite 1 [← mul_one |t|.log, (by ring : |t|.log ^ 2 = |t|.log * |t|.log)]
        gcongr
      nlinarith
























lemma ZetaDerivUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖ζ' (σ + t * I)‖ ≤ C * Real.log |t| ^ 2 := by
  obtain ⟨A, hA, _, _, _⟩ := ZetaUpperBnd
  let C := Real.exp A * 59
  refine ⟨A, hA, C, by positivity, ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, N_le_t, _, _, σPos, neOne⟩ := UpperBnd_aux hA t_gt σ_ge
  rw [← DerivZeta0EqDerivZeta Npos (by simp [σPos]) neOne]
  set N : ℕ := ⌊|t|⌋₊
  rw [(HasDerivAtZeta0 Npos (s := σ + t * I) (by simp [σPos]) neOne).deriv]
  dsimp only [ζ₀']
  rw [← add_assoc]
  set aa := ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)
  set bb := -(N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I)) ^ 2
  set cc := (Real.log N) * (N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I))
  set dd := (Real.log N) * (N : ℂ) ^ (-(σ + t * I)) / 2
  set ee := 1 * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1)
  set ff := (σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1) * -(Real.log x)
  rw [(by ring : aa + (bb + cc) + dd + ee + ff = aa + bb + cc + dd + ee + ff)]
  apply le_trans (by apply norm_add₆_le) ?_
  convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge, σ_le⟩

lemma Tendsto_nhdsWithin_punctured_map_add {f : ℝ → ℝ} (a x : ℝ)
    (f_mono : StrictMono f) (f_iso : Isometry f) :
    Tendsto (fun y ↦ f y + a) (𝓝[>] x) (𝓝[>] (f x + a)) := by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro v hv
  simp only [mem_nhdsWithin] at hv
  obtain ⟨u, hu, hu2, hu3⟩ := hv
  let t := {x | f x + a ∈ u}
  have : t ∩ Ioi x ∈ 𝓝[>] x := by
    simp only [mem_nhdsWithin]
    use t
    simp only [subset_inter_iff, inter_subset_left, inter_subset_right, and_self,
      and_true, t, mem_ofPred_eq]
    refine ⟨?_, by simp [hu2]⟩
    simp only [Metric.isOpen_iff, gt_iff_lt, mem_ofPred_eq] at hu ⊢
    intro x hx
    obtain ⟨ε, εpos, hε⟩ := hu (f x + a) hx
    simp only [Metric.ball, ofPred_subset_ofPred] at hε ⊢
    exact ⟨ε, εpos, fun _ hy ↦ hε (by simp [isometry_iff_dist_eq.mp f_iso, hy])⟩
  filter_upwards [this]
  intro b hb
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, t] at hb
  refine hu3 ?_
  simp only [mem_inter_iff, mem_Ioi, add_lt_add_iff_right]
  exact ⟨hb.1, f_mono hb.2⟩

lemma Tendsto_nhdsWithin_punctured_add (a x : ℝ) :
    Tendsto (fun y ↦ y + a) (𝓝[>] x) (𝓝[>] (x + a)) :=
  Tendsto_nhdsWithin_punctured_map_add a x strictMono_id isometry_id

lemma riemannZeta_isBigO_near_one_horizontal :
    (fun x : ℝ ↦ ζ (1 + x)) =O[𝓝[>] 0] (fun x ↦ (1 : ℂ) / x) := by
  have : (fun w : ℂ ↦ ζ (1 + w)) =O[𝓝[≠] 0] (1 / ·) := by
    have H : Tendsto (fun w ↦ w * ζ (1 + w)) (𝓝[≠] 0) (𝓝 1) := by
      convert Tendsto.comp (f := fun w ↦ 1 + w) riemannZeta_residue_one ?_ using 1
      · ext w
        simp only [Function.comp_apply, add_sub_cancel_left]
      · refine tendsto_iff_comap.mpr <| map_le_iff_le_comap.mp <| Eq.le ?_
        convert Homeomorph.map_punctured_nhds_eq (Homeomorph.addLeft (1 : ℂ)) 0 using 2 <;> simp
    exact ((Asymptotics.isBigO_mul_iff_isBigO_div eventually_mem_nhdsWithin).mp <|
      Tendsto.isBigO_one ℂ H).trans <| Asymptotics.isBigO_refl ..
  exact (isBigO_comp_ofReal_nhds_ne this).mono <| nhdsGT_le_nhdsNE 0
















lemma ZetaNear1BndFilter :
    (fun σ : ℝ ↦ ζ σ) =O[𝓝[>](1 : ℝ)] (fun σ ↦ (1 : ℂ) / (σ - 1)) := by
  have := Tendsto_nhdsWithin_punctured_add (a := -1) (x := 1)
  simp only [add_neg_cancel, ← sub_eq_add_neg] at this
  have := riemannZeta_isBigO_near_one_horizontal.comp_tendsto this
  convert this using 1 <;> {ext; simp}














lemma ZetaNear1BndExact :
    ∃ (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (_ : σ ∈ Ioc 1 2), ‖ζ σ‖ ≤ c / (σ - 1) := by
  have := ZetaNear1BndFilter
  rw [Asymptotics.isBigO_iff] at this
  obtain ⟨c, U, hU, V, hV, h⟩ := this
  obtain ⟨T, hT, T_open, h1T⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp T_open 1 h1T
  simp only [Metric.ball] at hε
  replace hε : Ico 1 (1 + ε) ⊆ U := by
    refine subset_trans (subset_trans ?_ hε) hT
    intro x hx
    simp only [mem_Ico] at hx
    simp only [dist, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let W := Icc (1 + ε) 2
  have W_compact : IsCompact {ofReal z | z ∈ W} :=
    IsCompact.image isCompact_Icc continuous_ofReal
  have cont : ContinuousOn ζ {ofReal z | z ∈ W} := by
    apply HasDerivAt.continuousOn (f' := ζ')
    intro σ hσ
    exact (differentiableAt_riemannZeta (by contrapose! hσ; simp [W, hσ, εpos])).hasDerivAt
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn W_compact cont
  let C' := max (C + 1) 1
  replace hC : ∀ (σ : ℝ), σ ∈ W → ‖ζ σ‖ < C' := by
    intro σ hσ
    simp only [lt_max_iff, C']
    have := hC σ
    simp only [mem_ofPred_eq, ofReal_inj, exists_eq_right] at this
    exact Or.inl <| lt_of_le_of_lt (this hσ) (by norm_num)
  have Cpos : 0 < C' := by simp [C']
  use max (2 * C') c, (by simp [Cpos])
  intro σ ⟨σ_ge, σ_le⟩
  by_cases hσ : σ ∈ U ∩ V
  · simp only [← h, mem_ofPred_eq] at hσ
    apply le_trans hσ ?_
    norm_cast
    have : 0 ≤ 1 / (σ - 1) := by apply one_div_nonneg.mpr; linarith
    simp only [Real.norm_eq_abs, abs_eq_self.mpr this, mul_div, mul_one]
    exact div_le_div₀ (by simp [Cpos.le]) (by simp) (by linarith) (by rfl)
  · replace hσ : σ ∈ W := by
      simp only [mem_inter_iff, hV σ_ge, and_true] at hσ
      simp only [mem_Icc, σ_le, and_true, W]
      contrapose! hσ; exact hε ⟨σ_ge.le, hσ⟩
    apply le_trans (hC σ hσ).le ((le_div_iff₀ (by linarith)).mpr ?_)
    rw [le_max_iff, mul_comm 2]; exact Or.inl <| mul_le_mul_of_nonneg_left (by linarith) Cpos.le

/-- For positive `x` and nonzero `y` we have that
$|\zeta(x)^3 \cdot \zeta(x+iy)^4 \cdot \zeta(x+2iy)| \ge 1$. -/
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖ζ (1 + x) ^ 3 * ζ (1 + x + I * y) ^ 4 * ζ (1 + x + 2 * I * y)‖ ≥ 1 := by
  have h₀ : 1 < ( 1 + x : ℂ).re := by simp[hx]
  have h₁ : 1 < (1 + x + I * y).re := by simp [hx]
  have h₂ : 1 < (1 + x + 2 * I * y).re := by simp [hx]
  simpa only [one_pow, norm_mul, norm_pow, DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta, h₀, h₁, h₂] using
    DirichletCharacter.norm_LSeries_product_ge_one (1 : DirichletCharacter ℂ 1) hx y


theorem ZetaLowerBound1_aux1 {σ t : ℝ} (this : 1 ≤ ‖ζ σ‖ ^ (3 : ℝ) * ‖ζ (σ + I * t)‖ ^ (4 : ℝ) * ‖ζ (σ + 2 * I * t)‖) :
  ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖ζ (σ + t * I)‖ ≥ 1 := by
  use (one_le_pow_iff_of_nonneg (by bound) four_ne_zero).1 (by_contra (this.not_gt ∘ ?_))
  simp_rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num [mul_right_comm, mul_comm (t : ℂ), mul_pow]

lemma ZetaLowerBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖ζ (σ + t * I)‖ ≥ 1 := by
  -- Start with the fundamental identity
  have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
  simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast]
    at this
  apply ZetaLowerBound1_aux1 this

lemma ZetaLowerBound2 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / (‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4)) ≤ ‖ζ (σ + t * I)‖ := by
  have := ZetaLowerBound1 (t := t) σ_gt
  exact (div_le_iff₀' (pos_of_mul_pos_left (one_pos.trans_le this) (norm_nonneg _) ) ).mpr this

theorem ZetaLowerBound3_aux1 (A : ℝ) (ha : A ∈ Ioc 0 (1 / 2)) (t : ℝ)
  (ht_2 : 3 < |2 * t|) : 0 < A / Real.log |2 * t| := by
  exact div_pos ha.1 <| Real.log_pos (by linarith)

theorem ZetaLowerBound3_aux2 {C : ℝ}
  {σ t : ℝ}
  (ζ_2t_bound : ‖ζ (σ + (2 * t) * I)‖ ≤ C * Real.log |2 * t|) :
  ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤ (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
  bound

theorem ZetaLowerBound3_aux3 (C : ℝ) (c_near : ℝ) {σ : ℝ} (t : ℝ) (σ_gt : 1 < σ) :
  c_near ^ ((3 : ℝ) / 4) * ((-1 + σ) ^ ((3 : ℝ) / 4))⁻¹ * C ^ ((1 : ℝ) / 4) * Real.log |t * 2| ^ ((1 : ℝ) / 4) =
    c_near ^ ((3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * Real.log |t * 2| ^ ((1 : ℝ) / 4) * (-1 + σ) ^ (-(3 : ℝ) / 4) := by
  exact (symm) (.trans (by rw [neg_div, Real.rpow_neg (by linarith)]) (by ring))

theorem ZetaLowerBound3_aux4 (C : ℝ) (hC : 0 < C)
  (c_near : ℝ) (hc_near : 0 < c_near) {σ : ℝ} (t : ℝ) (ht : 3 < |t|)
  (σ_gt : 1 < σ)
   :
  0 < c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * Real.log |2 * t| ^ ((1 : ℝ) / 4) := by
  match sub_pos.mpr σ_gt with | S => match Real.log_pos (by simp; linarith : abs (2 *t) > 1) with | S => positivity

theorem ZetaLowerBound3_aux5
  {σ : ℝ} (t : ℝ)
  (this : ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) * ‖ζ (σ + t * I)‖ ≥ 1) :
  0 < ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) :=
  pos_of_mul_pos_left (this.trans_lt' zero_lt_one) (norm_nonneg _)















lemma ZetaLowerBound3 :
    ∃ c > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    c * (σ - 1) ^ ((3 : ℝ) / 4) / (Real.log |t|) ^ ((1 : ℝ) / 4) ≤ ‖ζ (σ + t * I)‖ := by
  obtain ⟨A, ha, C, hC, h_upper⟩ := ZetaUpperBnd
  obtain ⟨c_near, hc_near, h_near⟩ := ZetaNear1BndExact

  use 1 / (c_near ^ ((3 : ℝ) / 4) * (2 * C) ^ ((1 : ℝ) / 4)), by positivity
  intro σ hσ t ht
  obtain ⟨σ_gt, σ_le⟩ := hσ

  -- Use ZetaLowerBound2
  have lower := ZetaLowerBound2 (t := t) σ_gt
  apply le_trans _ lower

  -- Now we need to bound the denominator from above
  -- This will give us a lower bound on the whole expression

  -- Upper bound on ‖ζ σ‖ from ZetaNear1BndExact
  have ζ_σ_bound : ‖ζ σ‖ ≤ c_near / (σ - 1) := by
    exact h_near σ ⟨σ_gt, σ_le⟩

  have ht_2 : 3 < |2 * t| := by simp only [abs_mul, Nat.abs_ofNat]; linarith

  -- Upper bound on ‖ζ (σ + 2*t * I)‖ from ZetaUpperBnd

  have σ_in_range : σ ∈ Icc (1 - A / Real.log |2 * t|) 2 := by
    constructor
    · -- σ ≥ 1 - A / Real.log |2*t|
      have : 0 < A / Real.log |2 * t| := by
        exact ZetaLowerBound3_aux1 A ha t ht_2
      nlinarith
    · exact σ_le

  have ζ_2t_bound := h_upper σ (2 * t) ht_2 σ_in_range

  -- Combine the bounds
  have denom_bound : ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤
      (c_near / (σ - 1)) ^ ((3 : ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    apply mul_le_mul
    · apply Real.rpow_le_rpow (norm_nonneg _) ζ_σ_bound (by norm_num)
    · apply ZetaLowerBound3_aux2
      convert ζ_2t_bound
      norm_cast
    · apply Real.rpow_nonneg (norm_nonneg _)
    · apply Real.rpow_nonneg (div_nonneg (by linarith) (by linarith))

  -- Simplify the bound
  have : (c_near / (σ - 1)) ^ ((3 : ℝ) / 4) * (C * Real.log |2 * t|) ^ ((1 : ℝ) / 4) =
         c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * (Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    rw [Real.div_rpow (by linarith) (by linarith), Real.mul_rpow (by linarith) (Real.log_nonneg (by linarith))]
    ring_nf
    exact ZetaLowerBound3_aux3 _ _ _ σ_gt
  rw [this] at denom_bound

  -- Take reciprocal (flipping inequality)
  have pos_left : 0 < c_near ^ ((3 : ℝ) / 4) * (σ - 1) ^ (-(3 : ℝ) / 4) * C ^ ((1 : ℝ) / 4) * (Real.log |2 * t|) ^ ((1 : ℝ) / 4) := by
    apply ZetaLowerBound3_aux4 C hC c_near hc_near t ht σ_gt

  have pos_right : 0 < ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
    -- This follows from ZetaLowerBound1 - if either factor were zero, we'd get 0 ≥ 1
    apply ZetaLowerBound3_aux5 _ <| ZetaLowerBound1 (t := t) σ_gt


  use (div_le_div_of_nonneg_left zero_le_one pos_right denom_bound).trans' ?_
  simp_rw [abs_mul, abs_two, neg_div, Real.rpow_neg (sub_pos.2 σ_gt).le] at *
  have hlog : 0 < Real.log |t| := Real.log_pos <| ht.trans' <| by norm_num
  have : 0 < Real.log |t| ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlog _
  have hlog2 : 0 < Real.log (2 * |t|) := Real.log_pos <| ht_2.trans' <| by norm_num
  have : 0 < Real.log (2 * |t|) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlog2 (1 / 4)
  field_simp
  rw [Real.mul_rpow two_pos.le hC.le]
  move_mul [C ^ (1 / 4)]
  rw [mul_le_mul_iff_left₀]
  swap
  · positivity
  rw [← Real.mul_rpow two_pos.le hlog.le]
  apply Real.rpow_le_rpow hlog2.le ?_ (by norm_num)
  rw [← Real.log_rpow (ht.trans' (by norm_num))]
  apply Real.log_le_log (ht_2.trans' (by norm_num))
  rw [Real.rpow_two, sq]
  gcongr
  exact ht.trans' (by norm_num) |>.le


















lemma ZetaInvBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / ‖ζ (σ + t * I)‖ ≤ ‖ζ σ‖ ^ ((3 : ℝ) / 4) * ‖ζ (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
  apply (div_le_iff₀ ?_).mpr
  · apply (Real.rpow_le_rpow_iff (z := 4) (by norm_num) ?_ (by norm_num)).mp
    · simp only [Real.one_rpow]
      rw [Real.mul_rpow, Real.mul_rpow, ← Real.rpow_mul, ← Real.rpow_mul]
      · simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.div_mul_cancel, Real.rpow_one]
        conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm]
        rw [← mul_assoc]
        have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
        simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast] at this
        convert this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  · have s_ne_one : σ + t * I ≠ 1 := by
      contrapose! σ_gt; apply le_of_eq; apply And.left; simpa [Complex.ext_iff] using σ_gt
    simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])

lemma Ioi_union_Iio_mem_cocompact {a : ℝ} (ha : 0 ≤ a) : Ioi (a : ℝ) ∪ Iio (-a : ℝ) ∈ cocompact ℝ := by
  simp only [Filter.mem_cocompact]
  use Icc (-a) a
  constructor
  · exact isCompact_Icc
  · rw [@compl_subset_iff_union, ← union_assoc, Icc_union_Ioi_eq_Ici, union_comm, Iio_union_Ici]
    linarith

lemma lt_abs_mem_cocompact {a : ℝ} (ha : 0 ≤ a) : {t | a < |t|} ∈ cocompact ℝ := by
  convert Ioi_union_Iio_mem_cocompact ha using 1; ext t
  simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]















lemma ZetaInvBound2 :
    ∃ C > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    1 / ‖ζ (σ + t * I)‖ ≤ C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4) := by
  obtain ⟨A, ha, C, hC, h⟩ := ZetaUpperBnd
  obtain ⟨c, hc, h_inv⟩ := ZetaNear1BndExact
  refine ⟨(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4), by positivity, ?_⟩
  intro σ hσ t t_gt
  obtain ⟨σ_gt, σ_le⟩ := hσ
  have ht' : 3 < |2 * t| := by simp only [abs_mul, Nat.abs_ofNat]; linarith
  have hnezero: ((σ - 1) / c) ^ (-3 / 4 : ℝ) ≠ 0 := by
    have : (σ - 1) / c ≠ 0 := ne_of_gt <| div_pos (by linarith) hc
    contrapose! this
    rwa [Real.rpow_eq_zero (div_nonneg (by linarith) hc.le) (by norm_num)] at this
  calc
    _ ≤ ‖‖ζ σ‖ ^ (3 / 4 : ℝ) * ‖ζ (↑σ + 2 * ↑t * I)‖ ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * ‖ζ (↑σ + 2 * ↑t * I)‖ ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * (Real.log |2 * t|) ^ (1 / 4 : ℝ)‖ := ?_
    _ ≤ ‖((σ - 1) / c) ^ (-3 / 4 : ℝ) * C ^ (1 / 4 : ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4 : ℝ)‖ := ?_
    _ = ‖((σ - 1)) ^ (-3 / 4 : ℝ) * c ^ (3 / 4 : ℝ) * (C ^ (1 / 4 : ℝ) * (Real.log (|t| ^ 2)) ^ (1 / 4 : ℝ))‖ := ?_
    _ = ‖((σ - 1)) ^ (-3 / 4 : ℝ) * c ^ (3 / 4 : ℝ) * ((2 * C) ^ (1 / 4 : ℝ) * Real.log |t| ^ (1 / 4 : ℝ))‖ := ?_
    _ = _ := ?_
  · simp only [norm_mul]
    convert ZetaInvBound1 σ_gt using 2
    <;> exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
  · have bnd1: ‖ζ σ‖ ^ (3 / 4 : ℝ) ≤ ((σ - 1) / c) ^ (-(3 : ℝ) / 4) := by
      have : ((σ - 1) / c) ^ (-(3 : ℝ) / 4) = (((σ - 1) / c) ^ (-1 : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_mul ?_]
        · ring_nf
        · exact div_nonneg (by linarith) hc.le
      rw [this]
      apply Real.rpow_le_rpow (by simp [norm_nonneg]) ?_ (by norm_num)
      convert! h_inv σ ⟨σ_gt, σ_le⟩ using 1; simp [Real.rpow_neg_one, inv_div]
    simp only [norm_mul]
    apply (mul_le_mul_iff_left₀ ?_).mpr
    · convert! bnd1 using 1
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
      · exact abs_eq_self.mpr <| Real.rpow_nonneg (div_nonneg (by linarith) hc.le) _
    · apply lt_iff_le_and_ne.mpr ⟨(by simp), ?_⟩
      have : ζ (↑σ + 2 * ↑t * I) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
      symm; exact fun h2 ↦ this (by simpa using h2)
  · replace h := h σ (2 * t) (by simpa using ht') ⟨?_, σ_le⟩
    · have : 0 ≤ Real.log |2 * t| := Real.log_nonneg (by linarith)
      conv => rhs; rw [mul_assoc, ← Real.mul_rpow hC.le this]
      rw [norm_mul, norm_mul]
      conv => rhs; rhs; rw [Real.norm_rpow_of_nonneg <| mul_nonneg hC.le this]
      conv => lhs; rhs; rw [Real.norm_rpow_of_nonneg <| norm_nonneg _]
      apply (mul_le_mul_iff_right₀ ?_).mpr
      · apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        convert h using 1
        · simp
        · rw [Real.norm_eq_abs, abs_eq_self.mpr <| mul_nonneg hC.le this]
      · simpa only [Real.norm_eq_abs, abs_pos]
    · linarith [(div_nonneg ha.1.le (Real.log_nonneg (by linarith)) : 0 ≤ A / Real.log |2 * t|)]
  · simp only [Real.log_abs, norm_mul]
    apply (mul_le_mul_iff_right₀ ?_).mpr
    · rw [← Real.log_abs, Real.norm_rpow_of_nonneg <| Real.log_nonneg (by linarith)]
      have : 1 ≤ |(|t| ^ 2)| := by
        simp only [_root_.sq_abs, _root_.abs_pow, one_le_sq_iff_one_le_abs]
        linarith
      conv => rhs; rw [← Real.log_abs, Real.norm_rpow_of_nonneg <| Real.log_nonneg this]
      apply Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      · rw [Real.norm_eq_abs, abs_eq_self.mpr <| Real.log_nonneg (by linarith)]
        rw [abs_eq_self.mpr <| Real.log_nonneg this, abs_mul, Real.log_abs, Nat.abs_ofNat]
        apply Real.log_le_log (mul_pos (by norm_num) (by linarith)) (by nlinarith)
    · apply mul_pos (abs_pos.mpr hnezero) (abs_pos.mpr ?_)
      have : C ≠ 0 := ne_of_gt hC
      contrapose! this; rwa [Real.rpow_eq_zero (by linarith) (by norm_num)] at this
  · have : (-3 : ℝ) / 4 = -((3 : ℝ)/ 4) := by norm_num
    simp only [norm_mul, mul_eq_mul_right_iff, this, ← mul_assoc]; left; left
    conv => lhs; rw [Real.div_rpow (by linarith) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, norm_mul]
  · simp only [Real.log_pow, Nat.cast_ofNat, norm_mul, Real.norm_eq_abs]
    congr! 1
    rw [Real.mul_rpow (by norm_num) hC.le, Real.mul_rpow (by norm_num) <|
        Real.log_nonneg (by linarith), abs_mul, abs_mul, ← mul_assoc, mul_comm _ |2 ^ (1 / 4)|]
  · simp only [norm_mul, Real.norm_eq_abs]
    have : (2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4) =
      |(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4)| := by
      rw [abs_eq_self.mpr (by apply mul_nonneg <;> (apply Real.rpow_nonneg; linarith))]
    rw [this, abs_mul, abs_eq_self.mpr (by apply Real.rpow_nonneg; linarith), abs_eq_self.mpr (by positivity),
      abs_eq_self.mpr (by positivity), abs_eq_self.mpr (by apply Real.rpow_nonneg (Real.log_nonneg (by linarith)))]
    ring_nf

set_option backward.isDefEq.respectTransparency false in
lemma deriv_fun_re {t : ℝ} {f : ℂ → ℂ} (diff : ∀ (σ : ℝ), DifferentiableAt ℂ f (↑σ + ↑t * I)) :
    (deriv fun {σ₂ : ℝ} ↦ f (σ₂ + t * I)) = fun (σ : ℝ) ↦ deriv f (σ + t * I) := by
  ext σ
  have := deriv_comp (h := fun (σ : ℝ) ↦ σ + t * I) (h₂ := f) σ (diff σ) ?_
  · simp only [deriv_add_const', _root_.deriv_ofReal, mul_one] at this
    exact this
  · apply DifferentiableAt.add_const _ <| differentiableAt_ofReal σ

set_option backward.isDefEq.respectTransparency false in











lemma Zeta_eq_int_derivZeta {σ₁ σ₂ t : ℝ} (t_ne_zero : t ≠ 0) :
    (∫ σ in σ₁..σ₂, ζ' (σ + t * I)) = ζ (σ₂ + t * I) - ζ (σ₁ + t * I) := by
  have diff : ∀ (σ : ℝ), DifferentiableAt ℂ ζ (σ + t * I) := by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero; apply And.right; simpa [Complex.ext_iff] using t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro s _
    apply DifferentiableAt.comp
    · exact (diff s).restrictScalars ℝ
    · exact DifferentiableAt.add_const (c := t * I) <| differentiableAt_ofReal _
  · apply ContinuousOn.comp (g := ζ') ?_ ?_ (mapsTo_image _ _)
    · apply HasDerivAt.continuousOn (f' := deriv <| ζ')
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx : x ≠ 1 := by
        contrapose! hx
        simp only [hx, mem_image, Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im, not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact differentiableAt_deriv_riemannZeta hx
    · exact continuous_ofReal.continuousOn.add continuousOn_const
















lemma Zeta_diff_Bnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ₁ σ₂ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : 1 - A / Real.log |t| ≤ σ₁) (_ : σ₂ ≤ 2) (_ : σ₁ < σ₂),
    ‖ζ (σ₂ + t * I) - ζ (σ₁ + t * I)‖ ≤  C * Real.log |t| ^ 2 * (σ₂ - σ₁) := by
  obtain ⟨A, hA, C, Cpos, hC⟩ := ZetaDerivUpperBnd
  refine ⟨A, hA, C, Cpos, ?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero : t ≠ 0 := by contrapose! t_gt; simp only [t_gt, abs_zero, Nat.ofNat_nonneg]
  rw [← Zeta_eq_int_derivZeta t_ne_zero]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr; rw [_root_.abs_of_nonneg (by linarith)]
  · intro σ hσ; rw [uIoc_of_le σ₁_lt_σ₂.le, mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le, le_trans hσ.2 σ₂_le⟩

lemma ZetaInvBnd_aux' {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| < Real.log |t| ^ (9 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y := 1) (z := 9) logt_gt_one |>.mpr (by norm_num)

lemma ZetaInvBnd_aux {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| ≤ Real.log |t| ^ (9 : ℝ) :=
    ZetaInvBnd_aux' logt_gt_one |>.le

lemma ZetaInvBnd_aux2 {A C₁ C₂ : ℝ} (Apos : 0 < A) (C₁pos : 0 < C₁) (C₂pos : 0 < C₂)
    (hA : A ≤ 1 / 2 * (C₁ / (C₂ * 2)) ^ (4 : ℝ)) :
    0 < (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹ := by
  simp only [inv_pos, sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [← Real.rpow_one A]
  rw [← Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z := 4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm, mul_one, Real.rpow_ofNat]
  apply half_lt_self
  positivity
































lemma ZetaInvBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    1 / ‖ζ (σ + t * I)‖ ≤ C * (Real.log |t|) ^ (7 : ℝ) := by
  obtain ⟨C', C'pos, hC₁⟩ := ZetaInvBound2
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd
  set C₁ := 1 / C'
  let A := min A' <| (1 / 2 : ℝ) * (C₁ / (C₂ * 2)) ^ (4 : ℝ)
  have Apos : 0 < A := by have := hA'.1; positivity
  have Ale : A ≤ 1 / 2 := by dsimp only [A]; apply min_le_iff.mpr; left; exact hA'.2
  set C := (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹
  have Cpos : 0 < C := by
    refine ZetaInvBnd_aux2 (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A, ⟨Apos, by linarith [hA'.2]⟩ , C, Cpos, ?_⟩
  intro σ t t_gt hσ
  have logt_gt_one := logt_gt_one t_gt.le
  have σ_ge : 1 - A / Real.log |t| ≤ σ := by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ (9 : ℝ) ≤ A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  obtain ⟨_, _, neOne⟩ := UpperBnd_aux ⟨Apos, Ale⟩ t_gt σ_ge
  set σ' := 1 + A / Real.log |t| ^ (9 : ℝ)
  have σ'_gt : 1 < σ' := by simp only [σ', lt_add_iff_pos_right]; positivity
  have σ'_le : σ' ≤ 2 := by
    simp only [σ']
    suffices A / Real.log |t| ^ (9 : ℝ) < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact lt_trans₄ (by linarith) logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
  set s := σ + t * I
  set s' := σ' + t * I
  by_cases h0 : ‖ζ s‖ ≠ 0
  swap
  · simp only [ne_eq, not_not] at h0; simp only [h0, div_zero]; positivity
  apply div_le_iff₀ (by positivity) |>.mpr <| div_le_iff₀' (by positivity) |>.mp ?_
  have pos_aux : 0 < (σ' - 1) := by linarith
  calc
    _ ≥ ‖ζ s'‖ - ‖ζ s - ζ s'‖ := ?_
    _ ≥ C₁ * (σ' - 1) ^ ((3 : ℝ)/ 4) * Real.log |t|  ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ 2 * (σ' - σ) := ?_
    _ ≥ C₁ * (A / Real.log |t| ^ (9 : ℝ)) ^ ((3 : ℝ)/ 4) * Real.log |t| ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ (2 : ℝ) * 2 * A / Real.log |t| ^ (9 : ℝ) := ?_
    _ ≥ C₁ * A ^ ((3 : ℝ)/ 4) * Real.log |t| ^ (-7 : ℝ) - C₂ * 2 * A * Real.log |t| ^ (-7 : ℝ) := ?_
    _ = (C₁ * A ^ ((3 : ℝ)/ 4) - C₂ * 2 * A) * Real.log |t| ^ (-7 : ℝ) := by ring
    _ ≥ _ := ?_
  · apply ge_iff_le.mpr
    convert norm_sub_norm_le (a := ζ s') (b := ζ s' - ζ s) using 1
    · rw [(by simp : ζ s' - ζ s = -(ζ s - ζ s'))]; simp only [norm_neg]
    · simp
  · apply sub_le_sub
    · have := one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt, σ'_le⟩ t t_gt
      · convert this using 1
        rw [one_div, mul_inv_rev, mul_comm, mul_inv_rev, mul_comm _ C'⁻¹]
        simp only [one_div C', C₁]
        congr <;> (rw [← Real.rpow_neg (by linarith), neg_div]); rw [neg_neg]
      · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    · rw [(by simp : ζ s - ζ s' = -(ζ s' - ζ s)), norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ; exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right, ← add_sub_right_comm, le_sub_iff_add_le, add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  · apply sub_le_sub (by simp only [add_sub_cancel_left, σ']; exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc, mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h : σ' + (1 - A / Real.log |t| ^ (9 : ℝ)) ≤ (1 + A / Real.log |t| ^ (9 : ℝ)) + σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1; ring_nf
    exact add_le_add (by linarith) (by linarith [hσ.1])
  · simp_rw [tsub_le_iff_right, div_eq_mul_inv _ (Real.log |t| ^ (9 : ℝ))]
    rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs; lhs; rw [mul_assoc, ← Real.rpow_add (by positivity)]
    rw [(by ring : C₂ * Real.log |t| ^ (2 : ℝ) * A * Real.log |t| ^ (-9 : ℝ) * 2 = C₂ * (Real.log |t| ^ (2 : ℝ) * Real.log |t| ^ (-9 : ℝ) ) * A * 2)]
    rw [← Real.rpow_add (by positivity)]; norm_num; group; exact le_rfl
  · apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm C, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have := inv_inv C ▸ mul_inv_cancel₀ (a := C⁻¹) (by positivity) |>.symm.le
    simpa [C] using this



-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**

/-
Annoyingly, it is not immediate from this that $\zeta$ doesn't vanish there! That's because
$1/0 = 0$ in Lean. So we give a second proof of the same fact (refactor this later), with a lower
 bound on $\zeta$ instead of upper bound on $1 / \zeta$.
-/











lemma ZetaLowerBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) 1),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖ζ (σ + t * I)‖ := by
  obtain ⟨C₁, C₁pos, hC₁⟩ := ZetaLowerBound3
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd

  -- Pick the right constants.
  -- Don't really like this because I can only do that after first finishing the proof.
  -- Is there a way to delay picking those
  let A := min A' ((C₁ / (4 * C₂)) ^ 4)
  have hA : A ∈ Ioc 0 (1 / 2) :=
    ⟨lt_min hA'.1 (by positivity), (min_le_left A' _).trans hA'.2⟩

  let C := C₁ * A ^ ((3:ℝ) /4) - 2 * C₂ * A
  have hc_pos : 0 < C := by
    have:= A.rpow_le_rpow hA.1.le (min_le_right _ _) (inv_pos.mpr four_pos).le
    erw [Real.pow_rpow_inv_natCast (div_pos C₁pos (mul_pos four_pos C₂pos)).le four_ne_zero,
      le_div_iff₀ (mul_pos four_pos C₂pos)] at this
    norm_num [mul_assoc, C, mul_left_comm, C₂pos, hA.1,
      (mul_le_mul_of_nonneg_right this (A.rpow_nonneg hA.1.le _)).trans_lt', ←A.rpow_add]

  refine ⟨A, hA, C, hc_pos, fun σ t L ⟨σ_low_bound, σ_le_one⟩=>?_⟩

  -- From here I followed the proof found in the blueprint
  let σ' := 1 + A / Real.log |t| ^  (9 : ℝ)

  have triangular :  ‖ζ (σ + t * I)‖ ≥  ‖ζ (σ' + t * I)‖ -  ‖ζ (σ + t * I) - ζ (σ' + t * I)‖ := by
    apply sub_le_iff_le_add.mpr.comp (sub_sub_self @_ (@_ : ℂ)▸norm_sub_le _ _).trans
      (by rw [add_comm])

  have one_leLogT : 1 ≤ Real.log |t| := (logt_gt_one L.le).le
  have one_half_le_log_pow : 1 / 2 ≤ Real.log |t| ^ 9 :=
    one_half_lt_one.le.trans <| one_le_pow₀ one_leLogT

  have σ'_ge : 1 ≤ σ' := by
    simp_all only [gt_iff_lt, mem_Ioc, Real.log_abs, one_div, and_imp, tsub_le_iff_right,
      lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos, mul_pos_iff_of_pos_left, pow_pos,
      and_self, inf_le_iff, true_or, sub_pos, mem_Ico, and_true, ofReal_add, ofReal_one,
      ofReal_div, ge_iff_le, le_add_iff_nonneg_right, A, C, σ']
    apply div_nonneg
    · apply le_min
      · linarith
      · have : (C₁ / (4 * C₂)) ^ 4 = ((C₁ / (4 * C₂)) ^ 2) ^ 2 := by ring
        rw [this]
        apply sq_nonneg
    · positivity

  have right_sub :  -‖ζ (σ + t * I) -  ζ (σ' + t * I)‖ ≥ - C₂ * Real.log |t| ^ 2 * (σ' - σ) := by
    change - C₂ * Real.log |t| ^ 2 * (σ' - σ) ≤ -‖ζ (σ + t * I) -  ζ (σ' + t * I)‖
    have := hC₂ σ σ' t L ?_ ?_ ?_
    · convert! neg_le_neg this using 1
      · ring
      · congr! 1
        have : ζ (↑σ + ↑t * I) - ζ (↑σ' + ↑t * I) =
            - (ζ (↑σ' + ↑t * I) - ζ (↑σ + ↑t * I)) := by ring
        rw [this, norm_neg]
    · have : 1 - A' / Real.log |t| ≤ (1 : ℝ) - A / (Real.log |t|) ^ (9 : ℝ) := by
        gcongr
        · exact hA'.1.le
        · bound
        · rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
          exact Real.rpow_le_rpow_of_exponent_le one_leLogT Nat.one_le_ofNat
      linarith
    · have : σ' ≤ 1 + A := by
        simp_all only [gt_iff_lt, mem_Ioc, Real.log_abs, one_div, and_imp, tsub_le_iff_right,
          lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos, mul_pos_iff_of_pos_left, pow_pos,
          and_self, inf_le_iff, true_or, sub_pos, mem_Ico, and_true, ofReal_add, ofReal_one,
          ofReal_div, ge_iff_le, le_add_iff_nonneg_right, add_le_add_iff_left, le_inf_iff,
          σ', A, C]
        have : 1 ≤ Real.log t ^ (9 : ℝ) := Real.one_le_rpow one_leLogT (Nat.ofNat_nonneg' 9)
        refine ⟨?_, ?_⟩
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            left
            bound
          · exact le_trans (zero_le_one) this
        · rw [← min_div_div_right]
          · rw [min_le_iff]
            right
            bound
          · exact le_trans (zero_le_one) this
      · bound [hA.2]
    · linarith

  have right' : -‖ζ (σ + t * I) -  ζ (σ' + t * I)‖   ≥ - C₂ * 2 * A / Real.log |t| ^ 7 := by
    have := (abs t).log_pos (by bound)
    refine right_sub.trans' ((div_le_iff₀ (pow_pos this 7)).2 @?_|>.trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_left σ_low_bound (1+_) )
        (by ·linear_combination C₂*this*(.log |t|))))
    exact (mod_cast (by linear_combination (2 *_* A) *div_self ↑(pow_pos this 09).ne'))

  have left_sub : ‖ζ (σ' + t * I)‖ ≥ C₁ * (σ' - 1) ^ ((3:ℝ) /4) / Real.log |t| ^ 4 := by
    use (hC₁ ⟨lt_add_of_pos_right (1) (by bound[hA.1]),
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans (?_)))⟩ t L).trans' ?_
    · norm_num only [one_mul, Real.rpow_ofNat, one_half_le_log_pow]
    · simp_all only [gt_iff_lt, mem_Ioc, lt_inf_iff, div_pos_iff_of_pos_left, Nat.ofNat_pos,
        mul_pos_iff_of_pos_left, pow_pos, and_self, inf_le_iff, true_or, sub_pos, mem_Ico,
        ofReal_add, ofReal_one, ofReal_div, ge_iff_le, le_add_iff_nonneg_right, neg_mul,
        neg_le_neg_iff, add_sub_cancel_left, σ', A, C]
      gcongr
      have :  Real.log |t| ^ ((1 : ℝ) / 4) ≤ Real.log |t| ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_leLogT (by norm_num)
      exact_mod_cast this

  have left' : ‖ζ (σ' + t * I)‖ ≥ C₁ * A ^ ((3:ℝ) /4) / Real.log |t| ^ 7 := by
    contrapose! hC₁
    use σ', ⟨lt_add_of_pos_right 1<|by bound[hA'.1],
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans ?_))⟩, t, L, hC₁.trans_le ?_
    · norm_num only [one_mul, Real.rpow_ofNat, one_half_le_log_pow]
    · norm_num only [σ', add_sub_cancel_left, A.div_rpow hA.1.le, mul_div, pow_pos, L.trans',
        ←Real.rpow_natCast, ←Real.rpow_mul, le_of_lt, Real.log_pos, refl, div_div, ←Real.rpow_sub]
      rw [Real.div_rpow hA.1.le, ← Real.rpow_mul (by linarith), ← mul_div_assoc, div_div, ← Real.rpow_add (by linarith)]
      · norm_num
      · apply Real.rpow_nonneg (by linarith)
  have ineq : ‖ζ (σ + t * I)‖ ≥ (C₁ * A ^ ((3:ℝ) /4) - C₂ * 2 * A) / Real.log |t| ^ 7 := by
    linear_combination left'+triangular+right'

  rw [mul_comm C₂] at ineq
  exact_mod_cast ineq

-- **End collaboration 6/20/25**

/-
Now we get a zero free region.
-/

def ZetaZeroFreeGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|) (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ n) 1),
    ζ (σ + t * I) ≠ 0











lemma ZetaZeroFree9 : ZetaZeroFreeGenProp 9 := by
  obtain ⟨A, hA, c, hc, h_lower⟩ := ZetaLowerBnd

  -- Use the same A for our result
  refine ⟨A, hA, ?_⟩

  -- Now prove that ζ has no zeros in this region
  intro σ t ht hσ h_zero

  have := h_lower σ t ht hσ

  rw [h_zero, norm_zero] at this

  have pos_bound : 0 < c / (Real.log |t|) ^ (7 : ℝ) := by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith















lemma LogDerivZetaBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))),
      ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤ C * Real.log |t| ^ (9 : ℝ) := by
  obtain ⟨A, hA, C, hC, h⟩ := ZetaInvBnd
  obtain ⟨A', hA', C', hC', h'⟩ := ZetaDerivUpperBnd
  use min A A', ⟨lt_min hA.1 hA'.1, min_le_of_right_le hA'.2⟩, C * C', mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge, σ_lt⟩
  have logt_gt : (1 : ℝ) < Real.log |t| := logt_gt_one t_gt.le
  have σ_ge' : 1 - A / Real.log |t| ^ (9 : ℝ) ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    apply Real.rpow_nonneg
    linarith
  have σ_ge'' : 1 - A' / Real.log |t| ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le logt_gt.le Nat.one_le_ofNat
  replace h := h σ t t_gt ⟨σ_ge', by calc
    σ < 1 + min A A' / Real.log |t| ^ (9 : ℝ) := σ_lt
    _ ≤ 1 + A / Real.log |t| ^ (9 : ℝ) := by gcongr; simp⟩
  replace h' := h' σ t t_gt ⟨σ_ge'', by
   calc
    σ ≤ 1 + min A A' / Real.log |t| ^ (9 : ℝ) := by linarith [σ_lt]
    _ ≤ 1 + (1/2) / Real.log |t| ^ (9 : ℝ) := by gcongr; simp [Set.mem_Ioc] at hA' hA ⊢ ; simp [hA.2]
    _ ≤ 1 + (1/2) / 1 := by
          gcongr
          calc
            1 ≤ Real.log |t| := by linarith
            _ ≤ (Real.log |t|) ^ (9 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    _ ≤ 2 := by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast; ring_nf); positivity




/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/





lemma ZetaNoZerosOn1Line (t : ℝ) : ζ (1 + t * I) ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp

-- **Begin collaboration with the Alpha Proof team! 5/29/25**

lemma ZetaCont : ContinuousOn ζ (univ \ {1}) := by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  convert differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and] at hx
  exact hx

/-
Then, since $\zeta$ doesn't vanish on the 1-line, there is a $\sigma<1$ (depending on $T$), so that
the box $[\sigma,1] \times_{ℂ} [-T,T]$ is free of zeros of $\zeta$.
-/




















lemma ZetaNoZerosInBox (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (σ' : ℝ) (_ : σ' ≥ σ), ζ (σ' + t * I) ≠ 0 := by
  by_contra! h
  have hn (n : ℕ) := h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))

  have : ∃ (tn : ℕ → ℝ) (σn : ℕ → ℝ), (∀ n, σn n ≤ 1) ∧
    (∀ n, (1 : ℝ) - 1 / (n + 1) ≤ σn n) ∧ (∀ n, |tn n| ≤ T) ∧
    (∀ n, ζ (σn n + tn n * I) = 0) := by
    choose t ht σ' hσ' hζ using hn
    refine ⟨t, σ', ?_, hσ', ht, hζ⟩
    intro n
    by_contra! hσn
    have := riemannZeta_ne_zero_of_one_lt_re (s := σ' n + t n * I)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, ne_eq] at this
    exact this hσn (hζ n)

  choose t σ' hσ'_le hσ'_ge ht hζ using this

  have σTo1 : Filter.Tendsto σ' Filter.atTop (𝓝 1) := by
    use sub_zero (1: ℝ)▸tendsto_order.2 ⟨fun A B=>? _,fun A B=>?_⟩
    · apply (((tendsto_inv_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat (1))).congr (by norm_num)).const_sub 1).eventually_const_lt
          B|>.mono (hσ'_ge ·|>.trans_lt')
    · norm_num[(hσ'_le _).trans_lt, B.trans_le']

  have : ∃ (t₀ : ℝ) (subseq : ℕ → ℕ),
      Filter.Tendsto (t ∘ subseq) Filter.atTop (𝓝 t₀) ∧
      Filter.Tendsto subseq Filter.atTop Filter.atTop := by
    refine (isCompact_Icc.isSeqCompact fun and => abs_le.1 (ht and)).imp fun and ⟨x, A, B, _⟩ => ?_
    use A, by omega, B.tendsto_atTop

  obtain ⟨t₀, subseq, tTendsto, subseqTendsto⟩ := this

  have σTo1 : Filter.Tendsto (σ' ∘ subseq) Filter.atTop (𝓝 1) :=
    σTo1.comp subseqTendsto

  have (n : ℕ) : ζ (σ' (subseq n) + I * (t (subseq n))) = 0 := by
    convert hζ (subseq n) using 3
    ring

  have ToOneT0 : Filter.Tendsto (fun n ↦ (σ' (subseq n) : ℂ) + Complex.I * (t (subseq n))) Filter.atTop
      (𝓝[≠]((1 : ℂ) + I * t₀)) := by
    simp_rw [tendsto_nhdsWithin_iff, Function.comp_def] at tTendsto ⊢
    constructor
    · exact (σTo1.ofReal.add (tTendsto.ofReal.const_mul _)).trans (by simp)
    · filter_upwards with n
      apply ne_of_apply_ne ζ
      rw [this]
      apply Ne.symm
      apply riemannZeta_ne_zero_of_one_le_re
      simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, add_zero, le_refl]

  by_cases ht₀ : t₀ = 0
  · have ZetaBlowsUp : ∀ᶠ s in 𝓝[≠](1 : ℂ), ‖ζ s‖ ≥ 1 := by
      simp_all only [ge_iff_le, one_div, tsub_le_iff_right, Function.comp_def, ofReal_zero,
        mul_zero, add_zero, norm_eq_sqrt_real_inner, Complex.inner, mul_re, conj_re, conj_im,
        mul_neg, sub_neg_eq_add, Real.one_le_sqrt, eventually_nhdsWithin_iff, mem_compl_iff,
        mem_singleton_iff]
      contrapose! h
      simp_all only [ne_eq]
      delta abs at*
      exfalso
      simp_rw [Metric.nhds_basis_ball.frequently_iff]at*
      choose! I A B using h
      choose a s using exists_seq_strictAnti_tendsto (0: ℝ)
      apply ((isCompact_closedBall _ _).isSeqCompact
        fun and=>(A _ (s.2.1 and)).le.trans (s.2.2.bddAbove_range.some_mem ⟨and, rfl⟩)).elim
      simp only [Metric.mem_ball, dist_eq_norm_sub] at A
      refine fun and ⟨a, H, S, M⟩=> ?_
      refine absurd (tendsto_nhds_unique M (tendsto_sub_nhds_zero_iff.1
        (( squeeze_zero_norm fun and=>le_of_lt (A _ (s.2.1 _) ) )
          (s.2.2.comp S.tendsto_atTop)))) fun and=>?_
      norm_num[*,Function.comp_def] at M
      have:=@riemannZeta_residue_one
      use one_ne_zero (tendsto_nhds_unique (this.comp (tendsto_nhdsWithin_iff.2
        ⟨ M,.of_forall (by norm_num[*])⟩)) ( squeeze_zero_norm ?_
          ((M.sub_const 1).norm.trans (by rw [sub_self,norm_zero]))))
      use fun and =>.trans (norm_mul_le_of_le ↑(le_rfl) (Complex.norm_def _▸Real.sqrt_le_one.mpr
        (B ↑_ (s.2.1 ↑_)).right.le)) (by rw [mul_one])

    have ZetaNonZ : ∀ᶠ s in 𝓝[≠](1 : ℂ), ζ s ≠ 0 := by
      filter_upwards [ZetaBlowsUp]
      intro s hs hfalse
      rw [hfalse] at hs
      simp only [norm_zero, ge_iff_le] at hs
      linarith

    rw [ht₀] at ToOneT0
    simp only [ofReal_zero, mul_zero, add_zero] at ToOneT0
    rcases (ToOneT0.eventually ZetaNonZ).exists with ⟨n, hn⟩
    exact hn (this n)

  · have zetaIsZero : ζ (1 + Complex.I * t₀) = 0 := by
      have cont := @ZetaCont
      use isClosed_singleton.isSeqClosed
        this
        (.comp
          (cont.continuousAt.comp (eventually_ne_nhds (by field_simp; simp [ht₀])).mono
            fun and=>.intro ⟨⟩)
          (ToOneT0.trans (inf_le_left)))

    exact riemannZeta_ne_zero_of_one_le_re (s := 1 + I * t₀) (by simp) zetaIsZero


-- **End collaboration**

lemma LogDerivZetaHoloOn {S : Set ℂ} (s_ne_one : 1 ∉ S)
    (nonzero : ∀ s ∈ S, ζ s ≠ 0) :
    HolomorphicOn (fun s ↦ ζ' s / ζ s) S := by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one

/-
We now prove that there's an absolute constant $\sigma_0$ so that $\zeta'/\zeta$ is holomorphic on
a rectangle $[\sigma_2,2] \times_{ℂ} [-3,3] \setminus \{1\}$.
-/














theorem LogDerivZetaHolcSmallT :
    ∃ (σ₂ : ℝ) (_ : σ₂ < 1), HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))
      (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂, hσ₂_lt_one, hζ_ne_zero⟩ := ZetaNoZerosInBox 3
  refine ⟨σ₂, hσ₂_lt_one, ?_⟩
  let U := ([[σ₂, 2]] ×ℂ [[-3, 3]]) \ {1}
  have s_in_U_im_le3 : ∀ s ∈ U, |s.im| ≤ 3 := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower, him_upper⟩ := him
    apply abs_le.2
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, inf_of_le_left] at him_lower
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, sup_of_le_right] at him_upper
    exact ⟨him_lower, him_upper⟩

  have s_in_U_re_ges2 : ∀ s ∈ U, σ₂ ≤ s.re := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, _him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower, hre_upper⟩ := hre
    have : min σ₂ 2 = σ₂ := by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [← this]

  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    · apply s_in_U_im_le3 _ hs
    · apply s_in_U_re_ges2 _ hs

lemma LogDerivZetaHolcSmallT' : ∃ (σ₂ : ℝ)
  (_ : σ₂ ∈ Ioo 0 1), HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))
    (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂', σ₂'_lt_one, holo2'⟩ := LogDerivZetaHolcSmallT
  let σ₂ : ℝ := max σ₂' (1 / 2)
  have σ₂_pos : 0 < σ₂ := by bound
  have σ₂_lt_one : σ₂ < 1 := by bound
  refine ⟨σ₂, ⟨σ₂_pos, σ₂_lt_one⟩, holo2'.mono (fun s hs ↦ ?_)⟩
  simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le, Set.mem_sdiff, mem_reProdIm, mem_Icc,
    mem_singleton_iff] at hs ⊢
  refine ⟨?_, hs.2⟩
  refine ⟨?_, hs.1.2⟩
  rcases hs.1.1 with ⟨left, right⟩
  constructor
  · apply le_trans _ left
    apply min_le_min_right
    apply le_max_left
  · rw [max_eq_right (by linarith)] at right ⊢
    exact right

def LogDerivZetaHolcLargeTGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))
      (( (Icc ((1 : ℝ) - A / Real.log T ^ n) 2)  ×ℂ (Icc (-T) T) ) \ {1})

lemma LogDerivZetaHolcLargeTGen {n : ℝ} (ZetaZeroFree : ZetaZeroFreeGenProp n) (n_pos : 0 < n) :
  LogDerivZetaHolcLargeTGenProp n := by
  obtain ⟨A, A_inter, restOfZetaZeroFree⟩ := ZetaZeroFree
  obtain ⟨σ₁, σ₁_lt_one, noZerosInBox⟩ := ZetaNoZerosInBox 3
  let A₀ := min A ((1 - σ₁) * Real.log 3 ^ n)
  refine ⟨A₀, ?_, ?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have := Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_, lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ n := by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1, this.2.2⟩
      _ ≤ _:= by exact this.1.1
  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ n := by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ n := by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ n)) / Real.log 3 ^ n := by
        gcongr
        apply min_le_right
      _ = _ := by field_simp; simp















theorem LogDerivZetaHolcLargeT9 : LogDerivZetaHolcLargeTGenProp 9 := by
  apply LogDerivZetaHolcLargeTGen ZetaZeroFree9 Nat.ofNat_pos'

theorem summable_complex_then_summable_real_part (f : ℕ → ℂ)
    (h : Summable f) : Summable (fun n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩

open ArithmeticFunction (vonMangoldt)
local notation "Λ" => vonMangoldt
--TODO generalize to any LSeries with nonnegative coefficients
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- ζ' (σ₁ + t * I) / ζ (σ₁ + t * I))‖ ≤ ‖ζ' σ₀ / ζ σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring

  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]

  let s₀ := σ₀

  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one

  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries

  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(Λ n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one

  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(Λ n)) σ₀ i).re) := by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(Λ n)) σ₀)
      summable_von_mangoldt_at_σ₀

  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(Λ n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg

theorem triv_bound_zeta :  ∃C ≥ 0, ∀(σ₀ t : ℝ), 1 < σ₀ →
    ‖- ζ' (σ₀ + t * I) / ζ (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  let ⟨U, ⟨U_in_nhds, zeta_residue_on_U⟩⟩ := riemannZetaLogDerivResidue
  let ⟨open_in_U, ⟨open_in_U_subs_U, open_in_U_is_open, one_in_open_U⟩⟩ :=
    mem_nhds_iff.mp U_in_nhds
  let ⟨ε₀, ⟨ε_pos, metric_ball_around_1_is_in_U'⟩⟩ :=
    EMetric.isOpen_iff.mp open_in_U_is_open (1 : ℂ) one_in_open_U

  let ε := if ε₀ = ⊤ then ENNReal.ofReal 1 else ε₀
  have O1 : ε ≠ ⊤ := by
    unfold ε
    by_cases h : ε₀ = ⊤ <;> simp [*]

  have metric_ball_around_1_is_in_U :
    Metric.eball (1 : ℂ) ε ⊆ U := by
      unfold ε
      by_cases h : ε₀ = ⊤
      · simp only [↓reduceIte, ENNReal.ofReal_one, h]
        have T : Metric.eball (1 : ℂ) 1 ⊆ Metric.eball 1 ε₀ := by
          simp [*]
        exact subset_trans (subset_trans T metric_ball_around_1_is_in_U') open_in_U_subs_U

      · simp only [h, ↓reduceIte]
        exact subset_trans metric_ball_around_1_is_in_U' open_in_U_subs_U

  have O2 : ε ≠ 0 := by
    unfold ε
    by_cases h : ε₀ = ⊤
    · simp [*]
    · simp only [↓reduceIte, ne_eq, h]
      exact pos_iff_ne_zero.mp ε_pos

  let metric_ball_around_1 := Metric.eball (1 : ℂ) ε
  let ε_div_two := ε / 2
  let boundary := ENNReal.toReal (1 + ε_div_two)

  let ⟨bound, ⟨bound_pos, bound_prop⟩⟩ :=
      BddAbove.exists_ge zeta_residue_on_U 0

  have boundary_geq_one : 1 < boundary := by
      unfold boundary
      have Z : (1 : ENNReal).toReal = 1 := by rfl
      rw [←Z]
      have U : ε_div_two ≠ ⊤ := by
        refine ENNReal.div_ne_top O1 ?_
        simp
      simp only [ENNReal.toReal_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true,
        ENNReal.toReal_add _ U, lt_add_iff_pos_right, gt_iff_lt]
      refine ENNReal.toReal_pos ?_ ?_
      · unfold ε_div_two
        simp [*]
      · exact U

  let const : ℝ := bound
  let final_const : ℝ := (boundary - 1)⁻¹ + const
  have final_const_pos : final_const ≥ 0 := by bound
  have const_le_final_const : const ≤ final_const := by bound

  /- final const is actually the constant that we will use -/

  refine ⟨final_const, final_const_pos, fun σ₀ t σ₀_gt ↦ ?_⟩
  have U4 : ENNReal.ofReal 1 ≠ ⊤ := by exact ENNReal.ofReal_ne_top
  have Z0 : ε_div_two.toReal < ε.toReal := by
    exact ENNReal.toReal_strict_mono O1 <| ENNReal.half_lt_self O2 O1

  -- Pick a neighborhood, if in neighborhood then we are good
  -- If outside of the neighborhood then use that ζ' / ζ is monotonic
  -- and take the bound to be the edge but this will require some more work

  by_cases! h : σ₀ ≤ boundary
  · have σ₀_in_ball : (↑σ₀ : ℂ) ∈ metric_ball_around_1 := by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm]
      norm_cast
      have U : 0 ≤ σ₀ - 1 := by linarith
      simp only [Real.norm_of_nonneg U, gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ ≤ boundary - 1 := by linarith
        _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two) := by
          simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne, ne_eq,
            ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal := Z0

    have σ₀_in_U : (↑σ₀ : ℂ) ∈ (U \ {1}) := by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U σ₀_in_ball
      · by_contra a
        have U : σ₀ = 1 := by exact ofReal_eq_one.mp a
        rw [U] at σ₀_gt
        linarith

    have bdd := Set.forall_mem_image.mp bound_prop (σ₀_in_U)
    simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at bdd

    calc
      _ ≤ ‖ζ' σ₀ / ζ σ₀‖ := by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t (σ₀_gt) (by simp)
      _ = ‖- ζ' σ₀ / ζ σ₀‖ := by simp only [Complex.norm_div, norm_neg]
      _ = ‖(- ζ' σ₀ / ζ σ₀ - (σ₀ - 1)⁻¹) + (σ₀ - 1)⁻¹‖ := by
        simp only [Complex.norm_div, norm_neg, ofReal_inv, ofReal_sub, ofReal_one, sub_add_cancel]
      _ ≤ ‖(- ζ' σ₀ / ζ σ₀ - (σ₀ - 1)⁻¹)‖ + ‖(σ₀ - 1)⁻¹‖ := by
        have Z := norm_add_le (- ζ' σ₀ / ζ σ₀ - (σ₀ - 1)⁻¹) ((σ₀ - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(σ₀ - 1)⁻¹‖ := by
        have U := add_le_add_left bdd ‖(σ₀ - 1)⁻¹‖
        ring_nf at U
        ring_nf
        norm_cast at U
        norm_cast
      _ ≤ const + (σ₀ - 1)⁻¹ := by
        simp [norm_inv]
        have pos : 0 ≤ σ₀ - 1 := by
          linarith
        simp [abs_of_nonneg pos]
      _ = (σ₀ - 1)⁻¹ + const := by
        rw [add_comm]
      _ ≤ (σ₀ - 1)⁻¹ + final_const := by
        simp [const_le_final_const]

  · have boundary_in_ball : (↑boundary : ℂ) ∈ metric_ball_around_1 := by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm]
      norm_cast
      have U : 0 ≤ boundary - 1 := by linarith
      simp only [Real.norm_of_nonneg U, gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ = ENNReal.toReal (1 + ε_div_two) - 1 := rfl
        _ = ENNReal.toReal (1 + ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1) := by simp
        _ ≤ ENNReal.toReal (1 + ε_div_two - ENNReal.ofReal 1) := ENNReal.le_toReal_sub U4
        _ = ENNReal.toReal (ε_div_two) := by
          simp only [ENNReal.ofReal_one, ENNReal.addLECancellable_iff_ne, ne_eq,
            ENNReal.one_ne_top, not_false_eq_true, AddLECancellable.add_tsub_cancel_left]
        _ < ε.toReal := Z0

    have boundary_in_U : (↑boundary : ℂ) ∈ U \ {1} := by
      refine Set.mem_sdiff_singleton.mpr ?_
      constructor
      · exact metric_ball_around_1_is_in_U boundary_in_ball
      · by_contra a
        norm_cast at a
        norm_cast at boundary_geq_one
        simp [←a] at boundary_geq_one

    have bdd := Set.forall_mem_image.mp bound_prop (boundary_in_U)

    calc
      _ ≤ ‖ζ' boundary / ζ boundary‖ := by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized boundary σ₀ t
          (boundary_geq_one) (by linarith)
      _ = ‖- ζ' boundary / ζ boundary‖ := by simp only [Complex.norm_div, norm_neg]
      _ = ‖(- ζ' boundary / ζ boundary - (boundary - 1)⁻¹) + (boundary - 1)⁻¹‖ := by
        simp only [Complex.norm_div, norm_neg, ofReal_inv, ofReal_sub, ofReal_one, sub_add_cancel]
      _ ≤ ‖(- ζ' boundary / ζ boundary - (boundary - 1)⁻¹)‖ + ‖(boundary - 1)⁻¹‖ := by
        have Z := norm_add_le (- ζ' boundary / ζ boundary - (boundary - 1)⁻¹) ((boundary - 1)⁻¹)
        norm_cast at Z
      _ ≤ const + ‖(boundary - 1)⁻¹‖ := by
        have U9 := add_le_add_left bdd ‖(boundary - 1)⁻¹‖
        ring_nf at U9
        ring_nf
        norm_cast at U9
        norm_cast
        simpa [*] using! U9
      _ ≤ const + (boundary - 1)⁻¹ := by
        simp [norm_inv]
        have pos : 0 ≤ boundary - 1 := by
          linarith
        simp [abs_of_nonneg pos]
      _ = (boundary - 1)⁻¹ + const := by
        rw [add_comm]
      _ = final_const := by rfl
      _ ≤ _ := by bound

def LogDerivZetaBndUnifGenProp (n₁ n₂ : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2))
  (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤
      C * Real.log |t| ^ n₂












lemma LogDerivZetaBndUnif99 : LogDerivZetaBndUnifGenProp 9 9 := by
  let ⟨A, pf_A, C, C_pos, ζbd_in⟩ := LogDerivZetaBnd
  let ⟨C_triv, ⟨pf_C_triv, ζbd_out⟩⟩ := triv_bound_zeta
  have T0 : A > 0 := pf_A.1

  have ha : 1 ≤ A⁻¹ := by
    simp only [one_div, mem_Ioc, true_and, T0] at pf_A
    have U := (inv_le_inv₀ (by positivity) (by positivity)).mpr pf_A
    simp only [inv_inv] at U
    linarith

  refine ⟨A, pf_A, ((1 + C + C_triv) * A⁻¹), (by positivity), fun σ t hyp_t hyp_σ ↦ ?_⟩
  have logt_gt' : (1 : ℝ) < Real.log |t| ^ (9 : ℝ) := by
    calc
      1 < Real.log |t| := logt_gt_one hyp_t.le
      _ ≤ (Real.log |t|) ^ (9 : ℝ) := ZetaInvBnd_aux (logt_gt_one hyp_t.le)

  have logt_gt'' : (1 : ℝ) < 1 + A / Real.log |t| ^ (9 : ℝ) := by
    simp only [lt_add_iff_pos_right, div_pos_iff_of_pos_left, T0]
    positivity

  have T1 : ∀⦃σ : ℝ⦄, 1 + A / Real.log |t| ^ (9 : ℝ) ≤ σ → 1 < σ := by
    intros
    linarith

  have T2 : ∀⦃σ : ℝ⦄, 1 + A / Real.log |t| ^ (9 : ℝ) ≤ σ → A / Real.log |t| ^ (9 : ℝ) ≤ σ - 1 := by
    intro σ' hyp_σ'
    calc
      A / Real.log |t| ^ (9 : ℝ) = (1 + A / Real.log |t| ^ (9 : ℝ)) - 1 := by ring_nf
      _ ≤ σ' - 1 := by gcongr


  by_cases h : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))
  · calc
      ‖ζ' (↑σ + ↑t * I) / ζ (↑σ + ↑t * I)‖ ≤ C * Real.log |t| ^ 9 := ζbd_in σ t hyp_t h
      _ ≤ ((1 + C + C_triv) * A⁻¹) * Real.log |t| ^ (9 : ℝ) := by
          gcongr
          · calc
              C ≤ 1 + C := by simp only [le_add_iff_nonneg_left, zero_le_one]
              _ ≤ (1 + C + C_triv) * 1 := by simp only [mul_one, le_add_iff_nonneg_right]; positivity
              _ ≤ (1 + C + C_triv) * A⁻¹ := by gcongr

  · simp only [mem_Ico, tsub_le_iff_right, not_and, not_lt, mem_Ici] at h hyp_σ
    replace h := h hyp_σ
    calc
      ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ = ‖-ζ' (σ + t * I) / ζ (σ + t * I)‖ := by simp only [Complex.norm_div,
        norm_neg]
      _ ≤ (σ - 1)⁻¹ + C_triv := ζbd_out σ t (by exact T1 h)
      _ ≤ (A / Real.log |t| ^ (9 : ℝ))⁻¹ + C_triv := by
          gcongr
          · exact T2 h
      _ ≤ (A / Real.log |t| ^ (9 : ℝ))⁻¹ + C_triv * A⁻¹ := by
          gcongr
          exact le_mul_of_one_le_right pf_C_triv ha
      _ ≤ (1 + C_triv) * A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
          simp only [inv_div]
          ring_nf
          gcongr
          · simp only [inv_pos, le_mul_iff_one_le_left, T0]
            linarith
      _ ≤ (1 + C + C_triv) * A⁻¹ * Real.log |t| ^ (9 : ℝ) := by gcongr; simp only [le_add_iff_nonneg_right]; positivity
end

section
-- PrimeNumberTheoremAnd.ZetaConj.lean
open scoped Complex ComplexConjugate


/-
Now in Mathlib:
-/












theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp











theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj']

theorem logDerivZeta_conj (s : ℂ) :
    (deriv riemannZeta / riemannZeta) (conj s) = conj ((deriv riemannZeta / riemannZeta) s) := by
  simp [deriv_riemannZeta_conj, riemannZeta_conj]

theorem logDerivZeta_conj' (s : ℂ) :
    (logDeriv riemannZeta) (conj s) = conj (logDeriv riemannZeta s) := logDerivZeta_conj s

/-
% TODO: Submit this to Mathlib.
-/
set_option backward.isDefEq.respectTransparency false in











theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]
end

section
-- PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support.lean
namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
end

section
-- PrimeNumberTheoremAnd.SmoothExistence.lean
set_option lang.lemmaCmd true

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

/-
Let $\nu$ be a bumpfunction.
-/












lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith
end

section
-- PrimeNumberTheoremAnd.MediumPNT.lean
set_option lang.lemmaCmd true

open Set Function Filter Complex Real

open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev

/-
The approach here is completely standard. We follow the use of
$\mathcal{M}(\widetilde{1_{\epsilon}})$ as in [Kontorovich 2015].
-/

local notation (name := mellintransform2) "𝓜" => mellin

local notation "Λ" => vonMangoldt

local notation "ζ" => riemannZeta

local notation "ζ'" => deriv ζ

namespace Chebyshev

theorem psi_eq_sum_range (x : ℝ) :
    ψ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n := by
  rw [psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]

end Chebyshev











noncomputable abbrev ChebyshevPsi (x : ℝ) : ℝ :=
  Chebyshev.psi x

/-
It has already been established that zeta doesn't vanish on the 1 line, and has a pole at $s=1$
of order 1.
We also have the following.
-/







theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, Λ n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]

/-

The main object of study is the following inverse Mellin-type transform, which will turn out to
be a smoothed Chebyshev function.
-/

noncomputable abbrev SmoothedChebyshevIntegrand
    (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s











noncomputable def SmoothedChebyshev (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)

open ComplexConjugate

set_option backward.isDefEq.respectTransparency false in
lemma smoothedChebyshevIntegrand_conj
    {SmoothingF : ℝ → ℝ} {ε X : ℝ} (Xpos : 0 < X) (s : ℂ) :
    SmoothedChebyshevIntegrand SmoothingF ε X (conj s) =
      conj (SmoothedChebyshevIntegrand SmoothingF ε X s) := by
  unfold SmoothedChebyshevIntegrand
  simp only [map_mul, map_div₀, map_neg]
  congr
  · exact deriv_riemannZeta_conj s
  · exact riemannZeta_conj s
  · unfold mellin
    rw[← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    congr
    nth_rw 1 [← map_one conj]
    rw[← map_sub, Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  · rw[Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm

open MeasureTheory

















lemma SmoothedChebyshevDirichlet_aux_integrable {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ 𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + y * I)) := by
  obtain ⟨c, cpos, hc⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  apply Integrable.mono' (g := (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
      SmoothingFpos mass_one (s := σ + x * I) (by simp only [add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _≤ c / ε * 1 / (σ^2 + t^2) := by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, half_le_self_iff]; linarith)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith) ε εpos  ε_lt_one using 1
        simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
        ring_nf
      _ ≤ _ := by
        gcongr; nlinarith

-- TODO: add to mathlib
attribute [fun_prop] Continuous.const_cpow

set_option backward.isDefEq.respectTransparency false in













lemma SmoothedChebyshevDirichlet_aux_tsum_integral {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + ↑t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by

  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + ↑a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith

  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast

  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      fun_prop (disch := simp[i_eq_zero, x_neq_zero])
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [nnnorm_real, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top ?_ ENNReal.coe_lt_top

    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]

    rw [ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top
    · rw [WithTop.lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
        (by simp only [ofReal_re]; linarith)).norm
      rw [LSeries.term_def]
      split_ifs with h <;> simp[h]
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos suppSmoothingF
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral

set_option backward.isDefEq.respectTransparency false in





















theorem SmoothedChebyshevDirichlet {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    SmoothedChebyshev SmoothingF ε X =
      ∑' n, ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (n / X) := by
  dsimp [SmoothedChebyshev, SmoothedChebyshevIntegrand, VerticalIntegral', VerticalIntegral]
  set σ : ℝ := 1 + (Real.log X)⁻¹
  have log_gt : 1 < Real.log X := logt_gt_one X_gt.le
  have σ_gt : 1 < σ := by
    simp only [σ]
    have : 0 < (Real.log X)⁻¹ := by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le : σ ≤ 2 := by
    simp only [σ]
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [LogDerivativeDirichlet]
    · rw [← tsum_mul_right, ← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact SmoothedChebyshevDirichlet_aux_tsum_integral diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · push_cast
    congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := mellinInv_mellin_eq σ (f := fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv, VerticalIntegral] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) (by linarith : 0 < X)
    · apply Smooth1MellinConvergent diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffSmoothingF SmoothingFpos suppSmoothingF
        εpos (by positivity)

/-
The smoothed Chebyshev function is close to the actual Chebyshev function.
-/

--open scoped ArithmeticFunction in
theorem SmoothedChebyshevClose_aux {Smooth1 : (ℝ → ℝ) → ℝ → ℝ → ℝ} (SmoothingF : ℝ → ℝ)
    (c₁ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt : c₁ < 1)
    (c₂ : ℝ) (c₂_pos : 0 < c₂) (c₂_lt : c₂ < 2)
    (hc₂ : ∀ (ε x : ℝ), ε ∈ Ioo 0 1 → 1 + c₂ * ε ≤ x → Smooth1 SmoothingF ε x = 0)
    (C : ℝ) (C_eq : C = 6 * (3 * c₁ + c₂))
    (ε : ℝ) (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (X_pos : 0 < X) (X_gt_three : 3 < X)
    (X_bound_1 : 1 ≤ X * ε * c₁) (X_bound_2 : 1 ≤ X * ε * c₂)
    (smooth1BddAbove : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≤ 1)
    (smooth1BddBelow : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≥ 0)
    (smoothIs1 : ∀ (n : ℕ), 0 < n → ↑n ≤ X * (1 - c₁ * ε) →
      Smooth1 SmoothingF ε (↑n / X) = 1)
    (smoothIs0 : ∀ (n : ℕ), 1 + c₂ * ε ≤ ↑n / X → Smooth1 SmoothingF ε (↑n / X) = 0) :
  ‖(↑((∑' (n : ℕ), ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (↑n / X))) : ℂ) -
      ψ X‖ ≤
    C * ε * X * Real.log X := by
  norm_cast

  let F := Smooth1 SmoothingF ε

  let n₀ := ⌈X * (1 - c₁ * ε)⌉₊

  have n₀_pos : 0 < n₀ := by
    simp only [Nat.ceil_pos, n₀]
    subst C_eq
    simp_all only [mem_Ioo, and_imp, ge_iff_le, implies_true, mul_pos_iff_of_pos_left, sub_pos]
    exact (mul_le_of_le_one_right c₁_pos.le ε_lt_one.le).trans_lt c₁_lt

  have n₀_inside_le_X : X * (1 - c₁ * ε) ≤ X := by
    nth_rewrite 2 [← mul_one X]
    apply mul_le_mul_of_nonneg_left _ X_pos.le
    apply sub_le_self
    positivity

  have n₀_le : n₀ ≤ X * ((1 - c₁ * ε)) + 1 := by
    simp only [n₀]
    exact le_of_lt (Nat.ceil_lt_add_one (by bound))

  have n₀_gt : X * ((1 - c₁ * ε)) ≤ n₀ := by
    simp only [n₀]
    exact Nat.le_ceil (X * (1 - c₁ * ε))

  have sumΛ : Summable (fun (n : ℕ) ↦ Λ n * F (n / X)) := by
    exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
    (hc₂ _ _ (⟨ε_pos, ε_lt_one⟩) ((le_div_iff₀ X_pos).2 (Nat.ceil_le.1 (not_lt.1
    (s ∘ Finset.mem_range.2))))))

  have sumΛn₀ (n₀ : ℕ) : Summable (fun n ↦ Λ (n + n₀) * F ((n + n₀) / X)) := by
    exact_mod_cast sumΛ.comp_injective fun Q => by omega

  rw[← Summable.sum_add_tsum_nat_add' (k := n₀) (mod_cast sumΛn₀ n₀)]

  let n₁ := ⌊X * (1 + c₂ * ε)⌋₊

  have n₁_pos : 0 < n₁ := by
    dsimp only [n₁]
    apply Nat.le_floor
    rw[Nat.succ_eq_add_one, zero_add]
    norm_cast
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    apply le_add_of_nonneg_right
    positivity

  have n₁_ge : X * (1 + c₂ * ε) - 1 ≤ n₁ := by
    simp only [tsub_le_iff_right, n₁]
    exact le_of_lt (Nat.lt_floor_add_one (X * (1 + c₂ * ε)))

  have n₁_le : (n₁ : ℝ) ≤ X * (1 + c₂ * ε) := by
    simp only [n₁]
    exact Nat.floor_le (by bound)

  have n₁_ge_n₀ : n₀ ≤ n₁ := by
    exact_mod_cast le_imp_le_of_le_of_le n₀_le n₁_ge (by linarith)

  have n₁_sub_n₀ : (n₁ : ℝ) - n₀ ≤ X * ε * (c₂ + c₁) := by
    calc
      (n₁ : ℝ) - n₀ ≤ X * (1 + c₂ * ε) - n₀ := by
                        exact sub_le_sub_right n₁_le ↑n₀
       _            ≤ X * (1 + c₂ * ε) - (X * (1 - c₁ * ε)) := by
          exact tsub_le_tsub_left n₀_gt (X * (1 + c₂ * ε))
       _            = X * ε * (c₂ + c₁) := by ring

  rw[show (∑' (n : ℕ), Λ (n + n₀ : ) * F ((n + n₀ : ) / X)) =
      (∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((n + n₀) / X)) +
      (∑' (n : ℕ), Λ (n + n₁ : ) * F ((n + n₁ : ) / X)) by
    rw[← Summable.sum_add_tsum_nat_add' (k := n₁ - n₀)]
    · congr! 5
      · simp only [Nat.cast_add]
      · omega
      · congr! 1
        norm_cast
        omega
    · convert sumΛn₀ ((n₁ - n₀) + n₀) using 4
      · omega
      · congr! 1
        norm_cast
        omega]

  rw [show(∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) = Λ (n₁) * F (↑n₁ / X) by
    have : (∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) =
        Λ (n₁) * F (↑n₁ / X) + (∑' (n : ℕ), Λ (n + 1 + n₁) * F (↑(n + 1 + n₁) / X)) := by
      let fTemp := fun n ↦ Λ (n + n₁) * F ((↑n + ↑n₁) / X)
      have hTemp (n : ℕ): fTemp n = Λ (n + n₁) * F (↑(n + n₁) / X) := by rw[Nat.cast_add]
      rw[← tsum_congr hTemp, ← tsum_congr fun n ↦ (hTemp (n + 1))]
      have : Λ n₁ * F (↑n₁ / X) = fTemp 0 := by
        dsimp only [fTemp]
        rw[← Nat.cast_add, zero_add]
      rw[this]
      exact Summable.tsum_eq_zero_add (sumΛn₀ n₁)
    rw[this]
    apply add_eq_left.mpr
    convert tsum_zero with n
    convert mul_zero _
    apply smoothIs0
    rw[← mul_le_mul_iff_left₀ X_pos]
    rw [(by field_simp : ↑(n + 1 + n₁) / X * X = ↑(n + 1 + n₁)),
      (by ring : (1 + c₂ * ε) * X = 1 + (X * (1 + c₂ * ε) - 1)), Nat.cast_add, Nat.cast_add]
    bound]

  have X_le_floor_add_one : X ≤ ↑⌊X + 1⌋₊ := by
    rw[Nat.floor_add_one (by linarith), Nat.cast_add, Nat.cast_one]
    apply le_trans <| Nat.le_ceil X
    exact_mod_cast Nat.ceil_le_floor_add_one X

  have floor_X_add_one_le_self : ↑⌊X + 1⌋₊ ≤ X + 1 := Nat.floor_le (by positivity)

  rw [show ψ X =
      (∑ x ∈ Finset.range n₀, Λ x) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + ↑n₀) by
    field_simp
    simp only [add_comm _ n₀]
    rw [← Finset.sum_range_add, Nat.add_sub_of_le, Chebyshev.psi_eq_sum_range,
      Nat.floor_add_one X_pos.le]
    dsimp only [n₀]
    exact Nat.ceil_le.mpr (by linarith)]

  rw [show ∑ n ∈ Finset.range n₀, Λ n * F (↑n / X) =
      ∑ n ∈ Finset.range n₀, Λ n by
    apply Finset.sum_congr rfl
    intro n hn
    obtain rfl|n_zero := eq_or_ne n 0
    · simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div, zero_mul]
    · convert mul_one _
      apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
      simp only [Finset.mem_range, n₀] at hn
      exact Nat.lt_ceil.mp hn |>.le]
  have vonBnd1 :
    ∀ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ ≤ Real.log (X * (1 + c₂ * ε)) := by
    intro n hn
    have n_add_n0_le_n1: (n : ℝ) + n₀ ≤ n₁ := by
      apply le_of_lt
      rw[Finset.mem_range] at hn
      rw[← add_lt_add_iff_right (-↑n₀), add_neg_cancel_right, add_comm, ← sub_eq_neg_add]
      exact_mod_cast hn
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    have inter2: Real.log (↑n + ↑n₀) ≤ Real.log (↑n₁) := by
      exact_mod_cast Real.log_le_log (by positivity) n_add_n0_le_n1
    have inter3: Real.log (↑n₁) ≤ Real.log (X * (1 + c₂ * ε)) := by
      exact Real.log_le_log (by bound) (by linarith)
    exact le_imp_le_of_le_of_le inter1 inter3 inter2

  have bnd1 :
    ∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖
    ≤ (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) := by
    have : (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) =
        (∑ n ∈ Finset.range (n₁ - n₀), Real.log (X * (1 + c₂ * ε))) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (n₁ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X * (1 + c₂ * ε))))
      exact n₁_ge_n₀
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul (vonBnd1 _ hn) _ (norm_nonneg _) (log_nonneg (by bound))
    rw[Real.norm_of_nonneg, ← Nat.cast_add]
    · dsimp only [F]
      apply smooth1BddAbove
      bound
    rw[← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddBelow
    bound

  have bnd2 :
    ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ ≤ (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) := by
    have : (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) =
        (∑ n ∈ Finset.range (⌊X + 1⌋₊ - n₀), Real.log (X + 1)) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (⌊X + 1⌋₊ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X + 1)))
      simp only [Nat.ceil_le, n₀]
      exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X
        X_le_floor_add_one
    rw[this]
    apply Finset.sum_le_sum
    intro n hn
    have n_add_n0_le_X_add_one: (n : ℝ) + n₀ ≤ X + 1 := by
      rw[Finset.mem_range] at hn
      rw [← add_le_add_iff_right (-↑n₀), add_assoc, ← sub_eq_add_neg, sub_self, add_zero,
        ← sub_eq_add_neg]
      have temp: (n : ℝ) < ⌊X + 1⌋₊ - n₀ := by
        rw [← Nat.cast_sub, Nat.cast_lt]
        · exact hn
        simp only [Nat.ceil_le, n₀]
        exact le_trans n₀_inside_le_X X_le_floor_add_one
      have : ↑⌊X + 1⌋₊ - ↑n₀ ≤ X + 1 - ↑n₀ := by
        apply sub_le_sub_right floor_X_add_one_le_self
      exact le_of_lt (lt_of_le_of_lt' this temp)
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    apply le_trans inter1
    exact_mod_cast Real.log_le_log (by positivity) (n_add_n0_le_X_add_one)

  clear vonBnd1

  have inter1 : Real.log (X * (1 + c₂ * ε)) ≤ Real.log (3 * X) := by
    apply Real.log_le_log (by positivity)
    have const_le_2: 1 + c₂ * ε ≤ 3 := by
      have : (3 : ℝ) = 1 + 2 := by ring
      rw[this]
      apply add_le_add_right
      rw[← mul_one 2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw[mul_comm]
    exact mul_le_mul const_le_2 (by rfl) (by positivity) (by positivity)

  calc
    _ = ‖∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((↑n + ↑n₀) / X) -
          ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + n₀) + Λ n₁ * F (↑n₁ / X)‖ := by
      congr 1
      ring
    _ ≤ (∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖) +
        ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ +
        ‖Λ n₁‖ * ‖F (↑n₁ / X)‖ := by
      apply norm_add_le_of_le
      · apply norm_sub_le_of_le
        · apply norm_sum_le_of_le
          intro b hb
          exact norm_mul_le_of_le (by rfl) (by rfl)
        apply norm_sum_le_of_le
        intro b hb
        rfl
      exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * Real.log X + Real.log (3 * X) := by
      apply add_le_add
      · apply le_trans <| add_le_add bnd1 bnd2
        rw [(by ring : 2 * (X * ε * (3 * c₁ + c₂)) = 2 * (X * ε * (c₁ + c₂)) + 4 * (X * ε * c₁)), add_mul]
        apply add_le_add
        · calc
            _ ≤ (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)) := by
              apply mul_le_mul n₁_sub_n₀ _ (log_nonneg (by linarith)) (by positivity)
              rw[← Real.log_mul (by positivity) (by positivity)]
              nth_rewrite 3 [mul_comm]
              exact inter1
            _ ≤ 2 * ((X * ε * (c₂ + c₁)) * Real.log X) := by
              rw[two_mul, mul_add]
              bound
            _ = _ := by ring
        calc
          _ ≤ 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)) := by
            apply mul_le_mul _ _ (log_nonneg (by linarith)) (by positivity)
            · rw [(by ring : 2 * (X * ε * c₁) = (X * (1 + ε * c₁)) - (X * (1 - ε * c₁)))]
              apply sub_le_sub
              · apply le_trans floor_X_add_one_le_self
                ring_nf
                rw[add_comm, add_le_add_iff_left]
                exact X_bound_1
              nth_rewrite 2 [mul_comm]
              exact n₀_gt
            rw[← Real.log_mul (by positivity) (by norm_num), mul_comm]
            exact Real.log_le_log (by positivity) (by linarith)
          _ = 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log 3) := by ring
          _ ≤ 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log X) := by gcongr
          _ = _ := by ring
      · apply le_trans _ inter1
        rw[← mul_one (Real.log (X * (1 + c₂ * ε)))]
        apply mul_le_mul _ _ (norm_nonneg _) (log_nonneg (by bound))
        · rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log <|
            Real.log_le_log (mod_cast n₁_pos) n₁_le
        rw[Real.norm_of_nonneg <| smooth1BddBelow _ n₁_pos]
        apply smooth1BddAbove _ n₁_pos
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * (Real.log X + (Real.log X + Real.log 3)) := by
      rw [← Real.log_mul (by positivity) (by positivity), mul_comm X 3]
      nth_rewrite 2 [mul_add]
      apply add_le_add_right
      nth_rewrite 1 [← one_mul (Real.log (3 * X))]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
      linarith
    _ = 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log 3 := by ring
    _ ≤ 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log X := by gcongr
    _ = _ := by
      rw [C_eq]
      ring




















theorem SmoothedChebyshevClose {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀ (X : ℝ) (_ : 3 < X) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 2 < X * ε),
    ‖SmoothedChebyshev SmoothingF ε X - ψ X‖ ≤ C * ε * X * Real.log X := by
  obtain ⟨c₁, c₁_pos, c₁_eq, hc₁⟩ := Smooth1Properties_below suppSmoothingF mass_one

  obtain ⟨c₂, c₂_pos, c₂_eq, hc₂⟩ := Smooth1Properties_above suppSmoothingF

  have c₁_lt : c₁ < 1 := by
    rw[c₁_eq]
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)

  have c₂_lt : c₂ < 2 := by
    rw[c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    · rfl
    · exact lt_trans (Real.log_two_lt_d9) (by norm_num)
    · exact Real.log_nonneg (by norm_num)
    · positivity

  let C : ℝ := 6 * (3 * c₁ + c₂)
  have C_eq : C = 6 * (3 * c₁ + c₂) := rfl

  clear_value C

  have Cpos : 0 < C := by
    rw [C_eq]
    positivity

  refine ⟨C, Cpos, fun X X_ge_C ε εpos ε_lt_one ↦ ?_⟩

  have X_gt_zero : (0 : ℝ) < X := by linarith

  have n_on_X_pos {n : ℕ} (npos : 0 < n) :
      0 < n / X := by
    have : (0 : ℝ) < n := by exact_mod_cast npos
    positivity

  have smooth1BddAbove (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≤ 1 :=
    Smooth1LeOne SmoothingFnonneg mass_one εpos (n_on_X_pos npos)

  have smooth1BddBelow (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≥ 0 :=
    Smooth1Nonneg SmoothingFnonneg (n_on_X_pos npos) εpos

  have smoothIs1 (n : ℕ) (npos : 0 < n) (n_le : n ≤ X * (1 - c₁ * ε)) :
      Smooth1 SmoothingF ε (↑n / X) = 1 := by
    apply hc₁ (ε := ε) (n / X) εpos (n_on_X_pos npos)
    exact (div_le_iff₀' X_gt_zero).mpr n_le

  have smoothIs0 (n : ℕ) (n_le : (1 + c₂ * ε) ≤ n / X) :=
    hc₂ (ε := ε) (n / X) ⟨εpos, ε_lt_one⟩ n_le

  have ε_pos: ε > 0 := by linarith
  have X_pos: X > 0 := by linarith
  have X_gt_three : 3 < X := by linarith

  intro X_bound

  have X_bound_1 : 1 ≤ X * ε * c₁ := by
    rw[c₁_eq, ← div_le_iff₀]
    · have : 1 / Real.log 2 < 2 := by
        nth_rewrite 2 [← one_div_one_div 2]
        rw[one_div_lt_one_div]
        · exact lt_of_le_of_lt (by norm_num) (Real.log_two_gt_d9)
        · exact Real.log_pos (by norm_num)
        norm_num
      exact le_of_lt (gt_trans X_bound this)
    exact Real.log_pos (by norm_num)

  have X_bound_2 : 1 ≤ X * ε * c₂ := by
    rw[c₂_eq, ← div_le_iff₀]
    · have : 1 / (2 * Real.log 2) < 2 := by
        nth_rewrite 3 [← one_div_one_div 2]
        · rw[one_div_lt_one_div, ← one_mul (1 / 2)]
          · apply mul_lt_mul
            · norm_num
            · apply le_of_lt
              exact lt_trans (by norm_num) (Real.log_two_gt_d9)
            repeat norm_num
          · norm_num
            exact Real.log_pos (by norm_num)
          · norm_num
      exact le_of_lt (gt_trans X_bound this)
    norm_num
    exact Real.log_pos (by norm_num)

  rw [SmoothedChebyshevDirichlet diffSmoothingF SmoothingFnonneg suppSmoothingF
    mass_one (by linarith) εpos ε_lt_one]

  convert SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C C_eq ε
    ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
    smoothIs1 smoothIs0







def LogDerivZetaHasBound (n₁ n₂ : ℝ) (A C : ℝ) : Prop := ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤
    C * Real.log |t| ^ n₂

/-
Suppose we have an estimate of the form in Definition \ref{LogDerivZetaHasBound}. Returning to the
definition of $\psi_{\epsilon}$, fix a large $T$ to be chosen later, and set
$\sigma_0 = 1 + 1 / log X$,
$\sigma_1 = 1- A/ \log T^{n_1}$ (where $n_1$ comes from our estimate from Definition
\ref{LogDerivZetaHasBound}), and
$\sigma_2<\sigma_1$ a constant.
Pull
contours (via rectangles!) to go
from $\sigma_0-i\infty$ up to $\sigma_0-iT$, then over to $\sigma_1-iT$, up to $\sigma_1-3i$,
over to $\sigma_2-3i$, up to $\sigma_2+3i$, back over to $\sigma_1+3i$, up to $\sigma_1+iT$,
over to $\sigma_0+iT$, and finally up to $\sigma_0+i\infty$.

In the process, we will pick up the residue at $s=1$.
We will do this in several stages. Here the interval integrals are defined as follows:
-/















noncomputable def I₁ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))














noncomputable def I₂ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * I)))














noncomputable def I₃₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))














noncomputable def I₈ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * I)))














noncomputable def I₉ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))














noncomputable def I₃ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..(-3),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))














noncomputable def I₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (3 : ℝ)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))














noncomputable def I₄ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * I)))














noncomputable def I₆ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + 3 * I)))














noncomputable def I₅ (SmoothingF : ℝ → ℝ) (ε X σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) *
    (I * (∫ t in (-3)..3, SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * I)))

theorem realDiff_of_complexDiff {f : ℂ → ℂ} (s : ℂ) (hf : DifferentiableAt ℂ f s) :
    ContinuousAt (fun (x : ℝ) ↦ f (s.re + x * I)) s.im := by
  apply ContinuousAt.comp _ (by fun_prop)
  convert hf.continuousAt
  simp

def LogDerivZetaIsHoloSmall (σ₂ : ℝ) : Prop :=
    HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))
    (((uIcc σ₂ 2)  ×ℂ (uIcc (-3) 3)) \ {1})

theorem dlog_riemannZeta_bdd_on_vertical_lines_explicit {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
  ∀(t : ℝ), ‖(-ζ' (σ₀ + t * I) / ζ (σ₀ + t * I))‖ ≤ ‖(ζ' σ₀ / ζ σ₀)‖ :=
  fun _ ↦ dlog_riemannZeta_bdd_on_vertical_lines_generalized _ _ _ σ₀_gt <| le_refl _

-- TODO : Move elsewhere (should be in Mathlib!) NOT NEEDED













theorem dlog_riemannZeta_bdd_on_vertical_lines {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
    ∃ c > 0, ∀(t : ℝ), ‖ζ' (σ₀ + t * I) / ζ (σ₀ + t * I)‖ ≤ c := by
  refine ⟨1 + ‖(ζ' σ₀ / ζ σ₀)‖, (by positivity), fun t ↦ ?_⟩
  have := dlog_riemannZeta_bdd_on_vertical_lines_explicit σ₀_gt t
  rw [neg_div, norm_neg] at this
  exact le_trans this (lt_one_add _).le

















theorem SmoothedChebyshevPull1_aux_integrable {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    {X : ℝ} (X_gt : 3 < X)
    {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) (σ₀_le_2 : σ₀ ≤ 2)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    :
    Integrable (fun (t : ℝ) ↦
      SmoothedChebyshevIntegrand SmoothingF ε X (σ₀ + (t : ℂ) * I)) volume := by
  obtain ⟨C, C_pos, hC⟩ := dlog_riemannZeta_bdd_on_vertical_lines σ₀_gt
  let c : ℝ := C * X ^ σ₀
  have : ∀ t, ‖(fun (t : ℝ) ↦ (- deriv riemannZeta (σ₀ + (t : ℂ) * I)) /
    riemannZeta (σ₀ + (t : ℂ) * I) *
    (X : ℂ) ^ (σ₀ + (t : ℂ) * I)) t‖ ≤ c := by
    intro t
    simp only [Complex.norm_mul, c]
    gcongr
    · convert! hC t using 1
      simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
      · simp
      · linarith
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, ne_eq]
        linarith
  convert (SmoothedChebyshevDirichlet_aux_integrable ContDiffSmoothingF SmoothingFnonneg
    suppSmoothingF mass_one ε_pos ε_lt_one σ₀_gt σ₀_le_2).bdd_mul
      (c := c) ?_ (ae_of_all _ this) using 2
  · unfold SmoothedChebyshevIntegrand
    ring
  · apply Continuous.aestronglyMeasurable
    rw [← continuousOn_univ]
    intro t _
    let s := σ₀ + (t : ℂ) * I
    have s_ne_one : s ≠ 1 := by
      intro h
      -- If σ₀ + t * I = 1, then taking real parts gives σ₀ = 1
      have : σ₀ = 1 := by
        have := congr_arg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re, s] at this
        exact this
      -- But this contradicts 1 < σ₀
      linarith [σ₀_gt]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · have diffζ := differentiableAt_riemannZeta s_ne_one
      apply ContinuousAt.div
      · apply ContinuousAt.neg
        have : DifferentiableAt ℂ (fun s ↦ deriv riemannZeta s) s :=
          differentiableAt_deriv_riemannZeta s_ne_one
        convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) this <;> simp
      · convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) diffζ <;> simp
      · apply riemannZeta_ne_zero_of_one_lt_re
        simp [σ₀_gt]
    · apply ContinuousAt.comp _ (by fun_prop)
      apply continuousAt_const_cpow
      norm_cast
      linarith






lemma BddAboveOnRect {g : ℂ → ℂ} {z w : ℂ} (holoOn : HolomorphicOn g (z.Rectangle w)) :
    BddAbove (norm ∘ g '' (z.Rectangle w)) := by
  have compact_rect : IsCompact (z.Rectangle w) := by
    apply IsCompact.reProdIm <;> apply isCompact_uIcc
  refine IsCompact.bddAbove_image compact_rect ?_
  apply holoOn.continuousOn.norm













theorem SmoothedChebyshevPull1 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    (X : ℝ) (X_gt : 3 < X)
    {T : ℝ} (T_pos : 0 < T) {σ₁ : ℝ}
    (σ₁_pos : 0 < σ₁) (σ₁_lt_one : σ₁ < 1)
    (holoOn : HolomorphicOn (ζ' / ζ) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    SmoothedChebyshev SmoothingF ε X =
      I₁ SmoothingF ε X T -
      I₂ SmoothingF ε T X σ₁ +
      I₃₇ SmoothingF ε T X σ₁ +
      I₈ SmoothingF ε T X σ₁ +
      I₉ SmoothingF ε X T
      + 𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) 1 * X := by
  unfold SmoothedChebyshev
  unfold VerticalIntegral'
  have X_eq_gt_one : 1 < 1 + (Real.log X)⁻¹ := by
    nth_rewrite 1 [← add_zero 1]
    bound
  have X_eq_lt_two : (1 + (Real.log X)⁻¹) < 2 := by
    rw[← one_add_one_eq_two]
    gcongr
    exact inv_lt_one_of_one_lt₀ <| logt_gt_one X_gt.le
  have X_eq_le_two : 1 + (Real.log X)⁻¹ ≤ 2 := X_eq_lt_two.le
  rw [verticalIntegral_split_three (a := -T) (b := T)]
  swap
  · exact SmoothedChebyshevPull1_aux_integrable ε_pos ε_lt_one X_gt X_eq_gt_one
      X_eq_le_two suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  · have temp : ↑(1 + (Real.log X)⁻¹) = (1 : ℂ) + ↑(Real.log X)⁻¹ := by simp
    unfold I₁
    simp only [smul_eq_mul, mul_add, temp, sub_eq_add_neg, add_assoc, add_left_cancel_iff]
    unfold I₉
    nth_rewrite 6 [add_comm]
    simp only [← add_assoc]
    rw [add_right_cancel_iff,
        ← add_right_inj (1 / (2 * ↑π * I) *
          -VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) (1 + (Real.log X)⁻¹) (-T) T),
        ← mul_add, ← sub_eq_neg_add, sub_self, mul_zero]
    unfold VIntegral I₂ I₃₇ I₈
    simp only [smul_eq_mul, temp, ← add_assoc, ← mul_neg, ← mul_add]
    let fTempRR : ℝ → ℝ → ℂ := fun x ↦ fun y ↦
      SmoothedChebyshevIntegrand SmoothingF ε X ((x : ℝ) + (y : ℝ) * I)
    let fTempC : ℂ → ℂ := fun z ↦ fTempRR z.re z.im
    have : ∫ (y : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * I) =
        ∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y := by
        unfold fTempRR
        simp only [temp]
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ - ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T) := by
        unfold fTempRR
        simp only [ofReal_neg, neg_mul, sub_eq_add_neg]
    rw[this]
    have : ∫ (t : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₁ + ↑t * I) =
        ∫ (y : ℝ) in -T..T, fTempRR σ₁ y := rfl
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ + ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T := rfl
    rw[this]
    have : (((I * -∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y) +
        -∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T)) +
        I * ∫ (y : ℝ) in -T..T, fTempRR σ₁ y) +
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T =
        -(2 * ↑π * I) * RectangleIntegral' fTempC (σ₁ - T * I) (1 + ↑(Real.log X)⁻¹ + T * I) := by
        unfold RectangleIntegral' RectangleIntegral HIntegral VIntegral fTempC
        simp only [mul_neg, one_div, mul_inv_rev, inv_I, neg_mul, sub_im, ofReal_im, mul_im,
          ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_sub, ofReal_neg, add_re,
          neg_re, mul_re, sub_self, neg_zero, add_im, neg_im, zero_add, sub_re, sub_zero,
          ofReal_inv, one_re, inv_re, normSq_ofReal, div_self_mul_self', one_im, inv_im,
          zero_div, ofReal_add, ofReal_one, smul_eq_mul, neg_neg]
        ring_nf
        simp only [I_sq, neg_mul, one_mul, ne_eq, ofReal_eq_zero, pi_ne_zero, not_false_eq_true,
          mul_inv_cancel_right₀, sub_neg_eq_add, I_pow_three]
        ring_nf
    rw[this]
    field_simp
    rw[mul_comm, eq_comm, neg_add_eq_zero]

    have pInRectangleInterior :
        (Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I) ∈ nhds 1) := by
      refine rectangle_mem_nhds_iff.mpr ?_
      refine mem_reProdIm.mpr ?_
      simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_zero, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero,
        sub_im, mul_im, zero_sub, add_im, one_im, inv_im, neg_zero, zero_div, zero_add]
      constructor
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨σ₁_lt_one, (by linarith)⟩
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨(by linarith), (by linarith)⟩

    apply ResidueTheoremOnRectangleWithSimplePole'
    · simp; linarith
    · simp; linarith
    · simp only [one_div]
      exact pInRectangleInterior
    · apply DifferentiableOn.mul
      · apply DifferentiableOn.mul
        · simp only [re_add_im]
          have : (fun z ↦ -ζ' z / ζ z) = -(ζ' / ζ) := by ext; simp; ring
          rw [this]
          apply DifferentiableOn.neg
          apply holoOn.mono
          apply Set.sdiff_subset_sdiff_left
          apply reProdIm_subset_iff'.mpr
          left
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero, sub_im, mul_im, zero_sub, add_im, one_im, inv_im,
            neg_zero, zero_div, zero_add]
          constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
        · intro s hs
          apply DifferentiableAt.differentiableWithinAt
          simp only [re_add_im]
          apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          have := mem_reProdIm.mp hs.1 |>.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        simp only [re_add_im]
        apply DifferentiableAt.const_cpow (by fun_prop)
        left
        norm_cast
        linarith
    · let U : Set ℂ := Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I)
      let f : ℂ → ℂ := fun z ↦ -ζ' z / ζ z
      let g : ℂ → ℂ := fun z ↦ 𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) z * ↑X ^ z
      unfold fTempC fTempRR SmoothedChebyshevIntegrand
      simp only [re_add_im]
      have g_holc : HolomorphicOn g U := by
        intro u uInU
        apply DifferentiableAt.differentiableWithinAt
        simp only [g]
        apply DifferentiableAt.mul
        · apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          simp only [ofReal_inv, U] at uInU
          unfold Rectangle at uInU
          rw[Complex.mem_reProdIm] at uInU
          have := uInU.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
        · unfold HPow.hPow instHPow
          apply DifferentiableAt.const_cpow differentiableAt_fun_id
          left
          norm_cast
          linarith
      have f_near_p : (f - fun (z : ℂ) => 1 * (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
        simp only [one_mul, f]
        exact riemannZetaLogDerivResidueBigO
      convert ResidueMult g_holc pInRectangleInterior f_near_p using 1
      ext
      simp [f, g]
      ring

lemma interval_membership (r : ℝ) (a b : ℝ) (h1 : r ∈ Set.Icc (min a b) (max a b)) (h2 : a < b) :
    a ≤ r ∧ r ≤ b := by
  -- Since a < b, we have min(a,b) = a and max(a,b) = b
  have min_eq : min a b = a := min_eq_left (le_of_lt h2)
  have max_eq : max a b = b := max_eq_right (le_of_lt h2)
  rw [min_eq, max_eq] at h1
  rw [← @mem_Icc]
  exact h1

lemma verticalIntegral_split_three_finite {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    VIntegral f σ s e =
    VIntegral f σ s a +
    VIntegral f σ a b +
    VIntegral f σ b e := by
  dsimp [VIntegral]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b)]
  · ring
  all_goals
    apply IntervalIntegrable.mono_set hf
    apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith

lemma verticalIntegral_split_three_finite' {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s e) =
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) := by
  have : (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) =
        (1 : ℂ) / (2 * π * I) * ((VIntegral f σ s a) +
    (VIntegral f σ a b) +
    (VIntegral f σ b e)) := by ring
  rw [this]
  clear this
  rw [← verticalIntegral_split_three_finite hf hab]

theorem SmoothedChebyshevPull2_aux1 {T σ₁ : ℝ} (σ₁lt : σ₁ < 1)
  (holoOn : HolomorphicOn (ζ' / ζ) (Icc σ₁ 2 ×ℂ Icc (-T) T \ {1})) :
  ContinuousOn (fun (t : ℝ) ↦ -ζ' (σ₁ + t * I) / ζ (σ₁ + t * I)) (Icc (-T) T) := by
  rw [show (fun (t : ℝ) ↦ -ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)) =
      -(ζ' / ζ) ∘ (fun (t : ℝ) ↦ ↑σ₁ + ↑t * I) by ext; simp; ring_nf]
  apply ContinuousOn.neg
  apply holoOn.continuousOn.comp (by fun_prop)
  intro t ht
  simp only [Set.mem_sdiff, mem_singleton_iff]
  constructor
  · apply mem_reProdIm.mpr
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, left_mem_Icc, ht, and_true]
    linarith
  · intro h
    replace h := congr_arg re h
    simp at h
    linarith

/-
Next pull contours to another box.
-/













theorem SmoothedChebyshevPull2 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (T_pos : 3 < T) {σ₁ σ₂ : ℝ}
    (σ₂_pos : 0 < σ₂) (σ₁_lt_one : σ₁ < 1)
    (σ₂_lt_σ₁ : σ₂ < σ₁)
    (holoOn : HolomorphicOn (ζ' / ζ) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (holoOn2 : HolomorphicOn (SmoothedChebyshevIntegrand SmoothingF ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (diff_SmoothingF : ContDiff ℝ 1 SmoothingF) :
    I₃₇ SmoothingF ε T X σ₁ =
      I₃ SmoothingF ε T X σ₁ -
      I₄ SmoothingF ε X σ₁ σ₂ +
      I₅ SmoothingF ε X σ₂ +
      I₆ SmoothingF ε X σ₁ σ₂ +
      I₇ SmoothingF ε T X σ₁ := by
  let z : ℂ := σ₂ - 3 * I
  let w : ℂ := σ₁ + 3 * I
  have σ₁_pos : 0 < σ₁ := by linarith
  -- Step (1)
  -- Show that the Rectangle is in a given subset of holomorphicity
  have sub : z.Rectangle w ⊆ Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1} := by
    -- for every point x in the Rectangle
    intro x hx
    constructor
    · -- x is in the locus of holomorphicity
      simp only [Rectangle, uIcc] at hx
      rw [Complex.mem_reProdIm] at hx ⊢
      obtain ⟨hx_re, hx_im⟩ := hx
      -- the real part of x is in the correct interval
      have hzw_re : z.re < w.re := by
        simpa [z, w] using σ₂_lt_σ₁
      have x_re_bounds : z.re ≤ x.re ∧ x.re ≤ w.re := by
        exact interval_membership x.re z.re w.re hx_re hzw_re
      have x_re_in_Icc : x.re ∈ Icc σ₂ 2 := by
        have ⟨h_left, h_right⟩ := x_re_bounds
        have h_left' : σ₂ ≤ x.re := by
          simpa [z] using h_left
        have h_right' : x.re ≤ 2 := by
          apply le_trans h_right
          have : w.re ≤ 2 := by
            simp [w]
            linarith
          exact this
        exact ⟨h_left', h_right'⟩
      -- the imaginary part of x is in the correct interval
      have hzw_im : z.im < w.im := by
        norm_num [z, w]
      have x_im_bounds : z.im ≤ x.im ∧ x.im ≤ w.im := by
        exact interval_membership x.im z.im w.im hx_im hzw_im
      have x_im_in_Icc : x.im ∈ Icc (-3) 3 := by
        have ⟨h_left, h_right⟩ := x_im_bounds
        have h_left' : -3 ≤ x.im := by
          simpa [z] using h_left
        have h_right' : x.im ≤ 3 := by
          simpa [w] using h_right
        exact ⟨h_left', h_right'⟩
      exact ⟨x_re_in_Icc, x_im_in_Icc⟩
    -- x is not in {1} by contradiction
    · simp only [mem_singleton_iff]
      -- x has real part less than 1
      have x_re_upper: x.re ≤ σ₁ := by
        simp only [Rectangle, uIcc] at hx
        rw [Complex.mem_reProdIm] at hx
        obtain ⟨hx_re, _⟩ := hx
        -- the real part of x is in the interval
        have hzw_re : z.re < w.re := by
          simpa [z, w] using σ₂_lt_σ₁
        have x_re_bounds : z.re ≤ x.re ∧ x.re ≤ w.re := by
          exact interval_membership x.re z.re w.re hx_re hzw_re
        have x_re_upper' : x.re ≤ w.re := x_re_bounds.2
        have hw_re : w.re = σ₁ := by simp [w]
        linarith
      -- by contracdiction
      have h_x_ne_one : x ≠ 1 := by
        intro h_eq
        have h_re : x.re = 1 := by rw [h_eq, Complex.one_re]
        have h1 : 1 ≤ σ₁ := by
          rw [← h_re]
          exact x_re_upper
        linarith
      exact h_x_ne_one
  have zero_over_box := HolomorphicOn.vanishesOnRectangle holoOn2 sub
  have splitting : I₃₇ SmoothingF ε T X σ₁ =
    I₃ SmoothingF ε T X σ₁ + I₅ SmoothingF ε X σ₁ + I₇ SmoothingF ε T X σ₁ := by
    unfold I₃₇ I₃ I₅ I₇
    apply verticalIntegral_split_three_finite'
    · apply ContinuousOn.integrableOn_Icc
      unfold SmoothedChebyshevIntegrand
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply SmoothedChebyshevPull2_aux1 σ₁_lt_one holoOn
        · apply continuousOn_of_forall_continuousAt
          intro t t_mem
          have := Smooth1MellinDifferentiable diff_SmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one (s := ↑σ₁ + ↑t * I) (by simpa)
          simpa using realDiff_of_complexDiff _ this
      · apply continuousOn_of_forall_continuousAt
        intro t t_mem
        apply ContinuousAt.comp
        · refine continuousAt_const_cpow' ?_
          intro h
          have : σ₁ = 0 := by
            have h_real : (↑σ₁ + ↑t * I).re = (0 : ℂ).re := by
              rw [h]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at h_real
            exact h_real
          linarith
        · -- continuity -- failed
          apply ContinuousAt.add
          · exact continuousAt_const
          · apply ContinuousAt.mul
            · apply continuous_ofReal.continuousAt
            · exact continuousAt_const
    · refine ⟨by linarith, by linarith, by linarith⟩
  calc I₃₇ SmoothingF ε T X σ₁ =
        I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) * (0 : ℂ) := by simp
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (RectangleIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z w) := by rw [← zero_over_box]
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp [RectangleIntegral]
    _ = I₃₇ SmoothingF ε T X σ₁ -
        ((1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - (1 / (2 * π * I)) *
            VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by ring
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, sub_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_sub, ofReal_neg,
        ofReal_ofNat, sub_re, ofReal_re, mul_re, sub_self, sub_zero, add_re, add_im, zero_add,
        sub_neg_eq_add, I₄, sub_right_inj, add_left_inj, neg_inj, mul_eq_mul_left_iff, mul_eq_zero,
        I_ne_zero, inv_eq_zero, ofReal_eq_zero, OfNat.ofNat_ne_zero, or_false, false_or, z, w]
      left
      rfl
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, add_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_add, ofReal_ofNat, sub_re,
        ofReal_re, mul_re, sub_self, sub_zero, add_re, sub_neg_eq_add, sub_im, zero_sub, I₆, w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, add_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, add_zero, sub_im, ofReal_im,
        mul_im, zero_sub, add_im, zero_add, smul_eq_mul, sub_re, sub_zero, sub_neg_eq_add, I₅,
        w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      simp only [I₅, one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, sub_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, sub_zero, sub_im, ofReal_im,
        mul_im, add_zero, zero_sub, add_im, zero_add, smul_eq_mul, sub_neg_eq_add, z, w]
    --- starting from now, we split the integral `I₃₇` into `I₃ σ₂ + I₅ σ₁ + I₇ σ₁` using `verticalIntegral_split_three_finite`
    _ = I₃ SmoothingF ε T X σ₁
    + I₅ SmoothingF ε X σ₁
    + I₇ SmoothingF ε T X σ₁
    - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      rw [splitting]
    _ = I₃ SmoothingF ε T X σ₁
    - I₄ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₂
    + I₆ SmoothingF ε X σ₁ σ₂
    + I₇ SmoothingF ε T X σ₁ := by
      ring

/-
We insert this information in $\psi_{\epsilon}$. We add and subtract the integral over the box
$[1-\delta,2] \times_{ℂ} [-T,T]$, which we evaluate as follows
-/












theorem ZetaBoxEval {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    ∃ C, ∀ᶠ ε in (nhdsWithin 0 (Ioi 0)), ∀ X : ℝ, 0 ≤ X →
    ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) 1 * X - X‖ ≤ C * ε * X := by
  have := MellinOfSmooth1c ContDiffSmoothingF suppSmoothingF mass_one
  clear suppSmoothingF mass_one ContDiffSmoothingF
  rw[Asymptotics.isBigO_iff] at this
  obtain ⟨C, hC⟩ := this
  use C
  have εpos : ∀ᶠ (ε : ℝ) in nhdsWithin 0 (Ioi 0), ε > 0 :=
    eventually_mem_of_tendsto_nhdsWithin fun ⦃U⦄ hU ↦ hU
  filter_upwards [hC, εpos] with ε hC εpos
  rw[id_eq, norm_of_nonneg (le_of_lt εpos)] at hC
  intro X Xnne
  nth_rw 2 [← one_mul (X : ℂ)]
  rw[← sub_mul, norm_mul, norm_real, norm_of_nonneg Xnne]
  exact mul_le_mul_of_nonneg_right hC Xnne

theorem poisson_kernel_integrable (x : ℝ) (hx : x ≠ 0) :
  MeasureTheory.Integrable (fun (t : ℝ) ↦ (‖x + t * I‖^2)⁻¹) := by
  -- First, simplify the complex norm
  have h1 : ∀ t : ℝ, ‖x + t * I‖^2 = x^2 + t^2 := by
    intro t
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  -- Rewrite the integrand using this simplification
  simp_rw [h1]
  apply integrable_comp_mul_left_iff _ hx |>.mp
  have : (fun t ↦ (x ^ 2 + (x * t) ^ 2) ⁻¹) = (fun t ↦ (1 / x ^ 2) * (1 + t ^ 2) ⁻¹) := by
    ext
    field_simp
  rw [this]
  apply integrable_inv_one_add_sq.const_mul

theorem ae_volume_of_contains_compl_singleton_zero
  (s : Set ℝ)
  (h : (univ : Set ℝ) \ {0} ⊆ s) :
  s ∈ (MeasureTheory.ae volume) := by
  -- The key insight is that {0} has measure zero in ℝ
  have h_zero_null : volume ({0} : Set ℝ) = 0 := by
    exact volume_singleton

  -- Since s contains univ \ {0} = ℝ \ {0}, its complement is contained in {0}
  have h_compl_subset : sᶜ ⊆ {0} := by
    intro x hx
    -- If x is not in s, then x is not in ℝ \ {0} (since ℝ \ {0} is a subset of s)
    -- This means x = 0
    by_contra h_not_zero
    have : x ∈ univ \ {0} := ⟨trivial, h_not_zero⟩
    exact hx (h this)

  -- Therefore, volume(sᶜ) ≤ volume({0}) = 0
  have h_compl_measure : volume sᶜ ≤ volume ({0} : Set ℝ) :=
    measure_mono h_compl_subset

  -- So volume(sᶜ) = 0
  have h_compl_zero : volume sᶜ = 0 := by
    rw [h_zero_null] at h_compl_measure
    exact le_antisymm h_compl_measure (by positivity)

  -- A set is in ae.sets iff its complement has measure zero
  rwa [mem_ae_iff]

theorem integral_evaluation (x : ℝ) (T : ℝ) (T_large : 3 < T) :
    ∫ (t : ℝ) in Iic (-T), (‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  have T00 : ∀ (x t : ℝ), t^2 ≤ ‖x + t * I‖^2 := by
    intro x t
    rw [Complex.norm_add_mul_I x t]
    ring_nf
    rw [Real.sq_sqrt _]
    · simp only [le_add_iff_nonneg_right]; positivity
    · positivity

  have T0 : ∀ (x t : ℝ), t ≠ 0 → (‖x + t * I‖^2)⁻¹ ≤ (t^2)⁻¹ := by
    intro x t hyp
    have U0 : 0 < t^2 := by positivity
    have U1 : 0 < ‖x + t * I‖^2 := by
      rw [Complex.norm_add_mul_I x t,
        Real.sq_sqrt _]

      · positivity
      · positivity
    rw [inv_le_inv₀ U1 U0]
    exact (T00 x t)

  have T1 : (fun (t : ℝ) ↦ (‖x + t * I‖^2)⁻¹) ≤ᶠ[ae (volume.restrict (Iic (-T)))] (fun (t : ℝ) ↦ (t^2)⁻¹) := by
    unfold Filter.EventuallyLE
    unfold Filter.Eventually
    simp_all only [ne_eq, measurableSet_Iic, ae_restrict_eq]
    refine mem_inf_of_left ?_
    · refine Filter.mem_sets.mp ?_
      · have U :  {x_1 : ℝ | x_1 ≠ 0} ⊆ {x_1 : ℝ | (‖x + x_1 * I‖ ^ 2)⁻¹ ≤ (x_1 ^ 2)⁻¹}  := by
          rw [Set.ofPred_subset_ofPred]
          intro t hyp_t
          exact T0 x t hyp_t
        have U1 : {x_1 : ℝ | x_1 ≠ 0} = (univ \ {0}) := by
          apply Set.ext
          intro x
          simp_all only [ne_eq, ofPred_subset_ofPred, not_false_eq_true, implies_true,
            mem_ofPred_eq, Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and]

        rw [U1] at U
        exact ae_volume_of_contains_compl_singleton_zero _ U

  have T3 : Integrable (fun (t : ℝ) ↦ (t^2)⁻¹) (volume.restrict (Iic (-T))) := by
    have D3 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by linarith : 0 < T) |>.comp_neg
    simp only [rpow_neg_ofNat, Int.reduceNeg, zpow_neg, neg_Ioi] at D3
    have D4 :=
      (integrableOn_Iic_iff_integrableOn_Iio'
        (by
          refine EReal.coe_ennreal_ne_coe_ennreal_iff.mp ?_
          simp_all only [ne_eq, measurableSet_Iic, ae_restrict_eq, measure_singleton,
            EReal.coe_ennreal_zero, EReal.coe_ennreal_top, EReal.zero_ne_top, not_false_eq_true])).mpr D3
    simp_all only [ne_eq, measurableSet_Iic, ae_restrict_eq]
    unfold IntegrableOn at D4
    have eq_fun : (fun (x : ℝ) ↦ ((-x)^2)⁻¹) = fun x ↦ (x^2)⁻¹ := by
      funext x
      simp_all only [even_two, Even.neg_pow]
    simp_all only [even_two, Even.neg_pow]
    norm_cast at D4
    simp_all only [even_two, Even.neg_pow]

  calc
    _ ≤ ∫ (t : ℝ) in Iic (-T), (t^2)⁻¹  := by
      apply MeasureTheory.integral_mono_of_nonneg _ T3 T1
      filter_upwards [] with x
      simp
    _ = _ := by
      rw [← integral_comp_neg_Ioi]
      conv => lhs; arg 2; ext x; rw [show ((-x) ^ 2)⁻¹ = x ^ (-2 : ℝ) by simp [zpow_ofNat]]
      rw[integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
      ring_nf
      rw [rpow_neg_one]

/-
It remains to estimate all of the integrals.
-/

/-
This auxiliary lemma is useful for what follows.
-/













lemma IBound_aux1 (X₀ : ℝ) (X₀pos : X₀ > 0) {k : ℝ} (k_pos : 0 < k) : ∃ C ≥ 1, ∀ X ≥ X₀, Real.log X ^ k ≤ C * X := by
  -- When X is large, the ratio goes to 0.
  have ⟨M, hM⟩ := Filter.eventually_atTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
  -- When X is small, use the extreme value theorem.
  let f := fun X ↦ Real.log X ^ k / X
  set I := Icc X₀ M with defI
  have : 0 ∉ I := notMem_Icc_of_lt X₀pos
  have f_cont : ContinuousOn f (Icc X₀ M) := by
    unfold f
    refine ContinuousOn.div₀ (ContinuousOn.rpow (continuousOn_log.mono ?_) continuousOn_const (fun _ _ ↦ Or.inr k_pos)) (continuousOn_id' _) (fun x hx h ↦ ?_)
    · simp only [subset_compl_singleton_iff, ← defI, this, not_false_eq_true]
    · rw [← defI, h] at hx
      exact this hx
  have ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn f_cont
  use max C₁ 1, le_max_right C₁ 1
  intro X hX
  have Xpos : X > 0 := lt_of_lt_of_le X₀pos hX
  by_cases hXM : X ≤ M
  · rw[← div_le_iff₀ Xpos]
    calc
      f X ≤ ‖f X‖ := le_norm_self _
      _ ≤ C₁ := hC₁ X ⟨hX, hXM⟩
      _ ≤ max C₁ 1 := le_max_left C₁ 1
  · calc
      Real.log X ^ k ≤ ‖Real.log X ^ k‖ := le_norm_self _
      _ ≤ ‖X ^ 1‖ := by exact_mod_cast hM X (by linarith[hXM])
      _ = 1 * X := by
        rw[pow_one, one_mul]
        apply norm_of_nonneg
        exact Xpos.le
      _ ≤ max C₁ 1 * X := by
        rw[mul_le_mul_iff_left₀ Xpos]
        exact le_max_right C₁ 1

def I1BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀(ε : ℝ) (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₁ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
























































theorem I1Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I1BoundGenProp SmoothingF := by

  obtain ⟨M, ⟨M_is_pos, M_bounds_mellin_hard⟩⟩ :=
    MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF

  have G0 : ∃K > 0, ∀(t σ : ℝ), 1 < σ → σ < 2 → ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ ≤ K * (σ - 1)⁻¹ := by
    let ⟨K', ⟨K'_pos, K'_bounds_zeta⟩⟩ := triv_bound_zeta
    use (2 * (K' + 1))
    use (by positivity)
    intro t σ cond cond2

    have T0 : 0 < K' + 1 := by positivity
    have T1 : 1 ≤ (σ - 1)⁻¹ := by
      have U : σ - 1 ≤ 1 := by linarith
      have U1 := (inv_le_inv₀ (by positivity) (by exact sub_pos.mpr cond)).mpr U
      simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, mul_inv_rev, ge_iff_le, Complex.norm_div,
        norm_neg, tsub_le_iff_right, inv_one]

    have T : (K' + 1) * 1 ≤ (K' + 1) * (σ - 1)⁻¹ :=
      by
        exact (mul_le_mul_iff_right₀ T0).mpr T1
    have U := calc
      ‖ζ' (σ + t * I) / ζ (σ + t * I)‖ = ‖-ζ' (σ + t * I) / ζ (σ + t * I)‖ := by
        rw [← norm_neg _, mul_comm, neg_div' _ _]
      _ ≤ (σ - 1)⁻¹ + K' := K'_bounds_zeta σ t cond
      _ ≤ (σ - 1)⁻¹ + (K' + 1) := by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1) := by aesop
      _ ≤ (K' + 1) * (σ - 1)⁻¹ + (K' + 1) * (σ - 1)⁻¹ := by linarith
      _ = 2 * (K' + 1) * (σ - 1)⁻¹ := by
        ring_nf

    exact U

  obtain ⟨K, ⟨K_is_pos, K_bounds_zeta_at_any_t'⟩⟩ := G0

  have C_final_pos : |π|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M) > 0 := by
    positivity

  use (|π|⁻¹ * 2⁻¹ * (Real.exp 1 * K * M))
  use C_final_pos

  intro eps eps_pos eps_less_one X X_large T T_large

  let pts_re := 1 + (Real.log X)⁻¹
  let pts := fun (t : ℝ) ↦ (pts_re + t * I)

  have pts_re_triv : ∀(t : ℝ), (pts t).re = pts_re := by
    intro t
    unfold pts
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]

  have pts_re_ge_one : 1 < pts_re := by
    unfold pts_re
    simp only [lt_add_iff_pos_right, inv_pos]
    have U : 1 < X := by linarith
    exact Real.log_pos U

  have pts_re_le_one : pts_re < 2 := by
    unfold pts_re
    have Z : Real.log 3 < Real.log X :=
      by
        refine log_lt_log ?_ X_large
        simp only [Nat.ofNat_pos]

    have Z01 : 1 < Real.log 3 := logt_gt_one le_rfl
    have Zpos0 : 0 < Real.log 3 := by positivity
    have Zpos1 : 0 < Real.log X := by calc
      0 < Real.log 3 := Zpos0
      _ < Real.log X := Z

    have Z1 : (Real.log X)⁻¹ < (Real.log 3)⁻¹ := (inv_lt_inv₀ Zpos1 Zpos0).mpr Z

    have Z02 : (Real.log 3)⁻¹ < 1 := by
      have T01 := (inv_lt_inv₀ ?_ ?_).mpr Z01
      · simp only [inv_one] at T01
        exact T01
      · exact Zpos0
      simp only [zero_lt_one]

    have Z2 : 1 + (Real.log X)⁻¹ < 1 + (Real.log 3)⁻¹ := by
      exact (add_lt_add_iff_left 1).mpr Z1

    have Z3 : 1 + (Real.log 3)⁻¹ < 2 := by
      calc
        1 + (Real.log 3)⁻¹ < 1 + 1 := by linarith
        _ = 2 := by ring_nf

    calc
      1 + (Real.log X)⁻¹ < 1 + (Real.log 3)⁻¹ := Z2
      _ < 2 := Z3

  have inve : (pts_re - 1)⁻¹ = Real.log X := by
    unfold pts_re
    simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, mul_inv_rev, gt_iff_lt,
      Complex.norm_div, add_sub_cancel_left, inv_inv]

  have K_bounds_zeta_at_any_t :
      ∀(t : ℝ), ‖ζ' (pts t) / ζ (pts t)‖ ≤ K * Real.log X := by
    intro t
    rw [←inve]
    exact K_bounds_zeta_at_any_t' t pts_re pts_re_ge_one pts_re_le_one

  have pts_re_pos : pts_re > 0 := by
    unfold pts_re
    positivity

  have triv_pts_lo_bound : ∀(t : ℝ), pts_re ≤ (pts t).re := by
    intro t
    unfold pts_re
    exact Eq.ge (pts_re_triv t)

  have triv_pts_up_bound : ∀(t : ℝ), (pts t).re ≤ 2 := by
    intro t
    unfold pts
    refine EReal.coe_le_coe_iff.mp ?_
    · simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, mul_inv_rev, gt_iff_lt,
      Complex.norm_div, le_refl, implies_true, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero, EReal.coe_le_coe_iff]
      exact le_of_lt pts_re_le_one

  have pts_re_ge_1 : pts_re > 1 := by
    unfold pts_re
    exact pts_re_ge_one

  have X_pos_triv : 0 < X := by positivity

  let f := fun (t : ℝ) ↦ SmoothedChebyshevIntegrand SmoothingF eps X (pts t)

  /- Main pointwise bound -/

  have G : ∀(t : ℝ), ‖f t‖ ≤ (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by

    intro t

    let M_bounds_mellin_easy := fun (t : ℝ) ↦
      M_bounds_mellin_hard pts_re pts_re_pos (pts t) (triv_pts_lo_bound t) (triv_pts_up_bound t)
        eps eps_pos eps_less_one

    let zeta_part := (fun (t : ℝ) ↦ -ζ' (pts t) / ζ (pts t))
    let mellin_part := (fun (t : ℝ) ↦ 𝓜 (fun x ↦ (Smooth1 SmoothingF eps x : ℂ)) (pts t))
    let X_part := (fun (t : ℝ) ↦ (↑X : ℂ) ^ (pts t))

    let g := fun (t : ℝ) ↦ (zeta_part t) * (mellin_part t) * (X_part t)

    have X_part_eq : ∀(t : ℝ), ‖X_part t‖ = X^pts_re := by
      intro t
      have U := Complex.norm_cpow_eq_rpow_re_of_pos (X_pos_triv) (pts t)
      rw [pts_re_triv t] at U
      exact U

    have X_part_bound : ∀(t : ℝ), ‖X_part t‖ ≤ X^pts_re := by
      intro t
      rw [←X_part_eq]

    have mellin_bound : ∀(t : ℝ), ‖mellin_part t‖ ≤ M * (eps * ‖pts t‖ ^ 2)⁻¹ := by
      intro t
      exact M_bounds_mellin_easy t

    have X_part_and_mellin_bound :
        ∀(t : ℝ), ‖mellin_part t * X_part t‖ ≤ M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by
      intro t
      exact norm_mul_le_of_le (mellin_bound t) (X_part_bound t)

    have T2 : ∀(t : ℝ), ‖zeta_part t‖ = ‖ζ' (pts t) / ζ (pts t)‖ := by
      intro t
      unfold zeta_part
      simp only [Complex.norm_div, norm_neg]

    have zeta_bound : ∀(t : ℝ), ‖zeta_part t‖ ≤ K * Real.log X := by
      intro t
      unfold zeta_part
      rw [T2]
      exact K_bounds_zeta_at_any_t t

    have g_bound : ∀(t : ℝ), ‖zeta_part t * (mellin_part t * X_part t)‖ ≤
        (K * Real.log X) * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) := by
      intro t
      exact norm_mul_le_of_le (zeta_bound t) (X_part_and_mellin_bound t)

    have T1 : f = g := rfl

    have final_bound_pointwise :
        ‖f t‖ ≤ K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) := by
      rw [T1]
      unfold g
      rw [mul_assoc]
      exact g_bound t

    have trivialize :
        K * Real.log X * (M * (eps * ‖pts t‖^2)⁻¹ * X^pts_re) =
          (K * M) * Real.log X * (eps * ‖pts t‖^2)⁻¹ * X^pts_re := by ring_nf

    rw [trivialize] at final_bound_pointwise
    exact final_bound_pointwise

  have σ₀_gt : 1 < pts_re := pts_re_ge_1
  have σ₀_le_2 : pts_re ≤ 2 := by
    unfold pts_re
    -- LOL!
    exact
      Preorder.le_trans (1 + (Real.log X)⁻¹) (pts (SmoothingF (SmoothingF M))).re 2
        (triv_pts_lo_bound (SmoothingF (SmoothingF M)))
        (triv_pts_up_bound (SmoothingF (SmoothingF M)))

  have f_integrable := SmoothedChebyshevPull1_aux_integrable eps_pos eps_less_one X_large σ₀_gt
    σ₀_le_2 suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF

  have S : X^pts_re = rexp 1 * X := by
    unfold pts_re

    calc
      X ^ (1 + (Real.log X)⁻¹) = X * X ^ ((Real.log X)⁻¹) := by
        refine rpow_one_add' ?_ ?_
        · positivity
        · exact Ne.symm (ne_of_lt pts_re_pos)
      _ = X * rexp 1 := by
        refine (mul_right_inj' ?_).mpr ?_
        · exact Ne.symm (ne_of_lt X_pos_triv)
        · refine rpow_inv_log X_pos_triv ?_
          · by_contra h
            simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, mul_inv_rev, gt_iff_lt,
              Complex.norm_div, Nat.not_ofNat_lt_one]
      _ = rexp 1 * X := by ring_nf

  have pts_re_neq_zero : pts_re ≠ 0 := by
    by_contra h
    rw [h] at pts_re_ge_1
    simp only [gt_iff_lt] at pts_re_ge_1
    norm_cast at pts_re_ge_1

  have Z :=
    by
      calc
        ‖∫ (t : ℝ) in Iic (-T), f t‖ ≤ ∫ (t : ℝ) in Iic (-T), ‖f t‖ := MeasureTheory.norm_integral_le_integral_norm f
        _ ≤ ∫ (t : ℝ) in Iic (-T), (K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re := by
            refine integral_mono ?_ ?_ (fun t ↦ G t)
            · refine Integrable.norm ?_
              · unfold f
                exact MeasureTheory.Integrable.restrict f_integrable
            · have equ : ∀(t : ℝ), (K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re = (K * M) * Real.log X * eps⁻¹ * X ^ pts_re * (‖pts t‖^2)⁻¹ := by
                   intro t; ring_nf
              have fun_equ : (fun (t : ℝ) ↦ ((K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re)) = (fun (t : ℝ) ↦ ((K * M) * Real.log X * eps⁻¹ * X ^ pts_re * (‖pts t‖^2)⁻¹)) := by
                   funext t
                   exact equ t

              rw [fun_equ]
              have simple_int : MeasureTheory.Integrable (fun (t : ℝ) ↦ (‖pts t‖^2)⁻¹)
                := by
                   unfold pts
                   exact poisson_kernel_integrable pts_re (pts_re_neq_zero)

              have U := MeasureTheory.Integrable.const_mul simple_int
                ((K * M) * Real.log X * eps⁻¹ * X ^ pts_re)
              refine MeasureTheory.Integrable.restrict ?_
              exact U
        _ = (K * M) * Real.log X * X ^ pts_re * eps⁻¹ *
              ∫ (t : ℝ) in Iic (-T), (‖pts t‖ ^ 2)⁻¹ := by
              have simpli_fun :
                  (fun (t : ℝ) ↦ (K * M) * Real.log X * (eps * ‖pts t‖ ^ 2)⁻¹ * X ^ pts_re) =
                    (fun (t : ℝ) ↦ ((K * M) * Real.log X * X ^ pts_re * eps⁻¹ * (‖pts t‖^2)⁻¹)) :=
                by funext t; ring_nf
              rw [simpli_fun]
              exact MeasureTheory.integral_const_mul ((K * M) * Real.log X * X ^ pts_re * eps⁻¹)
                (fun (t : ℝ) ↦ (‖pts t‖^2)⁻¹)
        _ ≤ (K * M) * Real.log X * X ^ pts_re * eps⁻¹ * T⁻¹ := by
              have U := integral_evaluation (pts_re) T (T_large)
              unfold pts
              simp only [ge_iff_le]
              have U2 : 0 ≤ (K * M) * Real.log X * X ^ pts_re * eps⁻¹ := by
                simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, mul_inv_rev, gt_iff_lt,
                  Complex.norm_div, le_refl, implies_true, inv_pos, mul_nonneg_iff_of_pos_right]
                refine Left.mul_nonneg ?_ ?_
                · refine Left.mul_nonneg ?_ ?_
                  · exact Left.mul_nonneg (by positivity) (by positivity)
                  · refine log_nonneg ?_
                    · linarith
                · refine Left.mul_nonneg ?_ ?_
                  · exact exp_nonneg 1
                  · exact le_of_lt X_pos_triv
              exact mul_le_mul_of_nonneg_left U U2
        _ = (Real.exp 1 * K * M) * Real.log X * X * eps⁻¹ * T⁻¹ := by
          rw [S]
          ring_nf
        _ = (Real.exp 1 * K * M) * X * Real.log X / (eps * T) := by ring_nf

  unfold I₁
  unfold f at Z
  unfold pts at Z
  have Z3 : (↑pts_re : ℂ) = 1 + (Real.log X)⁻¹ := by unfold pts_re; norm_cast
  rw [Z3] at Z
  rw [Complex.norm_mul (1 / (2 * ↑π * I)) _]
  simp only [one_div, mul_inv_rev, inv_I, neg_mul, norm_neg, Complex.norm_mul, norm_I, norm_inv,
    norm_real, norm_eq_abs, Complex.norm_ofNat, one_mul, ofReal_inv, ge_iff_le]
  have Z2 : 0 ≤ |π|⁻¹ * 2⁻¹ := by positivity
  simp only [ofReal_inv] at Z
  simp only [ge_iff_le]
  have Z4 := mul_le_mul_of_nonneg_left Z Z2
  ring_nf
  ring_nf at Z4
  exact Z4

set_option backward.isDefEq.respectTransparency false in
lemma I9I1 {SmoothingF : ℝ → ℝ} {ε X T : ℝ} (Xpos : 0 < X) :
    I₉ SmoothingF ε X T = conj (I₁ SmoothingF ε X T) := by
  unfold I₉ I₁
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← integral_conj, ← integral_comp_neg_Ioi, integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun <| measurableSet_Ioi
    intro t ht
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp

def I9BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀{ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₉ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)















theorem I9Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I9BoundGenProp SmoothingF := by
  obtain ⟨C, Cpos, bound⟩ := I1Bound suppSmoothingF ContDiffSmoothingF SmoothingFnonneg mass_one
  refine ⟨C, Cpos, ?_⟩
  intro ε εpos ε_lt_one X X_gt T T_gt
  specialize bound ε εpos ε_lt_one X X_gt T_gt
  rwa [I9I1 (by linarith), norm_conj]

lemma one_add_inv_log {X : ℝ} (X_ge : 3 ≤ X) : (1 + (Real.log X)⁻¹) < 2 := by
  rw[← one_add_one_eq_two]
  refine (add_lt_add_iff_left 1).mpr ?_
  refine inv_lt_one_of_one_lt₀ (logt_gt_one X_ge)

def I2BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1) {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₂ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)




































lemma I2GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I2BoundGenProp n₁ SmoothingF A := by
  have ⟨C₁, C₁pos, Mbd⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  have := (IBound_aux1 3 (by norm_num) n₂_pos)
  obtain ⟨C₃, ⟨C₃_gt, hC₃⟩⟩ := this

  let C' : ℝ := C₁ * C₂ * C₃ * rexp 1
  have : C' > 0 := by positivity
  use ‖1/(2*π*I)‖ * (2 * C'), by
    refine Right.mul_pos ?_ ?_
    · rw[norm_pos_iff]
      simp[pi_ne_zero]
    · simp[this]
  intro X X_gt ε ε_pos ε_lt_one T T_gt σ₁
  have Xpos : 0 < X := lt_trans (by simp only [Nat.ofNat_pos]) X_gt
  have Tpos : 0 < T := lt_trans (by norm_num) T_gt
  unfold I₂
  rw[norm_mul, mul_assoc (c := X), ← mul_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have interval_length_nonneg : σ₁ ≤ 1 + (Real.log X)⁻¹ := by
    dsimp[σ₁]
    rw[sub_le_iff_le_add]
    nth_rw 1 [← add_zero 1]
    rw[add_assoc]
    apply add_le_add_right
    refine Left.add_nonneg ?_ ?_
    · rw[inv_nonneg, log_nonneg_iff Xpos]
      exact le_trans (by norm_num) (le_of_lt X_gt)
    · refine div_nonneg ?_ ?_
      · exact A_in.1.le
      apply Real.rpow_nonneg
      rw[log_nonneg_iff Tpos]
      exact le_trans (by norm_num) (le_of_lt T_gt)
  have σ₁pos : 0 < σ₁ := by
    rw[sub_pos]
    calc
      A / Real.log T ^ n₁ ≤ 1 / 2 / Real.log T ^ n₁ := by
        refine div_le_div_of_nonneg_right (A_in.2) ?_
        apply Real.rpow_nonneg
        rw[log_nonneg_iff Tpos]
        exact le_trans (by norm_num) (le_of_lt T_gt)
      _ ≤ 1 / 2 / 1 := by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Real.one_le_rpow ?_ n₁_pos.le)
        rw[Real.le_log_iff_exp_le Tpos]
        linarith [Real.exp_one_lt_d9]
      _ < 1 := by norm_num
  suffices ∀ σ ∈ Ioc σ₁ (1 + (Real.log X)⁻¹),
      ‖SmoothedChebyshevIntegrand SmoothingF ε X (↑σ - ↑T * I)‖ ≤ C' * X / (ε * T) by
    calc
      ‖∫ (σ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
          SmoothedChebyshevIntegrand SmoothingF ε X (↑σ - ↑T * I)‖ ≤
          C' * X / (ε * T) * |1 + (Real.log X)⁻¹ - σ₁| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        convert this using 3
        apply uIoc_of_le
        exact interval_length_nonneg
      _ ≤ C' * X / (ε * T) * 2 := by
        apply mul_le_mul_of_nonneg_left
        · rw[abs_of_nonneg (sub_nonneg.mpr interval_length_nonneg)]
          calc
            1 + (Real.log X)⁻¹ - σ₁ ≤ 1 + (Real.log X)⁻¹ := by linarith
            _ ≤ 2 := (one_add_inv_log X_gt.le).le
        positivity
      _ = 2 * C' * X / (ε * T) := by ring
  intro σ hσ
  unfold SmoothedChebyshevIntegrand
  have log_deriv_zeta_bound : ‖ζ' (σ - T * I) / ζ (σ - T * I)‖ ≤ C₂ * (C₃ * T) := by
    calc
      ‖ζ' (σ - (T : ℝ) * I) / ζ (σ - (T : ℝ) * I)‖ = ‖ζ' (σ + (-T : ℝ) * I) / ζ (σ + (-T : ℝ) * I)‖ := by
        have Z : σ - (T : ℝ) * I = σ + (- T : ℝ) * I := by simp; ring_nf
        simp [Z]
      _ ≤ C₂ * Real.log |-T| ^ n₂ := has_bound σ (-T)
          (by simp only [abs_neg]; rw [abs_of_pos Tpos]; exact T_gt)
          (by unfold σ₁ at hσ; simp only [mem_Ioc, abs_neg, log_abs, mem_Ici,
            tsub_le_iff_right] at hσ ⊢; replace hσ := hσ.1; linarith)
      _ ≤ C₂ * Real.log T ^ n₂ := by simp
      _ ≤ C₂ * (C₃ * T) := by gcongr; exact hC₃ T (by linarith)

  calc
    ‖-ζ' (σ - T * I) / ζ (σ - T * I) * 𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ))
        (σ - T * I) * X ^ (σ - T * I)‖ =
        ‖-ζ' (σ - T * I) / ζ (σ - T * I)‖ * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ))
        (σ - T * I)‖ * ‖(X : ℂ) ^ (σ - T * I)‖ := by
      repeat rw[norm_mul]
    _ ≤ C₂ * (C₃ * T) * (C₁ * (ε * ‖σ - T * I‖ ^ 2)⁻¹) * (rexp 1 * X) := by
      apply mul_le_mul₃
      · rw[neg_div, norm_neg]
        exact log_deriv_zeta_bound
      · refine Mbd σ₁ σ₁pos _ ?_ ?_ ε ε_pos ε_lt_one
        · simp only [mem_Ioc, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, sub_zero, σ₁] at hσ ⊢
          linarith
        · simp only [mem_Ioc, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, sub_zero, σ₁] at hσ ⊢
          linarith[one_add_inv_log X_gt.le]
      · rw[cpow_def_of_ne_zero]
        · rw[norm_exp,← ofReal_log, re_ofReal_mul]
          · simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
              sub_zero]
            rw [← le_log_iff_exp_le, Real.log_mul (exp_ne_zero 1), Real.log_exp, ← le_div_iff₀', add_comm, add_div, div_self, one_div]
            · exact hσ.2
            · refine (Real.log_pos ?_).ne.symm
              linarith
            · apply Real.log_pos
              linarith
            · linarith
            · positivity
          · positivity
        · exact_mod_cast Xpos.ne.symm
      · positivity
      · positivity
      · positivity
    _ = (C' * X * T) / (ε * ‖σ - T * I‖ ^ 2) := by ring
    _ ≤ C' * X / (ε * T) := by
      have : ‖σ - T * I‖ ^ 2 ≥ T ^ 2 := by
        calc
          ‖σ - T * I‖ ^ 2 = ‖σ + (-T : ℝ) * I‖ ^ 2 := by
            congr 2
            push_cast
            ring
          _ = normSq (σ + (-T : ℝ) * I) := (normSq_eq_norm_sq _).symm
          _ = σ^2 + (-T)^2 := by
            rw[Complex.normSq_add_mul_I]
          _ ≥ T^2 := by
            rw[neg_sq]
            exact le_add_of_nonneg_left (sq_nonneg _)
      calc
        C' * X * T / (ε * ‖↑σ - ↑T * I‖ ^ 2) ≤ C' * X * T / (ε * T ^ 2) := by
          rw[div_le_div_iff_of_pos_left, mul_le_mul_iff_right₀]
          · exact this
          · exact ε_pos
          · positivity
          · apply mul_pos ε_pos
            exact lt_of_lt_of_le (pow_pos Tpos 2) this
          · positivity
        _ = C' * X / (ε * T) := by
          field_simp












lemma I8I2 {SmoothingF : ℝ → ℝ}
    {X ε T σ₁ : ℝ} (T_gt : 3 < T) :
    I₈ SmoothingF ε X T σ₁ = -conj (I₂ SmoothingF ε X T σ₁) := by
  unfold I₂ I₈
  rw[map_mul, ← neg_mul]
  congr
  · simp[conj_ofNat]
  · rw[← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only []
    rw[← smoothedChebyshevIntegrand_conj]
    · simp only [map_sub, conj_ofReal, map_mul, conj_I, mul_neg, sub_neg_eq_add]
    · exact lt_trans (by norm_num) T_gt

def I8BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_: 0 < ε)
    (_ : ε < 1)
    {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₈ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)













lemma I8GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂_pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I8BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, hC, i2Bound⟩ := I2GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos has_bound C₂_pos A_in
  use C, hC
  intro X hX ε hε0 hε1 T hT σ₁
  let i2Bound := i2Bound X hX hε0 hε1 hT
  rw[I8I2 hX, norm_neg, norm_conj]
  exact i2Bound















lemma Real.log_le_const_mul_rpow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log x ≤ c * x ^ (1 / c) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / c)); rw [Real.log_rpow hx] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le; field_simp at h'
  nlinarith [Real.rpow_pos_of_pos hx (1 / c)]

















lemma log_pow_over_xsq_integral_bounded :
  ∀ n : ℝ, (n_pos : 0 < n) →
    ∃ C : ℝ, 0 < C ∧ ∀ T > 3, ∫ x in Ioo 3 T, (Real.log x) ^ n / x ^ 2 < C := by
  intro n n_pos
  set c : ℝ := 2 * n with cDef
  have cpos : 0 < c := by linarith
  set g : ℝ → ℝ := fun x => c ^ n * x ^ (-(3 / 2) : ℝ) with gDef
  have g_nonneg : ∀ x ∈ Ioi (3 : ℝ), 0 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have gInt_nonneg : 0 ≤ ∫ x in Ioi (3 : ℝ), g x := setIntegral_nonneg measurableSet_Ioi g_nonneg
  have g_integrable : IntegrableOn g (Ioi 3) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)) _
  have g_mono : ∀ x ∈ Ioi (3 : ℝ), Real.log x ^ n / x ^ 2 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    have xpos : 0 < x := by linarith
    have logxPos : 0 < Real.log x := by
      rw [Real.log_pos_iff xpos.le]
      linarith
    have logBnd := Real.rpow_le_rpow logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
    rw [Real.mul_rpow cpos.le (Real.rpow_nonneg xpos.le _), ← Real.rpow_mul xpos.le, cDef] at logBnd
    field_simp at logBnd
    have : - ((3 : ℝ) / 2) = (1 / 2) - 2 := by norm_num
    simp only [cDef, gDef, this, Real.rpow_sub xpos, ← mul_div_assoc, rpow_ofNat]
    exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (ne_of_gt xpos))).mpr logBnd
  refine ⟨1 + (∫ x in Ioi (3 : ℝ), g x), by linarith, fun T _ => ?_⟩
  calc
    _ ≤ ∫ (x : ℝ) in Ioo 3 T, g x := by
      refine setIntegral_mono_on (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc
        (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
        (fun x hx ↦ ?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
        (fun x hx ↦ pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
        (IntegrableOn.mono_set g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
        (fun x hx ↦ g_mono x hx.1)
      · linarith [hx.1]
      · simp only [mem_Icc, ne_eq, log_eq_zero, not_or, n_pos.le, or_true, implies_true]
      · linarith [hx.1]
    _ ≤ ∫ (x : ℝ) in Ioi 3, g x := by
      refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
      exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx ↦ g_nonneg x hx)
  linarith

def I3BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₃ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε

set_option maxHeartbeats 400000 in
-- Slow

































theorem I3GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I3BoundGenProp n₁ SmoothingF A := by
  obtain ⟨CM, CMpos, CMhyp⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨Cint, Cintpos, Cinthyp⟩ := log_pow_over_xsq_integral_bounded n₂ n₂_pos
  use Cint * CM * Cζ
  have : Cint * CM > 0 := mul_pos Cintpos CMpos
  have : Cint * CM * Cζ > 0 := mul_pos this Cζpos
  use this
  intro X Xgt3 ε εgt0 εlt1 T Tgt3 σ₁
  unfold I₃
  unfold SmoothedChebyshevIntegrand

  have Xpos := zero_lt_three.trans Xgt3
  have Tgt3' : -T < -3 := neg_lt_neg_iff.mpr Tgt3

  have t_bounds : ∀ t ∈ Ioo (-T) (-3), 3 < |t| ∧ |t| < T := by
    intro t ht
    have : |t| = -t := by
      refine abs_of_neg ?_
      exact ht.2.trans (by norm_num)
    rw [← Set.neg_mem_Ioo_iff, mem_Ioo] at ht
    rwa [this]

  have logt2gt1_bounds :
      ∀ t, t ∈ Set.Icc (-T) (-3) → Real.log |t| ^ n₂ > 1 := by
    intro t ht
    refine Real.one_lt_rpow ?_ n₂_pos
    have : |t| = -t := by
        refine abs_of_neg ?_
        exact ht.2.trans_lt (by norm_num)
    rw [this, Real.lt_log_iff_exp_lt (by linarith [ht.2])]
    linarith [ht.2, Real.exp_one_lt_d9]

  have Aoverlogt2gtAoverlogT2_bounds : ∀ t, 3 < |t| ∧ |t| < T →
        A / Real.log |t| ^ n₁ > A / Real.log T ^ n₁ := by
    intro t ht
    refine div_lt_div_of_pos_left hA.1 ?_ ?_
    · exact zero_lt_one.trans <| Real.one_lt_rpow (logt_gt_one ht.1.le) n₁_pos
    · have h1 := log_lt_log (zero_lt_three.trans ht.1) ht.2
      have h2 := logt_gt_one ht.1.le
      have h3 : 0 ≤ Real.log |t| := zero_le_one.trans h2.le
      apply Real.rpow_lt_rpow h3 h1 n₁_pos

  have AoverlogT1in0half: A / Real.log T ^ n₁ ∈ Ioo 0 (1/2) := by
    have logT1gt1 : 1 < Real.log T ^ n₁ := by
      have logt_gt_one : 1 < Real.log T := logt_gt_one Tgt3.le
      exact Real.one_lt_rpow logt_gt_one n₁_pos
    have logT9pos := zero_lt_one.trans logT1gt1
    constructor
    · exact div_pos hA.1 logT9pos
    · rw [div_lt_comm₀ logT9pos one_half_pos, div_lt_iff₀' one_half_pos]
      apply hA.2.trans_lt
      rwa [lt_mul_iff_one_lt_right one_half_pos]

  have σ₁lt1 : σ₁ < 1 := by
    unfold σ₁
    linarith[AoverlogT1in0half.1]

  have σ₁pos : 0 < σ₁ := by
    unfold σ₁
    linarith[AoverlogT1in0half.2]

  have quotient_bound :
      ∀ t ∈ Ioo (-T) (-3), Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2) ≤ Real.log |t| ^ n₂ / t ^ 2 := by
    intro t ht
    have loght := logt2gt1_bounds t (Ioo_subset_Icc_self ht)
    have logpos : Real.log |t| ^ n₂ > 0 := zero_lt_one.trans loght
    have denom_le : t ^ 2 ≤ σ₁ ^ 2 + t ^ 2 := (le_add_iff_nonneg_left _).mpr <| sq_nonneg σ₁
    have denom_pos : 0 < t ^ 2 := by
      apply sq_pos_of_ne_zero
      rintro rfl
      norm_num [mem_Ioo] at ht
    have denom2_pos : 0 < σ₁ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) denom_pos
    exact (div_le_div_iff_of_pos_left logpos denom2_pos denom_pos).mpr denom_le

  have MellinBound : ∀ (t : ℝ),
      ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ₁ + t * I)‖ ≤
        CM * (ε * ‖(σ₁ + t * I)‖ ^ 2)⁻¹ := by
    intro t
    refine CMhyp σ₁ σ₁pos _ ?_ ?_ _ εgt0 εlt1 <;> simp [σ₁lt1.le.trans one_le_two]

  have logzetabnd : ∀ t : ℝ, 3 < |t| ∧ |t| < T → ‖ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)‖ ≤ Cζ * Real.log (|t| : ℝ) ^ n₂ := by
    intro t tbounds
    apply hCζ
    · exact tbounds.1
    · unfold σ₁
      rw [mem_Ici, sub_le_sub_iff_left]
      exact (Aoverlogt2gtAoverlogT2_bounds t tbounds).le

  let f t := (-ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)) *
        𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (↑σ₁ + ↑t * I) *
        ↑X ^ (↑σ₁ + ↑t * I)

  let g t := Cζ * CM * Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) * X ^ σ₁

  have bound_integral : ∀ t ∈ Ioo (-T) (-3), ‖f t‖ ≤ g t := by
    intro t ht
    unfold f

    have : ‖(-ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)) *
            𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₁ + ↑t * I) *
            ↑X ^ (↑σ₁ + ↑t * I)‖ ≤ ‖ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)‖ *
            ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₁ + ↑t * I)‖ *
            ‖(↑(X : ℝ) : ℂ) ^ (↑σ₁ + ↑t * I)‖ := by
      simp [norm_neg]

    have : ‖ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I)‖ *
            ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₁ + ↑t * I)‖ *
            ‖(↑X : ℂ) ^ (↑σ₁ + ↑t * I)‖ ≤ (Cζ * Real.log |t| ^ n₂) *
            (CM * (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)⁻¹) * X ^ σ₁:= by
      have Xσ_bound : ‖↑(X : ℂ) ^ (↑σ₁ + ↑t * I)‖ = X ^ σ₁ := by
        simp [norm_cpow_eq_rpow_re_of_pos Xpos]
      obtain ⟨ht_gt3, ht_ltT⟩ := t_bounds _ ht
      have logtgt1 : 1 < Real.log |t| := logt_gt_one ht_gt3.le
      have hζ := logzetabnd t ⟨ht_gt3, ht_ltT⟩
      have h𝓜 := MellinBound t
      rw[Xσ_bound]
      gcongr

    have : (Cζ * Real.log |t| ^ n₂) * (CM * (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)⁻¹) * X ^ σ₁ = g t := by
      unfold g
      ring_nf
    linarith

  have int_with_f :
      ∫ (t : ℝ) in (-T)..(-3),
        -ζ' (↑σ₁ + ↑t * I) / ζ (↑σ₁ + ↑t * I) *
          𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (↑σ₁ + ↑t * I) *
          ↑X ^ (↑σ₁ + ↑t * I) =
      ∫ (t : ℝ) in (-T)..(-3), f t := by
    simp only [f]
  rw[int_with_f]

  apply (norm_mul_le _ _).trans
  rw [Complex.norm_mul, Complex.norm_I, one_mul]

  have : ‖1 / (2 * ↑π * I)‖ * ‖∫ (t : ℝ) in (-T)..(-3), f ↑t‖ ≤ ‖∫ (t : ℝ) in (-T)..(-3), f ↑t‖ := by
    apply mul_le_of_le_one_left
    · apply norm_nonneg
    · simp only [one_div, norm_inv]
      apply inv_le_one_of_one_le₀
      simp only [Complex.norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs, pi_nonneg,
        abs_of_nonneg, norm_I, mul_one]
      apply one_le_mul_of_one_le_of_one_le one_le_two
      exact le_trans (by norm_num) pi_gt_three.le
  apply le_trans this

  apply le_trans (intervalIntegral.norm_integral_le_integral_norm Tgt3'.le)

  have ne_zero_of_mem_uIcc (x) (hx : x ∈ uIcc (-T) (-3)) : x ≠ 0 := by
    rintro rfl
    norm_num [mem_uIcc] at hx
    linarith

  have cont1 : ContinuousOn (fun t ↦ Real.log |t| ^ n₂) (uIcc (-T) (-3)) := by
    exact ContinuousOn.rpow (ContinuousOn.log continuous_abs.continuousOn (fun x hx ↦ abs_ne_zero.mpr (ne_zero_of_mem_uIcc x hx))) continuousOn_const (fun _ _ ↦ Or.inr n₂_pos)

  have g_cont : ContinuousOn g (uIcc (-T) (-3)) := by
    unfold g
    refine .mul ?_ continuousOn_const
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul cont1
    · fun_prop
    · intro x hx
      apply mul_ne_zero εgt0.ne'
      have : 0 < σ₁ ^ 2 + x ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos σ₁pos) (sq_nonneg x)
      simp only [Complex.sq_norm, normSq_add_mul_I, ne_eq, this.ne', not_false_eq_true]

  have int_normf_le_int_g: ∫ (t : ℝ) in (-T)..(-3), ‖f ↑t‖
                        ≤ ∫ (t : ℝ) in (-T)..(-3), g ↑t := by
    by_cases h_int : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖) volume (-T) (-3)
    · exact intervalIntegral.integral_mono_on_of_le_Ioo
        Tgt3'.le h_int g_cont.intervalIntegrable bound_integral
    · rw [intervalIntegral.integral_undef h_int]
      apply intervalIntegral.integral_nonneg Tgt3'.le
      intro t ht
      unfold g
      have := logt2gt1_bounds t ht
      positivity

  apply le_trans int_normf_le_int_g
  unfold g

  simp only [σ₁]

  have : X ^ (1 - A / Real.log T ^ n₁) = X * X ^ (- A / Real.log T ^ n₁) := by
    rw [sub_eq_add_neg, Real.rpow_add Xpos, Real.rpow_one, neg_div]

  rw[this]

  have Bound_of_log_int: ∫ (t : ℝ) in (-T)..(-3), Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) ≤ Cint / ε := by
    have : ∫ (t : ℝ) in (-T)..(-3), Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)
        = (1 / ε) * ∫ t in (-T)..(-3), Real.log |t| ^ n₂ / ‖↑σ₁ + ↑t * I‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      congr with t
      field_simp [εgt0]
    rw[this]

    have bound : ∫ t in (-T)..(-3), Real.log |t| ^ n₂ / ‖↑σ₁ + ↑t * I‖ ^ 2 ≤ Cint := by
      simp_rw [Complex.sq_norm, normSq_add_mul_I]

      have : ∫ t in (-T)..(-3), Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2)
            ≤ ∫ t in (-T)..(-3), Real.log |t| ^ n₂ /  t ^ 2 := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo Tgt3'.le ?_ ?_ ?_
        · have cont : ContinuousOn (fun t ↦ Real.log |t| ^ n₂ / (σ₁ ^ 2 + t ^ 2)) (Set.uIcc (-T) (-3)) := by
            refine ContinuousOn.div cont1 ?_ ?_
            · refine ContinuousOn.add ?_ ?_
              · exact continuousOn_const
              · refine ContinuousOn.pow ?_ 2
                exact continuousOn_id' _
            · intro t ht
              have h1 : 0 < t ^ 2 := pow_two_pos_of_ne_zero (ne_zero_of_mem_uIcc t ht)
              have h2 : 0 < σ₁ ^ 2 := sq_pos_of_pos σ₁pos
              exact (add_pos_of_pos_of_nonneg h2 h1.le).ne'
          apply cont.intervalIntegrable
        · have cont : ContinuousOn (fun t ↦ Real.log |t| ^ n₂ / t ^ 2) (Set.uIcc (-T) (-3)) := by
            refine ContinuousOn.div cont1 ?_ ?_
            · refine ContinuousOn.pow ?_ 2
              exact continuousOn_id' _
            · intro t ht
              exact pow_ne_zero 2 (ne_zero_of_mem_uIcc t ht)
          apply cont.intervalIntegrable
        · intro x hx
          exact quotient_bound x hx
      apply le_trans this
      rw [← intervalIntegral.integral_comp_neg]
      simp only [abs_neg, log_abs, even_two, Even.neg_pow]
      rw [intervalIntegral.integral_of_le Tgt3.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact (Cinthyp T Tgt3).le
    rw [mul_comm,
      ← mul_div_assoc, mul_one]

    exact (div_le_div_iff_of_pos_right εgt0).mpr bound

  have factor_out_constants :
  ∫ (t : ℝ) in (-T)..(-3), Cζ * CM * Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) * (X * X ^ (-A / Real.log T ^ n₁))
  = Cζ * CM * (X * X ^ (-A / Real.log T ^ n₁)) * ∫ (t : ℝ) in (-T)..(-3), Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2) := by
     rw [mul_assoc, ← mul_assoc (Cζ * CM), ← mul_assoc]
     field_simp
     simp only [log_abs]
     rw [← intervalIntegral.integral_const_mul]
     apply intervalIntegral.integral_congr
     intro t ht
     ring_nf

  rw [factor_out_constants]

  have : Cζ * CM * (X * X ^ (-A / Real.log T ^ n₁)) * ∫ (t : ℝ) in (-T)..(-3), Real.log |t| ^ n₂ / (ε * ‖↑σ₁ + ↑t * I‖ ^ 2)
        ≤ Cζ * CM * ((X : ℝ) * X ^ (-A / Real.log T ^ n₁)) * (Cint / ε) := by
    apply mul_le_mul_of_nonneg_left
    · exact Bound_of_log_int
    · positivity

  apply le_trans this
  ring_nf
  field_simp
  rfl

lemma I7I3 {SmoothingF : ℝ → ℝ} {ε X T σ₁ : ℝ} (Xpos : 0 < X) :
    I₇ SmoothingF ε T X σ₁ = conj (I₃ SmoothingF ε T X σ₁) := by
  unfold I₃ I₇
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only
    rw [← smoothedChebyshevIntegrand_conj Xpos]
    simp

def I7BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₇ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε













theorem I7GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I7BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, Cpos, bound⟩ := I3GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos hCζ Cζpos hA
  refine ⟨C, Cpos, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I7I3 (by linarith), norm_conj]

def I4BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₄ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε


















lemma I4GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : n > 0) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I4BoundGenProp n SmoothingF A σ₂ := by
  have reOne : re 1 = 1 := rfl
  have imOne : im 1 = 0 := rfl
  have reThree : re 3 = 3 := rfl
  have imThree : im 3 = 0 := rfl

  unfold I4BoundGenProp I₄ SmoothedChebyshevIntegrand

  let S : Set ℝ := (fun (t : ℝ) ↦ ↑‖-ζ' (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / ζ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)‖₊) '' Icc 0 1
  let C' : ℝ := sSup S
  have bddAboveS : BddAbove S := by
    refine IsCompact.bddAbove ?_
    unfold S
    refine IsCompact.image_of_continuousOn ?_ ?_
    · exact isCompact_Icc
    · refine ContinuousOn.norm ?_
      have : (fun (t : ℝ) ↦ -ζ' (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / ζ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)) =
        (fun (t : ℝ) ↦ -(ζ' (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / ζ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I))) := by
        apply funext
        intro x
        apply neg_div
      rw[this]
      refine ContinuousOn.neg ?_
      have : (fun (t : ℝ) ↦ ζ' (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / ζ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)) =
        ((ζ' / ζ) ∘ (fun (t : ℝ) ↦ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I))) := rfl
      rw[this]
      apply h_logDeriv_holo.continuousOn.comp' (by fun_prop)
      unfold MapsTo
      intro x xInIcc
      simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le, Set.mem_sdiff, mem_singleton_iff]
      have : ¬↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I = 1 := by
        by_contra h
        rw[Complex.ext_iff, sub_re, add_re, sub_im, add_im] at h
        repeat rw[mul_im] at h
        repeat rw[mul_re] at h
        rw[sub_im, sub_re, reOne, imOne, reThree, imThree, I_im, I_re] at h
        repeat rw[ofReal_re] at h
        repeat rw[ofReal_im] at h
        ring_nf at h
        obtain ⟨_, ripGoal⟩ := h
        linarith
      refine ⟨?_, this⟩
      rw [mem_reProdIm]
      simp only [sub_re, add_re, ofReal_re, mul_re, one_re, ofReal_im, sub_im, one_im, sub_self,
        mul_zero, sub_zero, re_ofNat, I_re, im_ofNat, I_im, mul_one, add_im, mul_im, zero_mul,
        add_zero, zero_sub, mem_Icc, le_refl, neg_le_self_iff, Nat.ofNat_nonneg, and_self, and_true]
      rw [Set.uIcc_of_le]
      · rw [mem_Icc]
        constructor
        · simp only [le_add_iff_nonneg_right]
          apply mul_nonneg
          · exact xInIcc.1
          · linarith [hσ₂.2]
        · have : σ₂ + x * (1 - σ₂) = σ₂ * (1 - x) + x := by ring
          rw [this]
          clear this
          have : (2 : ℝ) = 1 * 1 + 1 := by norm_num
          rw [this]
          clear this
          gcongr
          · linarith [xInIcc.2]
          · exact hσ₂.2.le
          · linarith [xInIcc.1]
          · exact xInIcc.2
      · linarith [hσ₂.2]

  have CPrimeNonneg : 0 ≤ C' := by
    apply Real.sSup_nonneg
    intro x x_in_S
    obtain ⟨t, ht, rfl⟩ := x_in_S
    exact NNReal.coe_nonneg _

  obtain ⟨D, Dpos, MellinSmooth1bBound⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  let C : ℝ := C' * D / sInf ((fun t => ‖ σ₂ + (t : ℝ) * (1 - σ₂) - 3 * I ‖₊ ^ 2) '' Set.Icc 0 1)
  use C
  have sInfPos : 0 < sInf ((fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1) := by
    refine (IsCompact.lt_sInf_iff_of_continuous ?_ ?_ ?_ 0).mpr ?_
    · exact isCompact_Icc
    · exact Nonempty.of_subtype
    · have : (fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) =
        (fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ * ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊) := by
        apply funext
        intro x
        rw[pow_two]
      rw[this]
      have : ContinuousOn (fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊) (Icc 0 1) := by
        refine ContinuousOn.nnnorm ?_
        refine ContinuousOn.sub ?_ (by exact continuousOn_const)
        refine ContinuousOn.add (by exact continuousOn_const) ?_
        exact ContinuousOn.mul (by exact Complex.continuous_ofReal.continuousOn) (by exact continuousOn_const)
      exact ContinuousOn.mul (by exact this) (by exact this)
    · intro x xLoc
      apply pow_pos
      have temp : |(↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I).im| ≤
        ‖↑σ₂ + ↑x * (1 - ↑σ₂) - 3 * I‖₊ := by apply Complex.abs_im_le_norm
      rw[sub_im, add_im, mul_im, mul_im, I_re, I_im, sub_im, sub_re] at temp
      repeat rw[ofReal_re] at temp
      repeat rw[ofReal_im] at temp
      rw[reThree, imOne] at temp
      ring_nf at temp ⊢
      rw[(by ring : σ₂ - σ₂ * x + x - I * 3 = σ₂ - σ₂ * x + (x - I * 3))] at temp ⊢
      rw[abs_of_neg, neg_neg] at temp
      · have : (3 : NNReal) ≤ ‖↑σ₂ - ↑σ₂ * ↑x + (↑x - I * 3)‖₊ := temp
        positivity
      · rw[neg_lt_zero]
        norm_num
  have CNonneg : 0 ≤ C := by
    unfold C
    apply mul_nonneg
    · exact mul_nonneg (by exact CPrimeNonneg) (by exact Dpos.le)
    · rw[inv_nonneg]
      norm_cast
      convert sInfPos.le using 5
      norm_cast
  use CNonneg

  let Tlb : ℝ := max 4 (max (rexp (A ^ (n : ℝ)⁻¹)) (rexp ((A / (1 - σ₂)) ^ (n : ℝ)⁻¹)))
  use Tlb

  have : 3 < Tlb := by
    unfold Tlb
    rw[lt_max_iff]
    refine Or.inl ?_
    norm_num
  use this

  intro X X_gt_three ε ε_pos ε_lt_one T T_gt_Tlb σ₁
  have σ₂_le_σ₁ : σ₂ ≤ σ₁ := by
    have logTlb_pos : 0 < Real.log Tlb := by
      rw[← Real.log_one]
      exact log_lt_log (by norm_num) (by linarith)
    have logTlb_nonneg : 0 ≤ Real.log Tlb := le_of_lt (by exact logTlb_pos)
    have expr_nonneg : 0 ≤ A / (1 - σ₂) := by
      apply div_nonneg
      · linarith [hA.1]
      · rw[sub_nonneg]
        exact le_of_lt hσ₂.2
    have temp : σ₂ ≤ 1 - A / Real.log Tlb ^ n := by
      have : rexp ((A / (1 - σ₂)) ^ (n : ℝ)⁻¹) ≤ Tlb := by
        unfold Tlb
        nth_rewrite 2 [max_comm]
        rw[max_left_comm]
        apply le_max_of_le_left (by rfl)
      rw[← Real.le_log_iff_exp_le] at this
      · have h1 : 0 ≤ (A / (1 - σ₂)) ^ (n : ℝ)⁻¹ := by apply Real.rpow_nonneg (by exact expr_nonneg)
        rw[← Real.rpow_le_rpow_iff h1 logTlb_nonneg n_pos] at this
        have h: ((A / (1 - σ₂)) ^ (n : ℝ)⁻¹) ^ (n : ℝ) = A / (1 - σ₂) := by
          apply rpow_inv_rpow (by exact expr_nonneg)
          exact Ne.symm (Std.ne_of_lt n_pos)
        rw[h, div_le_iff₀, mul_comm, ← div_le_iff₀] at this
        · linarith
        · exact rpow_pos_of_pos (by exact logTlb_pos) _
        · rw[sub_pos]
          exact hσ₂.2
      · positivity
    have : 1 - A / Real.log Tlb ^ n ≤ 1 - A / Real.log T ^ n := by
      apply sub_le_sub (by rfl)
      apply div_le_div₀
      · exact le_of_lt (by exact hA.1)
      · rfl
      · apply Real.rpow_pos_of_pos
        apply Real.log_pos
        linarith
      · exact Real.rpow_le_rpow logTlb_nonneg (log_le_log (by linarith) T_gt_Tlb.le) n_pos.le
    exact le_trans temp this
  have minσ₂σ₁ : min σ₂ σ₁ = σ₂ := min_eq_left (by exact σ₂_le_σ₁)
  have maxσ₂σ₁ : max σ₂ σ₁ = σ₁ := max_eq_right (by exact σ₂_le_σ₁)
  have σ₁_lt_one : σ₁ < 1 := by
    rw[← sub_zero 1]
    unfold σ₁
    apply sub_lt_sub_left
    apply div_pos (by exact hA.1)
    apply Real.rpow_pos_of_pos
    rw[← Real.log_one]
    exact log_lt_log (by norm_num) (by linarith)

  rw[norm_mul, ← one_mul C]
  have : 1 * C * X * X ^ (-A / Real.log T ^ n) / ε = 1 * (C * X * X ^ (-A / Real.log T ^ n) / ε) := by ring
  rw[this]
  apply mul_le_mul
  · rw[norm_div, norm_one]
    repeat rw[norm_mul]
    rw[Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg pi_nonneg, Complex.norm_I, mul_one]
    have : 1 / (2 * π) < 1 / 6 := by
      rw[_root_.one_div_lt_one_div]
      · refine (div_lt_iff₀' ?_).mp ?_
        · norm_num
        ring_nf
        refine gt_iff_lt.mpr ?_
        exact Real.pi_gt_three
      · positivity
      · norm_num
    exact le_of_lt (lt_trans this (by norm_num))
  · let f : ℝ → ℂ := fun σ ↦ (-ζ' (↑σ - 3 * I) / ζ (↑σ - 3 * I) * 𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (↑σ - 3 * I) * ↑X ^ (↑σ - 3 * I))
    have temp : ‖∫ (σ : ℝ) in σ₂..σ₁, -ζ' (↑σ - 3 * I) / ζ (↑σ - 3 * I) * 𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (↑σ - 3 * I) * ↑X ^ (↑σ - 3 * I)‖ ≤
      C * X * X ^ (-A / Real.log T ^ n) / ε * |σ₁ - σ₂| := by
      have : ∀ x ∈ Set.uIoc σ₂ σ₁, ‖f x‖ ≤ C * X * X ^ (-A / Real.log T ^ n) / ε := by
        intro x xInIoc
        let t : ℝ := (x - σ₂) / (1 - σ₂)
        have tInIcc : t ∈ Icc 0 1 := by
          unfold t
          constructor
          · apply div_nonneg
            · rw[sub_nonneg]
              unfold uIoc at xInIoc
              rw[minσ₂σ₁] at xInIoc
              exact le_of_lt (by exact xInIoc.1)
            · rw[sub_nonneg]
              apply le_of_lt (by exact hσ₂.2)
          · rw[div_le_one]
            · refine sub_le_sub ?_ (by rfl)
              unfold uIoc at xInIoc
              rw[maxσ₂σ₁] at xInIoc
              apply le_trans xInIoc.2
              exact le_of_lt (by exact σ₁_lt_one)
            · rw[sub_pos]
              exact hσ₂.2
        have tExpr : (↑σ₂ + t * (1 - ↑σ₂) - 3 * I) = (↑x - 3 * I) := by
          unfold t
          simp only [ofReal_div, ofReal_sub, ofReal_one, sub_left_inj]
          rw[div_mul_comm, div_self]
          · simp only [one_mul, add_sub_cancel]
          · refine sub_ne_zero_of_ne ?_
            apply Ne.symm
            rw[Complex.ofReal_ne_one]
            exact ne_of_lt (by exact hσ₂.2)
        unfold f
        simp only [Complex.norm_mul]
        have : C * X * X ^ (-A / Real.log T ^ n) / ε =
          (C / ε) * (X * X ^ (-A / Real.log T ^ n)) := by ring
        rw[this]
        have temp : ‖-ζ' (↑x - 3 * I) / ζ (↑x - 3 * I)‖ * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑x - 3 * I)‖ ≤
          C / ε := by
          unfold C
          rw[div_div]
          nth_rewrite 2 [div_eq_mul_inv]
          have temp : ‖-ζ' (↑x - 3 * I) / ζ (↑x - 3 * I)‖ ≤ C' := by
            unfold C'
            have : ‖-ζ' (↑x - 3 * I) / ζ (↑x - 3 * I)‖ ∈
              (fun (t : ℝ) ↦ ↑‖-ζ' (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I) / ζ (↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I)‖₊) '' Icc 0 1 := by
              rw[Set.mem_image]
              use t
              constructor
              · exact tInIcc
              · rw[tExpr]
                rfl
            exact le_csSup (by exact bddAboveS) (by exact this)
          have : ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑x - 3 * I)‖ ≤
            D * ((sInf ((fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1)) * ε)⁻¹ := by
            nth_rewrite 3 [mul_comm]
            let s : ℂ := x - 3 * I
            have : 𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑x - 3 * I) =
              𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s := rfl
            rw[this]
            have temp : σ₂ ≤ s.re := by
              unfold s
              rw[sub_re, mul_re, I_re, I_im, reThree, imThree, ofReal_re]
              ring_nf
              apply le_of_lt
              unfold uIoc at xInIoc
              rw[minσ₂σ₁] at xInIoc
              exact xInIoc.1
            have : s.re ≤ 2 := by
              unfold s
              rw[sub_re, mul_re, I_re, I_im, reThree, imThree, ofReal_re]
              ring_nf
              have : x < 1 := by
                unfold uIoc at xInIoc
                rw[maxσ₂σ₁] at xInIoc
                exact lt_of_le_of_lt xInIoc.2 σ₁_lt_one
              linarith
            have temp : ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤ D * (ε * ‖s‖ ^ 2)⁻¹ := by
              exact MellinSmooth1bBound σ₂ hσ₂.1 s temp this ε ε_pos ε_lt_one
            have : D * (ε * ‖s‖ ^ 2)⁻¹ ≤ D * (ε * ↑(sInf ((fun (t : ℝ) ↦ ‖↑σ₂ + ↑t * (1 - ↑σ₂) - 3 * I‖₊ ^ 2) '' Icc 0 1)))⁻¹ := by
              refine mul_le_mul (by rfl) ?_ ?_ (by exact le_of_lt (by exact Dpos))
              · rw[inv_le_inv₀]
                · apply mul_le_mul (by rfl)
                  · rw[NNReal.coe_sInf]
                    apply csInf_le
                    · apply NNReal.bddBelow_coe
                    · unfold s
                      rw[Set.mem_image]
                      let xNorm : NNReal := ‖x - 3 * I‖₊ ^ 2
                      use xNorm
                      constructor
                      · rw[Set.mem_image]
                        use t
                        exact ⟨tInIcc, by rw[tExpr]⟩
                      · rfl
                  · exact le_of_lt (by exact sInfPos)
                  · exact le_of_lt (by exact ε_pos)
                · apply mul_pos (ε_pos)
                  refine sq_pos_of_pos ?_
                  refine norm_pos_iff.mpr ?_
                  refine ne_zero_of_re_pos ?_
                  unfold s
                  rw[sub_re, mul_re, I_re, I_im, reThree, imThree, ofReal_re]
                  ring_nf
                  unfold uIoc at xInIoc
                  rw[minσ₂σ₁] at xInIoc
                  exact lt_trans hσ₂.1 xInIoc.1
                · exact mul_pos (ε_pos) (sInfPos)
              · rw[inv_nonneg]
                apply mul_nonneg (by exact le_of_lt (by exact ε_pos))
                exact sq_nonneg ‖s‖
            exact le_trans temp this
          rw[mul_assoc]
          apply mul_le_mul (by exact temp) (by exact this)
          · have this : 0 ≤ |(𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑x - 3 * I)).re| := by
              apply abs_nonneg
            exact le_trans this (by refine Complex.abs_re_le_norm ?_)
          · exact CPrimeNonneg
        have : ‖(X : ℂ) ^ (↑x - 3 * I)‖ ≤
          X * X ^ (-A / Real.log T ^ n) := by
          nth_rewrite 2 [← Real.rpow_one X]
          rw[← Real.rpow_add]
          · rw[Complex.norm_cpow_of_ne_zero]
            · rw[sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, reThree, imThree]
              ring_nf
              rw[Complex.norm_of_nonneg]
              · rw[Complex.arg_ofReal_of_nonneg]
                · rw[zero_mul, neg_zero, Real.exp_zero]
                  simp only [inv_one, mul_one]
                  refine rpow_le_rpow_of_exponent_le ?_ ?_
                  · linarith
                  · unfold uIoc at xInIoc
                    rw[maxσ₂σ₁] at xInIoc
                    unfold σ₁ at xInIoc
                    ring_nf at xInIoc
                    exact xInIoc.2
                · positivity
              · positivity
            · refine ne_zero_of_re_pos ?_
              rw[ofReal_re]
              positivity
          · positivity
        apply mul_le_mul
        · exact temp
        · exact this
        · rw[Complex.norm_cpow_eq_rpow_re_of_pos]
          · rw[sub_re, mul_re, ofReal_re, I_re, I_im, reThree, imThree]
            ring_nf
            apply Real.rpow_nonneg
            positivity
          · positivity
        · exact div_nonneg CNonneg (le_of_lt ε_pos)
      exact intervalIntegral.norm_integral_le_of_norm_le_const this
    have : C * X * X ^ (-A / Real.log T ^ n) / ε * |σ₁ - σ₂| ≤
      C * X * X ^ (-A / Real.log T ^ n) / ε := by
      have : |σ₁ - σ₂| ≤ 1 := by
        rw[abs_of_nonneg]
        · rw[← sub_zero 1]
          exact sub_le_sub σ₁_lt_one.le hσ₂.1.le
        · rw[sub_nonneg]
          exact σ₂_le_σ₁
      bound
    exact le_trans temp this
  · simp only [norm_nonneg]
  norm_num

lemma I6I4 {SmoothingF : ℝ → ℝ} {ε X σ₁ σ₂ : ℝ} (Xpos : 0 < X) :
    I₆ SmoothingF ε X σ₁ σ₂ = -conj (I₄ SmoothingF ε X σ₁ σ₂) := by
  unfold I₆ I₄
  simp only [map_mul, map_div₀, conj_ofReal, conj_I, map_one, conj_ofNat]
  rw [← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp [conj_ofNat]

def I6BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₆ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε














lemma I6GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : 0 < n) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I6BoundGenProp n SmoothingF A σ₂ := by
  obtain ⟨C, Cpos, Tlb, Tlb_gt, bound⟩ := I4GenBound suppSmoothingF ContDiffSmoothingF h_logDeriv_holo hσ₂ n_pos hA
  refine ⟨C, Cpos, Tlb, Tlb_gt, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I6I4 (by linarith), norm_neg, norm_conj]

def I5BoundGenProp (SmoothingF : ℝ → ℝ) (σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε) (_ : ε < 1),
    ‖I₅ SmoothingF ε X σ₂‖ ≤ C * X ^ σ₂ / ε















lemma I5Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1) :
    I5BoundGenProp SmoothingF σ₂ := by
  unfold LogDerivZetaIsHoloSmall HolomorphicOn at h_logDeriv_holo
  let zeta'_zeta_on_line := fun (t : ℝ) ↦ ζ' (σ₂ + t * I) / ζ (σ₂ + t * I)

  have subst : {σ₂} ×ℂ uIcc (-3) 3 ⊆ (uIcc σ₂ 2 ×ℂ uIcc (-3) 3) \ {1} := by
    simp! only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le]
    simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, neg_le_self_iff,
      Nat.ofNat_nonneg, uIcc_of_le]
    intro z hyp_z
    simp only [mem_reProdIm, mem_singleton_iff, mem_Icc] at hyp_z
    simp only [Set.mem_sdiff, mem_reProdIm, mem_Icc, mem_singleton_iff]
    constructor
    · constructor
      · rw [hyp_z.1]
        apply left_mem_uIcc
      · exact hyp_z.2
    · push Not
      by_contra h
      rw [h] at hyp_z
      simp only [one_re, one_im, Left.neg_nonpos_iff, Nat.ofNat_nonneg, and_self, and_true] at hyp_z
      linarith [hσ₂.2]

  have zeta'_zeta_cont := (h_logDeriv_holo.mono subst).continuousOn

  have is_compact' : IsCompact ({σ₂} ×ℂ uIcc (-3) 3) := by
    refine IsCompact.reProdIm ?_ ?_
    · exact isCompact_singleton
    · exact isCompact_uIcc

  let ⟨zeta_bound, zeta_prop⟩ :=
    IsCompact.exists_bound_of_continuousOn (is_compact') zeta'_zeta_cont

  let ⟨M, ⟨M_is_pos, M_bounds_mellin_hard⟩⟩ :=
    MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF

  clear is_compact' zeta'_zeta_cont subst zeta'_zeta_on_line h_logDeriv_holo

  unfold I5BoundGenProp I₅ SmoothedChebyshevIntegrand

  let mellin_prop : ∀ (t ε : ℝ),
  0 < ε → ε < 1 → ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ ≤ M * (ε * ‖↑σ₂ + ↑t * I‖ ^ 2)⁻¹  :=
    fun (t : ℝ) ↦ (M_bounds_mellin_hard σ₂ (by linarith[hσ₂.1]) (σ₂ + t * I) (by simp only [add_re,
      ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, le_refl]) (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith[hσ₂.2]))

  simp only [mul_inv_rev] at mellin_prop

  let Const := 1 + (σ₂^2)⁻¹ * (abs zeta_bound) * M

  let C := |π|⁻¹ * 2⁻¹ * 6 * Const
  use C
  have C_pos : 0 < C := by positivity
  use C_pos

  clear C_pos

  intros X X_gt ε ε_pos ε_lt_one

  have mellin_bound := fun (t : ℝ) ↦ mellin_prop t ε ε_pos ε_lt_one

  have U: 0 < σ₂^2 := by
    exact sq_pos_of_pos (by linarith[hσ₂.1])

  have easy_bound : ∀(t : ℝ), (‖↑σ₂ + ↑t * I‖^2)⁻¹ ≤ (σ₂^2)⁻¹ :=
    by
      intro t
      rw [inv_le_inv₀]
      · rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        ring_nf
        simp only [le_add_iff_nonneg_right]
        exact zpow_two_nonneg t
      · rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        ring_nf
        positivity
      positivity

  have T1 : ∀(t : ℝ), t ∈ uIoc (-3) (3 : ℝ) → ‖-ζ' (↑σ₂ + ↑t * I) / ζ (↑σ₂ + ↑t * I) * 𝓜 (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (↑σ₂ + ↑t * I) *
          (↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖ ≤ Const * ε⁻¹ * X ^ σ₂ := by
    intro t hyp_t
    have Z := by
      calc
        ‖(-ζ' (↑σ₂ + ↑t * I) / ζ (↑σ₂ + ↑t * I)) * (𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)) *
        (↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖ = ‖-ζ' (↑σ₂ + ↑t * I) / ζ (↑σ₂ + ↑t * I)‖ * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  := by simp only [Complex.norm_mul,
          Complex.norm_div, norm_neg]
        _ ≤ ‖ζ' (↑σ₂ + ↑t * I) / ζ (↑σ₂ + ↑t * I)‖ * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖ := by simp only [Complex.norm_div,
          norm_neg, le_refl]
        _ ≤ zeta_bound *  ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  :=
          by
            have U := zeta_prop (↑σ₂ + t * I) (by
                simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le]
                simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                  mul_one, sub_self, add_zero, mem_singleton_iff, add_im, mul_im, zero_add, mem_Icc]
                constructor
                · trivial
                · refine mem_Icc.mp ?_
                  · refine mem_Icc_of_Ioc ?_
                    · have T : (-3 : ℝ) ≤ 3 := by simp only [neg_le_self_iff, Nat.ofNat_nonneg]
                      rw [←Set.uIoc_of_le T]
                      exact hyp_t)
            simp only [Complex.norm_div] at U
            simp only [Complex.norm_div, ge_iff_le]
            linear_combination U * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖
        _ ≤ abs zeta_bound * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  := by
          have U : zeta_bound ≤ abs zeta_bound := by simp only [le_abs_self]
          linear_combination (U * ‖𝓜 (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (↑σ₂ + ↑t * I)‖ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  )
        _ ≤ abs zeta_bound * M * ((‖↑σ₂ + ↑t * I‖ ^ 2)⁻¹ * ε⁻¹) * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  := by
          have U := mellin_bound t
          linear_combination (abs zeta_bound) * U * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖
        _ ≤ abs zeta_bound * M * (σ₂^2)⁻¹ * ε⁻¹ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖  := by
          linear_combination (abs zeta_bound * M * easy_bound t * ε⁻¹ * ‖(↑X : ℂ) ^ (↑σ₂ + ↑t * I)‖)
        _ = abs zeta_bound * M * (σ₂^2)⁻¹ * ε⁻¹ * X ^ (σ₂) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos]
          · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero]
          positivity
        _ ≤ Const * ε⁻¹ * X ^ σ₂ := by
          unfold Const
          ring_nf
          simp only [inv_pow, le_add_iff_nonneg_right, inv_pos, mul_nonneg_iff_of_pos_left, ε_pos]
          positivity

    exact Z

  -- Now want to apply the triangle inequality
  -- and bound everything trivially
  simp only [one_div, mul_inv_rev, inv_I, neg_mul, norm_neg, Complex.norm_mul, norm_I, norm_inv,
    norm_real, norm_eq_abs, Complex.norm_ofNat, one_mul, ge_iff_le]
  have Z :=
    intervalIntegral.norm_integral_le_of_norm_le_const T1
  simp only [ge_iff_le]

  have S : |π|⁻¹ * 2⁻¹ * (Const * ε⁻¹ * X ^ σ₂ * |3 + 3|) = C * X ^ σ₂ / ε := by
    unfold C
    ring_nf

  simp only [sub_neg_eq_add] at Z
  simp only [← S, ge_iff_le]
  linear_combination (|π|⁻¹ * 2⁻¹ * Z)

def LogDerivZetaBoundedAndHoloGenProp (n₁ n₂ : ℝ) : Prop := ∃ A C : ℝ, 0 < C ∧ A ∈ Ioc 0 (1 / 2) ∧ LogDerivZetaHasBound n₁ n₂ A C
    ∧ ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ ζ' s / (ζ s))
    (( (Icc ((1 : ℝ) - A / Real.log T ^ n₁) 2)  ×ℂ (Icc (-T) T) ) \ {1})

lemma LogDerivZetaBoundedAndHoloGen {n₁ n₂ : ℝ}
  (LogDerivZetaBndUnif : LogDerivZetaBndUnifGenProp n₁ n₂)
  (LogDerivZetaHolcLargeT : LogDerivZetaHolcLargeTGenProp n₁) :
  LogDerivZetaBoundedAndHoloGenProp n₁ n₂ := by
  obtain ⟨A₁, A₁_in, C, C_pos, zeta_bnd⟩ := LogDerivZetaBndUnif
  obtain ⟨A₂, A₂_in, holo⟩ := LogDerivZetaHolcLargeT
  refine ⟨min A₁ A₂, C, C_pos, ?_, ?_, ?_⟩
  · exact ⟨lt_min A₁_in.1 A₂_in.1, le_trans (min_le_left _ _) A₁_in.2⟩
  · intro σ T hT hσ
    apply zeta_bnd _ _ hT
    apply mem_Ici.mpr (le_trans _ hσ)
    gcongr
    · bound
    · apply min_le_left
  · intro T hT
    apply (holo _ hT).mono
    intro s hs
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_reProdIm] at hs ⊢
    refine ⟨?_, hs.2⟩
    refine ⟨?_, hs.1.2⟩
    refine ⟨?_, hs.1.1.2⟩
    apply le_trans _ hs.1.1.1
    gcongr
    · bound
    · apply min_le_right

lemma LogDerivZetaBoundedAndHolo99 : LogDerivZetaBoundedAndHoloGenProp 9 9 := by
  exact LogDerivZetaBoundedAndHoloGen LogDerivZetaBndUnif99 LogDerivZetaHolcLargeT9

lemma MellinOfSmooth1cExplicit {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ ε ∈ Ioo 0 ε₀, ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1‖ ≤ c * ε := by
  have := MellinOfSmooth1c diffν suppν mass_one
  rw [Asymptotics.isBigO_iff'] at this
  rcases this with ⟨c, cpos, hc⟩
  unfold Filter.Eventually at hc
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
  rcases hc with ⟨ε₀, ε₀pos, h⟩
  refine ⟨ε₀, c, ε₀pos, cpos, fun ε hε ↦ ?_⟩
  specialize h hε
  rw [mem_ofPred_eq, id_eq, norm_of_nonneg hε.1.le] at h
  exact h

open Filter Topology

-- `x * rexp (-c * (log x) ^ B)) = Real.exp (Real.log x - c * (Real.log x) ^ B))`
-- so if `B < 1`, the exponent goes to infinity
lemma x_ε_to_inf (c : ℝ) {B : ℝ} (B_le : B < 1) : Tendsto
    (fun x ↦ x * Real.exp (-c * (Real.log x) ^ B)) atTop atTop := by
  have coeff_to_zero {B : ℝ} (B_le : B < 1) :
      Tendsto (fun x ↦ Real.log x ^ (B - 1)) atTop (𝓝 0) := by
    have B_minus_1_neg : B - 1 < 0 := by linarith
    rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
      zero_rpow (ne_of_lt B_minus_1_neg)]

    have one_minus_B_pos : 0 < 1 - B := by linarith
    rw [show B - 1 = -(1 - B) by ring]
    have : ∀ᶠ (x : ℝ) in atTop, Real.log x ^ (-(1 - B)) = (Real.log x ^ ((1 - B)))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      apply Real.rpow_neg
      exact Real.log_nonneg hx
    rw [tendsto_congr' this]
    apply tendsto_inv_atTop_zero.comp
    apply (tendsto_rpow_atTop one_minus_B_pos).comp
    exact tendsto_log_atTop

  have log_sub_log_pow_inf (c : ℝ) {B : ℝ} (B_le : B < 1) :
      Tendsto (fun (x : ℝ) ↦ Real.log x - c * Real.log x ^ B) atTop atTop := by
    have factor_form : ∀ x > 1, Real.log x - c * Real.log x ^ B =
        Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      intro x hx
      ring_nf
      congr! 1
      rw [mul_assoc, mul_comm (Real.log x), mul_assoc]
      congr! 1
      have log_pos : 0 < Real.log x := Real.log_pos hx
      rw [(by simp : Real.log x ^ (-1 + B) * Real.log x =
        Real.log x ^ (-1 + B) * (Real.log x) ^ (1 : ℝ))]
      rw [← Real.rpow_add log_pos]
      ring_nf
    have coeff_to_one : Tendsto (fun x ↦ 1 - c * Real.log x ^ (B - 1)) atTop (𝓝 1) := by
      specialize coeff_to_zero B_le
      apply Tendsto.const_mul c at coeff_to_zero
      convert (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))).sub coeff_to_zero
      ring

    have eventually_factored : ∀ᶠ x in atTop, Real.log x - c * Real.log x ^ B =
    Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact factor_form x hx

    rw [tendsto_congr' eventually_factored]
    apply Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) tendsto_log_atTop  coeff_to_one

  have x_εx_eq (c B : ℝ) : ∀ᶠ (x : ℝ) in atTop, x * rexp (-c * Real.log x ^ B) =
        rexp (Real.log x - c * Real.log x ^ B) := by
    filter_upwards [eventually_gt_atTop 0] with x hx_pos
    conv =>
      enter [1, 1]
      rw [(Real.exp_log hx_pos).symm]
    rw [← Real.exp_add]
    ring_nf

  rw [tendsto_congr' (x_εx_eq c B)]
  exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)

/-
\section{MediumPNT}
-/





















lemma GenStrengthPNT {n₁ n₂ : ℝ}
  (LogDerivZetaBoundedAndHolo : LogDerivZetaBoundedAndHoloGenProp n₁ n₂)
  (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) : ∃ c > 0,
  (ψ - id) =O[atTop]
    fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))) := by
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have ContDiff1ν : ContDiff ℝ 1 ν := by exact ContDiffν.of_le (by simp)
  have ν_nonneg : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have ν_massOne : ∫ x in Ioi 0, ν x / x = 1 := by rwa [← integral_Ici_eq_integral_Ioi]
  obtain ⟨A, C_bnd, C_bnd_pos, A_in_Ioc, zeta_bnd, holo1⟩ := LogDerivZetaBoundedAndHolo
  obtain ⟨σ₂, σ₂InIoo, holo2⟩ := LogDerivZetaHolcSmallT'
  obtain ⟨c_close, c_close_pos, h_close⟩ := SmoothedChebyshevClose ContDiff1ν ν_supp ν_nonneg ν_massOne
  obtain ⟨ε_main, C_main, ε_main_pos, C_main_pos, h_main⟩  := MellinOfSmooth1cExplicit ContDiff1ν ν_supp ν_massOne

  obtain ⟨c₁, c₁pos, hc₁⟩ := I1Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₂, c₂pos, hc₂⟩ := I2GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₃, c₃pos, hc₃⟩ := I3GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₅, c₅pos, hc₅⟩ := I5Bound ν_supp ContDiff1ν holo2  σ₂InIoo
  obtain ⟨c₇, c₇pos, hc₇⟩ := I7GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₈, c₈pos, hc₈⟩ := I8GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₉, c₉pos, hc₉⟩ := I9Bound ν_supp ContDiff1ν ν_nonneg ν_massOne

  obtain ⟨c₄, c₄pos, Tlb₄, Tlb₄bnd, hc₄⟩ := I4GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  obtain ⟨c₆, c₆pos, Tlb₆, Tlb₆bnd, hc₆⟩ := I6GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc

  let C' := c_close + C_main
  let C'' := c₁ + c₂ + c₈ + c₉
  let C''' := c₃ + c₄ + c₆ + c₇

  let c : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 4
  have cpos : 0 < c := by
    simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, gt_iff_lt, mem_Ioo, and_imp,
      mem_Ioc, Nat.ofNat_pos, neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le,
      div_pos_iff_of_pos_right, c]
    obtain ⟨left, right⟩ := A_in_Ioc
    positivity
  refine ⟨c, cpos, ?_⟩
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := C' + C'' + C''' + c₅
  refine ⟨C, ?_⟩

  let c_εx : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 2
  have c_εx_pos : 0 < c_εx := by
    simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, gt_iff_lt, mem_Ioo, and_imp,
      mem_Ioc, Nat.ofNat_pos, neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le,
      div_pos_iff_of_pos_right, c, c_εx]
  let c_Tx : ℝ := A ^ ((1 : ℝ) / (1 + n₁))
  have c_Tx_pos : 0 < c_Tx := by
    simp_all only [one_div, support_subset_iff, ne_eq, mem_Icc, gt_iff_lt, mem_Ioo, and_imp,
      mem_Ioc, Nat.ofNat_pos, neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le,
      div_pos_iff_of_pos_right, c, c_εx, c_Tx]

  let εx := (fun x ↦ Real.exp (-c_εx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))
  let Tx := (fun x ↦ Real.exp (c_Tx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))

  have one_div_succ_n₁_pos : 0 < (1 : ℝ) / (1 + n₁) := by
    simp only [one_div, inv_pos]
    linarith

  have one_div_succ_n₁_lt_one : (1 : ℝ) / (1 + n₁) < 1 := by
    rw [one_div, inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
    norm_num [n₁_pos]

  have Tx_to_inf : Tendsto Tx atTop atTop := by
    unfold Tx
    apply tendsto_exp_atTop.comp
    apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp Real.tendsto_log_atTop

  have ex_to_zero : Tendsto εx atTop (𝓝 0) := by
    unfold εx
    apply Real.tendsto_exp_atBot.comp
    have this (x) : -c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁)) = -(c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
      ring
    simp_rw [this]
    rw [tendsto_neg_atBot_iff]
    apply Tendsto.const_mul_atTop c_εx_pos
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp tendsto_log_atTop

  have eventually_εx_lt_one : ∀ᶠ (x : ℝ) in atTop, εx x < 1 := by
    apply (tendsto_order.mp ex_to_zero).2
    norm_num

  have eventually_2_lt : ∀ᶠ (x : ℝ) in atTop, 2 < x * εx x := by
    have := x_ε_to_inf c_εx one_div_succ_n₁_lt_one
    exact this.eventually_gt_atTop 2

  have eventually_T_gt_3 : ∀ᶠ (x : ℝ) in atTop, 3 < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop 3

  have eventually_T_gt_Tlb₄ : ∀ᶠ (x : ℝ) in atTop, Tlb₄ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_T_gt_Tlb₆ : ∀ᶠ (x : ℝ) in atTop, Tlb₆ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _

  have eventually_σ₂_lt_σ₁ : ∀ᶠ (x : ℝ) in atTop, σ₂ < 1 - A / (Real.log (Tx x)) ^ n₁ := by
    apply (tendsto_order.mp ?_).1
    · exact σ₂InIoo.2
    have := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop n₁_pos).comp
      (tendsto_log_atTop.comp Tx_to_inf))
    have := Tendsto.const_mul (b := A) this
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub this using 2
    · simp only [comp_apply, div_eq_mul_inv]
    · simp

  have eventually_ε_lt_ε_main : ∀ᶠ (x : ℝ) in atTop, εx x < ε_main := by
    apply (tendsto_order.mp ex_to_zero).2
    assumption

  have event_logX_ge : ∀ᶠ (x : ℝ) in atTop, 1 ≤ Real.log x := by
    apply Real.tendsto_log_atTop.eventually_ge_atTop

  have event_1_aux_1 {const1 const2 : ℝ} (const1pos : 0 < const1) (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp 0 := by
      have := ((isLittleO_log_rpow_atTop const2pos).bound const1pos)
      have : ∀ᶠ (x : ℝ) in atTop, Real.log (Real.log x) ≤
          const1 * (Real.log x) ^ const2 := by
        have := tendsto_log_atTop.eventually this
        filter_upwards [this, eventually_gt_atTop 10] with x hx x_gt
        convert hx using 1
        · rw [Real.norm_of_nonneg]
          exact Real.log_nonneg (logt_gt_one (by linarith)).le
        · congr! 1
          rw [Real.norm_of_nonneg]
          apply Real.rpow_nonneg
          apply Real.log_nonneg
          linarith
      have loglogx :  ∀ᶠ (x : ℝ) in atTop,
          Real.log x = rexp (Real.log (Real.log x)) := by
        filter_upwards [eventually_gt_atTop 3] with x hx
        rw [Real.exp_log]
        apply Real.log_pos
        linarith
      filter_upwards [loglogx, this] with x loglogx hx
      conv =>
        enter [1, 2]
        rw [loglogx]
      rw [← Real.exp_add]
      apply Real.exp_monotone
      grw [hx]
      simp

  have event_1_aux {const1 const1' const2 : ℝ} (const1bnds : const1' < const1)
    (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp (-const1' * Real.log x ^ const2) := by
      have : 0 < const1 - const1' := by linarith
      filter_upwards [event_1_aux_1 this const2pos] with x hx
      have : rexp (-const1 * Real.log x ^ const2) * Real.log x
        = rexp (-(const1') * Real.log x ^ const2)
          * rexp (-(const1 - const1') * Real.log x ^ const2) * Real.log x := by
          congr! 1
          rw [← Real.exp_add]
          congr! 1
          ring
      rw [this,
        mul_assoc]

      grw [hx]
      simp

  have event_1 : ∀ᶠ (x : ℝ) in atTop, C' * (εx x) * x * Real.log x ≤
      C' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx
    have const1bnd : (A ^ ((1 : ℝ) / (1 + n₁)) / 4) < (A ^ ((1 : ℝ) / (1 + n₁)) / 2) := by
        linarith
    have this (x) :
      C' * rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * x * Real.log x =
      C' * x * (rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * Real.log x) := by ring
    simp_rw [this]
    filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos, eventually_gt_atTop 3] with x x_bnd x_gt
    grw [x_bnd]

  have event_2 : ∀ᶠ (x : ℝ) in atTop, C'' * x * Real.log x / (εx x * Tx x) ≤
      C'' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx Tx c_Tx
    set const2 : ℝ := 1 / (1 + n₁)
    have const2bnd : 0 < const2 := one_div_succ_n₁_pos
    set const1 := (A ^ const2 / 2)
    set const1' := (A ^ const2 / 4)
    have this (x) : -(-const1 * Real.log x ^ const2 + A ^ const2 * Real.log x ^ const2) =
      -(A ^ const2 - const1) * Real.log x ^ const2 := by ring
    simp_rw [← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, this]
    have const1bnd : const1' < (A ^ const2 - const1) := by
      unfold const1' const1
      linarith
    filter_upwards [event_1_aux const1bnd const2bnd, eventually_gt_atTop 3] with x x_bnd x_gt
    rw [mul_assoc]
    conv =>
      enter [1, 2]
      rw [mul_comm]
    grw [x_bnd]

  have event_3_aux {const1 const1' const2 : ℝ} (const2_eq : const2 = 1 / (1 + n₁))
    (const1_eq : const1 = (A ^ const2 / 2)) (const1'_eq : const1' = (A ^ const2 / 4)) :
    ∀ᶠ (x : ℝ) in atTop,
      x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ)) *
      rexp (-(-const1 * Real.log x ^ const2)) ≤
      rexp (-const1' * Real.log x ^ const2) := by
    have : ∀ᶠ (x : ℝ) in atTop, x = rexp (Real.log x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.exp_log hx]
    filter_upwards [this, eventually_gt_atTop 3] with x hx x_gt_3
    have logxpos : 0 < Real.log x := by apply Real.log_pos; linarith
    conv =>
      enter [1, 1, 1]
      rw [hx]
    rw [← Real.exp_mul, Real.log_exp, Real.mul_rpow]
    · have {y : ℝ} (ypos : 0 < y) : y / (y ^ const2) ^ (n₁ : ℝ) = y ^ const2 := by
        rw [← Real.rpow_mul ypos.le,
          div_eq_mul_inv]

        rw [← Real.rpow_neg ypos.le]
        conv =>
          enter [1, 1]
          rw [← Real.rpow_one y]
        rw [← Real.rpow_add ypos, const2_eq]
        field_simp
        ring_nf
      rw [div_mul_eq_div_div, neg_div, this (A_in_Ioc.1), mul_div]
      conv =>
        enter [1, 1, 1, 1]
        rw [mul_comm]
      rw [← mul_div, this (y := Real.log x) logxpos, ← Real.exp_add]
      apply Real.exp_monotone
      have : -A ^ const2 * Real.log x ^ const2 + -(-const1 * Real.log x ^ const2)
       = (-(A ^ const2 - const1) * Real.log x ^ const2) := by ring
      rw [this]
      gcongr
      rw [const1'_eq, const1_eq]
      have : 0 ≤ A ^ const2 := by
        apply Real.rpow_nonneg A_in_Ioc.1.le
      linarith
    · rw [const2_eq]
      positivity
    · apply Real.rpow_nonneg
      apply Real.log_nonneg
      linarith

  have event_3 : ∀ᶠ (x : ℝ) in atTop, C''' * x * x ^ (-A / Real.log (Tx x) ^ n₁) / (εx x) ≤
      C''' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c Tx c_Tx εx c_εx
    set const2 : ℝ := 1 / (1 + n₁) with const2eq
    set const1 := (A ^ const2 / 2) with const1eq
    set const1' := (A ^ const2 / 4) with const1'eq
    conv =>
      enter [1, x, 1]
      rw [div_eq_mul_inv, ← Real.exp_neg]
    filter_upwards [event_3_aux const2eq const1eq const1'eq,
      eventually_gt_atTop 3] with x x_bnd x_gt
    have this (x) : C''' * x * x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ n₁)
        * rexp (-(-const1 * Real.log x ^ const2))
      = C''' * x * (x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ))
        * rexp (-(-const1 * Real.log x ^ const2))) := by
      ring
    rw [this]
    grw [x_bnd]

  have event_4_aux4 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      Tendsto (fun x ↦ c' * Real.log x ^ pow2) atTop (𝓝 0) := by
    rw [← mul_zero c']
    apply Tendsto.const_mul
    have := tendsto_rpow_neg_atTop (y := -pow2) (by linarith)
    rw [neg_neg] at this
    apply this.comp
    exact Real.tendsto_log_atTop

  have event_4_aux3 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      ∀ᶠ (x : ℝ) in atTop, c' * (Real.log x) ^ pow2 < c := by
    apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
    exact cpos

  have event_4_aux2 {c1 : ℝ} (c1pos : 0 < c1) (c2 : ℝ) {pow1 : ℝ} (pow1_lt : pow1 < 1) :
      ∀ᶠ (x : ℝ) in atTop, 0 ≤ Real.log x * (c1 - c2 * (Real.log x) ^ (pow1 - 1)) := by
    filter_upwards [eventually_gt_atTop 3 , event_4_aux3 (by linarith : pow1 - 1 < 0)
      (by linarith : 0 < c1 / 2) c2] with x x_gt hx
    have : 0 ≤ Real.log x := by
      apply Real.log_nonneg
      linarith
    apply mul_nonneg this
    linarith

  have event_4_aux1 {const1 : ℝ} (const1_lt : const1 < 1) (const2 const3 : ℝ)
      {pow1 : ℝ} (pow1_lt : pow1 < 1) : ∀ᶠ (x : ℝ) in atTop,
      const1 * Real.log x + const2 * Real.log x ^ pow1
        ≤ Real.log x - const3 * Real.log x ^ pow1 := by
    filter_upwards [event_4_aux2 (by linarith : 0 < 1 - const1) (const2 + const3) pow1_lt,
      eventually_gt_atTop 3] with x hx x_gt
    have :
      Real.log x - const3 * Real.log x ^ pow1 - (const1 * Real.log x + const2 * Real.log x ^ pow1)
      = (1 - const1) * Real.log x - (const2 + const3) * Real.log x ^ pow1 := by ring
    rw [← sub_nonneg, this]
    convert hx using 1
    ring_nf
    congr! 1
    · have : Real.log x * const2 * Real.log x ^ (-1 + pow1)
          = const2 * Real.log x ^ pow1 := by
        rw [mul_assoc, mul_comm, mul_assoc]
        congr! 1
        conv =>
          enter [1, 2]
          rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add (Real.log_pos (by linarith))]
        ring_nf
      rw [this]
    have : Real.log x * const3 * Real.log x ^ (-1 + pow1)
        = const3 * Real.log x ^ pow1 := by
      rw [mul_assoc, mul_comm, mul_assoc]
      congr! 1
      conv =>
        enter [1, 2]
        rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add (Real.log_pos (by linarith))]
      ring_nf
    rw [this]

  have event_4_aux : ∀ᶠ (x : ℝ) in atTop,
      c₅ * rexp (σ₂ * Real.log x + (A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) ≤
      c₅ * rexp (Real.log x - (A ^ ((1 : ℝ) / (1 + n₁)) / 4) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    filter_upwards [eventually_gt_atTop 3, event_4_aux1 σ₂InIoo.2 (A ^ ((1 : ℝ) / (1 + n₁)) / 2)
      (A ^ ((1 : ℝ) / (1 + n₁)) / 4) one_div_succ_n₁_lt_one] with x x_gt hx
    rw [mul_le_mul_iff_right₀ c₅pos]
    apply Real.exp_monotone
    convert hx

  have event_4 : ∀ᶠ (x : ℝ) in atTop, c₅ * x ^ σ₂ / (εx x) ≤
      c₅ * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold εx c_εx c
    filter_upwards [event_4_aux, eventually_gt_atTop 0] with x hx xpos
    convert hx using 1
    · rw [← mul_div]
      congr! 1
      rw [div_eq_mul_inv, ← Real.exp_neg]
      conv =>
        enter [1, 1, 1]
        rw [← Real.exp_log xpos]
      rw [← exp_mul, ← Real.exp_add]
      ring_nf
    · rw [mul_assoc]
      congr! 1
      conv =>
        enter [1, 1]
        rw [← Real.exp_log xpos]
      rw [← Real.exp_add]
      ring_nf

  filter_upwards [eventually_gt_atTop 3, eventually_εx_lt_one, eventually_2_lt,
    eventually_T_gt_3, eventually_T_gt_Tlb₄, eventually_T_gt_Tlb₆,
      eventually_σ₂_lt_σ₁, eventually_ε_lt_ε_main, event_logX_ge, event_1, event_2,
      event_3, event_4] with X X_gt_3 ε_lt_one ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
      σ₂_lt_σ₁ ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4

  clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
    eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge

  let ε : ℝ := εx X
  have ε_pos : 0 < ε := by positivity
  specialize h_close X X_gt_3 ε ε_pos ε_lt_one ε_X
  let ψ_ε_of_X := SmoothedChebyshev ν ε X

  let T : ℝ := Tx X
  specialize holo1 T T_gt_3.le
  let σ₁ : ℝ := 1 - A / (Real.log T) ^ n₁
  have σ₁pos : 0 < σ₁ := by calc
    1 - A / (Real.log T) ^ n₁ >= 1 - (1/2) / 1 ^ n₁ := by
      gcongr
      · exact A_in_Ioc.2
      · exact (logt_gt_one T_gt_3.le).le
    _ > 0 := by norm_num
  have σ₁_lt_one : σ₁ < 1 := by
    apply sub_lt_self
    apply div_pos A_in_Ioc.1
    bound

  rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at holo2

  have holo2a : HolomorphicOn (SmoothedChebyshevIntegrand ν ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}) := by
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · rw [(by ext; ring : (fun s ↦ -ζ' s / ζ s) = (fun s ↦ -(ζ' s / ζ s)))]
        apply DifferentiableOn.neg holo2
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        apply Smooth1MellinDifferentiable ContDiff1ν ν_supp ⟨ε_pos, ε_lt_one⟩ ν_nonneg ν_massOne
        linarith [mem_reProdIm.mp hs.1 |>.1.1, σ₂InIoo.1]
    · intro s hs
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_cpow (by fun_prop)
      left
      norm_cast
      linarith
  have ψ_ε_diff : ‖ψ_ε_of_X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ ≤ ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖
    + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖
    + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖ := by
    unfold ψ_ε_of_X
    rw [SmoothedChebyshevPull1 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₁pos σ₁_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
    rw [SmoothedChebyshevPull2 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₂InIoo.1 σ₁_lt_one σ₂_lt_σ₁ holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
    ring_nf
    iterate 5
      apply le_trans (by apply norm_add_le)
      gcongr
    rw [(by ring : I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂ = (I₁ ν ε X T - I₂ ν ε T X σ₁) + (I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂))]
    apply le_trans (by apply norm_add_le)
    rw [(by ring : ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ =
      (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖) + (‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖))]
    gcongr <;> apply le_trans (by apply norm_sub_le) <;> rfl
  specialize h_main ε ⟨ε_pos, ε_lt_ε_main⟩
  have main : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ ≤ C_main * ε * X := by
    nth_rewrite 2 [← one_mul X]
    push_cast
    rw [← sub_mul, norm_mul]
    gcongr
    rw [norm_real, norm_of_nonneg (by linarith)]
  specialize hc₁ ε ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₂ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₃ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₅ X X_gt_3 ε_pos ε_lt_one
  specialize hc₇ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₈ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₉ ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₄ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₄
  specialize hc₆ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₆

  clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2

  have C'bnd : c_close * ε * X * Real.log X + C_main * ε * X ≤ C' * ε * X * Real.log X := by
    have : C_main * ε * X * 1 ≤ C_main * ε * X * Real.log X := by
      gcongr
    linarith

  have C''bnd : c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T) + c₈ * X / (ε * T)
    + c₉ * X * Real.log X / (ε * T) ≤ C'' * X * Real.log X / (ε * T) := by
    unfold C''
    rw [(by ring : (c₁ + c₂ + c₈ + c₉) * X * Real.log X / (ε * T)
      = c₁ * X * Real.log X / (ε * T) + c₂ * X * Real.log X / (ε * T)
        + c₈ * X * Real.log X / (ε * T) + c₉ * X * Real.log X / (ε * T))]
    have : c₂ * X / (ε * T) * 1 ≤ c₂ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₂ * X / (ε * T) ≤ c₂ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]
    have : c₈ * X / (ε * T) * 1 ≤ c₈ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₈ * X / (ε * T) ≤ c₈ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]

  have C'''bnd : c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  ≤ C''' * X * X ^ (-A / Real.log T ^ n₁) / ε := by
    apply le_of_eq
    ring

  calc
    _         = ‖(ψ X - ψ_ε_of_X) + (ψ_ε_of_X - X)‖ := by ring_nf; norm_cast
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - X‖ := norm_add_le _ _
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖(ψ_ε_of_X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X)
                  + (𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X)‖ := by ring_nf
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖
                  + ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ := by
                    rw [add_assoc]
                    gcongr
                    apply norm_add_le
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + ‖ψ_ε_of_X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ := by ring
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖
                  + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖
                  + ‖I₉ ν ε X T‖) := by gcongr
    _         ≤ c_close * ε * X * Real.log X + C_main * ε * X
                  + (c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T)) := by
      gcongr
      convert! h_close using 1
      rw [← norm_neg]
      congr
      ring
    _         =  (c_close * ε * X * Real.log X + C_main * ε * X)
                  + ((c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T))
                  + (c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε)
                  + c₅ * X ^ σ₂ / ε
                  ) := by ring
    _         ≤ C' * ε * X * Real.log X
                  + (C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  ) := by
      gcongr
    _        = C' * ε * X * Real.log X
                  + C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                    := by ring
    _        ≤ C' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C'' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C''' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + c₅ * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by
      gcongr
    _        = C * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by ring
    _        = _ := by
      rw [Real.norm_of_nonneg]
      · rw [← mul_assoc]
      · positivity

/-- *** Prime Number Theorem (Medium Strength) *** The `ChebyshevPsi` function is asymptotic to `x`. -/








theorem MediumPNT : ∃ c > 0,
    (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  have := GenStrengthPNT LogDerivZetaBoundedAndHolo99 (by linarith) (by linarith); ring_nf at this
  simpa only [gt_iff_lt, one_div, neg_mul] using this

#print axioms MediumPNT
end

section
-- Ingham.Basic.lean
/-!
# Ingham's theorem, hard direction — interfaces

Target: if `ζ(s) ≠ 0` for `Re s > θ` (with `1/2 ≤ θ < 1`), then `ψ(x) = x + O(x^{θ+δ})` for
every `δ > 0`.

Strategy (PrimeNumberTheoremAnd's `MediumPNT`, with the contour moved to a *straight* line):

1. `ψ_ε(X)` = smoothed Chebyshev function (PNT+ `SmoothedChebyshev`), with
   `|ψ(X) - ψ_ε(X)| ≪ ε X log X` (PNT+ `SmoothedChebyshevClose`).
2. `ψ_ε(X) = X·𝓜(1) + I₁ - I₂ + I₃₇ + I₈ + I₉` (PNT+ `SmoothedChebyshevPull1`), shifting the line
   of integration from `Re s = 1 + 1/log X` to `Re s = σ₁ ∈ (θ, 1)`.
3. Bounds: `I₁, I₉ ≪ X log X/(εT)` (PNT+); `I₂, I₈ ≪ X log T/(εT²)` and
   `I₃₇ ≪ X^{σ₁} ε^{-κ}` (this project), using `ζ'/ζ(σ + it) ≪ log |t|` for `σ ≥ σ₁`
   (this project, Borel–Carathéodory) — this is the only place the zero-free hypothesis is used
   quantitatively.
4. Choose `ε = X^{σ₁ - 1}`, `T = X²`.

This file fixes the interfaces (as `Prop`s) so the pieces can be proved independently.
-/

open Set Function Filter Complex Real Asymptotics MeasureTheory


namespace Ingham

/-- No zeros of `ζ` with `Re s > θ`. (Same as `QuasiRH.ZeroFreeRight` in `../Formal`.) -/
def ZeroFreeRight (θ : ℝ) : Prop := ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0

/-- `ψ(x) - x = O(x^θ)`. (Same as `QuasiRH.PsiError` in `../Formal`.) -/
def PsiError (θ : ℝ) : Prop :=
  (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] (fun x : ℝ => x ^ θ)

/-- The standard hypotheses on the smoothing bump `ν` used throughout PNT+'s `MediumPNT`. -/
def SmoothingData (ν : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ν ∧ (∀ x > 0, 0 ≤ ν x) ∧ ν.support ⊆ Icc (1 / 2) 2 ∧
    ∫ x in Ioi 0, ν x / x = 1

/-- **Step A target.** `|ζ'/ζ(σ + it)| ≤ K log |t|` for `σ₁ ≤ σ ≤ 2`, `|t| ≥ 3`. -/
def LogDerivLogBound (σ₁ : ℝ) : Prop :=
  ∃ K > 0, ∀ σ t : ℝ, σ₁ ≤ σ → σ ≤ 2 → 3 ≤ |t| →
    ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ K * Real.log |t|

/-- **Step B target (vertical piece).** -/
def I37BoundProp (ν : ℝ → ℝ) (σ₁ κ : ℝ) : Prop :=
  ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 3 < X → ∀ T : ℝ, 3 < T →
    ‖I₃₇ ν ε T X σ₁‖ ≤ C * X ^ σ₁ * ε ^ (-κ)

/-- **Step B target (lower horizontal piece).** -/
def I2BoundProp (ν : ℝ → ℝ) (σ₁ : ℝ) : Prop :=
  ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 3 < X → ∀ T : ℝ, 3 < T →
    ‖I₂ ν ε T X σ₁‖ ≤ C * X * Real.log T / (ε * T ^ 2)

/-- **Step B target (upper horizontal piece).** -/
def I8BoundProp (ν : ℝ → ℝ) (σ₁ : ℝ) : Prop :=
  ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 3 < X → ∀ T : ℝ, 3 < T →
    ‖I₈ ν ε T X σ₁‖ ≤ C * X * Real.log T / (ε * T ^ 2)

end Ingham
end

section
-- Ingham.LogDerivBound.lean
set_option autoImplicit false

/-!
# `ζ'/ζ(σ + it) ≪ log |t|` to the right of a zero-free half-plane

We prove `Ingham.logDerivLogBound_of_zeroFreeRight`: if `ζ(s) ≠ 0` for `Re s > θ`
(`1/2 ≤ θ`), then for every `σ₁ > θ` there is `K` with
`‖ζ'/ζ(σ + it)‖ ≤ K log |t|` for `σ₁ ≤ σ ≤ 2`, `|t| ≥ 3`.

Proof (Titchmarsh §14.2): centre `s₀ = 2 + it`; on a disc around `s₀` avoiding the half-plane
`Re s ≤ θ`, `ζ` has a holomorphic logarithm `J` with `Re J = log|ζ(s)| - log|ζ(s₀)|`.
A polynomial upper bound for `ζ` and a lower bound for `|ζ(2 + it)|` bound `Re J ≪ log|t|`;
Borel–Carathéodory for the derivative then bounds `J' = ζ'/ζ`.

The general complex-analysis lemmas (Borel–Carathéodory for the derivative, holomorphic
logarithm of a non-vanishing function) are copied, with minor changes, from PNT+'s
`PrimeNumberTheoremAnd/StrongPNT.lean` (which is not imported by `MediumPNT`, hence not built
here); the lower bound for `ζ(2 + it)` is adapted from `ZetaFixedLowerBound` in the same file.
-/

open Complex Metric Set

namespace Ingham

namespace LogDerivBoundAux

/-- Borel–Carathéodory on an open ball (copied from PNT+ `borelCaratheodory'`). -/
theorem borelCaratheodory_ball {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (Rpos : 0 < R) (hyp_r : r < R)
    (analytic : AnalyticOn ℂ f (Metric.ball 0 R))
    (zeroAtZero : f 0 = 0)
    (realPartBounded : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (hyp_z : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ (2 * M * r) / (R - r) := by
  have h_borelCaratheodory : ∀ ε > 0, ‖f z‖ ≤ (2 * (M + ε) * ‖z‖) / (R - ‖z‖) := by
    intro ε εpos;
    apply Complex.borelCaratheodory_zero;
    exacts [by linarith, analytic.differentiableOn,
      fun z hz => by rw [Set.mem_ofPred_eq]; linarith [realPartBounded z hz],
      Rpos, by exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hyp_z) hyp_r),
      zeroAtZero]
  have h_limit : ‖f z‖ ≤ (2 * M * ‖z‖) / (R - ‖z‖) := by
    have h_limit : Filter.Tendsto (fun ε => (2 * (M + ε) * ‖z‖) / (R - ‖z‖))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * M * ‖z‖) / (R - ‖z‖))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by ring_nf))
      exact Continuous.div_const
        ((continuous_const.mul (continuous_const.add continuous_id)).mul continuous_const) _
    refine le_of_tendsto_of_tendsto tendsto_const_nhds h_limit ?_
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h_borelCaratheodory ε hε
  rw [mem_closedBall_iff_norm, sub_zero] at hyp_z
  refine le_trans h_limit ?_;
  gcongr
  exact mul_nonneg (mul_nonneg (zero_le_two) (le_of_lt Mpos)) (le_trans (norm_nonneg z) hyp_z)

/-- Cauchy's formula for the derivative (copied from PNT+ `cauchy_formula_deriv`). -/
lemma cauchy_formula_deriv {r r' R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_lt_r' : r < r') (r'_lt_R : r' < R)
    (hf_on_ball : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hz : z ∈ Metric.closedBall 0 r) :
    deriv f z = (1 / (2 * Real.pi * I)) • ∮ w in C(0, r'), (w - z)⁻¹ ^ 2 • f w := by
  have hz_in_ball : z ∈ Metric.ball 0 r' :=
    Metric.mem_ball.mpr <| (Metric.mem_closedBall.mp hz).trans_lt r_lt_r'
  simp [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball (Metric.closedBall_subset_ball r'_lt_R) hf_on_ball hz_in_ball]

/-- Copied from PNT+ `DerivativeBound`. -/
lemma derivativeBound {M r r' R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (pos_r : 0 < r) (r_lt_r' : r < r') (r'_lt_R : r' < R)
    (analytic_f : AnalyticOn ℂ f (Metric.ball 0 R))
    (f_zero_at_zero : f 0 = 0)
    (re_f_le_M : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (z_in_r : z ∈ Metric.closedBall 0 r) :
    ‖(deriv f) z‖ ≤ 2 * M * (r') ^ 2 / ((R - r') * (r' - r) ^ 2) := by
  rw [cauchy_formula_deriv r_lt_r' r'_lt_R analytic_f.differentiableOn  z_in_r, one_div]
  grw [circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by linarith)
    (C := 2 * M * r' / ((R - r') * (r' - r) ^ 2))]
  · exact le_of_eq (by ring)
  · intro z' hz'
    rw [smul_eq_mul, norm_mul]
    grw[borelCaratheodory_ball Mpos (by grind) r'_lt_R analytic_f f_zero_at_zero  re_f_le_M
      (Metric.sphere_subset_closedBall hz')]
    suffices ‖(z' - z)⁻¹ ^ 2‖ ≤ 1 / (r' - r) ^ 2 by
      grw [this]
      · exact le_of_eq (by field)
      · refine mul_nonneg (mul_nonneg ?_ ?_) (inv_nonneg.mpr ?_) <;> linarith
    have hdist : r' - r ≤ ‖z' - z‖ := by
      simp only [mem_sphere_iff_norm, sub_zero, Metric.mem_closedBall,
        dist_zero_right] at hz' z_in_r
      rw [← hz']
      exact le_trans (by linarith) (norm_sub_norm_le z' z)
    rw [norm_pow, norm_inv, one_div, inv_pow]
    gcongr

/-- Borel–Carathéodory for the derivative (copied from PNT+ `BorelCaratheodoryDeriv`). -/
theorem borelCaratheodoryDeriv {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (rpos : 0 < r) (hyp_r : r < R)
    (analytic_f : AnalyticOn ℂ f (Metric.ball 0 R))
    (zeroAtZero : f 0 = 0)
    (realPartBounded : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (hyp_z : z ∈ Metric.closedBall 0 r) :
    ‖deriv f z‖ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
  have hr' : 2 * M * ((R + r) / 2) ^ 2 / ((R - (R + r) / 2) * ((R + r) / 2 - r) ^ 2) =
      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by field_simp; ring
  calc ‖deriv f z‖
    _ ≤ 4 * M * (R + r) ^ 2 / (R - r) ^ 3 := hr' ▸
      derivativeBound Mpos rpos (by linarith) (by linarith)
        analytic_f zeroAtZero realPartBounded hyp_z
    _ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
      have : 16 * M * R ^ 2 = 4 * M * (2 * R) ^ 2 := by ring_nf
      rw [this]; bound

/-- Holomorphic logarithm of a non-vanishing analytic function on a disc
(copied from PNT+ `LogOfAnalyticFunction`). -/
theorem logOfAnalyticFunction {r R : ℝ} {B : ℂ → ℂ}
    (zero_lt_r : 0 < r) (r_lt_R : r < R)
    (BanalyticOnNhdOfDR : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (Bnonzero : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0) :
    ∃ (J_B : ℂ → ℂ), (AnalyticOnNhd ℂ J_B (Metric.ball 0 R)) ∧
      (J_B 0 = 0) ∧
      (∀ z ∈ Metric.closedBall 0 r, (deriv J_B) z = (deriv B) z / (B z)) ∧
      (∀ z ∈ Metric.ball 0 R, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by
  obtain ⟨J_B, hJB⟩ : ∃ J_B : ℂ → ℂ, (∀ z ∈ Metric.ball 0 R,
      (HasDerivAt J_B (deriv B z / B z) z)) ∧
      J_B 0 = 0 ∧ (∀ z ∈ Metric.ball 0 R, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by
    set f : ℂ → ℂ := fun z => deriv B z / B z;
    have hf : AnalyticOnNhd ℂ f (Metric.ball 0 R) :=
      (BanalyticOnNhdOfDR.deriv.mono Metric.ball_subset_closedBall).div
        (BanalyticOnNhdOfDR.mono Metric.ball_subset_closedBall)
        (fun z hz => Bnonzero z <| Metric.ball_subset_closedBall hz)
    obtain ⟨J, hJ⟩ := DifferentiableOn.isExactOn_ball hf.differentiableOn
    refine ⟨fun z ↦ J z - J 0, fun z hz ↦ (hJ z hz).sub_const _, by simp, ?_⟩
    set H : ℂ → ℂ := fun z => Complex.exp (J z - J 0) / B z
    have hJB_deriv : ∀ z ∈ Metric.ball 0 R, HasDerivAt (fun z ↦ J z - J 0) (f z) z :=
      fun z hz ↦ (hJ z hz).sub_const _
    have hH_deriv : ∀ z ∈ Metric.ball 0 R, HasDerivAt H 0 z := by
      intro z hz
      have := (Complex.hasDerivAt_exp _).comp z (hJB_deriv z hz)
      convert! this.div (BanalyticOnNhdOfDR.differentiableOn.differentiableAt
        (Metric.closedBall_mem_nhds_of_mem hz) |>.hasDerivAt)
        (Bnonzero z <| Metric.ball_subset_closedBall hz) using 1
      ring_nf!; grind
    have hH_const : ∀ z ∈ Metric.ball 0 R, H z = H 0 := by
      intro z hz
      have h_diffOn : DifferentiableOn ℂ H (Metric.ball 0 R) :=
        fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 R) h_diffOn ?_ hz
        (Metric.mem_ball_self (Metric.pos_of_mem_ball hz))
      intro x hx
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,
        ← ContinuousLinearMap.toSpanSingleton_zero]
      exact (hH_deriv x hx).hasFDerivAt.fderiv
    have h_exp_re : ∀ z ∈ Metric.ball 0 R, Real.exp (J z - J 0).re = ‖B z‖ / ‖B 0‖ := by
      intro z hz
      have hc := hH_const z hz
      simp only [H, sub_self, Complex.exp_zero, one_div] at hc
      rw [div_eq_iff (Bnonzero z (Metric.ball_subset_closedBall hz)), mul_comm] at hc
      rw [← Complex.norm_exp, ← norm_div, div_eq_mul_inv]
      exact enorm_eq_iff_norm_eq.mp (congrArg enorm hc)
    intro z hz
    have hBz := Bnonzero z (Metric.ball_subset_closedBall hz)
    have hB0 := Bnonzero 0 (by norm_num; linarith)
    rw [← Real.log_div (norm_ne_zero_iff.mpr hBz) (norm_ne_zero_iff.mpr hB0),
      ← h_exp_re z hz, Real.log_exp]
  refine ⟨J_B, fun z hz => ?_, hJB.2.1, fun z hz => ?_, hJB.2.2⟩
  · exact DifferentiableOn.analyticAt
      (fun w hw ↦ (hJB.1 w hw).differentiableAt.differentiableWithinAt)
      (IsOpen.mem_nhds Metric.isOpen_ball hz)
  · exact (hJB.1 z (Metric.closedBall_subset_ball r_lt_R hz)).deriv


section
variable {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
 {f : α → R} {x : R}

lemma hasProd_nnnorm (hfx : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp only [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ hfx
  exact hfx.nnnorm

theorem multipliable_nnnorm (hf : Multipliable f) : Multipliable (‖f ·‖₊) :=
  let ⟨x, hx⟩ := hf; ⟨‖x‖₊, hasProd_nnnorm hx⟩

lemma multipliable_nnnorm_tprod (hf : Multipliable f) : ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ :=
  (hasProd_nnnorm hf.hasProd).tprod_eq.symm
end

lemma zetaTwoLowerBound (t : ℝ) :
    ‖riemannZeta (2 + I * t)‖₊ ≥ ‖riemannZeta 4 / riemannZeta 2‖₊ := by
  have mp : ∀ {s : ℂ}, 1 < s.re → Multipliable fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro s hs
    exact ⟨riemannZeta s, riemannZeta_eulerProduct_hasProd hs⟩
  have h₁ : 1 < (2 : ℂ).re := by norm_num
  have h₂ : 1 < (4 : ℂ).re := by norm_num
  have h₃ : 1 < (2 + I * (t : ℂ)).re := by norm_num
  rw [nnnorm_div, ge_iff_le,
    div_le_iff₀ (nnnorm_pos.mpr (riemannZeta_ne_zero_of_one_le_re (by norm_num))),
    ← riemannZeta_eulerProduct_tprod h₁, ← riemannZeta_eulerProduct_tprod h₂,
    ← riemannZeta_eulerProduct_tprod h₃, multipliable_nnnorm_tprod (mp h₁),
    multipliable_nnnorm_tprod (mp h₂),
    multipliable_nnnorm_tprod (mp h₃),
    ← (multipliable_nnnorm (mp h₃)).tprod_mul (multipliable_nnnorm (mp h₁))]
  refine (multipliable_nnnorm (mp h₂)).tprod_le_tprod (fun p ↦ ?_)
    ((multipliable_nnnorm (mp h₃)).mul (multipliable_nnnorm (mp h₁)))
  simp only [nnnorm_inv, ← mul_inv]
  have hfact : ‖1 - (p : ℂ) ^ (-4 : ℂ)‖₊ =
      ‖1 + (p : ℂ) ^ (-2 : ℂ)‖₊ * ‖1 - (p : ℂ) ^ (-(2 : ℂ))‖₊ := by
    rw [← nnnorm_mul]; congr 1
    have : (p : ℂ) ^ (-4 : ℂ) = ((p : ℂ) ^ (-2 : ℂ)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    rw [this]; ring
  have hne : ∀ {s : ℂ}, 1 < s.re → (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
    fun hs ↦ Complex.one_sub_prime_cpow_ne_zero p.2 hs
  rw [inv_le_inv₀, hfact]
  · apply _root_.mul_le_mul_left
    rw [← norm_toNNReal, ← norm_toNNReal]
    apply Real.toNNReal_le_toNNReal
    calc ‖1 - (p : ℂ) ^ (-(2 + I * ↑t))‖
        ≤ 1 + ‖(p : ℂ) ^ (-(2 + I * ↑t))‖ := by
          rw [← Complex.norm_of_nonneg zero_le_one]; exact norm_sub_le _ _
      _ = ‖1 + (p : ℂ) ^ (-2 : ℂ)‖ := by
          have : 0 ≤ 1 + (p : ℝ) ^ (-(2 : ℝ)) :=
            by linarith [Real.rpow_nonneg (Nat.cast_nonneg' (p : ℕ)) (-2)]
          rw [Complex.norm_natCast_cpow_of_pos (Nat.Prime.pos p.2)]
          have e1 : (-(2 + I * (t : ℂ))).re = -(2 : ℝ) := by simp
          have e2 : ((p : ℕ) : ℂ) ^ (-2 : ℂ) = (((p : ℕ) : ℝ) ^ (-(2 : ℝ)) : ℝ) := by
            rw [Complex.ofReal_cpow (Nat.cast_nonneg' _)]; push_cast; rfl
          rw [e1, e2, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg this]
  · exact norm_pos_iff.mpr (hne h₂)
  · exact mul_pos (norm_pos_iff.mpr (hne h₃)) (norm_pos_iff.mpr (hne h₁))

lemma zeta_norm_le {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 4) (hi : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 11 + 2 * |s.im| := by
  have hs1 : s ≠ 1 := by
    rintro rfl; simp at hi; norm_num at hi
  have hs0 : s ≠ 0 := by
    rintro rfl; simp at hi; norm_num at hi
  have hσ : 0 < s.re := by linarith
  have hint := ZetaBnd_aux1b 1 le_rfl (t := s.im) hσ
  rw [re_add_im s, Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs1, riemannZeta0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, Nat.cast_zero,
    one_cpow, zero_cpow hs0, div_zero, zero_add, div_one] at hint ⊢
  set I1 := ∫ (x : ℝ) in Ioi 1, (↑⌊x⌋ + 1 / 2 - ↑x) / (x : ℂ) ^ (s + 1) with hI1
  have him : |s.im| ≤ ‖1 - s‖ := by
    have := abs_im_le_norm (1 - s); simpa using this
  have hA : ‖(-1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one, div_le_one (by linarith)]; linarith
  have hB : ‖(-1 : ℂ) / 2‖ = 1 / 2 := by simp
  have hs : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hσ]
  have hC : ‖s * I1‖ ≤ 8 + 2 * |s.im| := by
    rw [norm_mul]
    calc ‖s‖ * ‖I1‖ ≤ (s.re + |s.im|) * (1 / s.re) :=
          mul_le_mul hs hint (norm_nonneg _) (by positivity)
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (1 / 2) := by gcongr
      _ ≤ 8 + 2 * |s.im| := by linarith [abs_nonneg s.im]
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) / (1 - s)‖ + ‖(-1 : ℂ) / 2‖ + ‖s * I1‖ := norm_add₄_le
    _ ≤ 11 + 2 * |s.im| := by rw [norm_one, hB]; linarith


/-- The main estimate for a fixed ordinate `t`. -/
lemma logDeriv_bound_fixed {θ σ₁ : ℝ} (hθ : 1 / 2 ≤ θ) (hθσ : θ < σ₁) (hσ₁ : σ₁ ≤ 2)
    (hz : ZeroFreeRight θ) {σ t : ℝ} (hσ1 : σ₁ ≤ σ) (hσ2 : σ ≤ 2) (ht : 3 ≤ |t|) :
    ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      512 * (Real.log 7 + Real.log |t| - Real.log ‖riemannZeta 4 / riemannZeta 2‖ + 1) /
        ((σ₁ - θ) / 3) ^ 3 := by
  set δ := (σ₁ - θ) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hδle : δ ≤ 1 / 2 := by rw [hδ]; linarith
  set R₀ := 2 - θ - δ with hR₀
  set R := 2 - σ₁ + δ with hR
  set r := 2 - σ₁ + δ / 2 with hr
  set c := ‖riemannZeta 4 / riemannZeta 2‖ with hc
  set M := Real.log 7 + Real.log |t| - Real.log c + 1 with hM
  set s₀ : ℂ := 2 + t * I with hs₀
  set B : ℂ → ℂ := fun w => riemannZeta (s₀ + w) with hB
  have hr_pos : 0 < r := by rw [hr]; linarith
  have hr_lt_R : r < R := by rw [hr, hR]; linarith
  have hR_lt_R₀ : R < R₀ := by rw [hR, hR₀, hδ]; linarith
  have hr_lt_R₀ : r < R₀ := hr_lt_R.trans hR_lt_R₀
  have hR₀_le : R₀ ≤ 3 / 2 := by rw [hR₀]; linarith
  -- geometry of the disc
  have hre : ∀ w : ℂ, ‖w‖ ≤ R₀ → θ + δ ≤ (s₀ + w).re ∧ (s₀ + w).re ≤ 4 := by
    intro w hw
    have h1 := abs_re_le_norm w
    have h2 := abs_le.mp (h1.trans hw)
    have : (s₀ + w).re = 2 + w.re := by simp [hs₀]
    rw [this]; constructor <;> linarith
  have him : ∀ w : ℂ, ‖w‖ ≤ R₀ →
      |t| - 3 / 2 ≤ |(s₀ + w).im| ∧ |(s₀ + w).im| ≤ |t| + 3 / 2 := by
    intro w hw
    have h1 := (abs_im_le_norm w).trans hw
    have : (s₀ + w).im = t + w.im := by simp [hs₀]
    rw [this]
    constructor
    · have := abs_sub_abs_le_abs_sub t (-w.im)
      rw [sub_neg_eq_add, abs_neg] at this; linarith
    · have := abs_add_le t w.im; linarith
  have hne1 : ∀ w : ℂ, ‖w‖ ≤ R₀ → s₀ + w ≠ 1 := by
    intro w hw h
    have := (him w hw).1
    rw [h] at this; simp at this; linarith
  have hBan : AnalyticOnNhd ℂ B (closedBall 0 R₀) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    exact (analyticAt_riemannZeta (hne1 w hw)).comp (analyticAt_const.add analyticAt_id)
  have hBne : ∀ w ∈ closedBall (0 : ℂ) R₀, B w ≠ 0 := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    exact hz _ (by linarith [(hre w hw).1])
  obtain ⟨J, hJan, hJ0, hJd, hJre⟩ := logOfAnalyticFunction hr_pos hr_lt_R₀ hBan hBne
  -- upper bound for `B`
  have hBup : ∀ w : ℂ, ‖w‖ ≤ R₀ → ‖B w‖ ≤ 7 * |t| := by
    intro w hw
    have h := zeta_norm_le (s := s₀ + w) (by linarith [(hre w hw).1]) (hre w hw).2
      (by linarith [(him w hw).1])
    have := (him w hw).2
    show ‖riemannZeta (s₀ + w)‖ ≤ 7 * |t|
    linarith
  -- lower bound at the centre
  have hc_pos : 0 < c := by
    rw [hc, norm_div]
    exact div_pos (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))
      (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))
  have hB0 : c ≤ ‖B 0‖ := by
    have h := zetaTwoLowerBound t
    have e : B 0 = riemannZeta (2 + I * t) := by
      simp only [hB, hs₀, add_zero]; congr 1; ring
    rw [e, hc]
    exact_mod_cast h
  have hB0pos : 0 < ‖B 0‖ := hc_pos.trans_le hB0
  have ht0 : 0 < |t| := by linarith
  have hlogB0 : Real.log c ≤ Real.log ‖B 0‖ := Real.log_le_log hc_pos hB0
  have hlogup : ∀ w : ℂ, ‖w‖ ≤ R₀ → Real.log ‖B w‖ ≤ Real.log 7 + Real.log |t| := by
    intro w hw
    rw [← Real.log_mul (by norm_num) ht0.ne']
    exact Real.log_le_log (norm_pos_iff.mpr (hBne w (by simpa using hw))) (hBup w hw)
  have hMpos : 0 < M := by
    have := hlogup 0 (by simp; linarith)
    rw [hM]; linarith
  have hreJ : ∀ z ∈ ball (0 : ℂ) R, (J z).re ≤ M := by
    intro z hz'
    have hzR : ‖z‖ < R := by simpa using hz'
    rw [← hJre z (by simpa using hzR.trans hR_lt_R₀)]
    have := hlogup z (by linarith)
    rw [hM]; linarith
  have hzmem : ((σ : ℂ) - 2) ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]
    have : ((σ : ℂ) - 2) = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    rw [hr]; linarith
  have key := borelCaratheodoryDeriv hMpos hr_pos hr_lt_R
    ((hJan.mono (ball_subset_ball hR_lt_R₀.le)).analyticOn) hJ0 hreJ hzmem
  rw [hJd _ hzmem] at key
  have hder : deriv B ((σ : ℂ) - 2) = deriv riemannZeta (σ + t * I) := by
    rw [hB, deriv_comp_const_add]; congr 1; rw [hs₀]; ring
  have hval : B ((σ : ℂ) - 2) = riemannZeta (σ + t * I) := by
    simp only [hB, hs₀]; congr 1; ring
  rw [hder, hval] at key
  have hRr : R - r = δ / 2 := by rw [hR, hr]; ring
  have hR_nonneg : 0 ≤ R := by linarith
  have hR_le : R ≤ 2 := by rw [hR]; linarith
  calc _ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := key
    _ = 128 * M * R ^ 2 / δ ^ 3 := by rw [hRr]; field_simp; ring
    _ ≤ 128 * M * 2 ^ 2 / δ ^ 3 := by gcongr
    _ = 512 * M / δ ^ 3 := by ring

end LogDerivBoundAux

open LogDerivBoundAux in
/-- **`ζ'/ζ ≪ log |t|` to the right of a zero-free half-plane.** -/
theorem logDerivLogBound_of_zeroFreeRight {θ σ₁ : ℝ} (hθ : 1 / 2 ≤ θ) (hθσ : θ < σ₁)
    (hz : ZeroFreeRight θ) : LogDerivLogBound σ₁ := by
  by_cases hσ₁ : σ₁ ≤ 2
  · set δ := (σ₁ - θ) / 3 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    set c := ‖riemannZeta 4 / riemannZeta 2‖ with hc
    set L := Real.log 7 + |Real.log c| + 2 with hL
    have hlog7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
    have hLpos : 0 < L := by rw [hL]; positivity
    refine ⟨512 * L / δ ^ 3, by positivity, ?_⟩
    intro σ t h1 h2 ht
    have hlog : 1 ≤ Real.log |t| := (logt_gt_one ht).le
    have habs := neg_abs_le (Real.log c)
    calc _ ≤ 512 * (Real.log 7 + Real.log |t| - Real.log c + 1) / δ ^ 3 :=
          logDeriv_bound_fixed hθ hθσ hσ₁ hz h1 h2 ht
      _ ≤ 512 * (L * Real.log |t|) / δ ^ 3 := by
          gcongr
          rw [hL]
          nlinarith [abs_nonneg (Real.log c)]
      _ = 512 * L / δ ^ 3 * Real.log |t| := by ring
  · refine ⟨1, one_pos, ?_⟩
    intro σ t h1 h2 _
    exact absurd (h1.trans h2) hσ₁

end Ingham
end

section
-- Ingham.ContourBounds.lean
set_option autoImplicit false

/-!
# Bounds for the contour pieces `I₂`, `I₈`, `I₃₇`
-/

open Set Function Filter Complex Real MeasureTheory

namespace Ingham

/-- For `x ∈ [1/2, 2]` and `-1 ≤ a ≤ 1`, `x ^ a ≤ 2`. -/
lemma rpow_le_two_of_mem_Icc {x a : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (ha1 : -1 ≤ a)
    (ha2 : a ≤ 1) : x ^ a ≤ 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  have xpos : 0 < x := by linarith
  rcases le_or_gt 1 x with h | h
  · calc x ^ a ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ha2
      _ = x := Real.rpow_one x
      _ ≤ 2 := hx2
  · calc x ^ a ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge xpos h.le ha1
      _ = x⁻¹ := Real.rpow_neg_one x
      _ ≤ 2 := by
        rw [inv_le_comm₀ xpos (by norm_num)]; linarith

/-- The Mellin transform of `ν` is bounded on the strip `0 ≤ Re w ≤ 2`. -/
lemma mellin_nu_bounded {ν : ℝ → ℝ} (hν : SmoothingData ν) :
    ∃ B > 0, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → ‖mellin (fun x ↦ (ν x : ℂ)) w‖ ≤ B := by
  obtain ⟨diff, -, supp, -⟩ := hν
  have cont : Continuous ν := diff.continuous
  have hcs : HasCompactSupport ν :=
    HasCompactSupport.intro isCompact_Icc (fun x hx ↦ by
      by_contra h
      exact hx (supp h))
  have int : Integrable (fun x ↦ |ν x|) (volume.restrict (Ioi 0)) :=
    (cont.integrable_of_hasCompactSupport hcs).abs.restrict
  set J : ℝ := ∫ x in Ioi 0, |ν x| with hJ
  have Jnn : 0 ≤ J := integral_nonneg (fun _ ↦ abs_nonneg _)
  refine ⟨2 * J + 1, by linarith, ?_⟩
  intro w hw1 hw2
  have key : ‖mellin (fun x ↦ (ν x : ℂ)) w‖ ≤ ∫ x in Ioi 0, 2 * |ν x| := by
    unfold mellin
    refine norm_integral_le_of_norm_le (int.const_mul 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs]
    by_cases hνx : ν x = 0
    · simp [hνx]
    · have hxI : x ∈ Icc (1 / 2 : ℝ) 2 := supp hνx
      have : x ^ (w - 1).re ≤ 2 := by
        apply rpow_le_two_of_mem_Icc hxI <;> simp <;> linarith
      nlinarith [abs_nonneg (ν x)]
  calc _ ≤ ∫ x in Ioi 0, 2 * |ν x| := key
    _ = 2 * J := integral_const_mul _ _
    _ ≤ _ := by linarith

/-- `min a b ≤ a ^ (1 - κ) * b ^ κ` for `a, b ≥ 0`, `0 ≤ κ ≤ 1`. -/
lemma le_rpow_mul_rpow_of_le_of_le {m a b κ : ℝ} (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : m ≤ a ^ (1 - κ) * b ^ κ := by
  calc m = m ^ (1 - κ) * m ^ κ := by
        rw [← Real.rpow_add' hm (by norm_num), sub_add_cancel, Real.rpow_one]
    _ ≤ a ^ (1 - κ) * b ^ κ := by
        gcongr
        exact Real.rpow_nonneg (hm.trans ha) _

/-- Interpolated Mellin bound: `‖𝓜(Smooth1 ν ε) s‖ ≤ M ε^{-κ} ‖s‖^{-1-κ}`. -/
lemma mellin_smooth1_interp {ν : ℝ → ℝ} (hν : SmoothingData ν) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    ∃ M > 0, ∀ s : ℂ, 0 < s.re → s.re ≤ 2 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ M * ε ^ (-κ) * ‖s‖ ^ (-1 - κ) := by
  obtain ⟨B, Bpos, hB⟩ := mellin_nu_bounded hν
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi hν.1 hν.2.2.1
  refine ⟨B ^ (1 - κ) * C ^ κ, by positivity, ?_⟩
  intro s hs1 hs2 ε εpos εlt
  have sne : s ≠ 0 := fun h ↦ by simp [h] at hs1
  have snorm : 0 < ‖s‖ := norm_pos_iff.mpr sne
  rw [MellinOfSmooth1a hν.1 hν.2.2.1 εpos hs1]
  have hre : (↑ε * s).re = ε * s.re := by simp
  have h1 : ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ ≤ B :=
    hB _ (by rw [hre]; positivity) (by rw [hre]; nlinarith)
  have h2 : ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ ≤ C * (ε * ‖s‖)⁻¹ := by
    have := hC (ε * s.re) (by positivity) (ε * s) (by rw [hre]) (by rw [hre]; nlinarith)
    simpa [abs_of_pos εpos] using this
  have h3 := le_rpow_mul_rpow_of_le_of_le (norm_nonneg _) h1 h2 hκ.le hκ1.le
  rw [norm_mul, norm_inv]
  calc ‖s‖⁻¹ * ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖
      ≤ ‖s‖⁻¹ * (B ^ (1 - κ) * (C * (ε * ‖s‖)⁻¹) ^ κ) := by gcongr
    _ = B ^ (1 - κ) * C ^ κ * ε ^ (-κ) * ‖s‖ ^ (-1 - κ) := by
      rw [Real.mul_rpow Cpos.le (by positivity), Real.inv_rpow (by positivity),
        Real.mul_rpow εpos.le snorm.le, Real.rpow_neg εpos.le,
        show (-1 - κ) = -1 + -κ by ring, Real.rpow_add snorm, Real.rpow_neg snorm.le,
        Real.rpow_neg snorm.le, Real.rpow_one]
      field_simp


/-! ### Horizontal pieces -/

lemma rpow_one_add_inv_log {X : ℝ} (hX : 1 < X) :
    X ^ (1 + (Real.log X)⁻¹) = X * Real.exp 1 := by
  have Xpos : 0 < X := by linarith
  have hl : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  rw [Real.rpow_add Xpos, Real.rpow_one, Real.rpow_def_of_pos Xpos, mul_inv_cancel₀ hl]

lemma norm_cpow_le_of_re_le {X : ℝ} (hX : 1 < X) {s : ℂ} (hs : s.re ≤ 1 + (Real.log X)⁻¹) :
    ‖(X : ℂ) ^ s‖ ≤ X * Real.exp 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith), ← rpow_one_add_inv_log hX]
  exact Real.rpow_le_rpow_of_exponent_le hX.le hs

/-- Norm of the integrand splits as a product. -/
lemma norm_integrand_eq (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) :
    ‖SmoothedChebyshevIntegrand ν ε X s‖ =
      ‖deriv riemannZeta s / riemannZeta s‖ *
        ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * ‖(X : ℂ) ^ s‖ := by
  simp only [SmoothedChebyshevIntegrand, norm_mul, neg_div, norm_neg]

/-- Pointwise bound on the horizontal segment at height `-T`. -/
lemma i2_pointwise {ν : ℝ → ℝ} (hν : SmoothingData ν) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (hA : LogDerivLogBound σ₁) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 3 < X → ∀ T : ℝ, 3 < T →
      ∀ σ ∈ Icc σ₁ (1 + (Real.log X)⁻¹),
        ‖SmoothedChebyshevIntegrand ν ε X (σ - T * I)‖ ≤ C * X * Real.log T / (ε * T ^ 2) := by
  obtain ⟨K, Kpos, hK⟩ := hA
  obtain ⟨C₁, C₁pos, hC₁⟩ := MellinOfSmooth1b hν.1 hν.2.2.1
  refine ⟨K * C₁ * Real.exp 1, by positivity, ?_⟩
  intro ε εpos εlt X hX T hT σ hσ
  have Tpos : 0 < T := by linarith
  have hσ2 : σ ≤ 2 := hσ.2.trans (one_add_inv_log hX.le).le
  have eq1 : (σ : ℂ) - T * I = (σ : ℂ) + ((-T : ℝ) : ℂ) * I := by push_cast; ring
  have hre : ((σ : ℂ) - T * I).re = σ := by simp
  have hnorm : T ≤ ‖(σ : ℂ) - T * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) - T * I)
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_sub, abs_neg] at this
    rwa [abs_of_pos Tpos] at this
  have b1 : ‖deriv riemannZeta ((σ : ℂ) - T * I) / riemannZeta ((σ : ℂ) - T * I)‖ ≤
      K * Real.log T := by
    rw [eq1]
    have := hK σ (-T) hσ.1 hσ2 (by rw [abs_neg, abs_of_pos Tpos]; exact hT.le)
    rwa [abs_neg, abs_of_pos Tpos] at this
  have b2 : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) ((σ : ℂ) - T * I)‖ ≤ C₁ * (ε * T ^ 2)⁻¹ := by
    refine (hC₁ σ₁ hσ₁ _ (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ2) ε εpos εlt).trans ?_
    gcongr
  have b3 : ‖(X : ℂ) ^ ((σ : ℂ) - T * I)‖ ≤ X * Real.exp 1 :=
    norm_cpow_le_of_re_le (by linarith) (by rw [hre]; exact hσ.2)
  have logTpos : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [norm_integrand_eq]
  calc _ ≤ (K * Real.log T) * (C₁ * (ε * T ^ 2)⁻¹) * (X * Real.exp 1) := by
        gcongr
    _ = _ := by field_simp

theorem i2Bound {ν : ℝ → ℝ} {θ σ₁ : ℝ} (hν : SmoothingData ν)
    (hθσ : θ < σ₁) (_hσ₁ : σ₁ < 1) (hθ : 0 < θ) (_hz : ZeroFreeRight θ)
    (hA : LogDerivLogBound σ₁) : I2BoundProp ν σ₁ := by
  obtain ⟨C, Cpos, hC⟩ := i2_pointwise hν (hθ.trans hθσ) hA
  refine ⟨‖1 / (2 * π * I)‖ * (2 * C), by
    have : ‖1 / (2 * π * I)‖ ≠ 0 := by simp [pi_ne_zero]
    positivity, ?_⟩
  intro ε εpos εlt X hX T hT
  have Tpos : 0 < T := by linarith
  have hlogX : 0 < (Real.log X)⁻¹ := inv_pos.mpr (Real.log_pos (by linarith))
  have hle : σ₁ ≤ 1 + (Real.log X)⁻¹ := by linarith
  have hint : ‖∫ σ in σ₁..(1 + (Real.log X)⁻¹),
      SmoothedChebyshevIntegrand ν ε X (σ - T * I)‖ ≤
      C * X * Real.log T / (ε * T ^ 2) * 2 := by
    calc _ ≤ C * X * Real.log T / (ε * T ^ 2) * |1 + (Real.log X)⁻¹ - σ₁| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro σ hσ
          rw [uIoc_of_le hle] at hσ
          exact hC ε εpos εlt X hX T hT σ ⟨hσ.1.le, hσ.2⟩
      _ ≤ C * X * Real.log T / (ε * T ^ 2) * 2 := by
          have : 0 ≤ C * X * Real.log T / (ε * T ^ 2) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ T by linarith)
            have : 0 < X := by linarith
            positivity
          gcongr
          rw [abs_of_nonneg (by linarith)]
          linarith [one_add_inv_log hX.le, hθ.trans hθσ]
  unfold I₂
  rw [norm_mul]
  calc _ ≤ ‖1 / (2 * π * I)‖ * (C * X * Real.log T / (ε * T ^ 2) * 2) := by gcongr
    _ = _ := by ring

theorem i8Bound {ν : ℝ → ℝ} {θ σ₁ : ℝ} (hν : SmoothingData ν)
    (hθσ : θ < σ₁) (hσ₁ : σ₁ < 1) (hθ : 0 < θ) (hz : ZeroFreeRight θ)
    (hA : LogDerivLogBound σ₁) : I8BoundProp ν σ₁ := by
  obtain ⟨C, Cpos, hC⟩ := i2Bound hν hθσ hσ₁ hθ hz hA
  refine ⟨C, Cpos, ?_⟩
  intro ε εpos εlt X hX T hT
  rw [I8I2 hX, norm_neg, Complex.norm_conj]
  exact hC ε εpos εlt X hX T hT


/-! ### The vertical piece -/

lemma continuous_logDeriv_line {θ σ₁ : ℝ} (hθσ : θ < σ₁) (hσ₁ : σ₁ < 1)
    (hz : ZeroFreeRight θ) :
    Continuous (fun t : ℝ ↦ deriv riemannZeta ((σ₁ : ℂ) + t * I) /
      riemannZeta ((σ₁ : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hl : Continuous (fun t : ℝ ↦ (σ₁ : ℂ) + t * I) := by fun_prop
  have hre : ((σ₁ : ℂ) + t * I).re = σ₁ := by simp
  have hne : (σ₁ : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, one_re] at this
    linarith
  have hz' : riemannZeta ((σ₁ : ℂ) + t * I) ≠ 0 := hz _ (by rw [hre]; exact hθσ)
  refine ContinuousAt.div (f := fun t : ℝ ↦ deriv riemannZeta ((σ₁ : ℂ) + t * I))
    (g := fun t : ℝ ↦ riemannZeta ((σ₁ : ℂ) + t * I)) ?_ ?_ hz'
  · exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ₁ : ℂ) + t * I)
      (differentiableAt_deriv_riemannZeta hne).continuousAt hl.continuousAt
  · exact ContinuousAt.comp (f := fun t : ℝ ↦ (σ₁ : ℂ) + t * I)
      (differentiableAt_riemannZeta hne).continuousAt hl.continuousAt

lemma logDeriv_line_bound {θ σ₁ κ : ℝ} (hθσ : θ < σ₁) (hσ₁ : σ₁ < 1)
    (hz : ZeroFreeRight θ) (hA : LogDerivLogBound σ₁) (hκ : 0 < κ) :
    ∃ D > 0, ∀ t : ℝ, ‖deriv riemannZeta ((σ₁ : ℂ) + t * I) /
      riemannZeta ((σ₁ : ℂ) + t * I)‖ ≤ D * (1 + |t|) ^ (κ / 2) := by
  obtain ⟨K, Kpos, hK⟩ := hA
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (continuous_logDeriv_line hθσ hσ₁ hz).continuousOn
  refine ⟨max B 1 + K * (2 / κ), by positivity, ?_⟩
  intro t
  have h1 : 1 ≤ (1 + |t|) ^ (κ / 2) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have hpow : 0 ≤ (1 + |t|) ^ (κ / 2) := by positivity
  rcases le_or_gt |t| 3 with ht | ht
  · have := hB t (by rw [mem_Icc]; constructor <;> linarith [abs_le.mp ht])
    calc _ ≤ B := this
      _ ≤ max B 1 := le_max_left _ _
      _ ≤ max B 1 * (1 + |t|) ^ (κ / 2) := le_mul_of_one_le_right (by positivity) h1
      _ ≤ _ := by
        rw [add_mul]
        have : 0 ≤ K * (2 / κ) * (1 + |t|) ^ (κ / 2) := by positivity
        linarith
  · have hlog : Real.log |t| ≤ (2 / κ) * (1 + |t|) ^ (κ / 2) := by
      have := Real.log_le_rpow_div (abs_nonneg t) (show 0 < κ / 2 by positivity)
      calc Real.log |t| ≤ |t| ^ (κ / 2) / (κ / 2) := this
        _ = (2 / κ) * |t| ^ (κ / 2) := by field_simp
        _ ≤ (2 / κ) * (1 + |t|) ^ (κ / 2) := by
          gcongr
          linarith
    calc _ ≤ K * Real.log |t| := hK σ₁ t le_rfl (by linarith) ht.le
      _ ≤ K * ((2 / κ) * (1 + |t|) ^ (κ / 2)) := by gcongr
      _ ≤ _ := by
        rw [add_mul]
        have : 0 ≤ max B 1 * (1 + |t|) ^ (κ / 2) := by positivity
        linarith

lemma norm_line_ge {σ₁ : ℝ} (hσ₀ : 0 < σ₁) (hσ₁ : σ₁ < 1) (t : ℝ) :
    σ₁ / 2 * (1 + |t|) ≤ ‖(σ₁ : ℂ) + t * I‖ := by
  have h1 := Complex.abs_re_le_norm ((σ₁ : ℂ) + t * I)
  have h2 := Complex.abs_im_le_norm ((σ₁ : ℂ) + t * I)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h1 h2
  rw [abs_of_pos hσ₀] at h1
  nlinarith [abs_nonneg t]


/-- Pointwise bound on the vertical line `Re s = σ₁`. -/
lemma i37_pointwise {ν : ℝ → ℝ} {θ σ₁ κ : ℝ} (hν : SmoothingData ν)
    (hθσ : θ < σ₁) (hσ₁ : σ₁ < 1) (hθ : 0 < θ) (hz : ZeroFreeRight θ)
    (hA : LogDerivLogBound σ₁) (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ Q > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ t : ℝ,
      ‖SmoothedChebyshevIntegrand ν ε X ((σ₁ : ℂ) + t * I)‖ ≤
        Q * X ^ σ₁ * ε ^ (-κ) * (1 + ‖t‖) ^ (-(1 + κ / 2)) := by
  have hσ₀ : 0 < σ₁ := hθ.trans hθσ
  obtain ⟨D, Dpos, hD⟩ := logDeriv_line_bound hθσ hσ₁ hz hA hκ
  obtain ⟨M, Mpos, hM⟩ := mellin_smooth1_interp hν hκ hκ1
  refine ⟨D * M * (σ₁ / 2) ^ (-1 - κ), by positivity, ?_⟩
  intro ε εpos εlt X Xpos t
  have hre : ((σ₁ : ℂ) + t * I).re = σ₁ := by simp
  have u0 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have b1 := hD t
  have b2 := hM ((σ₁ : ℂ) + t * I) (by rw [hre]; exact hσ₀) (by rw [hre]; linarith) ε εpos εlt
  have b2' : ‖(σ₁ : ℂ) + t * I‖ ^ (-1 - κ) ≤ (σ₁ / 2) ^ (-1 - κ) * (1 + |t|) ^ (-1 - κ) := by
    rw [← Real.mul_rpow (by positivity) u0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_line_ge hσ₀ hσ₁ t) (by linarith)
  have b3 : ‖(X : ℂ) ^ ((σ₁ : ℂ) + t * I)‖ = X ^ σ₁ := by
    rw [norm_cpow_eq_rpow_re_of_pos Xpos, hre]
  have hexp : (1 + |t|) ^ (κ / 2) * (1 + |t|) ^ (-1 - κ) = (1 + |t|) ^ (-(1 + κ / 2)) := by
    rw [← Real.rpow_add u0]; congr 1; ring
  rw [norm_integrand_eq, b3, Real.norm_eq_abs]
  calc _ ≤ (D * (1 + |t|) ^ (κ / 2)) *
        (M * ε ^ (-κ) * ((σ₁ / 2) ^ (-1 - κ) * (1 + |t|) ^ (-1 - κ))) * X ^ σ₁ := by
        gcongr
        exact b2.trans (by gcongr)
    _ = D * M * (σ₁ / 2) ^ (-1 - κ) * X ^ σ₁ * ε ^ (-κ) *
        ((1 + |t|) ^ (κ / 2) * (1 + |t|) ^ (-1 - κ)) := by ring
    _ = _ := by rw [hexp]

theorem i37Bound {ν : ℝ → ℝ} {θ σ₁ κ : ℝ} (hν : SmoothingData ν)
    (hθσ : θ < σ₁) (hσ₁ : σ₁ < 1) (hθ : 0 < θ) (hz : ZeroFreeRight θ)
    (hA : LogDerivLogBound σ₁) (hκ : 0 < κ) (hκ1 : κ < 1) : I37BoundProp ν σ₁ κ := by
  obtain ⟨Q, Qpos, hQ⟩ := i37_pointwise hν hθσ hσ₁ hθ hz hA hκ hκ1
  set g : ℝ → ℝ := fun t ↦ (1 + ‖t‖) ^ (-(1 + κ / 2)) with hg
  have gint : Integrable g := integrable_one_add_norm (by simp; linarith)
  have gnn : ∀ t, 0 ≤ g t := fun t ↦ by positivity
  set G : ℝ := ∫ t, g t with hG
  have Gnn : 0 ≤ G := integral_nonneg gnn
  refine ⟨‖1 / (2 * π * I)‖ * (Q * (G + 1)), by
    have : ‖1 / (2 * π * I)‖ ≠ 0 := by simp [pi_ne_zero]
    positivity, ?_⟩
  intro ε εpos εlt X hX T hT
  have Xpos : 0 < X := by linarith
  have hTle : -T ≤ T := by linarith
  have hint : ‖∫ t in (-T)..T, SmoothedChebyshevIntegrand ν ε X ((σ₁ : ℂ) + t * I)‖ ≤
      Q * X ^ σ₁ * ε ^ (-κ) * G := by
    rw [intervalIntegral.integral_of_le hTle]
    have hc : 0 ≤ Q * X ^ σ₁ * ε ^ (-κ) := by positivity
    calc _ ≤ ∫ t in Ioc (-T) T, Q * X ^ σ₁ * ε ^ (-κ) * g t := by
          refine norm_integral_le_of_norm_le ((gint.const_mul _).restrict) ?_
          exact Eventually.of_forall (fun t ↦ hQ ε εpos εlt X Xpos t)
      _ ≤ ∫ t, Q * X ^ σ₁ * ε ^ (-κ) * g t :=
          setIntegral_le_integral (gint.const_mul _)
            (Eventually.of_forall (fun t ↦ mul_nonneg hc (gnn t)))
      _ = _ := integral_const_mul _ _
  unfold I₃₇
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hXσ : 0 ≤ X ^ σ₁ := by positivity
  have hεκ : 0 ≤ ε ^ (-κ) := by positivity
  calc _ ≤ ‖1 / (2 * π * I)‖ * (Q * X ^ σ₁ * ε ^ (-κ) * G) := by gcongr
    _ ≤ ‖1 / (2 * π * I)‖ * (Q * X ^ σ₁ * ε ^ (-κ) * (G + 1)) := by gcongr; linarith
    _ = _ := by ring

end Ingham
end

section
-- Ingham.Assembly.lean
set_option autoImplicit false

/-!
# Ingham's theorem: assembly of the contour-shift bounds

Assuming the bounds on the contour pieces `I₂`, `I₃₇`, `I₈` (as `Prop`s from `Ingham.Basic`),
we deduce `ψ(x) = x + O(x^{θ+δ})` following PNT+'s `GenStrengthPNT`, with the choices
`σ₁ = θ + δ/2`, `κ = δ/4`, `ε = X^{σ₁-1}`, `T = X`.
-/

open Set Function Filter Complex Real Asymptotics MeasureTheory

namespace Ingham

/-- `ζ'/ζ` is holomorphic on the rectangle (minus `1`) when there are no zeros to the right of
`θ < σ₁`. -/
lemma holo_logDeriv_of_zeroFree {θ σ₁ T : ℝ} (hz : ZeroFreeRight θ) (h : θ < σ₁) :
    HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}) := by
  intro s hs
  have hs1 : s ≠ 1 := hs.2
  have hre : σ₁ ≤ s.re := (mem_reProdIm.mp hs.1).1.1
  apply DifferentiableAt.differentiableWithinAt
  exact (differentiableAt_deriv_riemannZeta hs1).div (differentiableAt_riemannZeta hs1)
    (hz s (by linarith))

/-- The trivial case: exponent at least `1` (Chebyshev's bound). -/
lemma psiError_of_one_le {α : ℝ} (hα : 1 ≤ α) : PsiError α := by
  refine IsBigO.of_bound (Real.log 4 + 5) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 := Chebyshev.psi_le_const_mul_self (x := x) (by linarith)
  have h2 := Chebyshev.psi_nonneg x
  have h3 : x ≤ x ^ α := by
    calc x = x ^ (1 : ℝ) := (rpow_one x).symm
    _ ≤ x ^ α := rpow_le_rpow_of_exponent_le hx hα
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  constructor <;> nlinarith

lemma norm_seven_le (a b c d e f g : ℂ) :
    ‖-a + b - c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_add_le (-a + b - c + d + e + f) g
  have h2 := norm_add_le (-a + b - c + d + e) f
  have h3 := norm_add_le (-a + b - c + d) e
  have h4 := norm_add_le (-a + b - c) d
  have h5 := norm_sub_le (-a + b) c
  have h6 := norm_add_le (-a) b
  have h7 := norm_neg a
  linarith

/-- The decomposition of `ψ(X) - X` coming from `SmoothedChebyshevPull1`. -/
lemma psi_sub_le_pieces {ν : ℝ → ℝ} (hν : SmoothingData ν) {θ σ₁ ε X T : ℝ}
    (hz : ZeroFreeRight θ) (hθσ : θ < σ₁) (hσ₁0 : 0 < σ₁) (hσ₁ : σ₁ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hX : 3 < X) (hT : 0 < T) :
    |Chebyshev.psi X - X| ≤ ‖SmoothedChebyshev ν ε X - (Chebyshev.psi X : ℂ)‖ +
      ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃₇ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖ +
      ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ := by
  obtain ⟨hdiff, hnonneg, hsupp, hmass⟩ := hν
  have hS := SmoothedChebyshevPull1 hε hε1 X hX hT hσ₁0 hσ₁
    (holo_logDeriv_of_zeroFree (T := T) hz hθσ) hsupp hnonneg hmass hdiff
  have key : ((Chebyshev.psi X : ℂ) - X) =
      -(SmoothedChebyshev ν ε X - (Chebyshev.psi X : ℂ)) + I₁ ν ε X T - I₂ ν ε T X σ₁ +
        I₃₇ ν ε T X σ₁ + I₈ ν ε T X σ₁ + I₉ ν ε X T +
        (mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X) := by
    rw [hS]; ring
  have habs : |Chebyshev.psi X - X| = ‖((Chebyshev.psi X : ℂ) - X)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs, key]
  exact norm_seven_le _ _ _ _ _ _ _


lemma div_le_of_sq {c X L P : ℝ} (hc : 0 ≤ c) (hP : 0 < P) (hL : 0 ≤ L) (hPP : X ≤ P * P) :
    c * X * L / P ≤ c * (P * L) := by
  rw [div_le_iff₀ hP]
  have := mul_le_mul_of_nonneg_left hPP (mul_nonneg hc hL)
  calc c * X * L = c * L * X := by ring
    _ ≤ c * L * (P * P) := this
    _ = c * (P * L) * P := by ring

lemma div_le_of_sq' {c X L P : ℝ} (hc : 0 ≤ c) (hP : 1 ≤ P) (hX : 0 < X) (hL : 0 ≤ L) :
    c * X * L / (P * X) ≤ c * (P * L) := by
  have hP0 : 0 < P := by linarith
  rw [div_le_iff₀ (mul_pos hP0 hX)]
  have h1 : 1 ≤ P * P := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hc hL) hX.le)
  calc c * X * L = c * L * X * 1 := by ring
    _ ≤ c * L * X * (P * P) := this
    _ = c * (P * L) * (P * X) := by ring

theorem psiError_of_bounds {θ : ℝ} (hθ : 1 / 2 ≤ θ) (_hθ1 : θ < 1)
    (hz : Ingham.ZeroFreeRight θ)
    (hA : ∀ σ₁, θ < σ₁ → σ₁ < 1 → Ingham.LogDerivLogBound σ₁)
    (hB : ∀ (ν : ℝ → ℝ) (σ₁ κ : ℝ), Ingham.SmoothingData ν → θ < σ₁ → σ₁ < 1 → 0 < κ → κ < 1 →
      Ingham.LogDerivLogBound σ₁ →
      Ingham.I37BoundProp ν σ₁ κ ∧ Ingham.I2BoundProp ν σ₁ ∧ Ingham.I8BoundProp ν σ₁) :
    ∀ δ > 0, Ingham.PsiError (θ + δ) := by
  intro δ hδ
  by_cases hα : 1 ≤ θ + δ
  · exact psiError_of_one_le hα
  replace hα : θ + δ < 1 := not_le.mp hα
  set σ₁ : ℝ := θ + δ / 2 with hσ₁def
  set κ : ℝ := δ / 4 with hκdef
  have hθσ : θ < σ₁ := by linarith
  have hσ₁1 : σ₁ < 1 := by linarith
  have hσ₁0 : 0 < σ₁ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  obtain ⟨ν, hνsmooth, hνnonneg, hνsupp, hνmass⟩ := SmoothExistence
  have hν : SmoothingData ν := ⟨hνsmooth.of_le (by simp), fun x _ => hνnonneg x, hνsupp,
    by rwa [← integral_Ici_eq_integral_Ioi]⟩
  obtain ⟨⟨c37, c37pos, h37⟩, ⟨c2, c2pos, h2⟩, ⟨c8, c8pos, h8⟩⟩ :=
    hB ν σ₁ κ hν hθσ hσ₁1 hκ0 hκ1 (hA σ₁ hθσ hσ₁1)
  obtain ⟨cc, ccpos, hclose⟩ := SmoothedChebyshevClose hν.1 hν.2.2.1 hν.2.1 hν.2.2.2
  obtain ⟨ε₀, cm, ε₀pos, cmpos, hmain⟩ := MellinOfSmooth1cExplicit hν.1 hν.2.2.1 hν.2.2.2
  obtain ⟨c1, c1pos, h1⟩ := I1Bound hν.2.2.1 hν.1 hν.2.1 hν.2.2.2
  obtain ⟨c9, c9pos, h9⟩ := I9Bound hν.2.2.1 hν.1 hν.2.1 hν.2.2.2
  have ev2 : ∀ᶠ X : ℝ in atTop, 2 < X ^ σ₁ := (tendsto_rpow_atTop hσ₁0).eventually_gt_atTop 2
  have evε : ∀ᶠ X : ℝ in atTop, X ^ (σ₁ - 1) < ε₀ := by
    have := tendsto_rpow_neg_atTop (y := 1 - σ₁) (by linarith)
    rw [neg_sub] at this
    exact this.eventually_lt_const ε₀pos
  refine IsBigO.of_bound ((cc + c1 + c2 + c8 + c9) * (2 / δ) + c37 + cm) ?_
  filter_upwards [eventually_gt_atTop (3 : ℝ), ev2, evε] with X hX hX2 hXε
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set ε : ℝ := X ^ (σ₁ - 1) with hεdef
  set P : ℝ := X ^ σ₁ with hPdef
  set L : ℝ := Real.log X with hLdef
  have hεpos : 0 < ε := rpow_pos_of_pos hX0 _
  have hε1 : ε < 1 := rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hεP : ε = P / X := rpow_sub_one hX0.ne' σ₁
  have hεX : X * ε = P := by rw [hεP]; field_simp
  have hPpos : 0 < P := rpow_pos_of_pos hX0 _
  have hP1 : 1 ≤ P := one_le_rpow hX1 hσ₁0.le
  have hPP : X ≤ P * P := by
    rw [hPdef, ← rpow_add hX0]
    calc X = X ^ (1 : ℝ) := (rpow_one X).symm
      _ ≤ X ^ (σ₁ + σ₁) := rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg hX1
  have hXα0 : 0 ≤ X ^ (θ + δ) := (rpow_pos_of_pos hX0 _).le
  have hPL : P * L ≤ (2 / δ) * X ^ (θ + δ) := by
    have hlog := Real.log_le_rpow_div hX0.le (half_pos hδ)
    have hexp : σ₁ + δ / 2 = θ + δ := by rw [hσ₁def]; ring
    calc P * L ≤ P * (X ^ (δ / 2) / (δ / 2)) := by gcongr
      _ = (2 / δ) * (X ^ σ₁ * X ^ (δ / 2)) := by rw [hPdef]; field_simp
      _ = (2 / δ) * X ^ (θ + δ) := by rw [← rpow_add hX0, hexp]
  have hPα : P ≤ X ^ (θ + δ) := rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP37 : P * ε ^ (-κ) ≤ X ^ (θ + δ) := by
    rw [hεdef, hPdef, ← rpow_mul hX0.le, ← rpow_add hX0]
    apply rpow_le_rpow_of_exponent_le hX1
    nlinarith
  -- the individual bounds
  have bc : ‖SmoothedChebyshev ν ε X - (Chebyshev.psi X : ℂ)‖ ≤ cc * (P * L) := by
    have := hclose X hX ε hεpos hε1 (by rw [hεX]; exact hX2)
    calc _ ≤ cc * ε * X * Real.log X := this
      _ = cc * (P * L) := by rw [← hεX]; ring
  have bm : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ ≤ cm * P := by
    have := hmain ε ⟨hεpos, hXε⟩
    have heq : mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X =
        (mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) * (X : ℂ) := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le]
    calc _ ≤ cm * ε * X := by gcongr
      _ = cm * P := by rw [← hεX]; ring
  have b1 : ‖I₁ ν ε X X‖ ≤ c1 * (P * L) := by
    have := h1 ε hεpos hε1 X hX (T := X) hX
    rw [mul_comm ε X, hεX] at this
    exact this.trans (div_le_of_sq c1pos.le hPpos hL0 hPP)
  have b9 : ‖I₉ ν ε X X‖ ≤ c9 * (P * L) := by
    have := h9 hεpos hε1 X hX (T := X) hX
    rw [mul_comm ε X, hεX] at this
    exact this.trans (div_le_of_sq c9pos.le hPpos hL0 hPP)
  have hεX2 : ε * X ^ 2 = P * X := by rw [← hεX]; ring
  have b2 : ‖I₂ ν ε X X σ₁‖ ≤ c2 * (P * L) := by
    have := h2 ε hεpos hε1 X hX X hX
    rw [hεX2] at this
    exact this.trans (div_le_of_sq' c2pos.le hP1 hX0 hL0)
  have b8 : ‖I₈ ν ε X X σ₁‖ ≤ c8 * (P * L) := by
    have := h8 ε hεpos hε1 X hX X hX
    rw [hεX2] at this
    exact this.trans (div_le_of_sq' c8pos.le hP1 hX0 hL0)
  have b37 : ‖I₃₇ ν ε X X σ₁‖ ≤ c37 * X ^ (θ + δ) := by
    have := h37 ε hεpos hε1 X hX X hX
    calc _ ≤ c37 * X ^ σ₁ * ε ^ (-κ) := this
      _ = c37 * (P * ε ^ (-κ)) := by rw [hPdef]; ring
      _ ≤ c37 * X ^ (θ + δ) := by gcongr
  have hdec := psi_sub_le_pieces hν (T := X) hz hθσ hσ₁0 hσ₁1 hεpos hε1 hX hX0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hXα0]
  have hsum : 0 ≤ cc + c1 + c2 + c8 + c9 := by positivity
  have k1 := mul_le_mul_of_nonneg_left hPL hsum
  have k2 := mul_le_mul_of_nonneg_left hPα cmpos.le
  nlinarith

end Ingham
end

section
-- Ingham.Main.lean
/-!
# Ingham's theorem (hard direction), and the consequence of OpenAI's quasi-RH

* `Ingham.psiError_of_zeroFreeRight` — if `ζ(s) ≠ 0` for `Re s > θ` with `1/2 ≤ θ < 1`, then
  `ψ(x) = x + O(x^{θ+δ})` for every `δ > 0`.
* `Ingham.psiError_of_RH` — RH gives `ψ(x) = x + O(x^{1/2+δ})` (von Koch's theorem, ε-form).
* `Ingham.psiError_seven_eighths_of_openAI` — OpenAI's statement (copied verbatim from their
  comparator challenge) gives `ψ(x) = x + O(x^{7/8+δ})`.
-/

open Complex

namespace Ingham

theorem psiError_of_zeroFreeRight {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hz : ZeroFreeRight θ) : ∀ δ > 0, PsiError (θ + δ) := by
  refine psiError_of_bounds hθ hθ1 hz
    (fun σ₁ hσ _ => logDerivLogBound_of_zeroFreeRight hθ hσ hz) ?_
  intro ν σ₁ κ hν hσ hσ1 hκ hκ1 hA
  have hθ0 : 0 < θ := by linarith
  exact ⟨i37Bound hν hσ hσ1 hθ0 hz hA hκ hκ1, i2Bound hν hσ hσ1 hθ0 hz hA,
    i8Bound hν hσ hσ1 hθ0 hz hA⟩

/-- OpenAI's theorem, verbatim from `ComparatorChallenges/QuasiRiemannHypothesis.lean`. -/
def OpenAIStatement : Prop :=
  ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0

/-- **The prime number theorem with error `O(x^{7/8+δ})`, from OpenAI's quasi-RH.** -/
theorem psiError_seven_eighths_of_openAI (h : OpenAIStatement) :
    ∀ δ > 0, PsiError (7 / 8 + δ) :=
  psiError_of_zeroFreeRight (by norm_num) (by norm_num) (fun _ hs => h hs)

/-- **von Koch (1901), ε-form.** RH implies `ψ(x) = x + O(x^{1/2+δ})`. -/
theorem psiError_of_RH (hRH : RiemannHypothesis) : ∀ δ > 0, PsiError (1 / 2 + δ) := by
  refine psiError_of_zeroFreeRight (by norm_num) (by norm_num) ?_
  intro s hs hzero
  have hs1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hzero
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : ((-2 * ((n : ℂ) + 1)) : ℂ).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have := hRH s hzero htriv hs1
  linarith

end Ingham
end

section
-- PsiPower.lean
namespace ESS
open Filter

lemma psiPower (hr : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      |Chebyshev.psi x - x| ≤ C * Real.rpow x (5/8 : ℝ) := by
  have h := Ingham.psiError_of_RH hr (1/8) (by norm_num)
  rw [show (1:ℝ)/2 + 1/8 = 5/8 by norm_num] at h
  unfold Ingham.PsiError at h
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound.bound, eventually_ge_atTop (0:ℝ)] with x hx hx0
  change |Chebyshev.psi x - x| ≤ C * x ^ (5/8:ℝ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 (5/8:ℝ))] using hx

end ESS
end

section
-- MFinal.lean
open Finset
namespace ESS.Multi

def Result : Prop :=
  Conclusion ∧ ∀ (n d : ℕ), 0 < d →
    mult (range n) (fun i => i/d+1) d ∧
    sums (range n) (fun i => i/d+1) 0 = Icc 1 (total n d) ∧
    primes (range n) (fun i => i/d+1) 0 = Nat.primesLE (total n d)

theorem combine (hf : FourTermEquation.Bound) (hr : RiemannHypothesis) : Result :=
  ⟨uniform (strong bal_all bal_proved (supply (psiPower hr)) (height (quad_of_four hf))), optimal⟩

end ESS.Multi
end

#print axioms ESS.Multi.optimal
#print axioms ESS.Multi.strong
#print axioms ESS.Multi.supply
#print axioms ESS.Multi.height
#print axioms ESS.bal_proved
#print axioms ESS.bal_all
#print axioms quad_of_four
#print axioms ESS.Multi.uniform
#print axioms ESS.Multi.combine
#check ESS.Multi.combine
#print ESS.Multi.Conclusion
