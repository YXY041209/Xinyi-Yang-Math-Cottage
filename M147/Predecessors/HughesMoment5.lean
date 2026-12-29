module

public import Predecessors.HughesDefs
public import Predecessors.HughesMertens
public import Predecessors.HughesMoment3
public import Predecessors.HughesMoment4

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- 仅保留主证明依赖的非空性命题，其中包括 M3NonVac。
-- 原模块 CmpBound336
section
namespace Short336
open MeasureTheory Set

lemma cmpBound_sharp (L A0 Y : ℝ) (n : ℤ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 4 * L ^ (3 * A0) / Y := by
  have hs : Dirty.M1 L A0 Y ⊆ Ico (0 : ℝ) 1 := fun _ h => ⟨h.1, h.2.1⟩
  have hfin : volume (Dirty.M1 L A0 Y) < ⊤ :=
    (measure_mono hs).trans_lt (by simp)
  calc
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 1 * volume.real (Dirty.M1 L A0 Y) := by
      unfold Dirty.cmpM1
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro θ _
      simp [Complex.norm_exp]
    _ = volume.real (Dirty.M1 L A0 Y) := one_mul _
    _ ≤ 4 * L ^ (3 * A0) / Y := measure_M1_bound L A0 Y hL hY

theorem cmpBound : Clean.CmpBound := by
  intro L A0 Y n hL _hA0 hY
  exact cmpBound_sharp L A0 Y n (by linarith) (by linarith)

end Short336
end


-- 原模块 P5Bound
section
/-!
# Abstract `ℓ²` bounds for P5 (`Clean.BlockRed`, node n28)

* `normSq_add3`, `isBound_add3` : three pieces with bound `β` give bound `3 β`
 (`|a+b+c|² ≤ 3(|a|²+|b|²+|c|²)`, no operator-norm triangle inequality needed);
* `block_bound` : a matrix whose nonzero entries join row class `f s` to column class `g t = f s`, and
 which is bounded on every class, is bounded;
* `compress_bound` : the compression `T r c = σ u(r) v(c) E(φr r, φc c)` of a bounded `E` along injective
 maps, with `‖u‖², ‖v‖² ≤ α`, has `‖T x‖² ≤ σ² α² M² ‖x‖²`.
-/

namespace P5

open Reg Matrix

section

variable {m n : Type} [Fintype m] [Fintype n]

theorem normSq_nonneg (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem norm_add3_sq (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

theorem normSq_add3 (u v w : m → ℂ) :
    normSq (u + v + w) ≤ 3 * (normSq u + normSq v + normSq w) := by
  unfold normSq
  calc ∑ i, ‖(u + v + w) i‖ ^ 2 ≤ ∑ i, 3 * (‖u i‖ ^ 2 + ‖v i‖ ^ 2 + ‖w i‖ ^ 2) :=
        Finset.sum_le_sum (fun i _ => by simpa using norm_add3_sq (u i) (v i) (w i))
    _ = 3 * (∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2 + ∑ i, ‖w i‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]

theorem isBound_add3 (A1 A2 A3 : Matrix m n ℂ) (β : ℝ) (hβ : 0 ≤ β)
    (h1 : ∀ x, normSq (A1 *ᵥ x) ≤ β ^ 2 * normSq x)
    (h2 : ∀ x, normSq (A2 *ᵥ x) ≤ β ^ 2 * normSq x)
    (h3 : ∀ x, normSq (A3 *ᵥ x) ≤ β ^ 2 * normSq x) :
    IsBound (A1 + A2 + A3) (3 * β) := by
  refine ⟨by positivity, fun x => ?_⟩
  rw [Matrix.add_mulVec, Matrix.add_mulVec]
  have e1 := h1 x
  have e2 := h2 x
  have e3 := h3 x
  calc normSq (A1 *ᵥ x + A2 *ᵥ x + A3 *ᵥ x)
      ≤ 3 * (normSq (A1 *ᵥ x) + normSq (A2 *ᵥ x) + normSq (A3 *ᵥ x)) := normSq_add3 _ _ _
    _ ≤ 3 * (β ^ 2 * normSq x + β ^ 2 * normSq x + β ^ 2 * normSq x) := by linarith
    _ = (3 * β) ^ 2 * normSq x := by ring

/-- Block-diagonal bound: entries vanish unless `f s = g t`, and on each class `c` the rows of class `c`
of `A x`, for `x` supported on the columns of class `c`, are bounded. -/
theorem block_bound {κ : Type} [DecidableEq κ] (A : Matrix m n ℂ) (f : m → κ) (g : n → κ)
    (β2 : ℝ) (hβ2 : 0 ≤ β2)
    (hsupp : ∀ s t, A s t ≠ 0 → f s = g t)
    (hblock : ∀ c : κ, ∀ x : n → ℂ, (∀ t, g t ≠ c → x t = 0) →
      ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ x) s‖ ^ 2 ≤ β2 * normSq x) :
    ∀ x : n → ℂ, normSq (A *ᵥ x) ≤ β2 * normSq x := by
  intro x
  let xc : κ → n → ℂ := fun c t => if g t = c then x t else 0
  have key : ∀ s, (A *ᵥ x) s = (A *ᵥ xc (f s)) s := by
    intro s
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : g t = f s
    · simp [xc, h]
    · have h0 : A s t = 0 := by
        by_contra hne
        exact h (hsupp s t hne).symm
      simp [h0]
  have hfib : ∀ c, normSq (xc c) = ∑ t, if g t = c then ‖x t‖ ^ 2 else 0 := by
    intro c
    unfold normSq
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h : g t = c <;> simp [xc, h]
  have hsum : ∑ c ∈ Finset.univ.image f, (∑ t, if g t = c then ‖x t‖ ^ 2 else 0) ≤ normSq x := by
    rw [Finset.sum_comm]
    unfold normSq
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_refl _
    · exact sq_nonneg _
  calc normSq (A *ᵥ x) = ∑ s, ‖(A *ᵥ x) s‖ ^ 2 := rfl
    _ = ∑ c ∈ Finset.univ.image f,
          ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ x) s‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to
          (fun s _ => Finset.mem_image_of_mem f (Finset.mem_univ s)) _).symm
    _ = ∑ c ∈ Finset.univ.image f,
          ∑ s ∈ Finset.univ.filter (fun s => f s = c), ‖(A *ᵥ xc c) s‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun s hs => ?_))
        rw [key s, (Finset.mem_filter.1 hs).2]
    _ ≤ ∑ c ∈ Finset.univ.image f, β2 * normSq (xc c) := by
        refine Finset.sum_le_sum (fun c _ => hblock c (xc c) (fun t ht => ?_))
        simp [xc, ht]
    _ = β2 * ∑ c ∈ Finset.univ.image f, (∑ t, if g t = c then ‖x t‖ ^ 2 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [hfib c]
    _ ≤ β2 * normSq x := mul_le_mul_of_nonneg_left hsum hβ2

end

/-- Sum over an injective image is at most the full sum of a nonnegative function. -/
theorem sum_comp_le {R ι : Type} [Fintype R] [Fintype ι] [DecidableEq ι] (φ : R → ι)
    (hφ : Function.Injective φ) (h : ι → ℝ) (h0 : ∀ i, 0 ≤ h i) :
    ∑ r, h (φ r) ≤ ∑ i, h i := by
  rw [← Finset.sum_image (fun a _ b _ hab => hφ hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)

/-- Compression of a bounded matrix along injective maps, with multipliers. -/
theorem compress_bound {ι R C : Type} [Fintype ι] [Fintype R] [Fintype C] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (M : ℝ) (hE : IsBound E M)
    (φr : R → ι) (hφr : Function.Injective φr) (φc : C → ι) (hφc : Function.Injective φc)
    (u : R → ℂ) (v : C → ℂ) (α σ : ℝ) (hα : 0 ≤ α) (hu : ∀ r, ‖u r‖ ^ 2 ≤ α)
    (hv : ∀ c, ‖v c‖ ^ 2 ≤ α) (x : C → ℂ) :
    ∑ r, ‖∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c‖ ^ 2 ≤
      σ ^ 2 * α ^ 2 * M ^ 2 * ∑ c, ‖x c‖ ^ 2 := by
  let x' : ι → ℂ := fun i => ∑ c, if φc c = i then v c * x c else 0
  have hEx : ∀ r, ∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c =
      (σ : ℂ) * u r * (E *ᵥ x') (φr r) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, x', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single (φc c)]
    · simp only [ite_true]
      ring
    · intro j _ hj
      have : φc c ≠ j := Ne.symm hj
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ c, x' (φc c) = v c * x c := by
    intro c
    simp only [x']
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hφc.ne hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h0 : ∀ i, i ∉ Finset.univ.image φc → x' i = 0 := by
    intro i hi
    simp only [x']
    refine Finset.sum_eq_zero (fun c _ => ?_)
    have : φc c ≠ i := fun h => hi (h ▸ Finset.mem_image_of_mem φc (Finset.mem_univ c))
    simp [this]
  have hx'n : normSq x' = ∑ c, ‖v c * x c‖ ^ 2 := by
    unfold normSq
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φc))
      (fun i _ hi => by rw [h0 i hi]; simp)]
    rw [Finset.sum_image (fun a _ b _ hab => hφc hab)]
    simp only [h1]
  have hx'b : normSq x' ≤ α * ∑ c, ‖x c‖ ^ 2 := by
    rw [hx'n, Finset.mul_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hv c) (sq_nonneg _)
  have hEb : normSq (E *ᵥ x') ≤ M ^ 2 * normSq x' := hE.2 x'
  have hσ : ‖(σ : ℂ)‖ ^ 2 = σ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrow : ∑ r, ‖(E *ᵥ x') (φr r)‖ ^ 2 ≤ normSq (E *ᵥ x') :=
    sum_comp_le φr hφr (fun i => ‖(E *ᵥ x') i‖ ^ 2) (fun i => sq_nonneg _)
  calc ∑ r, ‖∑ c, (σ : ℂ) * u r * v c * E (φr r) (φc c) * x c‖ ^ 2
      = ∑ r, σ ^ 2 * (‖u r‖ ^ 2 * ‖(E *ᵥ x') (φr r)‖ ^ 2) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hEx r, norm_mul, norm_mul, mul_pow, mul_pow, hσ]
        ring
    _ ≤ ∑ r, σ ^ 2 * (α * ‖(E *ᵥ x') (φr r)‖ ^ 2) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hu r) (sq_nonneg _)) (sq_nonneg _)
    _ = σ ^ 2 * α * ∑ r, ‖(E *ᵥ x') (φr r)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ring
    _ ≤ σ ^ 2 * α * normSq (E *ᵥ x') :=
        mul_le_mul_of_nonneg_left hrow (mul_nonneg (sq_nonneg _) hα)
    _ ≤ σ ^ 2 * α * (M ^ 2 * (α * ∑ c, ‖x c‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hEb.trans ?_) (mul_nonneg (sq_nonneg _) hα)
        exact mul_le_mul_of_nonneg_left hx'b (sq_nonneg _)
    _ = σ ^ 2 * α ^ 2 * M ^ 2 * ∑ c, ‖x c‖ ^ 2 := by ring

end P5
end


-- 原模块 P5Arith
section
/-!
# Arithmetic facts for P5 (`Clean.BlockRed`, node n28)

* `tau_bounds` : `1/16 ≤ τ(z) ≤ 16` on the position set (`e_1 ∈ Zz`, `τ(e_1) = 1`);
* `phi_sub`, `phi_det_bounds` : `φ(z') - φ(z) = det(z,z')/(τ(z)τ(z'))`, `φ(z) = z_2/τ(z)`, so
 `|φ(z')-φ(z)| ≤ 256 |det|` and `|det| ≤ 256 |φ(z')-φ(z)|`;
* `floor_close`, `close_of_floor` : floors of reals at distance `< 1` differ by at most `1`, and reals
 whose floors differ by at most `1` are at distance `< 2`;
* `lineP_eq_of_dvd`, `dvd_of_lineP_eq` : for a prime `p`, `p ∣ det(z,z') ↔ [z]_p = [z']_p` (primitive
 vectors for `→`);
* `val_prime`, `val_injective`, `prodS_dvd` : sites carry distinct primes under `BandHyp`, so
 `∏_H val ∣ n` as soon as every `val q`, `q ∈ H`, divides `n`.
-/

namespace P5

open Reg Count

theorem tau_e1 (ρ : ℝ) : tau ρ e1 = 1 := by simp [tau, e1]

theorem tau_bounds {ρ : ℝ} (P : PositionSet ρ) (z : Vec) (hz : z ∈ P.points) :
    1 / 16 ≤ tau ρ z ∧ tau ρ z ≤ 16 := by
  have h := P.ratio_bounds e1 P.root_mem z hz
  rw [tau_e1, div_one] at h
  exact h

/-- `φ(z) = z_2 / τ(z)`. -/
noncomputable def phi (ρ : ℝ) (z : Vec) : ℝ := (z.2 : ℝ) / tau ρ z

theorem det_cast (z z' : Vec) : ((det z z' : ℤ) : ℝ) = (z.1 : ℝ) * z'.2 - (z.2 : ℝ) * z'.1 := by
  simp [det]

theorem phi_sub (ρ : ℝ) (z z' : Vec) (h : tau ρ z ≠ 0) (h' : tau ρ z' ≠ 0) :
    phi ρ z' - phi ρ z = (det z z' : ℝ) / (tau ρ z * tau ρ z') := by
  rw [det_cast, phi, phi, div_sub_div _ _ h' h, mul_comm (tau ρ z') (tau ρ z)]
  congr 1
  simp only [tau]
  ring

theorem phi_det_bounds {ρ : ℝ} (P : PositionSet ρ) {z z' : Vec} (hz : z ∈ P.points)
    (hz' : z' ∈ P.points) :
    |phi ρ z' - phi ρ z| ≤ 256 * |(det z z' : ℝ)| ∧
      |(det z z' : ℝ)| ≤ 256 * |phi ρ z' - phi ρ z| := by
  obtain ⟨a1, a2⟩ := tau_bounds P z hz
  obtain ⟨b1, b2⟩ := tau_bounds P z' hz'
  have ht : 0 < tau ρ z := by linarith
  have ht' : 0 < tau ρ z' := by linarith
  have hpos : 0 < tau ρ z * tau ρ z' := mul_pos ht ht'
  have hp1 : 1 / 256 ≤ tau ρ z * tau ρ z' := by nlinarith
  have hp2 : tau ρ z * tau ρ z' ≤ 256 := by nlinarith
  rw [phi_sub ρ z z' ht.ne' ht'.ne', abs_div, abs_of_pos hpos]
  have hd := abs_nonneg ((det z z' : ℤ) : ℝ)
  constructor
  · rw [div_le_iff₀ hpos]
    nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ hpos]
    nlinarith

theorem floor_close {x y : ℝ} (h : |x - y| < 1) : ⌊x⌋ ≤ ⌊y⌋ + 1 ∧ ⌊y⌋ ≤ ⌊x⌋ + 1 := by
  have h1 := abs_lt.1 h
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  constructor
  · have : ⌊x⌋ < ⌊y⌋ + 2 := by
      have : ((⌊x⌋ : ℤ) : ℝ) < ((⌊y⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have : ⌊y⌋ < ⌊x⌋ + 2 := by
      have : ((⌊y⌋ : ℤ) : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

theorem close_of_floor {x y : ℝ} (h1 : ⌊x⌋ ≤ ⌊y⌋ + 1) (h2 : ⌊y⌋ ≤ ⌊x⌋ + 1) : |x - y| < 2 := by
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  have c1 : ((⌊x⌋ : ℤ) : ℝ) ≤ ((⌊y⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h1
  have c2 : ((⌊y⌋ : ℤ) : ℝ) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at c1 c2
  rw [abs_lt]
  constructor <;> linarith

theorem zmod_eq_zero_iff (p : ℕ) [NeZero p] (a : ℤ) : ((a : ZMod p) = 0) ↔ (p : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a p

theorem det_zmod (p : ℕ) (z z' : Vec) :
    (((det z z' : ℤ) : ZMod p)) = (z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p) := by
  simp [det]

/-- Same line at `p` gives `p ∣ det` (no primitivity needed). -/
theorem dvd_of_lineP_eq {p : ℕ} (hp : p.Prime) {z z' : Vec}
    (h : Dirty.lineP p z = Dirty.lineP p z') : (p : ℤ) ∣ det z z' := by
  have := Fact.mk hp
  rw [← zmod_eq_zero_iff, det_zmod]
  unfold Dirty.lineP at h
  by_cases hb : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases hb' : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [hb, hb']
    ring
  · rw [ite_eq_left hb, ite_eq_right hb'] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hb, ite_eq_left hb'] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hb, ite_eq_right hb'] at h
    have h2 := Option.some.inj h
    field_simp at h2
    linear_combination h2

theorem not_both_zero {p : ℕ} (hp : p.Prime) {z : Vec} (hz : Primitive z)
    (h1 : ((z.1 : ℤ) : ZMod p) = 0) (h2 : ((z.2 : ℤ) : ZMod p) = 0) : False := by
  have := Fact.mk hp
  rw [zmod_eq_zero_iff] at h1 h2
  have h3 : (p : ℤ) ∣ ((Int.gcd z.1 z.2 : ℕ) : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [hz] at h3
  have h4 : p ∣ 1 := by exact_mod_cast h3
  exact hp.ne_one (Nat.dvd_one.1 h4)

/-- `p ∣ det` gives the same line at `p`, for primitive vectors. -/
theorem lineP_eq_of_dvd {p : ℕ} (hp : p.Prime) {z z' : Vec} (hz : Primitive z) (hz' : Primitive z')
    (h : (p : ℤ) ∣ det z z') : Dirty.lineP p z = Dirty.lineP p z' := by
  have := Fact.mk hp
  rw [← zmod_eq_zero_iff, det_zmod] at h
  unfold Dirty.lineP
  by_cases hb : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases hb' : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [ite_eq_left hb, ite_eq_left hb']
  · exfalso
    rw [hb] at h
    have : ((z.1 : ℤ) : ZMod p) = 0 := by
      have h' : ((z.1 : ℤ) : ZMod p) * ((z'.2 : ℤ) : ZMod p) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' hb'
    exact not_both_zero hp hz this hb
  · exfalso
    rw [hb'] at h
    have : ((z'.1 : ℤ) : ZMod p) = 0 := by
      have h' : ((z.2 : ℤ) : ZMod p) * ((z'.1 : ℤ) : ZMod p) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hb
      · exact h''
    exact not_both_zero hp hz' this hb'
  · rw [ite_eq_right hb, ite_eq_right hb']
    congr 1
    field_simp
    linear_combination h

theorem val_prime {X : Dirty.Data} (q : (Dirty.setup X).S) : (Dirty.val (X := X) q).Prime := by
  have h := q.2.2
  simp only [Dirty.P, Finset.mem_filter] at h
  exact h.2

theorem val_injective (X : Dirty.Data) (hB : Dirty.BandHyp X) :
    Function.Injective (fun q : (Dirty.setup X).S => Dirty.val (X := X) q) := by
  intro q q' h
  obtain ⟨i, p, hp⟩ := q
  obtain ⟨i', p', hp'⟩ := q'
  simp only [Dirty.val] at h
  subst h
  have hi : i = i' := by
    by_contra hne
    simp only [Dirty.P, Finset.mem_filter] at hp hp'
    exact Finset.disjoint_left.1 (hB.2 i i' hne) hp.1 hp'.1
  subst hi
  rfl

theorem prodS_pos (X : Dirty.Data) (A : Finset (Dirty.setup X).S) : 0 < Clean.prodS X A := by
  unfold Clean.prodS
  exact Finset.prod_pos (fun q _ => (val_prime q).pos)

/-- Squarefree divisibility: distinct primes. -/
theorem prodS_dvd (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S) (n : ℤ)
    (h : ∀ q ∈ H, ((Dirty.val (X := X) q : ℕ) : ℤ) ∣ n) : ((Clean.prodS X H : ℕ) : ℤ) ∣ n := by
  have e : ((Clean.prodS X H : ℕ) : ℤ) = ∏ q ∈ H, ((Dirty.val (X := X) q : ℕ) : ℤ) :=
    Nat.cast_prod (fun q => Dirty.val (X := X) q) H
  rw [e]
  apply Finset.prod_dvd_of_coprime
  · intro q _ q' _ hne
    have hp := val_prime q
    have hp' := val_prime q'
    have hne' : Dirty.val (X := X) q ≠ Dirty.val (X := X) q' := fun h => hne (val_injective X hB h)
    show IsCoprime ((Dirty.val (X := X) q : ℕ) : ℤ) ((Dirty.val (X := X) q' : ℕ) : ℤ)
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes hp hp').2 hne'
  · exact h

end P5
end


-- 原模块 P5State
section
/-!
# State-level facts for P5 (`Clean.BlockRed`, node n28)

* `omission` : for a shared `H ⊆ G`, `∏ H` is an omission product of `G` (the `J+1` sites of `G` in each
 band minus the `J` of `H` leave one site per band);
* `above_ext` : under `BandHyp`, a state above `H` is determined by its position and `∏ (G \ H)`;
* `prod_ov_norm_sq_le` : `‖∏_{A} ov‖² ≤ 1 / ∏_A val` (`n_q = q + 1`);
* `uvec`, `uvec_bound` : the multiplier `u(s) = 1_good(s) ∏_{G\H} ov · η(b/Y)`, `‖u‖² ≤ η_m²/Y`;
* `tenl_ne_zero` : what a nonzero entry of `T^enl` forces;
* `entry_eq` : on positions `z = B κ`, `z' = B l` with `det(Bk,Bl) = ε D det(k,l)`, every entry is
 `σ u(s) u(t) E_0((κ,b),(l,a))` with `σ = (d_0/D) ∏ V_i^{-1} Y`.
-/

namespace P5

open Reg Count

theorem omission (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (hH : Clean.IsShared (Dirty.setup X) H) (s : State (Dirty.setup X)) (hs : H ⊆ grp s) :
    Dirty.IsOmission X (grp s) (Clean.prodS X H) := by
  have hcard : ∀ i : Fin (Dirty.setup X).K,
      ((grp s \ H).filter (fun q => (Dirty.setup X).band q = i)).card = 1 := by
    intro i
    have e : (grp s \ H).filter (fun q => (Dirty.setup X).band q = i) =
        (grp s).filter (fun q => (Dirty.setup X).band q = i) \
          H.filter (fun q => (Dirty.setup X).band q = i) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hs)]
    have h1 : ((grp s).filter (fun q => (Dirty.setup X).band q = i)).card =
        (Dirty.setup X).J + 1 := s.2 i
    have h2 : (H.filter (fun q => (Dirty.setup X).band q = i)).card = (Dirty.setup X).J := hH i
    rw [h1, h2]
    omega
  choose o ho using fun i => Finset.card_eq_one.1 (hcard i)
  have hmem : ∀ i, o i ∈ grp s \ H ∧ (Dirty.setup X).band (o i) = i := by
    intro i
    have hm : o i ∈ (grp s \ H).filter (fun q => (Dirty.setup X).band q = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 hm
  have hset : grp s \ Finset.univ.image o = H := by
    ext q
    constructor
    · intro hq
      rw [Finset.mem_sdiff] at hq
      by_contra hqH
      have hm : q ∈ (grp s \ H).filter
          (fun q' => (Dirty.setup X).band q' = (Dirty.setup X).band q) := by
        rw [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨hq.1, hqH⟩, rfl⟩
      rw [ho ((Dirty.setup X).band q), Finset.mem_singleton] at hm
      exact hq.2 (hm ▸ Finset.mem_image_of_mem o (Finset.mem_univ _))
    · intro hq
      rw [Finset.mem_sdiff]
      refine ⟨hs hq, fun him => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 him
      have := (Finset.mem_sdiff.1 (hmem i).1).2
      exact this (hi ▸ hq)
  refine ⟨o, fun i => ⟨(Finset.mem_sdiff.1 (hmem i).1).1, (hmem i).2⟩, ?_⟩
  unfold Clean.prodS
  exact Finset.prod_congr hset.symm (fun _ _ => rfl)

theorem mem_iff_dvd (X : Dirty.Data) (hB : Dirty.BandHyp X) (A : Finset (Dirty.setup X).S)
    (q : (Dirty.setup X).S) : q ∈ A ↔ Dirty.val (X := X) q ∣ Clean.prodS X A := by
  constructor
  · intro hq
    exact Finset.dvd_prod_of_mem _ hq
  · intro hd
    have hp := val_prime q
    obtain ⟨q', hq', hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime (Dirty.val (X := X))).1 hd
    have e : Dirty.val (X := X) q = Dirty.val (X := X) q' :=
      (Nat.prime_dvd_prime_iff_eq hp (val_prime q')).1 hdq
    rw [val_injective X hB e]
    exact hq'

theorem eq_of_prodS_eq (X : Dirty.Data) (hB : Dirty.BandHyp X) (A A' : Finset (Dirty.setup X).S)
    (h : Clean.prodS X A = Clean.prodS X A') : A = A' := by
  ext q
  rw [mem_iff_dvd X hB A q, mem_iff_dvd X hB A' q, h]

theorem above_ext (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (hpos : pos s.1 = pos t.1)
    (hb : Clean.prodS X (grp s.1 \ H) = Clean.prodS X (grp t.1 \ H)) : s = t := by
  have h1 : grp s.1 \ H = grp t.1 \ H := eq_of_prodS_eq X hB _ _ hb
  have h2 : grp s.1 = grp t.1 := by
    rw [← Finset.sdiff_union_of_subset s.2, ← Finset.sdiff_union_of_subset t.2, h1]
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hpos h2

theorem n_setup (X : Dirty.Data) (q : (Dirty.setup X).S) :
    n (Dirty.setup X) q = Dirty.val (X := X) q + 1 := by
  have : NeZero q.2.1 := ⟨(val_prime q).ne_zero⟩
  unfold n
  rw [Fintype.card_eq_nat_card]
  show Nat.card (Option (ZMod q.2.1)) = q.2.1 + 1
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

theorem ov_norm_sq (X : Dirty.Data) (q : (Dirty.setup X).S) :
    ‖ov (Dirty.setup X) q‖ ^ 2 = 1 / ((Dirty.val (X := X) q : ℝ) + 1) := by
  unfold ov
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    n_setup]
  push_cast
  ring

theorem ov_norm_sq_le (X : Dirty.Data) (q : (Dirty.setup X).S) :
    ‖ov (Dirty.setup X) q‖ ^ 2 ≤ 1 / (Dirty.val (X := X) q : ℝ) := by
  rw [ov_norm_sq]
  have hp : (0 : ℝ) < Dirty.val (X := X) q := by exact_mod_cast (val_prime q).pos
  apply one_div_le_one_div_of_le hp
  linarith

theorem prod_ov_norm_sq_le (X : Dirty.Data) (A : Finset (Dirty.setup X).S) :
    ‖∏ p ∈ A, ov (Dirty.setup X) p‖ ^ 2 ≤ 1 / (Clean.prodS X A : ℝ) := by
  rw [norm_prod, ← Finset.prod_pow]
  have e : ((Clean.prodS X A : ℕ) : ℝ) = ∏ q ∈ A, ((Dirty.val (X := X) q : ℕ) : ℝ) :=
    Nat.cast_prod (fun q => Dirty.val (X := X) q) A
  calc ∏ p ∈ A, ‖ov (Dirty.setup X) p‖ ^ 2 ≤ ∏ p ∈ A, 1 / (Dirty.val (X := X) p : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p _ => ov_norm_sq_le X p)
    _ = 1 / (Clean.prodS X A : ℝ) := by
        rw [e]
        simp only [one_div]
        rw [Finset.prod_inv_distrib]

open Classical in
/-- The multiplier `u(s) = 1_good(s) ∏_{G \ H} ov · η(b/Y)`, `b = ∏ (G \ H)`. -/
noncomputable def uvec (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : ℂ :=
  (if Dirty.Good X k s.1 then 1 else 0) * (∏ p ∈ grp s.1 \ H, ov (Dirty.setup X) p) *
    ((k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) : ℝ) : ℂ)

open Classical in
theorem uvec_bound (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (ηm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) (hY : 1 ≤ k.Y)
    (s : Clean.Above (Dirty.setup X) H) : ‖uvec X k H s‖ ^ 2 ≤ ηm ^ 2 / k.Y := by
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hYpos : 0 < k.Y := by linarith
  by_cases h0 : k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) = 0
  · have : uvec X k H s = 0 := by
      unfold uvec
      rw [h0]
      simp
    have hnn : (0 : ℝ) ≤ ηm ^ 2 / k.Y := by positivity
    rw [this]
    simpa using hnn
  · have hb1 : 1 ≤ (Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y := by
      by_contra hlt
      exact h0 (hηs _ (Or.inl (lt_of_not_ge hlt)))
    have hbY : k.Y ≤ (Clean.prodS X (grp s.1 \ H) : ℝ) := by
      rwa [le_div_iff₀ hYpos, one_mul] at hb1
    have hbpos : (0 : ℝ) < (Clean.prodS X (grp s.1 \ H) : ℝ) := by linarith
    have hg : ‖(if Dirty.Good X k s.1 then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by
      split_ifs <;> simp
    have hov := prod_ov_norm_sq_le X (grp s.1 \ H)
    have hηb : ‖((k.η ((Clean.prodS X (grp s.1 \ H) : ℝ) / k.Y) : ℝ) : ℂ)‖ ^ 2 ≤ ηm ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hη _) 2
    unfold uvec
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    calc _ ≤ 1 * (1 / (Clean.prodS X (grp s.1 \ H) : ℝ)) * ηm ^ 2 :=
          mul_le_mul (mul_le_mul hg hov (sq_nonneg _) zero_le_one) hηb (sq_nonneg _)
            (by positivity)
      _ = ηm ^ 2 / (Clean.prodS X (grp s.1 \ H) : ℝ) := by ring
      _ ≤ ηm ^ 2 / k.Y := by
          rw [div_le_div_iff₀ hbpos hYpos]
          nlinarith [sq_nonneg ηm]

theorem tenl_ne_zero (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (h : Clean.Tenl X k H s t ≠ 0) :
    Dirty.Good X k s.1 ∧ (k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0) ∧
      ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 ∧
      k.ψ1 (((det (pos s.1).1 (pos t.1).1 / (Clean.prodS X H : ℕ) : ℤ) : ℝ) / k.Y) ≠ 0 := by
  unfold Clean.Tenl Dirty.Psi Dirty.env at h
  by_cases hg : Dirty.Good X k s.1
  · by_cases hd : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0
    · by_cases hdv : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1
      · by_cases hψ : k.ψ1 (((det (pos s.1).1 (pos t.1).1 / (Clean.prodS X H : ℕ) : ℤ) : ℝ) / k.Y) = 0
        · exfalso
          apply h
          simp only [hψ, mul_zero]
          simp
        · exact ⟨hg, hd, hdv, hψ⟩
      · exfalso
        apply h
        simp only [ite_eq_right hdv]
        simp
    · exfalso
      apply h
      simp only [ite_eq_right hd]
      simp
  · exfalso
    apply h
    simp [hg]

end P5
end


-- 原模块 P5Entry
section
/-!
# Classes, sparsity, strip and the entry identity for P5 (`Clean.BlockRed`, node n28)

* `Lam k T0 = (512|T_0|+1) d_0 Y`, `jcl s = ⌊φ(z)/Λ⌋`, `lcl s` = the lines `[z]_p` at the sites of `H`;
* `lcl_eq_of_dvd`, `dvd_of_lcl_eq` : `∏ H ∣ det(z,z') ↔` equal `lcl` (primitive positions, squarefree);
* `jcl_close` : a nonzero entry has `|jcl s - jcl t| ≤ 1` (strict `|φ(z)-φ(z')| < Λ`);
* `strip` : classes with equal lines and `|jcl - jcl_*| ≤ 1` lie in `InStrip z_* D Y (Ct T0)`;
* `entry_eq` : the entry identity `T^enl(s,t) = σ u(s) u(t) E_0((κ,b),(l,a))`.
-/

namespace P5

open Reg Count

noncomputable def Lam (k : Dirty.Kern) (T0 : ℝ) : ℝ := (512 * |T0| + 1) * k.d0 * k.Y

noncomputable def jcl (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : ℤ :=
  ⌊phi X.ρ (pos s.1).1 / Lam k T0⌋

noncomputable def lcl (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : (q : (Dirty.setup X).S) → Option (ZMod q.2.1) :=
  fun q => if q ∈ H then Dirty.lineP q.2.1 (pos s.1).1 else none

theorem val_dvd_prodS (X : Dirty.Data) (H : Finset (Dirty.setup X).S) (q : (Dirty.setup X).S)
    (hq : q ∈ H) : ((Dirty.val (X := X) q : ℕ) : ℤ) ∣ ((Clean.prodS X H : ℕ) : ℤ) := by
  have : Dirty.val (X := X) q ∣ Clean.prodS X H := Finset.dvd_prod_of_mem _ hq
  exact_mod_cast this

theorem lcl_eq_of_dvd (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H)
    (h : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1) : lcl X H s = lcl X H t := by
  funext q
  unfold lcl
  by_cases hq : q ∈ H
  · rw [ite_eq_left hq, ite_eq_left hq]
    exact lineP_eq_of_dvd (val_prime q) (X.Zz.primitive _ (pos s.1).2)
      (X.Zz.primitive _ (pos t.1).2) (dvd_trans (val_dvd_prodS X H q hq) h)
  · rw [ite_eq_right hq, ite_eq_right hq]

theorem dvd_of_lcl_eq (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (h : lcl X H s = lcl X H t) :
    ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 := by
  apply prodS_dvd X hB H
  intro q hq
  have e := congrFun h q
  unfold lcl at e
  rw [ite_eq_left hq, ite_eq_left hq] at e
  exact dvd_of_lineP_eq (val_prime q) e

theorem div_eq_of_dvd' (X : Dirty.Data) (H : Finset (Dirty.setup X).S) (d q : ℤ)
    (hq : d = ((Clean.prodS X H : ℕ) : ℤ) * q) : d / ((Clean.prodS X H : ℕ) : ℤ) = q := by
  rw [hq]
  exact Int.mul_ediv_cancel_left q (by exact_mod_cast (prodS_pos X H).ne')

theorem jcl_close (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (hψ : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y) (s t : Clean.Above (Dirty.setup X) H)
    (h : Clean.Tenl X k H s t ≠ 0) :
    jcl X k T0 H s ≤ jcl X k T0 H t + 1 ∧ jcl X k T0 H t ≤ jcl X k T0 H s + 1 := by
  obtain ⟨_, hD, hdv, hψne⟩ := tenl_ne_zero X k H s t h
  have hYpos : 0 < k.Y := by linarith
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  obtain ⟨q, hq⟩ := hdv
  rw [div_eq_of_dvd' X H _ q hq] at hψne
  have hqb : |(q : ℝ) / k.Y| ≤ T0 := by
    by_contra hc
    exact hψne (hψ _ (lt_of_not_ge hc))
  have hT0 : 0 ≤ T0 := (abs_nonneg _).trans hqb
  have hqY : |(q : ℝ)| ≤ T0 * k.Y := by
    rw [abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos] at hqb
    exact hqb
  have hdetR : ((det (pos s.1).1 (pos t.1).1 : ℤ) : ℝ) = (Clean.prodS X H : ℝ) * q := by
    rw [hq]
    push_cast
    ring
  have hdetb : |((det (pos s.1).1 (pos t.1).1 : ℤ) : ℝ)| ≤ 2 * k.d0 * T0 * k.Y := by
    rw [hdetR, abs_mul, abs_of_pos hDpos]
    calc (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ (Clean.prodS X H : ℝ) * (T0 * k.Y) :=
          mul_le_mul_of_nonneg_left hqY hDpos.le
      _ ≤ 2 * k.d0 * (T0 * k.Y) := mul_le_mul_of_nonneg_right hD.2.le (by positivity)
      _ = 2 * k.d0 * T0 * k.Y := by ring
  have hφ := (phi_det_bounds X.Zz (pos s.1).2 (pos t.1).2).1
  have hΛ : 0 < Lam k T0 := by unfold Lam; positivity
  have hdY : 0 < k.d0 * k.Y := mul_pos hd0 hYpos
  have hlt : |phi X.ρ (pos t.1).1 - phi X.ρ (pos s.1).1| < Lam k T0 := by
    unfold Lam
    rw [abs_of_nonneg hT0]
    nlinarith
  have hlt' : |phi X.ρ (pos s.1).1 / Lam k T0 - phi X.ρ (pos t.1).1 / Lam k T0| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hΛ, div_lt_one hΛ, abs_sub_comm]
    exact hlt
  exact floor_close hlt'

theorem Ct_nonneg (T0 : ℝ) : 0 ≤ Clean.Ct T0 := by unfold Clean.Ct; positivity

theorem strip (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (hB : Dirty.BandHyp X) (hY : 1 ≤ k.Y)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0)
    (s0 s : Clean.Above (Dirty.setup X) H) (hl : lcl X H s0 = lcl X H s)
    (hj1 : jcl X k T0 H s ≤ jcl X k T0 H s0 + 1) (hj2 : jcl X k T0 H s0 ≤ jcl X k T0 H s + 1) :
    Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 := by
  have hYpos : 0 < k.Y := by linarith
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  have hΛ : 0 < Lam k T0 := by unfold Lam; positivity
  have hdv := dvd_of_lcl_eq X hB H s0 s hl
  refine ⟨(pos s.1).2, hdv, ?_⟩
  have h2 : |phi X.ρ (pos s.1).1 / Lam k T0 - phi X.ρ (pos s0.1).1 / Lam k T0| < 2 :=
    close_of_floor hj1 hj2
  have h2' : |phi X.ρ (pos s.1).1 - phi X.ρ (pos s0.1).1| < 2 * Lam k T0 := by
    rw [← sub_div, abs_div, abs_of_pos hΛ, div_lt_iff₀ hΛ] at h2
    exact h2
  have hdet := (phi_det_bounds X.Zz (pos s0.1).2 (pos s.1).2).2
  obtain ⟨q, hq⟩ := hdv
  rw [div_eq_of_dvd' X H _ q hq]
  have hdetR : ((det (pos s0.1).1 (pos s.1).1 : ℤ) : ℝ) = (Clean.prodS X H : ℝ) * q := by
    rw [hq]
    push_cast
    ring
  rw [hdetR, abs_mul, abs_of_pos hDpos] at hdet
  have hCt : Clean.Ct T0 = 512 * (512 * |T0| + 1) := rfl
  have hb1 : (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ Clean.Ct T0 * k.d0 * k.Y := by
    rw [hCt]
    unfold Lam at h2'
    nlinarith
  have hb2 : Clean.Ct T0 * k.d0 * k.Y ≤ Clean.Ct T0 * (Clean.prodS X H : ℝ) * k.Y := by
    have := Ct_nonneg T0
    have : 0 ≤ Clean.Ct T0 * k.Y := mul_nonneg this hYpos.le
    nlinarith [hD.1]
  have hb3 : (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ (Clean.prodS X H : ℝ) * (Clean.Ct T0 * k.Y) := by
    nlinarith
  exact le_of_mul_le_mul_left hb3 hDpos

/-- The entry identity on positions `z = B κ_s`, `z' = B κ_t`. -/
theorem entry_eq (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0) (hY : k.Y ≠ 0)
    (B : Box.Mat) (ε : ℤ)
    (hdet : ∀ k l : Vec, det (Box.act B k) (Box.act B l) = ε * (Clean.prodS X H : ℤ) * det k l ∧
      det (Box.act B k) (Box.act B l) / (Clean.prodS X H : ℤ) = ε * det k l)
    (s t : Clean.Above (Dirty.setup X) H) (κs κt : Vec)
    (hs : (pos s.1).1 = Box.act B κs) (ht : (pos t.1).1 = Box.act B κt)
    (A A' : ℝ) (W : Finset ℤ) (x y : Clean.boxR A A' × W)
    (hx1 : x.1.1 = κs) (hx2 : x.2.1 = ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ))
    (hy1 : y.1.1 = κt) (hy2 : y.2.1 = ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ)) :
    Clean.Tenl X k H s t =
      ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
        uvec X k H s * uvec X k H t * Clean.E0 k A A' ε W x y := by
  have hdv : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 := by
    rw [hs, ht, (hdet κs κt).1]
    exact ⟨ε * det κs κt, by ring⟩
  have hq : det (pos s.1).1 (pos t.1).1 / ((Clean.prodS X H : ℕ) : ℤ) = ε * det κs κt := by
    rw [hs, ht]
    exact (hdet κs κt).2
  have hc : (ε * det κs κt = ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) -
      ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ)) ↔
      (ε * det κs κt - ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) +
        ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ) = 0) := by
    constructor <;> intro h <;> linarith
  have hY' : (k.Y : ℂ) ≠ 0 := by exact_mod_cast hY
  unfold Clean.Tenl Dirty.Psi Dirty.env Clean.E0 uvec
  rw [ite_eq_left hdv, ite_eq_left hD, hq, hx1, hx2, hy1, hy2]
  simp only [hc]
  by_cases hgs : Dirty.Good X k s.1
  · by_cases hgt : Dirty.Good X k t.1
    · rw [ite_eq_left (And.intro hgs hgt), ite_eq_left hgs, ite_eq_left hgt]
      push_cast
      field_simp
    · rw [ite_eq_right (fun h => hgt h.2), ite_eq_right hgt]
      ring
  · rw [ite_eq_right (fun h => hgs h.1), ite_eq_right hgs]
    ring

end P5
end


-- 原模块 P5Main
section
/-!
# P5, the block reduction: proof of `Clean.BlockRed` (node n28)

`T^enl = T_{-1} + T_0 + T_1`, `T_δ` the entries with `jcl t = jcl s + δ` (`jcl_close`). Each `T_δ` is
block diagonal for the classes `f s = (jcl s, lcl s)`, `g t = (jcl t - δ, lcl t)` (`block_bound`); a class
with a good row state `s_*` lies in the strip of `z_*` (`strip`), so `Box.B1` (second conjunct, `Ct T0`)
gives `B, A, A', ε`, and the block is the compression `σ u(s) u(t) E_0(ι s, ι t)` (`entry_eq`,
`compress_bound`), with `σ (η_m²/Y) M ≤ η_m² v_0^{-K} M`.
-/

namespace P5

open Reg Count Matrix

/-- The part of `T^enl` with `jcl t = jcl s + δ`. -/
noncomputable def Tdel (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (δ : ℤ) : Matrix (Clean.Above (Dirty.setup X) H) (Clean.Above (Dirty.setup X) H) ℂ :=
  fun s t => if jcl X k T0 H t = jcl X k T0 H s + δ then Clean.Tenl X k H s t else 0

theorem boxR_mem (A A' : ℝ) (v : Vec) (h1 : |(v.1 : ℝ)| ≤ A) (h2 : |(v.2 : ℝ)| ≤ A') :
    v ∈ Clean.boxR A A' := by
  unfold Clean.boxR
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : -v.1 ≤ ⌊A⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 (by linarith)
  · have : -v.2 ≤ ⌊A'⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 (by linarith)

theorem class_bound (hB1 : Box.B1) (X : Dirty.Data) (k : Dirty.Kern) (v0 ηm T0 M : ℝ)
    (H : Finset (Dirty.setup X).S) [Fintype (Clean.Above (Dirty.setup X) H)]
    [DecidableEq (ℤ × ((q : (Dirty.setup X).S) → Option (ZMod q.2.1)))]
    (hBand : Dirty.BandHyp X) (hv0 : 0 < v0) (hVb : ∀ i, v0 ≤ Dirty.Vb X i)
    (hη : ∀ x, |k.η x| ≤ ηm) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hY : 1 ≤ k.Y) (hM : 0 ≤ M)
    (hShared : Clean.IsShared (Dirty.setup X) H)
    (hE0 : ∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Clean.Cb T0 * k.Y → A ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) →
      A' ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) → (ε = 1 ∨ ε = -1) → IsBound (Clean.E0 k A A' ε W) M)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0)
    (δ : ℤ) (hδ : -1 ≤ δ ∧ δ ≤ 1)
    (c : ℤ × ((q : (Dirty.setup X).S) → Option (ZMod q.2.1)))
    (x : Clean.Above (Dirty.setup X) H → ℂ)
    (hx : ∀ t, (jcl X k T0 H t - δ, lcl X H t) ≠ c → x t = 0) :
    ∑ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
      ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2 ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
  classical
  have hYpos : 0 < k.Y := by linarith
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  by_cases hex : ∃ s0 : Clean.Above (Dirty.setup X) H,
      (jcl X k T0 H s0, lcl X H s0) = c ∧ Dirty.Good X k s0.1
  swap
  · have hz : ∀ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
        ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2 = 0 := by
      intro s hs
      have hfs := (Finset.mem_filter.1 hs).2
      have h0 : (Tdel X k T0 H δ *ᵥ x) s = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero (fun t _ => ?_)
        have : Tdel X k T0 H δ s t = 0 := by
          unfold Tdel
          split_ifs
          · by_contra hne
            exact hex ⟨s, hfs, (tenl_ne_zero X k H s t hne).1⟩
          · rfl
        rw [this, zero_mul]
      rw [h0, norm_zero]
      ring
    rw [Finset.sum_eq_zero hz]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  obtain ⟨s0, hs0c, hs0g⟩ := hex
  obtain ⟨-, hBox⟩ := hB1.2 X k s0.1 (Clean.Ct T0) (Clean.prodS X H) hY (Ct_nonneg T0)
    (prodS_pos X H) hs0g.1 (omission X H hShared s0.1 s0.2) hD.1 hD.2
  obtain ⟨B, A, A', ε, hε, -, hA1, hA'1, hAA', hA8, hA'8, hcover, hdet⟩ := hBox
  let W : Finset ℤ := Finset.univ.image
    (fun s : Clean.Above (Dirty.setup X) H => ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ))
  have hE : IsBound (Clean.E0 k A A' ε W) M := hE0 A A' ε W hA1 hA'1 hAA' hA8 hA'8 hε
  have hbW : ∀ s : Clean.Above (Dirty.setup X) H,
      ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) ∈ W :=
    fun s => Finset.mem_image_of_mem _ (Finset.mem_univ s)
  have hjs0 : jcl X k T0 H s0 = c.1 := congrArg Prod.fst hs0c
  have hls0 : lcl X H s0 = c.2 := congrArg Prod.snd hs0c
  have hstripR : ∀ s : Clean.Above (Dirty.setup X) H, (jcl X k T0 H s, lcl X H s) = c →
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 := by
    intro s hs
    have hj : jcl X k T0 H s = c.1 := congrArg Prod.fst hs
    have hl : lcl X H s = c.2 := congrArg Prod.snd hs
    exact strip X k T0 H hBand hY hD s0 s (hls0.trans hl.symm) (by omega) (by omega)
  have hstripC : ∀ t : Clean.Above (Dirty.setup X) H, (jcl X k T0 H t - δ, lcl X H t) = c →
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos t.1).1 := by
    intro t ht
    have hj : jcl X k T0 H t - δ = c.1 := congrArg Prod.fst ht
    have hl : lcl X H t = c.2 := congrArg Prod.snd ht
    exact strip X k T0 H hBand hY hD s0 t (hls0.trans hl.symm) (by omega) (by omega)
  have hcov : ∀ s : Clean.Above (Dirty.setup X) H,
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 →
      ∃ κ : Vec, (pos s.1).1 = Box.act B κ ∧ |(κ.1 : ℝ)| ≤ A ∧ |(κ.2 : ℝ)| ≤ A' :=
    fun s h => hcover _ h
  choose κ hκ using hcov
  let R := {s : Clean.Above (Dirty.setup X) H // (jcl X k T0 H s, lcl X H s) = c}
  let C := {t : Clean.Above (Dirty.setup X) H // (jcl X k T0 H t - δ, lcl X H t) = c}
  let φr : R → Clean.boxR A A' × W := fun r =>
    (⟨κ r.1 (hstripR r.1 r.2), boxR_mem A A' _ (hκ _ _).2.1 (hκ _ _).2.2⟩, ⟨_, hbW r.1⟩)
  let φc : C → Clean.boxR A A' × W := fun r =>
    (⟨κ r.1 (hstripC r.1 r.2), boxR_mem A A' _ (hκ _ _).2.1 (hκ _ _).2.2⟩, ⟨_, hbW r.1⟩)
  have hφr : Function.Injective φr := by
    intro r1 r2 h
    have h1 : κ r1.1 (hstripR r1.1 r1.2) = κ r2.1 (hstripR r2.1 r2.2) :=
      congrArg (fun p => p.1.1) h
    have h2 : ((Clean.prodS X (grp r1.1.1 \ H) : ℕ) : ℤ) =
        ((Clean.prodS X (grp r2.1.1 \ H) : ℕ) : ℤ) := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply above_ext X hBand H
    · apply Subtype.ext
      rw [(hκ r1.1 (hstripR r1.1 r1.2)).1, (hκ r2.1 (hstripR r2.1 r2.2)).1, h1]
    · exact_mod_cast h2
  have hφc : Function.Injective φc := by
    intro r1 r2 h
    have h1 : κ r1.1 (hstripC r1.1 r1.2) = κ r2.1 (hstripC r2.1 r2.2) :=
      congrArg (fun p => p.1.1) h
    have h2 : ((Clean.prodS X (grp r1.1.1 \ H) : ℕ) : ℤ) =
        ((Clean.prodS X (grp r2.1.1 \ H) : ℕ) : ℤ) := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply above_ext X hBand H
    · apply Subtype.ext
      rw [(hκ r1.1 (hstripC r1.1 r1.2)).1, (hκ r2.1 (hstripC r2.1 r2.2)).1, h1]
    · exact_mod_cast h2
  have hent : ∀ (r : R) (t : C), Tdel X k T0 H δ r.1 t.1 =
      ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
        uvec X k H r.1 * uvec X k H t.1 * Clean.E0 k A A' ε W (φr r) (φc t) := by
    intro r t
    have hj : jcl X k T0 H t.1 = jcl X k T0 H r.1 + δ := by
      have e1 : jcl X k T0 H r.1 = c.1 := congrArg Prod.fst r.2
      have e2 : jcl X k T0 H t.1 - δ = c.1 := congrArg Prod.fst t.2
      omega
    unfold Tdel
    rw [ite_eq_left hj]
    exact entry_eq X k H hD hYpos.ne' B ε hdet r.1 t.1 _ _ (hκ _ _).1 (hκ _ _).1 A A' W _ _
      rfl rfl rfl rfl
  have hrow : ∀ r : R, (Tdel X k T0 H δ *ᵥ x) r.1 = ∑ t : C, Tdel X k T0 H δ r.1 t.1 * x t.1 := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_of_ne (p := fun t => (jcl X k T0 H t - δ, lcl X H t) = c)
      (fun t _ hne => by
        by_contra hc
        exact hne (by rw [hx t hc, mul_zero]))]
    exact Finset.sum_subtype _ (fun t => by simp) _
  have hCx : ∑ t : C, ‖x t.1‖ ^ 2 ≤ normSq x := by
    rw [← Finset.sum_subtype (Finset.univ.filter
      (fun t => (jcl X k T0 H t - δ, lcl X H t) = c)) (fun t => by simp) (fun t => ‖x t‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg _)
  have hV0 : 0 ≤ ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hv0.le.trans (hVb i)))
  have hV1 : ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ ≤ (v0⁻¹) ^ X.K := by
    calc ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ ≤ ∏ _i : Fin X.K, v0⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (hv0.le.trans (hVb i)))
            (fun i _ => inv_anti₀ hv0 (hVb i))
      _ = (v0⁻¹) ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : k.d0 / (Clean.prodS X H : ℝ) ≤ 1 := (div_le_one hDpos).2 hD.1
  have h2 : 0 ≤ k.d0 / (Clean.prodS X H : ℝ) := div_nonneg hd0.le hDpos.le
  have hsa0 : 0 ≤ k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
      (ηm ^ 2 / k.Y) * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 hV0) hYpos.le)
      (div_nonneg (sq_nonneg _) hYpos.le)) hM
  have hsa : k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
      (ηm ^ 2 / k.Y) * M ≤ ηm ^ 2 * (v0⁻¹) ^ X.K * M := by
    have e : k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
        (ηm ^ 2 / k.Y) * M =
        k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * (ηm ^ 2 * M) := by
      field_simp
    rw [e]
    have h3 : 0 ≤ ηm ^ 2 * M := mul_nonneg (sq_nonneg _) hM
    calc k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * (ηm ^ 2 * M)
        ≤ 1 * (v0⁻¹) ^ X.K * (ηm ^ 2 * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hV1 hV0 zero_le_one) h3
      _ = ηm ^ 2 * (v0⁻¹) ^ X.K * M := by ring
  calc ∑ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
        ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2
      = ∑ r : R, ‖(Tdel X k T0 H δ *ᵥ x) r.1‖ ^ 2 :=
        Finset.sum_subtype _ (fun s => by simp) _
    _ = ∑ r : R, ‖∑ t : C,
          ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
            uvec X k H r.1 * uvec X k H t.1 * Clean.E0 k A A' ε W (φr r) (φc t) * x t.1‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hrow r]
        congr 2
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hent r t]
    _ ≤ (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y) ^ 2 *
          (ηm ^ 2 / k.Y) ^ 2 * M ^ 2 * ∑ t : C, ‖x t.1‖ ^ 2 :=
        compress_bound _ M hE φr hφr φc hφc (fun r => uvec X k H r.1) (fun t => uvec X k H t.1)
          (ηm ^ 2 / k.Y) _ (div_nonneg (sq_nonneg _) hYpos.le)
          (fun r => uvec_bound X k H ηm hη hηs hY r.1)
          (fun t => uvec_bound X k H ηm hη hηs hY t.1) (fun t => x t.1)
    _ ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
        refine mul_le_mul ?_ hCx (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
        have hp := pow_le_pow_left₀ hsa0 hsa 2
        calc (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y) ^ 2 *
              (ηm ^ 2 / k.Y) ^ 2 * M ^ 2
            = (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
              (ηm ^ 2 / k.Y) * M) ^ 2 := by ring
          _ ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 := hp

/-- **P5, `Clean.BlockRed`.** -/
theorem blockRed : Clean.BlockRed := by
  intro hB1 X k v0 ηm T0 M H hBand hv0 hVb hη hηs hψ hY hM hShared hE0
  classical
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hβ0 : 0 ≤ ηm ^ 2 * (v0⁻¹) ^ X.K * M := by positivity
  have hgoal : 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * M = 3 * (ηm ^ 2 * (v0⁻¹) ^ X.K * M) := by ring
  rw [hgoal]
  by_cases hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0
  swap
  · have h0 : Clean.Tenl X k H = 0 := by
      ext s t
      by_contra hne
      exact hD (tenl_ne_zero X k H s t hne).2.1
    rw [h0]
    refine ⟨by positivity, fun x => ?_⟩
    have e : normSq ((0 : Matrix (Clean.Above (Dirty.setup X) H)
        (Clean.Above (Dirty.setup X) H) ℂ) *ᵥ x) = 0 := by
      simp [normSq]
    rw [e]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  have hsplit : Clean.Tenl X k H = Tdel X k T0 H (-1) + Tdel X k T0 H 0 + Tdel X k T0 H 1 := by
    ext s t
    simp only [Matrix.add_apply, Tdel]
    by_cases hne : Clean.Tenl X k H s t = 0
    · simp [hne]
    · have hc := jcl_close X k T0 H hψ hY s t hne
      by_cases e1 : jcl X k T0 H t = jcl X k T0 H s + -1
      · have e2 : ¬ jcl X k T0 H t = jcl X k T0 H s + 0 := by omega
        have e3 : ¬ jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
        rw [ite_eq_left e1, ite_eq_right e2, ite_eq_right e3]
        ring
      · by_cases e2 : jcl X k T0 H t = jcl X k T0 H s + 0
        · have e3 : ¬ jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
          rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right e3]
          ring
        · have e3 : jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
          rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left e3]
          ring
  rw [hsplit]
  have hδb : ∀ δ : ℤ, -1 ≤ δ ∧ δ ≤ 1 → ∀ x, normSq (Tdel X k T0 H δ *ᵥ x) ≤
      (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
    intro δ hδ
    apply block_bound (Tdel X k T0 H δ) (fun s => (jcl X k T0 H s, lcl X H s))
      (fun t => (jcl X k T0 H t - δ, lcl X H t)) _ (sq_nonneg _)
    · intro s t hst
      unfold Tdel at hst
      split_ifs at hst with hj
      · have hl := lcl_eq_of_dvd X H s t (tenl_ne_zero X k H s t hst).2.2.1
        simp only [Prod.mk.injEq]
        exact ⟨by omega, hl⟩
      · exact absurd rfl hst
    · intro c x hx
      exact class_bound hB1 X k v0 ηm T0 M H hBand hv0 hVb hη hηs hY hM hShared hE0 hD δ hδ c x hx
  exact isBound_add3 _ _ _ _ hβ0 (hδb (-1) (by norm_num)) (hδb 0 (by norm_num))
    (hδb 1 (by norm_num))

end P5
end


-- 原模块 CmpIdent336
section
namespace Short336
open MeasureTheory Set

lemma measurable_dZ : Measurable Dirty.dZ := by
  change Measurable (fun x : ℝ => |x - (round x : ℝ)|)
  simp only [round_eq]
  exact (measurable_id.sub
    ((measurable_of_countable ((↑) : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_id.add measurable_const)))).abs

lemma measurable_M1 (L A0 Y : ℝ) : MeasurableSet (Dirty.M1 L A0 Y) := by
  simp only [Dirty.M1, setOf_and, setOf_exists]
  refine measurableSet_Ici.inter (measurableSet_Iio.inter ?_)
  refine MeasurableSet.iUnion (fun kk => MeasurableSet.iUnion (fun h => ?_))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter
      (measurableSet_le (measurable_dZ.comp (measurable_id.sub measurable_const))
        measurable_const)))

lemma M1_subset (L A0 Y : ℝ) : Dirty.M1 L A0 Y ⊆ Ico 0 1 :=
  fun _ h => ⟨h.1, h.2.1⟩

lemma char_eq (n : ℤ) :
    (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
      fun θ => CleanC2.e (θ * (n : ℝ)) := by
  funext θ
  simp only [CleanC2.e, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

theorem cmpIdent : Clean.CmpIdent := by
  intro L A0 Y n
  have hf : IntegrableOn
      (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)))
      (Ico 0 1) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ico_subset_Icc_self
    fun_prop
  rw [setIntegral_sdiff (measurable_M1 L A0 Y) hf (M1_subset L A0 Y)]
  unfold Dirty.cmpM1
  rw [char_eq, C2P.integral_char]

end Short336
end


-- 原模块 RV334Root
section
/-!
# Verification review: the frozen root `Clean.C3` (n30) from its seven frozen pieces.

Written independently of the executor's `Composition.lean`. The theorem assumes exactly the
frozen statements of n19, n20, n21, n22, n25, n28, n29, in that order, and nothing else.
-/

namespace RV334

open Reg Matrix

/-- The final comparison of constants: `a δ + b e ≤ (a + b)(δ + e)` for nonnegative reals. -/
theorem scalar_le (a b δ e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    a * δ + b * e ≤ (a + b) * (δ + e) := by
  nlinarith [mul_nonneg ha he, mul_nonneg hb hδ]

theorem c3_of_pieces (h0 : Clean.BoundOps) (h1 : Clean.Compress) (h2 : Clean.SharedDecomp)
    (h3 : Clean.EnlErr) (h4 : Clean.CmpBound) (h5 : Clean.BlockRed) (h6 : Clean.E0Bound) :
    Clean.C3 := by
  intro hT1 hB1 hNB X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL hA0
    hηs hψs hrep B
  -- Signs, all from the root's premises.
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hG0 : 0 ≤ G0 :=
    le_trans (MeasureTheory.integral_nonneg (fun v => norm_nonneg (g v))) hrep.2.2.1
  have hG1 : 0 ≤ G1 := by
    have h := hrep.2.2.2 1 one_pos
    rw [div_one] at h
    exact le_trans (MeasureTheory.integral_nonneg (fun v => norm_nonneg (g v))) h
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < k.Y := by linarith
  have hfpos : 0 < f := by linarith
  have hlog : 0 < Real.log (2 * k.Y) := Real.log_pos (by linarith)
  have hLA : 0 < L ^ (-A0) := Real.rpow_pos_of_pos hLpos _
  have hYA : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hYpos _
  have hq : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hLpos.le _
  have hδ0 : 0 ≤ L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    have := mul_pos hLA hlog
    have := mul_pos hYA hlog
    linarith
  have he0 : 0 ≤ (1 + L ^ (3 * A0)) * f⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.mpr hfpos.le)
  have hCb : 0 ≤ Clean.Cb T0 := by
    unfold Clean.Cb Box.boxConstant
    positivity
  have hCone : 0 ≤ Clean.Cone (Clean.Cb T0) G0 G1 := by
    unfold Clean.Cone
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hpre : 0 ≤ 3 * ηm ^ 2 * (v0⁻¹) ^ X.K :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ηm)) (pow_nonneg (inv_nonneg.mpr hv0.le) _)
  have ha0 : 0 ≤ 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1 :=
    mul_nonneg hpre hCone
  have hb0 : 0 ≤ Clean.Cschur X.K v0 ηm ψm T0 := by
    unfold Clean.Cschur
    have h1' : (0 : ℝ) ≤ (X.K : ℝ) := Nat.cast_nonneg _
    have h2' : (0 : ℝ) ≤ 2 * |T0| + 1 := by positivity
    have h3' : (0 : ℝ) ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
    have h4' : (0 : ℝ) ≤ ηm ^ 2 := sq_nonneg ηm
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1') h2') h4')
      hψm) h3'
  -- The common bound for every `E0` that `BlockRed` asks for, from `E0Bound` at `Cbox = Cb T0`.
  have hM0 : 0 ≤ Clean.Cone (Clean.Cb T0) G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) :=
    mul_nonneg hCone hδ0
  have hE0 : ∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Clean.Cb T0 * k.Y → A ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) →
      A' ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) → (ε = 1 ∨ ε = -1) →
      IsBound (Clean.E0 k A A' ε W) (Clean.Cone (Clean.Cb T0) G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) := by
    intro A A' ε W hA hA' hAA hA8 hA'8 hε
    exact h6 hNB k L A0 G0 G1 (Clean.Cb T0) A A' g ε W hcmp hL hA0 hY hrep hA hA' hAA hA8 hA'8 hε
  -- The comparison-coefficient premise of `EnlErr`, from `CmpBound` and `k.cmp = cmpM1`.
  have hcmpB : ∀ n : ℤ, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y := by
    intro n
    rw [hcmp]
    exact h4 L A0 k.Y n hL hA0 hY
  -- `JoinedSupport` for the paper's matrix, from the definition of `AAAof`.
  have hJS : JoinedSupport (Dirty.setup X)
      (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) := by
    intro s t hst
    by_contra hj
    apply hst
    simp [Dirty.AAAof, hj]
  -- The constant of the root and its nonnegativity.
  have hQ0 : 0 ≤ Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
        (1 + L ^ (3 * A0)) * f⁻¹) := by
    unfold Clean.Cclean
    exact mul_nonneg (add_nonneg ha0 hb0) (add_nonneg hδ0 he0)
  -- At every shared `H`: `TH = Tenl - (Tenl - TH)`, `BlockRed` + `EnlErr` + `BoundOps`.
  have hTH : ∀ H : Finset (Dirty.setup X).S, Clean.IsShared (Dirty.setup X) H →
      IsBound (Clean.TH (Dirty.setup X)
          (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H)
        (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹)) := by
    intro H hH
    have hT := h5 hB1 X k v0 ηm T0 _ H hBand hv0 hV hη hηs hψs hY hM0 hH hE0
    have hE := h3 hT1 X k L A0 f v0 ηm ψm T0 H hBand hv0 hV hf hw hη hψ hY hψs hcmpB hH
    have hsub := h0.1 _ _ _ _ _ _ hT hE
    rw [sub_sub_cancel] at hsub
    refine h0.2 _ _ _ _ _ hsub ?_
    have key := scalar_le (3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1)
      (Clean.Cschur X.K v0 ηm ψm T0)
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))
      ((1 + L ^ (3 * A0)) * f⁻¹) ha0 hb0 hδ0 he0
    unfold Clean.Cclean
    calc 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * (Clean.Cone (Clean.Cb T0) G0 G1 *
            (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) +
          Clean.Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹
        = 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * Clean.Cone (Clean.Cb T0) G0 G1 *
            (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) +
          Clean.Cschur X.K v0 ηm ψm T0 * ((1 + L ^ (3 * A0)) * f⁻¹) := by ring
      _ ≤ _ := key
  -- `SharedDecomp` then `Compress`.
  have hN := h2 (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k))
    _ hQ0 hJS hTH
  exact h1 (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) B _ hN

end RV334
end


-- 原模块 E0Proof
section
/-!
unit: `CleanC1.C1 → CleanC2.C2 → Clean.CmpIdent → Clean.E0Bound`.
Local check only (not the stage gate).
-/

open MeasureTheory Reg Matrix

namespace E0P

theorem isBound_reindex {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β)
    (N : Matrix β β ℂ) (c : ℝ) (h : IsBound N c) :
    IsBound (fun i j => N (σ i) (σ j) : Matrix α α ℂ) c := by
  refine ⟨h.1, fun x => ?_⟩
  have key : ∀ i, ((fun i j => N (σ i) (σ j) : Matrix α α ℂ) *ᵥ x) i
      = (N *ᵥ (x ∘ σ.symm)) (σ i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Function.comp]
    exact Fintype.sum_equiv σ _ _ (fun j => by simp)
  have h1 : normSq ((fun i j => N (σ i) (σ j) : Matrix α α ℂ) *ᵥ x) = normSq (N *ᵥ (x ∘ σ.symm)) := by
    unfold normSq
    exact Fintype.sum_equiv σ _ _ (fun i => by rw [key i])
  have h2 : normSq (x ∘ σ.symm) = normSq x := by
    unfold normSq
    exact Fintype.sum_equiv σ.symm _ _ (fun j => by simp)
  rw [h1, ← h2]
  exact h.2 _

theorem isBound_smul {m n : Type} [Fintype m] [Fintype n] (r : ℝ) (hr : 0 ≤ r)
    (N : Matrix m n ℂ) (c : ℝ) (h : IsBound N c) :
    IsBound (fun i j => (r : ℂ) * N i j : Matrix m n ℂ) (r * c) := by
  refine ⟨mul_nonneg hr h.1, fun x => ?_⟩
  have key : ∀ i, ((fun i j => (r : ℂ) * N i j : Matrix m n ℂ) *ᵥ x) i = (r : ℂ) * (N *ᵥ x) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h1 : normSq ((fun i j => (r : ℂ) * N i j : Matrix m n ℂ) *ᵥ x) = r ^ 2 * normSq (N *ᵥ x) := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [key i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1]
  have := h.2 x
  calc r ^ 2 * normSq (N *ᵥ x) ≤ r ^ 2 * (c ^ 2 * normSq x) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg r)
    _ = (r * c) ^ 2 * normSq x := by ring

theorem isBound_mono {m n : Type} [Fintype m] [Fintype n] (N : Matrix m n ℂ) (c c' : ℝ)
    (h : IsBound N c) (hc : c ≤ c') : IsBound N c' := by
  refine ⟨le_trans h.1 hc, fun x => ?_⟩
  have hx : 0 ≤ normSq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : c ^ 2 ≤ c' ^ 2 := pow_le_pow_left₀ h.1 hc 2
  exact le_trans (h.2 x) (mul_le_mul_of_nonneg_right hsq hx)

/-- κ ↦ (κ.1, κ.2). -/
def sig1 (A A' : ℝ) : Clean.boxR A A' ≃ CleanC1.R A A' where
  toFun κ := (⟨κ.1.1, (Finset.mem_product.1 κ.2).1⟩, ⟨κ.1.2, (Finset.mem_product.1 κ.2).2⟩)
  invFun u := ⟨(u.1.1, u.2.1), Finset.mem_product.2 ⟨u.1.2, u.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- κ ↦ (κ.2, κ.1): the box with sides swapped. -/
def sig2 (A A' : ℝ) : Clean.boxR A A' ≃ CleanC1.R A' A where
  toFun κ := (⟨κ.1.2, (Finset.mem_product.1 κ.2).2⟩, ⟨κ.1.1, (Finset.mem_product.1 κ.2).1⟩)
  invFun u := ⟨(u.2.1, u.1.1), Finset.mem_product.2 ⟨u.2.2, u.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem measurable_dZ : Measurable Dirty.dZ := by
  unfold Dirty.dZ
  have : (fun x : ℝ => |x - (round x : ℝ)|) = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; rw [round_eq]
  rw [this]
  have hf : Measurable (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  exact (measurable_id.sub hf).abs

theorem measurableSet_M1 (L A0 Y : ℝ) : MeasurableSet (Dirty.M1 L A0 Y) := by
  have hset : Dirty.M1 L A0 Y = ({θ : ℝ | 0 ≤ θ} ∩ {θ | θ < 1}) ∩
      ⋃ kk : ℕ, ⋃ h : ℤ, ({_θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        {θ : ℝ | Dirty.dZ (θ - h / kk) ≤ 2 * L ^ A0 / Y}) := by
    ext θ
    simp only [Dirty.M1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, and_assoc]
  rw [hset]
  refine (measurableSet_le measurable_const measurable_id |>.inter
    (measurableSet_lt measurable_id measurable_const)).inter ?_
  refine MeasurableSet.iUnion (fun kk => MeasurableSet.iUnion (fun h => ?_))
  exact (MeasurableSet.const _).inter
    (measurableSet_le (measurable_dZ.comp (measurable_id.sub_const _)) measurable_const)

theorem main (hC1 : CleanC1.C1) (hC2 : CleanC2.C2) (hId : Clean.CmpIdent) : Clean.E0Bound := by
  intro hNB k L A0 G0 G1 Cbox A A' g ε W hcmp hL hA0 hY hψ hA hA' hAA hA8 hA'8 hε
  -- data
  let S : Set ℝ := Set.Ico (0 : ℝ) 1 \ Dirty.M1 L A0 k.Y
  let F : ℝ → Matrix (Clean.boxR A A') (Clean.boxR A A') ℂ := fun θ κ l =>
    ((k.Y⁻¹ * k.ψ1 (((ε * Count.det κ.1 l.1 : ℤ) : ℝ) / k.Y) : ℝ) : ℂ) *
      CleanC2.e (θ * ((ε * Count.det κ.1 l.1 : ℤ) : ℝ))
  -- Step 4: E0 = E W S F
  have hE : Clean.E0 k A A' ε W = CleanC2.E W S F := by
    funext x y
    simp only [Clean.E0, CleanC2.E, CleanC2.phase, CleanC2.e, F]
    rw [hcmp, hId L A0 k.Y (ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1), ← integral_const_mul]
    refine setIntegral_congr_fun (by
      exact (measurableSet_Ico.diff (measurableSet_M1 L A0 k.Y))) (fun θ _ => ?_)
    rw [show ∀ c a b : ℂ, c * Complex.exp a * Complex.exp b = c * Complex.exp (a + b) from
      fun c a b => by rw [mul_assoc, ← Complex.exp_add]]
    congr 2
    push_cast
    ring
  -- Step 1: signs
  have hYpos : 0 < k.Y := lt_of_lt_of_le one_pos hY
  have hCpos : 0 < Cbox := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ A * A' := one_le_mul_of_one_le_of_one_le hA hA'
    have h2 : Cbox * k.Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hYpos.le
    linarith
  have hG0 : 0 ≤ G0 := le_trans (integral_nonneg (fun v => norm_nonneg (g v))) hψ.2.2.1
  have hG1 : 0 ≤ G1 := by
    have := hψ.2.2.2 1 one_pos
    rw [div_one] at this
    exact le_trans (integral_nonneg (fun v => norm_nonneg (g v))) this
  have hlog : 0 < Real.log (2 * k.Y) := Real.log_pos (by linarith)
  have hdec : 0 < L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    have a1 : 0 < L ^ (-A0) := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL) _
    have a2 : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hYpos _
    positivity
  have hCone : 0 ≤ Clean.Cone Cbox G0 G1 := by
    unfold Clean.Cone; positivity
  have hC1le : CleanC1.C1const Cbox G0 G1 ≤ Clean.Cone Cbox G0 G1 := by
    unfold CleanC1.C1const Clean.Cone
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Cbox + 1) hG0, mul_nonneg hCpos.le hG1, hG1]
  have hdecay : CleanC1.decay k.Y L A0 =
      L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) := by
    unfold CleanC1.decay
    norm_num
  have h08 : (0.8 : ℝ) = 4 / 5 := by norm_num
  rw [h08] at hA8 hA'8
  -- Step 2: Outside
  have hOut : ∀ θ ∈ S, CleanC1.Outside L A0 k.Y θ := by
    intro θ hθ kk hk1 hkL h hgcd
    by_contra hcon
    apply hθ.2
    exact ⟨hθ.1.1, hθ.1.2, kk, h, hk1, hkL, hgcd, not_lt.mp hcon⟩
  -- Step 5: pointwise bound
  have hFb : ∀ θ ∈ S, IsBound (F θ)
      (Clean.Cone Cbox G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) := by
    intro θ hθ
    have hconst : k.Y⁻¹ * (CleanC1.C1const Cbox G0 G1 * k.Y * CleanC1.decay k.Y L A0)
        ≤ Clean.Cone Cbox G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) := by
      rw [hdecay]
      have : k.Y⁻¹ * (CleanC1.C1const Cbox G0 G1 * k.Y *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y))) =
          CleanC1.C1const Cbox G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hC1le hdec.le
    rcases hε with rfl | rfl
    · have hW := hC1.2 hNB Cbox G0 G1 k.Y L A0 A A' θ k.ψ1 g
        ⟨hY, hL, hA0, hA, hA', hAA, hA8, hA'8, hOut θ hθ, hψ⟩
      have hR := isBound_smul k.Y⁻¹ (inv_nonneg.2 hYpos.le) _ _
        (isBound_reindex (sig1 A A') _ _ hW)
      have hF : F θ = (fun i j => ((k.Y⁻¹ : ℝ) : ℂ) *
          (CleanC1.W k.Y θ A A' k.ψ1) ((sig1 A A') i) ((sig1 A A') j)) := by
        funext κ l
        simp only [F, CleanC1.W, CleanC1.kernel, CleanC1.det, sig1, Equiv.coe_fn_mk, Count.det,
          CleanC2.e, BoxB3.e, one_mul]
        push_cast
        ring
      rw [hF]
      exact isBound_mono _ _ _ hR hconst
    · have hW := hC1.2 hNB Cbox G0 G1 k.Y L A0 A' A θ k.ψ1 g
        ⟨hY, hL, hA0, hA', hA, by rw [mul_comm]; exact hAA, hA'8, hA8, hOut θ hθ, hψ⟩
      have hR := isBound_smul k.Y⁻¹ (inv_nonneg.2 hYpos.le) _ _
        (isBound_reindex (sig2 A A') _ _ hW)
      have hF : F θ = (fun i j => ((k.Y⁻¹ : ℝ) : ℂ) *
          (CleanC1.W k.Y θ A' A k.ψ1) ((sig2 A A') i) ((sig2 A A') j)) := by
        funext κ l
        simp only [F, CleanC1.W, CleanC1.kernel, CleanC1.det, sig2, Equiv.coe_fn_mk, Count.det,
          CleanC2.e, BoxB3.e]
        have hd : ((-1 * (κ.1.1 * l.1.2 - κ.1.2 * l.1.1) : ℤ) : ℝ)
            = ((κ.1.2 * l.1.1 - κ.1.1 * l.1.2 : ℤ) : ℝ) := by push_cast; ring
        rw [hd]
        push_cast
        ring
      rw [hF]
      exact isBound_mono _ _ _ hR hconst
  -- Step 3 and conclusion via C2
  have hM0 : 0 ≤ Clean.Cone Cbox G0 G1 *
      (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)) :=
    mul_nonneg hCone hdec.le
  have hmeas : MeasurableSet S := measurableSet_Ico.diff (measurableSet_M1 L A0 k.Y)
  have hsub : S ⊆ Set.Icc 0 1 := fun θ hθ => ⟨hθ.1.1, hθ.1.2.le⟩
  have hcont : ∀ κ l : Clean.boxR A A', ContinuousOn (fun θ : ℝ => F θ κ l) S := by
    intro κ l
    apply Continuous.continuousOn
    simp only [F, CleanC2.e]
    fun_prop
  rw [hE]
  exact hC2.2 (Clean.boxR A A') W S F _ hM0 hmeas hsub hcont hFb

end E0P

/-- The statement checked, with its axioms. -/
theorem E0Bound_of_C1_C2_CmpIdent :
    CleanC1.C1 → CleanC2.C2 → Clean.CmpIdent → Clean.E0Bound := E0P.main
end


-- 原模块 AuditClean
section
/-!
Outside audit of Clean, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order). Nothing is assumed.
-/

namespace AuditClean

theorem c1 : CleanC1.C1 := C1P332.c1
theorem c2 : CleanC2.C2 := C2P.main

theorem cmpIdent : Clean.CmpIdent := Short336.cmpIdent
theorem e0Bound : Clean.E0Bound := E0Bound_of_C1_C2_CmpIdent c1 c2 cmpIdent
theorem boundOps : Clean.BoundOps := Short336.boundOps
theorem compress : Clean.Compress := Compress330.compress
theorem sharedDecomp : Clean.SharedDecomp := P2.sharedDecomp
theorem enlErr : Clean.EnlErr := Clean.Enl.enlErr
theorem cmpBound : Clean.CmpBound := Short336.cmpBound
theorem blockRed : Clean.BlockRed := P5.blockRed

theorem c3 : Clean.C3 :=
  RV334.c3_of_pieces boundOps compress sharedDecomp enlErr cmpBound blockRed e0Bound

end AuditClean
end


-- 原模块 AuditCleanCompose
section
/-!
Outside audit of Clean, part 2: the four closed LWW stages composed.

* `clean_closed`: lem:clean (C3) with its three named hypotheses `Count.T1`, `Box.B1`, `BoxB3.NormBound`
 supplied by the closed proofs of Dirty and Box.
* `env_abs_le`, `psiComp_bound`, `psiComp_support`: the two kernel facts that Dirty's `DirtyNorm`
 takes as hypotheses (|Ψ^comp| ≤ Cc L^{3A_0}/Y and Ψ^comp ≠ 0 ⇒ |t| ≤ Ct Y), proved for the paper's
 `cmpM1` from C3's own hypotheses with `Cc = 4 η_m² ψ_m` and `Ct = |T_0|` (using the closed piece
 `Clean.CmpBound`, the measure of M₁).
* `moment_final`: the starting inequality of thm:moment (lines 815–817) for the paper's matrix, whose
 hypotheses are only the paper's standing assumptions of line 640 (as in C3) and the representation of
 ψ₁; no matrix input and no kernel fact is left as a hypothesis.
-/

open Reg Count Dirty

namespace AuditCleanCompose

theorem clean_closed (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1) (B : ℕ) :
    IsBound (MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) ∅ ∅ B)
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
          (1 + L ^ (3 * A0)) * f⁻¹)) :=
  AuditClean.c3 AuditDirty.t1 AuditBox.b1 AuditBox.b3.2.2.2 X k L A0 f v0 ηm ψm T0 G0 G1 g
    hcmp hBand hv0 hV hf hw hη hψ hY hL hA0 hηs hψs hrep B

theorem env_abs_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : (0 : ℝ) ≤ ηm ^ 2 * ψm := mul_nonneg (pow_nonneg hηm 2) hψm
  unfold env
  split_ifs with hdvd hind
  · obtain ⟨h1, h2⟩ := hind
    have hd0 : 0 < k.d0 := by
      by_contra hc
      push Not at hc
      have : (0 : ℝ) ≤ (Dd : ℝ) := Nat.cast_nonneg _
      linarith
    have hDd : (0 : ℝ) < (Dd : ℝ) := lt_of_lt_of_le hd0 h1
    have hq : |k.d0 / (Dd : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos hd0 hDd)]
      exact (div_le_one hDd).2 h1
    simp only [mul_one, abs_mul]
    have e1 := hη ((a : ℝ) / k.Y)
    have e2 := hη ((b : ℝ) / k.Y)
    have e3 := hψ (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y)
    have s1 : |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| ≤ 1 * ηm :=
      mul_le_mul hq e1 (abs_nonneg _) zero_le_one
    have s2 : |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| ≤ 1 * ηm * ηm :=
      mul_le_mul s1 e2 (abs_nonneg _) (by linarith)
    have s3 := mul_le_mul s2 e3 (abs_nonneg _) (by nlinarith)
    calc _ ≤ 1 * ηm * ηm * ψm := s3
      _ = ηm ^ 2 * ψm := by ring
  · simp only [mul_zero, zero_mul, abs_zero]
    exact h0
  · simp only [abs_zero]
    exact h0

theorem psiComp_bound (k : Kern) (L A0 ηm ψm : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) :
    ∀ (z z' : Vec) (Dd a b : ℕ),
      ‖PsiComp k z z' Dd a b‖ ≤ (4 * ηm ^ 2 * ψm) * L ^ (3 * A0) / k.Y := by
  intro z z' Dd a b
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  unfold PsiComp
  rw [hcmp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc := AuditClean.cmpBound L A0 k.Y (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ)) hL hA0 hY
  have he := env_abs_le k ηm ψm hη hψ z z' Dd a b
  calc |env k z z' Dd a b| * ‖cmpM1 L A0 k.Y (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖
      ≤ (ηm ^ 2 * ψm) * (4 * L ^ (3 * A0) / k.Y) :=
        mul_le_mul he hc (norm_nonneg _) (mul_nonneg (pow_nonneg hηm 2) hψm)
    _ = (4 * ηm ^ 2 * ψm) * L ^ (3 * A0) / k.Y := by ring

theorem psiComp_support (k : Kern) (T0 : ℝ) (hY : 1 ≤ k.Y) (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) :
    ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y := by
  intro z z' Dd a b h
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have henv : env k z z' Dd a b ≠ 0 := by
    intro h0
    apply h
    simp [PsiComp, h0]
  have hpsi : k.ψ1 (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y) ≠ 0 := by
    intro h0
    apply henv
    unfold env
    split_ifs <;> simp [h0]
  have hle : |((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y| ≤ T0 := by
    by_contra hc
    push Not at hc
    exact hpsi (hψs _ hc)
  rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hle
  calc |((det z z' / (Dd : ℤ) : ℤ) : ℝ)| ≤ T0 * k.Y := hle
    _ ≤ |T0| * k.Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le

theorem moment_final (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (R : ℕ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    ‖moment (setup X) (AuditCompose.AAA X k) R‖ ≤
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R) ^ (2 * R) :=
  AuditBoxCompose.moment_bound_clean_only X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0| _ R
    hBand hv0 hV hf hw hη hψ hY (lt_of_lt_of_le zero_lt_one hL) (abs_nonneg _)
    (psiComp_bound k L A0 ηm ψm hcmp hη hψ hY hL hA0) (psiComp_support k T0 hY hψs) hB heps
    (clean_closed X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL hA0 hηs hψs hrep
      (X.K * R))

end AuditCleanCompose
end


-- 原模块 MainM1
section
/-!
# M1 of Main: the nonnegativity of `M_R`

the paper (sha256 306c6a03fb491f70...), line 676: the `0 ≤` of (eq:main), with `M_R` as
defined at line 669. RegDefs.lean is Core's frozen file, imported byte for byte
(sha256 cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45). `Reg.moment` is used
exactly as defined there, with no new definition of it:
`Reg.moment D AAA R = (card Ω)⁻¹ * ∑ ω, star u_ω ⬝ᵥ ((A_ω * A_ωᴴ) ^ R *ᵥ u_ω)`,
the paper's `M_R = E_ω ⟨u_ω, (A_ω A_ω^*)^R u_ω⟩`, `E_ω` the uniform average over `Ω`.

Statements, four small setups and closed pins only; no proofs.
-/

namespace MainM1

open Matrix

/-- **M1** (line 676, the `0 ≤` of (eq:main); `M_R` as at line 669). For every setup `D`, every
complex matrix `AAA` on its states and every `R : ℕ` (`R = 0` included), `M_R` is a nonnegative
real: its imaginary part is `0` and its real part is `≥ 0`. There is no hypothesis on `D` (any `V`,
`V i ≤ 0` included; `State` may be empty), on `AAA` or on `R`. -/
def M1 : Prop :=
  ∀ (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ),
    (Reg.moment D AAA R).im = 0 ∧ 0 ≤ (Reg.moment D AAA R).re

/-- One state and one point of `Ω`: `K = 1`, `J = 1`, the two sites of `Fin 2` in the one band,
one line at each site, one position (the root), `V = 1`. Then `C = ((1 ^ 2)⁻¹ * 2!) ^ (1/2) = √2`,
and every matrix on the one state is a scalar `c • 1`. -/
def one : Reg.Setup where
  K := 1
  J := 1
  S := Fin 2
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- One state and two points of `Ω`: `K = 1`, `J = 0`, one site with the two lines of `Fin 2`, one
position (the root) whose line at the site is `0`, `V = 1`. Then `C = 1`, and `Π_ω` keeps the state
iff `ω` is the line `0`. -/
def two : Reg.Setup where
  K := 1
  J := 0
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 2
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- The edge `V ≤ 0`: one site, one line, one position, `J = 0` and `V = -1`, so that `C` is the
`Real.sqrt` of `((-1) ^ 1)⁻¹ * 1! = -1`, which is `0`. -/
def negV : Reg.Setup where
  K := 1
  J := 0
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => -1

/-- The edge of an empty `State`: the one band has one site and `J + 1 = 2`, so no `G` exists. -/
def noState : Reg.Setup where
  K := 1
  J := 1
  S := Fin 1
  band := fun _ => 0
  L := fun _ => Fin 1
  Pos := Fin 1
  root := 0
  line := fun _ _ => 0
  V := fun _ => 1

/-- Closed pins on the four setups.
* `one`: one state, one `ω`, `C = √2`, and `M_R = 2 * |c| ^ (2R)` for `AAA = c • 1` and every `R`
 (so `(A A^*)^R` with the conjugate transpose: `c = I` gives `2`, where `A A^T` would give `-2`;
 `R = 0` gives `⟨u, u⟩ = C ^ 2 = 2` for every `c`, `c = 0` included).
* `two`: `|Ω| = 2`, `C = 1`, and `M_1 = 1/2` for `AAA = 1`: the uniform average over `Ω` (the
 factor `(card Ω)⁻¹`) of `‖Π_ω u‖ ^ 2`, which is `1` at one `ω` and `0` at the other.
* `negV` (`V = -1`): `C = 0` and `M_R = 0` for every `AAA` and `R`.
* `noState`: no state, and `M_R = 0` for every `AAA` and `R`. -/
def Pins : Prop :=
  Fintype.card (Reg.State one) = 1 ∧ Fintype.card (Reg.Omega one) = 1 ∧
  Reg.C one = Real.sqrt 2 ∧
  (∀ (c : ℂ) (R : ℕ), Reg.moment one (c • 1) R = 2 * ((Complex.normSq c : ℝ) : ℂ) ^ R) ∧
  Reg.moment one (Complex.I • 1) 1 = 2 ∧
  Fintype.card (Reg.State two) = 1 ∧ Fintype.card (Reg.Omega two) = 2 ∧
  Reg.C two = 1 ∧ Reg.moment two 1 1 = 1 / 2 ∧
  Reg.C negV = 0 ∧
  (∀ (AAA : Matrix (Reg.State negV) (Reg.State negV) ℂ) (R : ℕ), Reg.moment negV AAA R = 0) ∧
  Fintype.card (Reg.State noState) = 0 ∧
  (∀ (AAA : Matrix (Reg.State noState) (Reg.State noState) ℂ) (R : ℕ),
    Reg.moment noState AAA R = 0)

/-- **M1NonVac**: the pins, and a setup in the paper's ranges (`K ≥ 1`, `J ≥ 1` and `V_i > 0`,
line 640), a matrix and `R ≥ 1` with `M_R ≠ 0`. -/
def M1NonVac : Prop :=
  Pins ∧
  ∃ (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ),
    1 ≤ R ∧ 1 ≤ D.K ∧ 1 ≤ D.J ∧ (∀ i, 0 < D.V i) ∧ Reg.moment D AAA R ≠ 0

end MainM1
end


-- 原模块 M1Proof
section
/-!
Proof of the frozen `MainM1.M1`: `(A_ω A_ωᴴ) ^ R` is positive semidefinite, so each
`star u_ω ⬝ᵥ ((A_ω A_ωᴴ) ^ R *ᵥ u_ω)` is `≥ 0` in the order of `ℂ`; the sum keeps this and so does the
factor `(card Ω)⁻¹`, a nonnegative real. `0 ≤ z` in `ℂ` is `0 ≤ z.re ∧ 0 = z.im`.
-/

open Matrix
open scoped ComplexOrder

namespace MainM1

theorem moment_nonneg (D : Reg.Setup) (AAA : Matrix (Reg.State D) (Reg.State D) ℂ) (R : ℕ) :
    0 ≤ Reg.moment D AAA R := by
  unfold Reg.moment
  refine mul_nonneg ?_ (Finset.sum_nonneg fun ω _ => ?_)
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact ((posSemidef_self_mul_conjTranspose _).pow R).dotProduct_mulVec_nonneg _

theorem m1 : M1 := by
  intro D AAA R
  have h := Complex.nonneg_iff.mp (moment_nonneg D AAA R)
  exact ⟨h.2.symm, h.1⟩

end MainM1
end


-- 原模块 MainM2
section
/-!
Frozen M2 for Main, the paper 640, 674-676, 815-816.
No custom numeric definitions: P, heps, and the concluding bound are inline in
exactly the stage goal's forms. All divisions are total field division;
all powers with real exponent use Real.rpow, and ^ K and ^ (2 * R) are natural
powers. The pins are conclusions, not hypotheses. They include the excluded
R = 0 case, where the zero base root would be 1, not 0.

Cmain and L0 are chosen after all fixed data and before L,f,Y,J,R,M. There is
no added hypothesis L >= 1: the proof may choose L0 >= 1. There is no upper
bound on f. M2NonVac quantifies an arbitrary L0 as well as Lstar, so it works
for whichever threshold the proof of M2 chooses. It asserts every input
hypothesis, including a nonzero M satisfying the actual inline moment bound.
-/

namespace MainM2

/-- M2, including closed convention pins, then (i) heps and (ii) the main bound. -/
def M2 : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (K : ℕ) (A0 C theta cY ctheta Cl Cd : ℝ),
    1 ≤ K → 0 < A0 → 0 < C → 0 < theta → theta < 1 →
    0 < cY → 0 < ctheta → 0 ≤ Cl → 0 ≤ Cd →
    ∃ Cmain L0 : ℝ, ∀ (L f Y : ℝ) (J R : ℕ),
      L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C →
      (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ Y → f ≤ cY * Y →
      Real.log Y ≤ ctheta * L ^ theta →
      (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ (K : ℝ) + 1) ∧
      (∀ M : ℂ,
        ‖M‖ ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ^ (2 * R) →
        ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ Cmain * (L ^ (theta - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) + L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))))

/-- Arbitrarily large admissible data with Cl > 0 and a nonzero M; L0 is arbitrary. -/
def M2NonVac : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (K : ℕ) (A0 C theta cY ctheta Cl Cd : ℝ),
    1 ≤ K → 0 < A0 → 0 < C → 0 < theta → theta < 1 →
    0 < cY → 0 < ctheta → 0 < Cl → 0 ≤ Cd →
    ∀ L0 Lstar : ℝ, ∃ (L f Y : ℝ) (J R : ℕ) (M : ℂ),
      Lstar ≤ L ∧ L0 ≤ L ∧ 1 ≤ R ∧ (R : ℝ) ≤ L ^ C ∧
      (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * C * K + 1) ≤ f ∧ 1 ≤ Y ∧ f ≤ cY * Y ∧
      Real.log Y ≤ ctheta * L ^ theta ∧ M ≠ 0 ∧
      ‖M‖ ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ^ (2 * R)

end MainM2
end


-- 原模块 MainM2Eps
section
namespace MainM2

/-- Part (i), with the explicit threshold H^4, H = (K:real)^K.
Only the hypotheses needed for heps are retained. The threshold is chosen
from K alone; it is not a new assumption on the root theorem's data. -/
def Eps : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (K : ℕ) (C : ℝ), 1 ≤ K → 0 < C →
    ∀ (L f : ℝ) (J R : ℕ),
      1 ≤ L → ((K : ℝ) ^ K) ^ 4 ≤ L →
      (R : ℝ) ≤ L ^ C → (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f →
      ((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ (K : ℝ) + 1

end MainM2
end


-- 原模块 MainM2Bound
section
namespace MainM2

/-- Part (ii) before extracting a root. No custom abbreviations are used.
This stronger piece needs only A0,C,theta >= 0, f,L,Y >= 1; it needs neither
R >= 1, the packing bound, the stronger lower bound on f, nor theta < 1.
The coefficient is fully explicit and depends only on fixed data. -/
def Bound : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (K : ℕ) (A0 C theta cY ctheta Cl Cd : ℝ),
    0 ≤ A0 → 0 ≤ C → 0 ≤ theta → 0 < cY → 0 ≤ ctheta →
    0 ≤ Cl → 0 ≤ Cd →
    ∀ (L f Y : ℝ) (J R : ℕ),
      1 ≤ L → 1 ≤ f → 1 ≤ Y → (R : ℝ) ≤ L ^ C →
      f ≤ cY * Y → Real.log Y ≤ ctheta * L ^ theta →
      0 ≤ (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ∧
      (Cl * (L ^ (-A0) * Real.log (2 * Y) + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹)
      + Cd * (Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
              + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))))) ≤
        (Cl * (Real.log 2 + ctheta + 40 * cY ^ (1 / 20 : ℝ) + 2)
          + Cd * (Real.sqrt (K : ℝ) + Real.sqrt ((K : ℝ) ^ K)
              + (K : ℝ) ^ K * (1 + cY ^ (1 / 20 : ℝ)))) *
        (L ^ (theta - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) + L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))

end MainM2
end


-- 原模块 MainM2Power
section
namespace MainM2

/-- Natural power input, real power output; P = 0 and M = 0 are allowed.
P >= 0 is essential: even natural powers alone do not determine its sign. -/
def Power : Prop :=
  ((∀ x : ℝ, x / 0 = 0) ∧ (0 : ℝ)⁻¹ = 0 ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    Real.log (0 : ℝ) = 0 ∧ Real.sqrt (0 : ℝ) = 0 ∧
    Real.sqrt (-1 : ℝ) = 0 ∧
    (∀ J K : ℕ, 0 < ((J : ℝ) + 1) ^ K) ∧
    (∀ R : ℕ, 1 ≤ R → 0 < (1 : ℝ) / (2 * R) ∧
      (0 : ℝ) ^ ((1 : ℝ) / (2 * R)) = 0 ∧ (0 : ℝ) ^ (2 * R) = 0) ∧
    (1 : ℝ) / (2 * (0 : ℕ)) = 0 ∧
    ((0 : ℝ) ^ ((1 : ℝ) / (2 * (0 : ℕ)))) = 1 ∧
    (∀ (x : ℝ) (n : ℕ), x ^ (n : ℝ) = x ^ n) ∧
    (0.1 : ℝ) = 1 / 10 ∧ (0.05 : ℝ) = 1 / 20 ∧
    ((1 / 2 : ℝ) ^ (2 : ℝ)) = 1 / 4 ∧
    ((1 / 2 : ℝ) ^ (-1 : ℝ)) = 2) ∧
  ∀ (P : ℝ) (R : ℕ) (M : ℂ),
    0 ≤ P → 1 ≤ R → ‖M‖ ≤ P ^ (2 * R) →
    ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ P

end MainM2
end


-- 原模块 RootProof362
section
namespace M2Proof362

theorem root (heps : MainM2.Eps) (hbound : MainM2.Bound) (hpower : MainM2.Power) :
    MainM2.M2 := by
  refine ⟨heps.1, ?_⟩
  intro K A0 C theta cY ctheta Cl Cd hK hA0 hC ht ht1 hcY hct hCl hCd
  refine ⟨Cl * (Real.log 2 + ctheta + 40 * cY ^ (1 / 20 : ℝ) + 2)
      + Cd * (Real.sqrt (K : ℝ) + Real.sqrt ((K : ℝ) ^ K)
          + (K : ℝ) ^ K * (1 + cY ^ (1 / 20 : ℝ))),
    max 1 (((K : ℝ) ^ K) ^ 4), ?_⟩
  intro L f Y J R hL0 hR hRL hq hf hY hfc hlog
  have hL : 1 ≤ L := le_trans (le_max_left _ _) hL0
  have hKL : ((K : ℝ) ^ K) ^ 4 ≤ L := le_trans (le_max_right _ _) hL0
  have hf1 : 1 ≤ f := (Real.one_le_rpow hL (by positivity : (0 : ℝ) ≤ 4 * C * K + 1)).trans hf
  refine ⟨heps.2 K C hK hC L f J R hL hKL hRL hq hf, ?_⟩
  intro M hM
  obtain ⟨hP, hPB⟩ := hbound.2 K A0 C theta cY ctheta Cl Cd
    hA0.le hC.le ht.le hcY hct.le hCl hCd L f Y J R hL hf1 hY hRL hfc hlog
  exact (hpower.2 _ R M hP hR hM).trans hPB

end M2Proof362
end


-- 原模块 EpsProof362
section
namespace M2Proof362

theorem eps : MainM2.Eps := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro K C hK hC L f J R hL hKL hR hq hf
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hH : 0 ≤ (K : ℝ) ^ K := pow_nonneg hKn _
    have hb : ((K * R : ℕ) : ℝ) ^ K ≤ (K : ℝ) ^ K * L ^ (C * K) := by
      rw [Nat.cast_mul, mul_pow, Real.rpow_mul_natCast hLp.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR K) hH
    have hfirst : ((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ (K : ℝ) := by
      rw [Nat.cast_mul, mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hq hKn
    have hroot : (K : ℝ) ^ K ≤ L ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (pow_nonneg hH 4) hKL (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast_mul hH] at h
      norm_num at h
      exact h
    have hfneg : f ^ (-(1 / 4 : ℝ)) ≤ L ^ ((4 * C * K + 1) * (-(1 / 4 : ℝ))) := by
      rw [Real.rpow_mul hLp.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLp _) hf (by norm_num)
    have hsecond : ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      calc
        _ ≤ ((K : ℝ) ^ K * L ^ (C * K)) * L ^ ((4 * C * K + 1) * (-(1 / 4 : ℝ))) :=
          mul_le_mul hb hfneg (Real.rpow_nonneg (by linarith [Real.rpow_pos_of_pos hLp (4 * C * K + 1)]) _) (by positivity)
        _ = (K : ℝ) ^ K * L ^ (-(1 / 4 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hLp]
          congr 2
          ring
        _ ≤ 1 := by
          rw [Real.rpow_neg hLp.le]
          change (K : ℝ) ^ K / L ^ (1 / 4 : ℝ) ≤ 1
          exact (div_le_one (Real.rpow_pos_of_pos hLp _)).mpr hroot
    exact add_le_add hfirst hsecond

end M2Proof362
end


-- 原模块 M2Scalar362
section
namespace M2Scalar362

lemma krpow_le (K R : ℕ) (L C : ℝ) (hL : 0 ≤ L) (hR : (R : ℝ) ≤ L ^ C) :
    ((K * R : ℕ) : ℝ) ^ K ≤ (K : ℝ) ^ K * L ^ (C * K) := by
  rw [Nat.cast_mul, mul_pow, Real.rpow_mul_natCast hL]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR K) (by positivity)

lemma transfer (f Y c : ℝ) (hf : 0 < f) (hY : 0 ≤ Y) (hc : 0 < c)
    (hfc : f ≤ c * Y) : Y ^ (-(1 / 20 : ℝ)) ≤ c ^ (1 / 20 : ℝ) * f ^ (-(1 / 20 : ℝ)) := by
  have hn := Real.rpow_le_rpow_of_nonpos hf hfc (by norm_num : -(1 / 20 : ℝ) ≤ 0)
  have he : c ^ (1 / 20 : ℝ) * (c * Y) ^ (-(1 / 20 : ℝ)) = Y ^ (-(1 / 20 : ℝ)) := by
    rw [Real.mul_rpow hc.le hY, ← mul_assoc, ← Real.rpow_add hc]
    norm_num
  rw [← he]
  exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hc.le _)

lemma log2_mul_small (Y : ℝ) (hY : 1 ≤ Y) :
    Real.log (2 * Y) ≤ 40 * Y ^ (1 / 20 : ℝ) := by
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have h1 := Real.one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have hlog := Real.log_le_rpow_div hYp.le (by norm_num : (0 : ℝ) < 1 / 20)
  have htwo := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num) (ne_of_gt hYp)]
  norm_num at hlog
  linarith

lemma sqrt_add_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma sqrt_rpow (x t : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ t) = x ^ (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

end M2Scalar362
end


-- 原模块 BoundProof362
section
namespace M2Proof362
open M2Scalar362

theorem bound : MainM2.Bound := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro K A0 C theta cY ctheta Cl Cd hA0 hC ht hcY hct hCl hCd
      L f Y J R hL hf hY hR hfc hlog
    have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hfp : 0 < f := lt_of_lt_of_le zero_lt_one hf
    have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
    have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hck : 0 ≤ C * (K : ℝ) := mul_nonneg hC hk
    have hlog2 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hb := krpow_le K R L C hLp.le hR
    let H : ℝ := (K : ℝ) ^ K
    let D : ℝ := cY ^ (1 / 20 : ℝ)
    let T : ℝ := L ^ (theta - A0)
    let Q : ℝ := Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
    let E : ℝ := L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hD : 0 ≤ D := Real.rpow_nonneg hcY.le _
    have hT : 0 ≤ T := Real.rpow_nonneg hLp.le _
    have hQ : 0 ≤ Q := Real.sqrt_nonneg _
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have heL : 1 ≤ L ^ (C * K + 3 * A0 + 1) :=
      Real.one_le_rpow hL (by linarith)
    have hfe : f ^ (-(1 / 20 : ℝ)) ≤ E := by
      dsimp [E]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hfp.le _) heL
    have hYf : Y ^ (-(1 / 20 : ℝ)) ≤ D * f ^ (-(1 / 20 : ℝ)) :=
      transfer f Y cY hfp hYp.le hcY hfc
    have hYfe : Y ^ (-(1 / 20 : ℝ)) ≤ D * E :=
      hYf.trans (mul_le_mul_of_nonneg_left hfe hD)
    have hclean1 : L ^ (-A0) * Real.log (2 * Y) ≤ (Real.log 2 + ctheta) * T := by
      have htL := Real.one_le_rpow hL ht
      have hlog' : Real.log (2 * Y) ≤ (Real.log 2 + ctheta) * L ^ theta := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYp)]
        nlinarith only [hlog, mul_le_mul_of_nonneg_left htL hlogtwo]
      calc
        _ ≤ L ^ (-A0) * ((Real.log 2 + ctheta) * L ^ theta) :=
          mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hLp.le _)
        _ = (Real.log 2 + ctheta) * T := by
          dsimp [T]
          rw [mul_left_comm, ← Real.rpow_add hLp]
          congr 2
          ring
    have hclean2 : Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) ≤ 40 * D * E := by
      calc
        _ ≤ Y ^ (-(0.1 : ℝ)) * (40 * Y ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (log2_mul_small Y hY) (Real.rpow_nonneg hYp.le _)
        _ = 40 * Y ^ (-(1 / 20 : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hYp]
          norm_num
        _ ≤ 40 * (D * E) := mul_le_mul_of_nonneg_left hYfe (by norm_num)
        _ = 40 * D * E := by ring
    have hclean3 : (1 + L ^ (3 * A0)) * f⁻¹ ≤ 2 * E := by
      have hf' : f⁻¹ ≤ f ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
      have hL' : L ^ (3 * A0) ≤ L ^ (C * K + 3 * A0 + 1) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      have hL'' : 1 + L ^ (3 * A0) ≤ 2 * L ^ (C * K + 3 * A0 + 1) := by linarith
      dsimp [E]
      calc
        _ ≤ (2 * L ^ (C * K + 3 * A0 + 1)) * f ^ (-(1 / 20 : ℝ)) :=
          mul_le_mul hL'' hf' (inv_nonneg.mpr hfp.le) (by positivity)
        _ = _ := by ring
    have hdirtysqrt : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹
          + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
        ≤ Real.sqrt (K : ℝ) * Q + Real.sqrt H * E := by
      have hs1 : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
          = Real.sqrt (K : ℝ) * Q := by
        rw [Nat.cast_mul, mul_assoc, Real.sqrt_mul hk]
      have hs2 : Real.sqrt (((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
          ≤ Real.sqrt H * E := by
        calc
          _ ≤ Real.sqrt ((H * L ^ (C * K)) * f ^ (-(1 / 4 : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hfp.le _))
          _ = Real.sqrt H * (L ^ ((C * K) / 2) * f ^ (-(1 / 8 : ℝ))) := by
            rw [mul_assoc, Real.sqrt_mul hH, Real.sqrt_mul (Real.rpow_nonneg hLp.le _),
              sqrt_rpow L _ hLp.le, sqrt_rpow f _ hfp.le]
            norm_num
          _ ≤ Real.sqrt H * E := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg H)
            exact mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hf (by norm_num))
              (Real.rpow_nonneg hfp.le _) (Real.rpow_nonneg hLp.le _)
      calc
        _ ≤ Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹)
            + Real.sqrt (((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ))) :=
          sqrt_add_bound _ _ (by positivity) (by positivity)
        _ ≤ _ := by rw [hs1]; exact add_le_add le_rfl hs2
    have hdirtytail : ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))) ≤ H * (1 + D) * E := by
      have hsum : f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))
          ≤ (1 + D) * f ^ (-(1 / 20 : ℝ)) := by
        have hf' := Real.rpow_le_rpow_of_exponent_le hf (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 20 : ℝ))
        have hYf' : Y ^ (-(0.05 : ℝ)) ≤ D * f ^ (-(1 / 20 : ℝ)) := by convert hYf using 1 <;> norm_num
        nlinarith only [hf', hYf']
      have hprod : ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          ≤ H * L ^ (C * K + 3 * A0 + 1) := by
        calc
          _ ≤ (H * L ^ (C * K)) * L ^ (3 * A0) :=
            mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hLp.le _)
          _ = H * L ^ (C * K + 3 * A0) := by rw [mul_assoc, ← Real.rpow_add hLp]
          _ ≤ H * L ^ (C * K + 3 * A0 + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hH
      calc
        _ ≤ (H * L ^ (C * K + 3 * A0 + 1)) * ((1 + D) * f ^ (-(1 / 20 : ℝ))) :=
          mul_le_mul hprod hsum (by positivity) (by positivity)
        _ = H * (1 + D) * E := by dsimp [E]; ring
    constructor
    · positivity
    · have hTsum : T ≤ T + Q + E := by linarith
      have hQsum : Q ≤ T + Q + E := by linarith
      have hEsum : E ≤ T + Q + E := by linarith
      have hc1 : 0 ≤ Real.log 2 + ctheta := by linarith
      have hc2 : 0 ≤ 40 * D := by positivity
      have hc3 : 0 ≤ H * (1 + D) := by positivity
      have hclean := add_le_add (add_le_add hclean1 hclean2) hclean3
      have hdirty := add_le_add hdirtysqrt hdirtytail
      have hclean' : L ^ (-A0) * Real.log (2 * Y)
          + Y ^ (-(0.1 : ℝ)) * Real.log (2 * Y) + (1 + L ^ (3 * A0)) * f⁻¹
          ≤ (Real.log 2 + ctheta + 40 * D + 2) * (T + Q + E) := by
        calc
          _ ≤ (Real.log 2 + ctheta) * T + 40 * D * E + 2 * E := hclean
          _ ≤ (Real.log 2 + ctheta) * (T + Q + E)
              + (40 * D) * (T + Q + E) + 2 * (T + Q + E) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTsum hc1)
              (mul_le_mul_of_nonneg_left hEsum hc2))
              (mul_le_mul_of_nonneg_left hEsum (by norm_num))
          _ = _ := by ring
      have hdirty' : Real.sqrt (((K * R : ℕ) : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹
          + ((K * R : ℕ) : ℝ) ^ K * f ^ (-(1 / 4 : ℝ)))
          + ((K * R : ℕ) : ℝ) ^ K * L ^ (3 * A0)
          * (f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ)))
          ≤ (Real.sqrt (K : ℝ) + Real.sqrt H + H * (1 + D)) * (T + Q + E) := by
        calc
          _ ≤ Real.sqrt (K : ℝ) * Q + Real.sqrt H * E + H * (1 + D) * E := hdirty
          _ ≤ Real.sqrt (K : ℝ) * (T + Q + E) + Real.sqrt H * (T + Q + E)
              + (H * (1 + D)) * (T + Q + E) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQsum (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left hEsum (Real.sqrt_nonneg _)))
              (mul_le_mul_of_nonneg_left hEsum hc3)
          _ = _ := by ring
      have hfinal := add_le_add (mul_le_mul_of_nonneg_left hclean' hCl)
        (mul_le_mul_of_nonneg_left hdirty' hCd)
      simpa only [← mul_assoc, ← add_mul] using hfinal

end M2Proof362
end


-- 原模块 PowerProof362
section
namespace M2Proof362

theorem power : MainM2.Power := by
  constructor
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp,
      by norm_num, ?_, ?_, by norm_num, by norm_num,
      Real.rpow_natCast, by norm_num, by norm_num, by norm_num,
      by norm_num [Real.rpow_neg_one]⟩
    · intro x hx
      exact Real.zero_rpow hx
    · intro J K
      positivity
    · intro R hR
      have hRp : 0 < R := by omega
      have he : 0 < (1 : ℝ) / (2 * R) := by positivity
      exact ⟨he, Real.zero_rpow (ne_of_gt he), zero_pow (by omega)⟩
  · intro P R M hP hR hM
    have hr : (0 : ℝ) < 2 * R := by exact_mod_cast (show 0 < 2 * R by omega)
    calc
      ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ (P ^ (2 * R)) ^ ((1 : ℝ) / (2 * R)) :=
        Real.rpow_le_rpow (norm_nonneg _) hM (le_of_lt (one_div_pos.mpr hr))
      _ = P := by
        rw [← Real.rpow_natCast_mul hP]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        rw [mul_one_div_cancel (ne_of_gt hr), Real.rpow_one]

end M2Proof362
end


-- 原模块 MainM3
section
/-!
# MainM3: target M3 of Main

The corollary of Theorem thm:moment at the parameters of [LWW], the paper
(sha256 306c6a03fb491f70...): statement lines 676-677, proof line 818, parameters line 640.

Parameters of [LWW] (line 640), written as Lean terms in the real `L`:
* `f = Real.exp (L ^ (1 / 10 : ℝ))`,
* `J = ⌊L ^ (0.01 : ℝ)⌋₊` (the natural floor),
* `R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊` (the natural ceiling),
* `C = 1 / 2` and `theta = 1 / 5`, written `(1 / 2 : ℝ)` and `(1 / 5 : ℝ)` where M2 has `C` and
 `theta`.

`f`, `J` and `R` are bound variables tied to these terms by equations, so that the hypotheses of
M2 and the conclusion of M2 (ii) appear exactly as M2 writes them, with `C` and `theta`
replaced by the two literals. Only Mathlib definitions occur. This file holds closed
propositions and no proofs.

* `M3a` : for large `L` these `f, J, R` satisfy M2's hypotheses `1 ≤ R`, `(R : ℝ) ≤ L ^ C`,
 `(R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1` and `L ^ (4 * C * K + 1) ≤ f` at `C = 1 / 2`.
* `M3b` : for large `L`, M2 (ii)'s conclusion at these data forces `‖M‖ ≤ L ^ (-(2 R G))`.
* `M3NonVac` : M2's hypotheses on `Y` can be met at `f = exp (L ^ (1/10))`, `theta = 1 / 5`.
* `M3Pins` : closed values of the casts, floors, ceilings, literals and zero conventions.
* `M3` : the conjunction of the four.
-/

namespace MainM3

/-- M3 (a). For fixed `G > 0`, `A0 > G + 3` and natural `K` with `200 (G + 3) < K`, there is
`L1` such that for every `L ≥ L1` the parameters `f, J, R` of [LWW] satisfy M2's hypotheses
`1 ≤ R`, `(R : ℝ) ≤ L ^ C`, `(R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1`, `L ^ (4 * C * K + 1) ≤ f`
at `C = 1 / 2`. -/
def M3a : Prop :=
  ∀ (G A0 : ℝ) (K : ℕ), 0 < G → G + 3 < A0 → 200 * (G + 3) < (K : ℝ) →
    ∃ L1 : ℝ, ∀ L : ℝ, L1 ≤ L →
      ∀ (f : ℝ) (J R : ℕ),
        f = Real.exp (L ^ (1 / 10 : ℝ)) → J = ⌊L ^ (0.01 : ℝ)⌋₊ → R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
          1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
            L ^ (4 * (1 / 2 : ℝ) * K + 1) ≤ f

/-- M3 (b). For fixed `G > 0`, `A0 > G + 3`, natural `K` with `200 (G + 3) < K`, and every
`Cmain > 0`, there is `L2` such that for every `L ≥ L2` and every complex `M` satisfying the
conclusion of M2 (ii) at `C = 1 / 2`, `theta = 1 / 5` and the parameters `f, J, R` of [LWW],
`‖M‖ ≤ L ^ (-(2 R G))` (line 677: `M_R ≤ L^{-2 R G_0}`). -/
def M3b : Prop :=
  ∀ (G A0 : ℝ) (K : ℕ), 0 < G → G + 3 < A0 → 200 * (G + 3) < (K : ℝ) →
    ∀ Cmain : ℝ, 0 < Cmain →
      ∃ L2 : ℝ, ∀ L : ℝ, L2 ≤ L →
        ∀ (f : ℝ) (J R : ℕ),
          f = Real.exp (L ^ (1 / 10 : ℝ)) → J = ⌊L ^ (0.01 : ℝ)⌋₊ → R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
            ∀ M : ℂ,
              ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤
                  Cmain * (L ^ ((1 / 5 : ℝ) - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) +
                    L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) →
                ‖M‖ ≤ L ^ (-(2 * (R : ℝ) * G))

/-- M3NonVac. M2's hypotheses on `Y` (`1 ≤ Y`, `f ≤ cY * Y`, `Real.log Y ≤ ctheta * L ^ theta`,
line 640: `Y ≫ f`, `log Y ≪_K L^theta`) can be met at `f = exp (L ^ (1 / 10))` and
`theta = 1 / 5`, for every `cY > 0` and `ctheta > 0` and all large `L`. -/
def M3NonVac : Prop :=
  ∀ cY ctheta : ℝ, 0 < cY → 0 < ctheta →
    ∃ L3 : ℝ, ∀ L : ℝ, L3 ≤ L →
      ∃ Y : ℝ, 1 ≤ Y ∧ Real.exp (L ^ (1 / 10 : ℝ)) ≤ cY * Y ∧
        Real.log Y ≤ ctheta * L ^ (1 / 5 : ℝ)

/-- Closed pins.
(a) the literal `0.01` is `1 / 100`;
(b) `R = ⌈L ^ (1/2) / 2⌉₊` is the natural ceiling: `0` at `L = 0` (`0 ^ (1/2) = 0`) and at
 `L = -4` (the negative-base `rpow` at exponent `1/2` is `0`), `1` at `L = 1` and `L = 4`,
 `2` at `L = 9` (`⌈3/2⌉₊ = 2`) and `L = 16`;
(c) `J = ⌊L ^ 0.01⌋₊` is the natural floor: `0` at `L = 0` and `L = 1/2`, `1` at `L = 1` and
 `L = 2^100 - 1`, `2` at `L = 2^100`;
(d) `f = exp (L ^ (1/10))` is `1` at `L = 0` and `exp 2` at `L = 1024`, and
 `f ^ (-(1/20)) = exp (-1)` at `L = 20 ^ 10`;
(e) the exponent `(1 : ℝ) / (2 * R)` of M2 (ii) is `0` at `R = 0` (Lean's `x / 0 = 0`), so its
 left side is then `‖M‖ ^ 0 = 1` for every `M`, and it is `1/2` at `R = 1`;
(f) `0 ^ x = 0` for `x ≠ 0`, as at `x = 1/5 - A0` with `A0 > 3`, and `0 ^ 0 = 1`, as in the
 conclusion at `R = 0`;
(g) `((J : ℝ) + 1) ^ K` is the natural power of a real: it is `1` at `J = 0` for every `K`,
 `8` at `J = 1, K = 3`, and `√(4 * ((1 + 1) ^ 2)⁻¹) = 1`;
(h) `200 * (G + 3) < K` compares reals with `K` cast from `ℕ`: true at `G = 1, K = 801`,
 false at `G = 1, K = 800`. -/
def M3Pins : Prop :=
  (0.01 : ℝ) = 1 / 100 ∧
  ⌈(0 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ∧
  ⌈(-4 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ∧
  ⌈(1 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 1 ∧
  ⌈(4 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 1 ∧
  ⌈(9 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 2 ∧
  ⌈(16 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 2 ∧
  ⌊(0 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 ∧
  ⌊(1 / 2 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ) ^ (0.01 : ℝ)⌋₊ = 1 ∧
  ⌊((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ)⌋₊ = 1 ∧
  ⌊((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ)⌋₊ = 2 ∧
  Real.exp ((0 : ℝ) ^ (1 / 10 : ℝ)) = 1 ∧
  Real.exp ((1024 : ℝ) ^ (1 / 10 : ℝ)) = Real.exp 2 ∧
  Real.exp (((20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ)) ^ (-(1 / 20 : ℝ)) = Real.exp (-1) ∧
  (1 : ℝ) / (2 * ((0 : ℕ) : ℝ)) = 0 ∧
  (∀ M : ℂ, ‖M‖ ^ ((1 : ℝ) / (2 * ((0 : ℕ) : ℝ))) = 1) ∧
  (1 : ℝ) / (2 * ((1 : ℕ) : ℝ)) = 1 / 2 ∧
  (∀ A0 : ℝ, 3 < A0 → (0 : ℝ) ^ ((1 / 5 : ℝ) - A0) = 0) ∧
  (∀ G : ℝ, (0 : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ) * G)) = 1) ∧
  (∀ K : ℕ, (((0 : ℕ) : ℝ) + 1) ^ K = 1) ∧
  (((1 : ℕ) : ℝ) + 1) ^ (3 : ℕ) = 8 ∧
  Real.sqrt (((4 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) + 1) ^ (2 : ℕ))⁻¹) = 1 ∧
  200 * ((1 : ℝ) + 3) < ((801 : ℕ) : ℝ) ∧
  ¬ (200 * ((1 : ℝ) + 3) < ((800 : ℕ) : ℝ))

/-- Target M3 with its non-vacuity and pins. -/
def M3 : Prop := M3Pins ∧ M3a ∧ M3b ∧ M3NonVac

end MainM3
end


-- 原模块 M3RootProof
section
namespace M3Proof

theorem root (h1 : MainM3.M3Pins) (h2 : MainM3.M3a)
    (h3 : MainM3.M3b) (h4 : MainM3.M3NonVac) : MainM3.M3 :=
  ⟨h1, h2, h3, h4⟩

end M3Proof
end


-- 原模块 M3Bounds
section
open Filter Topology
namespace M3Proof

/-- Exponential decay in L^(1/10) beats any fixed real power. -/
theorem stretched_exp (s b : ℝ) (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ s * Real.exp (-b * L ^ (1 / 10 : ℝ)))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * s) b hb).comp
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ)))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  dsimp
  rw [← Real.rpow_mul hL]
  congr 2
  ring

/-- The exact floor denominator dominates the corresponding real power. -/
theorem floor_power (L : ℝ) (hL : 0 ≤ L) (K : ℕ) :
    L ^ ((0.01 : ℝ) * K) ≤ (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by
  rw [Real.rpow_mul_natCast hL]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hL _) (Nat.lt_floor_add_one _).le _

/-- At L>=4 the exact ceiling is positive and at most L^(1/2). -/
theorem ceil_bounds (L : ℝ) (hL : 4 ≤ L) :
    1 ≤ ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ ∧
      (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
  have hLp : 0 < L := by linarith
  have hroot : 2 ≤ L ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hL
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      convert Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℕ) ≠ 0) using 1 <;> norm_num
    rwa [h4] at h
  constructor
  · exact Nat.ceil_pos.mpr (by positivity)
  · have h := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 2 : ℝ) / 2 by positivity)
    linarith

/-- The floor/ceiling part of M3(a), under the weaker K>=50 margin. -/
theorem ratio_le_one (L : ℝ) (hL : 4 ≤ L) (K : ℕ) (hK : (50 : ℝ) ≤ K) :
    (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) *
      ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hden : 0 < (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by positivity
  have hpow : L ^ (1 / 2 : ℝ) ≤ L ^ ((0.01 : ℝ) * K) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [← div_eq_mul_inv, div_le_one hden]
  exact (ceil_bounds L hL).2.trans (hpow.trans (floor_power L hL0 K))

end M3Proof
end


-- 原模块 M3aProof
section
open Filter Topology
namespace M3Proof

theorem part_a : MainM3.M3a := by
  intro G A0 K hG hA0 hK
  let a : ℝ := 4 * (1 / 2 : ℝ) * K + 1
  have hlim := stretched_exp a 1 (by norm_num)
  have hevent : ∀ᶠ L : ℝ in atTop, L ^ a * Real.exp (-1 * L ^ (1 / 10 : ℝ)) < 1 :=
    (tendsto_order.1 hlim).2 1 (by norm_num)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 hevent
  refine ⟨max L1 4, ?_⟩
  intro L hL f J R hf hJ hR
  subst f J R
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hlarge := (hL1 L ((le_max_left _ _).trans hL)).le
  refine ⟨(ceil_bounds L hL4).1, (ceil_bounds L hL4).2,
    ratio_le_one L hL4 K (by linarith), ?_⟩
  have hexp : 0 < Real.exp (L ^ (1 / 10 : ℝ)) := Real.exp_pos _
  have hid : Real.exp (-1 * L ^ (1 / 10 : ℝ)) =
      (Real.exp (L ^ (1 / 10 : ℝ)))⁻¹ := by rw [neg_one_mul, Real.exp_neg]
  rw [hid, ← div_eq_mul_inv] at hlarge
  exact (div_le_one hexp).mp hlarge
end M3Proof
end


-- 原模块 M3bProof
section
open Filter Topology
namespace M3Proof

/-- Exact floor/ceiling expressions, estimated by a single real power. -/
theorem sqrt_ratio (L : ℝ) (hL : 4 ≤ L) (K : ℕ) :
    Real.sqrt ((⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) *
      ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹) ≤
        L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) := by
  have hLp : 0 < L := by linarith
  have hp : 0 < L ^ ((0.01 : ℝ) * K) := Real.rpow_pos_of_pos hLp _
  have hd : 0 < (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by positivity
  have hi : ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤
      (L ^ ((0.01 : ℝ) * K))⁻¹ := (inv_le_inv₀ hd hp).2 (floor_power L hLp.le K)
  have hprod := mul_le_mul (ceil_bounds L hL).2 hi (by positivity)
    (Real.rpow_nonneg hLp.le (1 / 2 : ℝ))
  have hpowers : L ^ (1 / 2 : ℝ) * (L ^ ((0.01 : ℝ) * K))⁻¹ =
      L ^ ((1 / 2 : ℝ) - (0.01 : ℝ) * K) := by
    simp only [Real.rpow_sub hLp, div_eq_mul_inv]
  rw [hpowers] at hprod
  calc
    Real.sqrt _ ≤ Real.sqrt (L ^ ((1 / 2 : ℝ) - (0.01 : ℝ) * K)) := Real.sqrt_le_sqrt hprod
    _ = L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLp.le]
      congr 1
      ring

/-- A positive root bound can be raised back to the original nonnegative scalar. -/
theorem recover_norm (L G : ℝ) (hL : 0 < L) (R : ℕ) (hR : 1 ≤ R) (M : ℂ)
    (hM : ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ L ^ (-G)) :
    ‖M‖ ≤ L ^ (-(2 * (R : ℝ) * G)) := by
  have hRp : (0 : ℝ) < 2 * (R : ℝ) := by exact_mod_cast (show 0 < 2 * R by omega)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg M) _ ) hM hRp.le
  rw [← Real.rpow_mul (norm_nonneg M), one_div_mul_cancel hRp.ne', Real.rpow_one,
    ← Real.rpow_mul hL.le] at h
  convert h using 1 <;> congr 1 <;> ring

/-- M3(b), with one common eventual threshold chosen before L,f,J,R,M. -/
theorem part_b : MainM3.M3b := by
  intro G A0 K hG hA0 hK Cmain hCmain
  let e1 : ℝ := G + (1 / 5 : ℝ) - A0
  let e2 : ℝ := G + (1 / 4 : ℝ) - (K : ℝ) / 200
  let q : ℝ := G + (1 / 2 : ℝ) * K + 3 * A0 + 1
  have he1 : e1 < 0 := by dsimp [e1]; linarith
  have he2 : e2 < 0 := by dsimp [e2]; linarith
  have ht1 : Tendsto (fun L : ℝ => L ^ e1) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he1)
  have ht2 : Tendsto (fun L : ℝ => L ^ e2) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he2)
  have ht3 := stretched_exp q (1 / 20 : ℝ) (by norm_num)
  have ht : Tendsto (fun L : ℝ => Cmain * (L ^ e1 + L ^ e2 +
      L ^ q * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)))) atTop (𝓝 0) := by
    convert ((ht1.add ht2).add ht3).const_mul Cmain using 1 <;> simp
  have hev := (tendsto_order.1 ht).2 1 (by norm_num)
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hev
  refine ⟨max L2 4, ?_⟩
  intro L hL f J R hf hJ hR M hM
  subst f J R
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLp : 0 < L := by linarith
  have hnorm := (hL2 L ((le_max_left _ _).trans hL)).le
  have hsqrt := sqrt_ratio L hL4 K
  have hfexp : (Real.exp (L ^ (1 / 10 : ℝ))) ^ (-(1 / 20 : ℝ)) =
      Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hfexp] at hM
  have hM' : ‖M‖ ^ ((1 : ℝ) / (2 * (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ))) ≤
      Cmain * (L ^ ((1 / 5 : ℝ) - A0) + L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
        L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
          Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by
    exact hM.trans (mul_le_mul_of_nonneg_left (by linarith) hCmain.le)
  have hscaled : L ^ G * (Cmain * (L ^ ((1 / 5 : ℝ) - A0) +
      L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
        Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)))) ≤ 1 := by
    have heq1 : G + ((1 / 5 : ℝ) - A0) = e1 := by dsimp [e1]; ring
    have heq2 : G + ((1 / 4 : ℝ) - (K : ℝ) / 200) = e2 := by dsimp [e2]; ring
    have heq3 : G + ((1 / 2 : ℝ) * K + 3 * A0 + 1) = q := by dsimp [q]; ring
    calc
      _ = Cmain * ((L ^ G * L ^ ((1 / 5 : ℝ) - A0)) +
          (L ^ G * L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200)) +
          (L ^ G * L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1)) *
            Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by ring
      _ = Cmain * (L ^ e1 + L ^ e2 +
          L ^ q * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp,
          heq1, heq2, heq3]
      _ ≤ 1 := hnorm
  have hbound : Cmain * (L ^ ((1 / 5 : ℝ) - A0) +
      L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
        Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) ≤ L ^ (-G) := by
    rw [Real.rpow_neg hLp.le]
    have h := mul_le_mul_of_nonneg_left hscaled
      (inv_nonneg.mpr (Real.rpow_pos_of_pos hLp G).le)
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hLp G).ne',
      one_mul, mul_one] using h
  exact recover_norm L G hLp _ (ceil_bounds L hL4).1 M (hM'.trans hbound)
end M3Proof
end


-- 原模块 M3NonVacProof
section
open Filter Topology
namespace M3Proof

theorem nonvac : MainM3.M3NonVac := by
  intro cY ctheta hcY hctheta
  let d : ℝ := max 0 (-Real.log cY)
  have hd : 0 ≤ d := le_max_left _ _
  have hdlog : -Real.log cY ≤ d := le_max_right _ _
  have hlim : Tendsto (fun L : ℝ => L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ)))
      atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 10 : ℝ))).add
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 5 : ℝ))).const_mul d) using 1 <;> simp
  have hev : ∀ᶠ L : ℝ in atTop,
      L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ)) < ctheta :=
    (tendsto_order.1 hlim).2 ctheta hctheta
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 hev
  refine ⟨max L3 1, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLp : 0 < L := by linarith
  have hsmall := (hL3 L ((le_max_left _ _).trans hL)).le
  let v : ℝ := L ^ (1 / 10 : ℝ)
  refine ⟨Real.exp (v + d), ?_, ?_, ?_⟩
  · exact Real.one_le_exp (by dsimp [v]; positivity)
  · have hc : (1 : ℝ) ≤ cY * Real.exp d := by
      calc
        1 = Real.exp (Real.log cY + (-Real.log cY)) := by simp
        _ ≤ Real.exp (Real.log cY + d) := Real.exp_le_exp.mpr (by linarith)
        _ = cY * Real.exp d := by rw [Real.exp_add, Real.exp_log hcY]
    calc
      Real.exp (L ^ (1 / 10 : ℝ)) ≤ Real.exp v * (cY * Real.exp d) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hc (Real.exp_pos v).le
      _ = cY * Real.exp (v + d) := by rw [Real.exp_add]; ring
  · rw [Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_right hsmall (Real.rpow_pos_of_pos hLp (1 / 5 : ℝ)).le
    have h10 : L ^ (-(1 / 10 : ℝ)) * L ^ (1 / 5 : ℝ) = v := by
      rw [← Real.rpow_add hLp]
      congr 1
      norm_num
    have h20 : L ^ (-(1 / 5 : ℝ)) * L ^ (1 / 5 : ℝ) = 1 := by
      rw [← Real.rpow_add hLp]
      norm_num
    calc
      v + d = (L ^ (-(1 / 10 : ℝ)) + d * L ^ (-(1 / 5 : ℝ))) * L ^ (1 / 5 : ℝ) := by
        rw [add_mul, mul_assoc, h10, h20, mul_one]
      _ ≤ ctheta * L ^ (1 / 5 : ℝ) := hmul
end M3Proof
end


-- 原模块 M3PinsProof
section
set_option pp.numericTypes true
namespace M3IndependentAudit

private theorem root_pow (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (hn : n ≠ 0) :
    (b ^ n) ^ (1 / (n : ℝ)) = b := by
  simpa only [one_div] using Real.pow_rpow_inv_natCast hb hn

private theorem negative_half (b : ℝ) (hb : b < 0) : b ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hb]
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]

theorem checked_pins : MainM3.M3Pins := by
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    convert root_pow 3 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    convert root_pow 4 (by norm_num) 2 (by norm_num) using 1 <;> norm_num
  have h100 : ((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 100 (by norm_num) using 1 <;> norm_num
  have h1024 : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
    convert root_pow 2 (by norm_num) 10 (by norm_num) using 1 <;> norm_num
  have h20 : (((20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ)) = 20 := by
    exact root_pow 20 (by norm_num) 10 (by norm_num)
  have hsmall : ⌊(1 / 2 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hboundary : ⌊((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ)⌋₊ = 1 := by
    have lower : (1 : ℝ) ≤ ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have upper0 : ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) <
        ((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
    have upper : ((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ) < 2 := by
      rwa [h100] at upper0
    apply (Nat.floor_eq_iff (Real.rpow_nonneg (by norm_num) (0.01 : ℝ))).mpr
    exact ⟨by simpa only [Nat.cast_one] using lower,
      by simpa only [Nat.cast_one, one_add_one_eq_two] using upper⟩
  unfold MainM3.M3Pins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [negative_half (-4) (by norm_num)]; norm_num
  · norm_num
  · rw [h4]; norm_num
  · rw [h9]; norm_num
  · rw [h16]; norm_num
  · norm_num
  · exact hsmall
  · norm_num
  · exact hboundary
  · rw [h100]; norm_num
  · norm_num
  · rw [h1024]
  · rw [h20, ← Real.exp_mul]; congr 1; norm_num
  · norm_num
  · intro M; norm_num
  · norm_num
  · intro A0 hA0; apply Real.zero_rpow; linarith
  · intro G; norm_num
  · intro K; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

-- Excluded edge: R=0 is equivalent to L<=0 for this exact real-rpow convention.
theorem ceil_half_zero (L : ℝ) : ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ↔ L ≤ 0 := by
  rw [Nat.ceil_eq_zero]
  constructor
  · intro h
    by_contra hL
    have hLp : 0 < L := lt_of_not_ge hL
    have : 0 < L ^ (1 / 2 : ℝ) / 2 := div_pos (Real.rpow_pos_of_pos hLp _) (by norm_num)
    linarith
  · intro hL
    rcases eq_or_lt_of_le hL with hL | hL
    · subst L; norm_num
    · rw [negative_half L hL]; norm_num

-- A control rejecting the erroneous zero-root convention.
example : ¬ (∀ M : ℂ, ‖M‖ ^ ((1 : ℝ) / (2 * ((0 : ℕ) : ℝ))) = 0) := by
  intro h
  have := h 0
  norm_num at this

end M3IndependentAudit
end


-- 原模块 MainM4
section
/-!
Frozen statements for M4 of Main.

Paper: the paper, line 640 (real, smooth, compactly supported psi_1)
and line 763 (Fourier inversion with e(v*s) = exp(2*pi*i*v*s)).

The order `∞ : WithTop ℕ∞` is the coercion of the top of ℕ∞. It means
all finite differentiability orders, and is strictly below the analytic
order `⊤ : WithTop ℕ∞`. No analytic hypothesis is imposed on psi.

Clean.PsiRep is imported unchanged. All measures in it are Lebesgue measure.
Only definitions and closed propositions occur here; there are no proofs.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace MainM4

/-- The same unscaled bump formula as CompactWitness.bump in Clean,
without importing that stage's proof module. -/
def bump (s : ℝ) : ℝ := expNegInvGlue (1 - s ^ 2)

/-- Closed pins for the smoothness order, a nonzero compact smooth bump,
the zero denominator convention, and both a true and a false PsiRep control. -/
def DefsPins : Prop :=
  (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) ∧
  (∞ : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) ∧
  (∀ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ ↔ ∀ n : ℕ, ContDiff ℝ n ψ) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) bump ∧
  HasCompactSupport bump ∧
  bump 0 = Real.exp (-1) ∧
  bump (1 / 2) = Real.exp (-4 / 3) ∧
  0 < bump 0 ∧
  (∀ s : ℝ, 1 ≤ |s| → bump s = 0) ∧
  (∀ G : ℝ, G / 0 = 0) ∧
  Clean.PsiRep (fun _ : ℝ => 0) (fun _ : ℝ => (0 : ℂ)) 0 0 ∧
  (∀ G0 G1 : ℝ,
    ¬ Clean.PsiRep (fun _ : ℝ => 1) (fun _ : ℝ => (0 : ℂ)) G0 G1)

/-- M4: only real-valuedness, smoothness, and compact support are assumed.
The constants are chosen after psi, and are independent of s and V.
The bound in PsiRep is required for every real V > 0; V = 0 is excluded. -/
def M4 : Prop :=
  DefsPins ∧
  ∀ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ →
    HasCompactSupport ψ →
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1

/-- Non-vacuity independently of M4: a nonzero member of its exact domain.
Once M4 is proved, applying its second conjunct to this witness supplies g. -/
def M4NonVac : Prop :=
  ∃ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ ∧
    HasCompactSupport ψ ∧
    ψ ≠ (fun _ : ℝ => 0)

end MainM4
end


-- 原模块 M4Proof
section
/-!
Proof of `MainM4.M4` (node n10 of Main).

First conjunct: the twelve closed pins of `MainM4.DefsPins`.
Second conjunct: for smooth compactly supported real `ψ`, cast `ψ` to `ℂ`, form the
Schwartz map `F` (`HasCompactSupport.toSchwartzMap`), take `g = 𝓕 F` (a Schwartz map),
`G0 = ∫ ‖g‖`, `G1 = ∫ |v| ‖g‖`. Pointwise inversion is `fourierInv_fourier_eq`; the tail
bound is Markov's inequality on `{v | V < |v|}` for every `V > 0`.
The frozen file is imported unchanged; nothing in it is restated.
-/

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace M4Proof

/-! ### The bump and the closed pins -/

lemma bump_eq_zero (s : ℝ) (hs : 1 ≤ |s|) : MainM4.bump s = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have h := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg s) |>.2 hs
  nlinarith [sq_abs s]

lemma bump_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) MainM4.bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma bump_compact : HasCompactSupport MainM4.bump := by
  apply HasCompactSupport.intro (K := Icc (-1 : ℝ) 1) isCompact_Icc
  intro s hs
  apply bump_eq_zero
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · exact (by linarith : 1 ≤ -s).trans (neg_le_abs s)
  · exact hs.le.trans (le_abs_self s)

lemma bump_at_zero : MainM4.bump 0 = Real.exp (-1) := by
  norm_num [MainM4.bump, expNegInvGlue]

lemma bump_at_half : MainM4.bump (1 / 2) = Real.exp (-4 / 3) := by
  norm_num [MainM4.bump, expNegInvGlue]

lemma psirep_zero : Clean.PsiRep (fun _ : ℝ => 0) (fun _ : ℝ => (0 : ℂ)) 0 0 := by
  refine ⟨integrable_zero _ _ _, ?_, ?_, ?_⟩
  · intro s; simp
  · simp
  · intro V _; simp

lemma psirep_one_fails (G0 G1 : ℝ) :
    ¬ Clean.PsiRep (fun _ : ℝ => 1) (fun _ : ℝ => (0 : ℂ)) G0 G1 := by
  rintro ⟨_, h, _, _⟩
  have := h 0
  simp at this

theorem pins : MainM4.DefsPins := by
  refine ⟨rfl, WithTop.coe_lt_top _, fun ψ => contDiff_infty, bump_smooth, bump_compact,
    bump_at_zero, bump_at_half, ?_, bump_eq_zero, fun G => div_zero G, psirep_zero,
    psirep_one_fails⟩
  rw [bump_at_zero]; exact Real.exp_pos _

/-! ### The representation -/

theorem rep : ∀ ψ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1 := by
  intro ψ hs hc
  let F : SchwartzMap ℝ ℂ :=
    (hc.comp_left (g := fun x : ℝ ↦ (x : ℂ)) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hs)
  have hF : ∀ s, F s = (ψ s : ℂ) := fun s => rfl
  let S : SchwartzMap ℝ ℂ := 𝓕 F
  have hmom : Integrable (fun v : ℝ ↦ |v| * ‖S v‖) := by
    simpa only [pow_one, Real.norm_eq_abs] using S.integrable_pow_mul volume 1
  refine ⟨S, ∫ v : ℝ, ‖S v‖, ∫ v : ℝ, |v| * ‖S v‖, S.integrable, ?_, le_rfl, ?_⟩
  · intro s
    have hi := congrArg (fun f : SchwartzMap ℝ ℂ ↦ f s)
      (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) F)
    change (𝓕⁻ S) s = F s at hi
    rw [hF, SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
    rw [← hi]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (S v)]
    congr 2
    push_cast
    ring
  · intro V hV
    apply (le_div_iff₀ hV).mpr
    rw [mul_comm, ← integral_const_mul]
    calc
      (∫ v in {v : ℝ | V < |v|}, V * ‖S v‖) ≤
          ∫ v in {v : ℝ | V < |v|}, |v| * ‖S v‖ := by
        apply setIntegral_mono_on
          ((S.integrable (μ := volume)).norm.const_mul V).integrableOn
          hmom.integrableOn
          (measurableSet_lt measurable_const measurable_id.abs)
        intro v hv
        exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
      _ ≤ ∫ v : ℝ, |v| * ‖S v‖ := setIntegral_le_integral hmom
        (Filter.Eventually.of_forall (fun v ↦ mul_nonneg (abs_nonneg v) (norm_nonneg _)))

/-! ### M4 -/

theorem main : MainM4.M4 := ⟨pins, rep⟩

end M4Proof
end


-- 原模块 AuditMain
section
/-!
Outside audit of Main, part 1: the module's closed chain composed outside the gate. Every term
below is a proof the gate accepted, applied to the proofs of the nodes it was checked with (`--uses`, in the
recorded order: n14 ← n19 n20 n21; n16 ← n15 n9 n11 n13). Nothing is assumed.
-/

namespace AuditMain

theorem m1 : MainM1.M1 := MainM1.m1
theorem m2 : MainM2.M2 := M2Proof362.root M2Proof362.eps M2Proof362.bound M2Proof362.power
theorem m3 : MainM3.M3 :=
  M3Proof.root M3IndependentAudit.checked_pins M3Proof.part_a M3Proof.part_b M3Proof.nonvac
theorem m4 : MainM4.M4 := M4Proof.main

end AuditMain
end


-- 原模块 AuditMainCompose
section
/-!
Outside audit of Main, part 2: thm:moment of the top-level audit's paper for the paper's matrix.

* `eq_main`: (eq:main) (lines 673-678). `M_R` is a nonnegative real and
 `M_R^{1/(2R)} ≤ C_main (L^{ϑ-A_0} + (R(J+1)^{-K})^{1/2} + L^{CK+3A_0+1} f^{-1/20})`, with `C_main` and
 the threshold `L_0` chosen after the fixed data (K, A_0, C, ϑ, the implied constants c_Y, c_ϑ of line 640,
 v_0, η_m, ψ_m, T_0, G_0, G_1) and before the matrix data. The proof is `moment_final` (the four closed
 stages composed, audited before) with its two remaining non-standing hypotheses discharged: `heps` by
 M2 (i) and the bound by M2 (ii); the `0 ≤` by M1.
* `lww_corollary`: the corollary (lines 676-677, 818) at the parameters of [LWW]: `M_R ≤ L^{-2RG}`, by
 `eq_main` at `C = 1/2`, `ϑ = 1/5` with M3 (a) and (b).

The hypotheses left are the paper's standing assumptions of line 640 as `moment_final` states them
(BandHyp, Mertens `v_0 ≤ V_i`, `log f ≤ w_i`, the supports and sup bounds of η and ψ_1, `cmp = cmpM1`) and
the representation `PsiRep ψ_1 g G_0 G_1`, which M4 supplies for every smooth compactly supported ψ_1
(`psiRep_of_smooth` below; `G_0, G_1` are then whatever M4 provides).
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMainCompose

/-- `C_l`: the constant of lem:clean. -/
noncomputable def Cl (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) : ℝ := Clean.Cclean K v0 ηm ψm T0 G0 G1

/-- `C_d`: the number of nonempty mask pairs times the prefactor of `Cdirty` at
`Cc = 4 η_m² ψ_m`, `Ct = |T_0|`, `Cx = CxB2`. -/
noncomputable def Cd (K : ℕ) (v0 ηm ψm T0 : ℝ) : ℝ :=
  ((2 ^ K) ^ 2 - 1) *
    (16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ K * Real.sqrt ((K : ℝ) + 1) +
      16 * (2 * |T0| + 1) * (4 * ηm ^ 2 * ψm) + BoxB2.CxB2 K v0 |T0| (4 * ηm ^ 2 * ψm))

lemma Cl_nonneg (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) (hv0 : 0 < v0) (hψm : 0 ≤ ψm) (hG0 : 0 ≤ G0)
    (hG1 : 0 ≤ G1) : 0 ≤ Cl K v0 ηm ψm T0 G0 G1 := by
  unfold Cl Clean.Cclean Clean.Cone Clean.Cb Clean.Cschur Box.boxConstant
  have hv : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have hG : 0 ≤ G0 + G1 := add_nonneg hG0 hG1
  have h1 : 0 ≤ 3 * ηm ^ 2 * v0⁻¹ ^ K := by positivity
  have h2 : 0 ≤ 1000 * (4 * (Clean.Ct T0 + 16) ^ 2 + 1) * (G0 + G1) := by positivity
  have h3 : 0 ≤ 64 * (K : ℝ) * (2 * |T0| + 1) * ηm ^ 2 * ψm * v0⁻¹ := by positivity
  exact add_nonneg (mul_nonneg h1 h2) h3

lemma Cd_nonneg (K : ℕ) (v0 ηm ψm T0 : ℝ) (hψm : 0 ≤ ψm) : 0 ≤ Cd K v0 ηm ψm T0 := by
  unfold Cd BoxB2.CxB2
  have hm : 0 ≤ max 1 v0⁻¹ := le_trans zero_le_one (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ (2 ^ K) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hc : 0 ≤ 4 * ηm ^ 2 * ψm := by positivity
  have h3 : 0 ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ K * Real.sqrt ((K : ℝ) + 1) := by positivity
  have h4 : 0 ≤ 16 * (2 * |T0| + 1) * (4 * ηm ^ 2 * ψm) := by positivity
  have h5 : 0 ≤ 64 * (4 * ηm ^ 2 * ψm) * (|T0| + 16) ^ 2 * (max 1 v0⁻¹) ^ K := by positivity
  exact mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (add_nonneg h3 h4) h5)

/-- The base of `moment_final`'s bound is M2's `P` with `Cl`, `Cd` above, `K = X.K`, `J = X.J`, `Y = k.Y`. -/
lemma base_eq (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (R : ℕ) :
    Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R =
      Cl X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        Cd X.K v0 ηm ψm T0 *
          (Real.sqrt (((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
              ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
            ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ)))) := by
  unfold Cl Cd AuditCompose.Cdirty
  ring

lemma real_of_nonneg (M : ℂ) (him : M.im = 0) (hre : 0 ≤ M.re) :
    M = ((M.re : ℝ) : ℂ) ∧ ‖M‖ = M.re := by
  have hM : M = ((M.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨hM, ?_⟩
  conv_lhs => rw [hM]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]

/-- **(eq:main)** for the paper's matrix (lines 673-678). -/
theorem eq_main (K : ℕ) (A0 C θ cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  by_cases hpos : 0 ≤ ψm ∧ 0 ≤ G0 ∧ 0 ≤ G1
  · obtain ⟨hψm, hG0, hG1⟩ := hpos
    obtain ⟨Cmain, L0, hM2⟩ := AuditMain.m2.2 K A0 C θ cY cθ (Cl K v0 ηm ψm T0 G0 G1)
      (Cd K v0 ηm ψm T0) hK hA0 hC hθ0 hθ1 hcY hcθ (Cl_nonneg K v0 ηm ψm T0 G0 G1 hv0 hψm hG0 hG1)
      (Cd_nonneg K v0 ηm ψm T0 hψm)
    refine ⟨Cmain, max L0 1, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    have hL0 : L0 ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hexp : (0 : ℝ) ≤ 4 * C * K + 1 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) zero_le_one
    have hf1 : 1 ≤ f := le_trans (Real.one_le_rpow hL1 hexp) hfL
    obtain ⟨heps, hmain⟩ := hM2 L f k.Y X.J R hL0 hR hRL hq hfL hY hfY hlogY
    have hB : 1 ≤ X.K * R := by
      rw [hXK]
      exact Nat.mul_pos (by omega) (by omega)
    have hmf := AuditCleanCompose.moment_final X k L A0 f v0 ηm ψm T0 G0 G1 g R hcmp hBand hv0 hV
      hf1 hw hη hψ hY hL1 hA0 hηs hψs hrep hB (by rw [hXK]; exact heps)
    rw [base_eq, hXK] at hmf
    have hroot := hmain _ hmf
    obtain ⟨him, hre⟩ := AuditMain.m1 (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R
    obtain ⟨hM, hnorm⟩ := real_of_nonneg _ him hre
    refine ⟨hM, hre, ?_⟩
    rw [← hnorm]
    exact hroot
  · refine ⟨0, 0, ?_⟩
    intro X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
    exfalso
    apply hpos
    refine ⟨le_trans (abs_nonneg _) (hψ 0),
      le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) hrep.2.2.1, ?_⟩
    have h1 := hrep.2.2.2 1 one_pos
    rw [div_one] at h1
    exact le_trans (MeasureTheory.integral_nonneg fun v => norm_nonneg _) h1

/-- **The corollary of thm:moment** (lines 676-677, 818) at the parameters of [LWW] (line 640):
`f = exp(L^{1/10})`, `J = ⌊L^{0.01}⌋`, `R = ⌈L^{1/2}/2⌉`, `ϑ = 1/5`: `0 ≤ M_R ≤ L^{-2RG}`. -/
theorem lww_corollary (K : ℕ) (G A0 cY cθ v0 ηm ψm T0 G0 G1 : ℝ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0 : 0 < v0) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K → Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
      (∀ x, T0 < |x| → k.ψ1 x = 0) → Clean.PsiRep k.ψ1 g G0 G1 →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  obtain ⟨Cmain, L0, hmain⟩ := eq_main K A0 (1 / 2) (1 / 5) cY cθ v0 ηm ψm T0 G0 G1 hK1
    (by linarith) (by norm_num) (by norm_num) (by norm_num) hcY hcθ hv0
  obtain ⟨L1, ha⟩ := AuditMain.m3.2.1 G A0 K hG hA0 hK
  obtain ⟨L2, hb⟩ := AuditMain.m3.2.2.1 G A0 K hG hA0 hK (max Cmain 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨max (max L0 L1) (max L2 1), ?_⟩
  intro X k L f g R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hψ hηs hψs hrep
  have hL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1 : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLone : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hLone
  have hfpos : 0 < f := by rw [hf]; exact Real.exp_pos _
  obtain ⟨hR1, hRL, hq, hfL⟩ := ha L hL1 f X.J R hf hJ hR
  obtain ⟨-, hre, hbound⟩ := hmain X k L f g R hXK hL0 hR1 hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hψ hηs hψs hrep
  obtain ⟨him, -⟩ := AuditMain.m1 (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R
  obtain ⟨-, hnorm⟩ := real_of_nonneg _ him hre
  have hbr : 0 ≤ L ^ ((1 / 5 : ℝ) - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) := by
    have e1 := Real.rpow_nonneg hLpos.le ((1 / 5 : ℝ) - A0)
    have e2 := Real.sqrt_nonneg ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹)
    have e3 := Real.rpow_nonneg hLpos.le ((1 / 2 : ℝ) * K + 3 * A0 + 1)
    have e4 := Real.rpow_nonneg hfpos.le (-(1 / 20 : ℝ))
    have e5 := mul_nonneg e3 e4
    linarith
  have hfin := hb L hL2 f X.J R hf hJ hR (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R)
    (by rw [hnorm]; exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_left _ _) hbr))
  rw [hnorm] at hfin
  exact ⟨him, hre, hfin⟩

/-- M4 supplies the representation for every smooth compactly supported real ψ_1 (lines 640, 763). -/
theorem psiRep_of_smooth (ψ : ℝ → ℝ) (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1 :=
  AuditMain.m4.2 ψ hs hc

end AuditMainCompose
end


-- 原模块 AuditMainFinal
section
/-!
Outside audit of Main, part 4: thm:moment with ψ₁ as the paper fixes it (line 640: a real
`ψ_1 ∈ C_c^∞(ℝ)`), with no Fourier representation, sup bound or support radius assumed for ψ₁: M4 supplies
`g, G_0, G_1`; continuity and compact support supply `ψ_m` and `T_0`.

* `eq_main_smooth`: (eq:main) for the paper's matrix, `C_main` and `L_0` depending only on the fixed data
 (K, A_0, C, ϑ, c_Y, c_ϑ, v_0, η_m and the fixed ψ).
* `lww_corollary_smooth`: `0 ≤ M_R ≤ L^{-2RG}` at the parameters of [LWW].
* `eqMainSmooth_nonvac`, `corollarySmooth_nonvac`: the hypotheses of each hold jointly above every
 threshold, for the C^∞ bump of Clean as ψ.

The only analytic input left as a hypothesis is Mertens' `v_0 ≤ V_i` (line 640), with the other standing
assumptions of line 640 (`BandHyp`, `log f ≤ w_i`, `Y ≫ f`, `log Y ≪ L^ϑ`, the support and bound of η,
`cmp = cmpM1`).
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMainFinal

theorem eq_main_smooth (K : ℕ) (A0 C θ cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hv0 : 0 < v0) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Cmain, L0, h⟩ :=
    AuditMainCompose.eq_main K A0 C θ cY cθ v0 ηm ψm T0 G0 G1 hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, L0, ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hηs hψ
  have hψb : ∀ x, |k.ψ1 x| ≤ ψm := fun x => by rw [hψ, ← Real.norm_eq_abs]; exact hψm x
  have hψs : ∀ x, T0 < |x| → k.ψ1 x = 0 := by
    intro x hx
    rw [hψ]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hT0 hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hrep' : Clean.PsiRep k.ψ1 g G0 G1 := by rw [hψ]; exact hrep
  exact h X k L f g R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw hη hψb hηs hψs hrep'

theorem lww_corollary_smooth (K : ℕ) (G A0 cY cθ v0 ηm : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0 : 0 < v0) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y → BandHyp X → (∀ i, v0 ≤ Vb X i) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  obtain ⟨g, G0, G1, hrep⟩ := AuditMain.m4.2 ψ hs hc
  obtain ⟨ψm, hψm⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨T0, hT0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hc.isCompact.isBounded
  obtain ⟨Lstar, h⟩ :=
    AuditMainCompose.lww_corollary K G A0 cY cθ v0 ηm ψm T0 G0 G1 hG hA0 hK hcY hcθ hv0
  refine ⟨Lstar, ?_⟩
  intro X k L f R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hηs hψ
  have hψb : ∀ x, |k.ψ1 x| ≤ ψm := fun x => by rw [hψ, ← Real.norm_eq_abs]; exact hψm x
  have hψs : ∀ x, T0 < |x| → k.ψ1 x = 0 := by
    intro x hx
    rw [hψ]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb := hT0 hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hrep' : Clean.PsiRep k.ψ1 g G0 G1 := by rw [hψ]; exact hrep
  exact h X k L f g R hXK hL hf hJ hR hY hfY hlogY hcmp hBand hV hw hη hψb hηs hψs hrep'

end AuditMainFinal
end


-- 原模块 MertensV2
section
/-!
Frozen statements for V2 of Mertens.
All analytic variables and powers below are real. Fin K is zero-based.
VsumPins and the convention pins are conclusions, never hypotheses.
-/
namespace MertensV2

/-- The arithmetic parts (i)--(iii), with the goal's substituted value of f. -/
def V2arith : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∀ a : Fin K → ℝ, StrictMono a →
    (∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)) →
    ∃ L4 : ℝ, ∀ L : ℝ, L4 ≤ L →
      (∀ i : Fin K, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ))

/-- The full target (i)--(iv); v0 and L4 precede the universally quantified L. -/
def V2 : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∀ a : Fin K → ℝ, StrictMono a →
    (∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)) →
    ∃ v0 L4 : ℝ, 0 < v0 ∧ ∀ L : ℝ, L4 ≤ L →
      (∀ i : Fin K, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ)) ∧
      (∀ i : Fin K, v0 ≤ Band.Vsum 2 (L ^ (a i)))

/-- The exponent hypotheses are satisfiable for each permitted K. -/
def V2NonVac : Prop :=
  Band.VsumPins ∧
  (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) ∧
  ∀ (K : ℕ), 1 ≤ K → ∃ a : Fin K → ℝ, StrictMono a ∧
    ∀ i : Fin K, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ)

end MertensV2
end


-- 原模块 V2BridgeV1
section
open Filter
theorem MertensV2.root_of (hA : MertensV2.V2arith) (hV1 : MertensV1.V1) : MertensV2.V2 := by
  refine ⟨hA.1, hA.2.1, ?_⟩
  intro K hK a ha hb
  obtain ⟨v0, W0, hv0, hv⟩ := hV1.2.2 2 le_rfl
  obtain ⟨LA, hLA⟩ := hA.2.2 K hK a ha hb
  have hg : ∀ᶠ L : ℝ in atTop, ∀ i : Fin K, W0 ≤ L ^ (a i) :=
    Filter.eventually_all.mpr fun i =>
      (tendsto_rpow_atTop (lt_trans (by norm_num) (hb i).1)).eventually (eventually_ge_atTop W0)
  obtain ⟨LB, hLB⟩ := Filter.eventually_atTop.mp hg
  refine ⟨v0, max LA LB, hv0, fun L hL => ?_⟩
  obtain ⟨hI, hII, hIII⟩ := hLA L ((le_max_left LA LB).trans hL)
  exact ⟨hI, hII, hIII, fun i => hv _ (hLB L ((le_max_right LA LB).trans hL) i)⟩
end


-- 原模块 V2LocalProof
section
open Filter
open scoped Topology
namespace MertensV2Proof

theorem power_gap (a b : ℝ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, 2 * L ^ a < L ^ b := by
  have hg : ∀ᶠ L : ℝ in atTop, 2 < L ^ (b - a) :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop 2
  filter_upwards [hg, eventually_ge_atTop (1 : ℝ)] with L hgap hL
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : 0 < L ^ a := Real.rpow_pos_of_pos hpos a
  have he : b = a + (b - a) := by ring
  rw [he, Real.rpow_add hpos]
  nlinarith

theorem arithmetic (K : ℕ) (a : Fin K → ℝ) (ha : StrictMono a)
    (hb : ∀ i, (1 / 10 : ℝ) ≤ a i ∧ a i < (1 / 5 : ℝ)) :
    ∃ L4 : ℝ, ∀ L : ℝ, L4 ≤ L →
      (∀ i, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ)) := by
  have hsep : ∀ᶠ L : ℝ in atTop,
      ∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · filter_upwards [power_gap (a i) (a j) (ha hij)] with L hL
      exact fun _ => hL
    · exact Filter.Eventually.of_forall (fun L h => (hij h).elim)
  have hupper : ∀ᶠ L : ℝ in atTop,
      ∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [power_gap (a i) (1 / 5 : ℝ) (hb i).2] with L hL
    exact hL.le
  apply Filter.eventually_atTop.mp
  filter_upwards [hsep, hupper, eventually_ge_atTop (1 : ℝ)] with L hs hu hL
  refine ⟨?_, hs, hu⟩
  intro i
  rw [Real.log_exp]
  exact Real.rpow_le_rpow_of_exponent_le hL (hb i).1

theorem nonvac (K : ℕ) :
    ∃ a : Fin K → ℝ, StrictMono a ∧
      ∀ i, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ) := by
  let a : Fin K → ℝ := fun i => 1 / 10 + ((i : ℕ) + 1 : ℝ) / (10 * (K + 1))
  have hden : (0 : ℝ) < 10 * (K + 1 : ℝ) := by positivity
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    dsimp [a]
    have hnum : ((i : ℕ) + 1 : ℝ) < ((j : ℕ) + 1 : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 < (j : ℕ) + 1 by omega)
    have hfrac := (div_lt_div_iff_of_pos_right hden).mpr hnum
    linarith
  · intro i
    dsimp [a]
    constructor
    · have hpos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / (10 * (K + 1)) := by positivity
      linarith
    · have hi : ((i : ℕ) : ℝ) < K := by exact_mod_cast i.isLt
      have hfrac : (((i : ℕ) + 1 : ℝ) / (10 * (K + 1))) < 1 / 10 := by
        apply (div_lt_iff₀ hden).mpr
        nlinarith
      linarith


theorem conventions : (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) := by
  refine ⟨by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x hx
    exact Real.zero_rpow hx
  · intro x
    exact Real.one_rpow x
  · intro L x hL
    exact Real.rpow_def_of_neg hL x
  · intro L x hL
    exact Real.rpow_def_of_pos hL x
  · intro x
    exact Real.log_exp x

theorem arith_of_pins (hPins : Band.VsumPins) : MertensV2.V2arith := by
  refine ⟨hPins, conventions, ?_⟩
  intro K _hK a ha hb
  exact arithmetic K a ha (fun i => ⟨(hb i).1.le, (hb i).2⟩)

theorem nonvac_of_pins (hPins : Band.VsumPins) : MertensV2.V2NonVac := by
  refine ⟨hPins, conventions, ?_⟩
  intro K _hK
  exact nonvac K

end MertensV2Proof
end


-- 原模块 AuditMertensFinal
section
/-!
Outside audit of Mertens: thm:moment with Mertens' lower bound proved, not assumed.

Main's `AuditMainFinal` proved (eq:main) and the [LWW] corollary with the paper's analytic standing
input `v_0 ≤ V_i` (line 640) as a hypothesis on arbitrary bands. Here the bands are the paper's
`P_i = {p prime : e^{w_i} < p ≤ e^{c w_i}}` (line 640), and Mertens's closed V1/V2 supply the lower
bound, so that hypothesis disappears.

* `v1`, `v2`, `v2NonVac`: the frozen `MertensV1.V1`, `MertensV2.V2`, `MertensV2.V2NonVac` from the closed chain
 (n5 `Band.vsumPins`, n24 `MertensV1.v1_root`, n12 `MertensV2Proof.arith_of_pins`, n14 `MertensV2.root_of`,
 n15 `MertensV2Proof.nonvac_of_pins`).
* `v3`: the frozen `MertensV3.V3` (n22 `MertensV3.root382` over n10, n20 and their chain n3, n7, n16, n17, n19).
* `vb_lww_asymp`: line 640's `V_i = log c + o(1)` at the parameters of [LWW], uniformly in `i`.
* `lww_corollary_bands`: `0 ≤ M_R ≤ L^{-2RG}` at the parameters of [LWW] (`c = 2`, `w_i = L^{a_i}` with
 `1/10 < a_1 < ... < a_K < 1/5`), for the paper's bands; `BandHyp`, `v_0 ≤ V_i` and `log f ≤ w_i` are derived.
* `eq_main_bands`: (eq:main) for the paper's bands at any fixed `c ≥ 2`, under line 640's band conditions
 `log f ≤ w_i` and `w_{i+1} > c w_i`; `BandHyp` and `v_0 ≤ V_i` are derived.
* `corollaryBands_nonvac`, `eqMainBands_nonvac`: the hypotheses of each hold jointly above every threshold,
 with every `V_i > 0`.
-/

open Reg Count Dirty
open scoped ContDiff

namespace AuditMertensFinal

theorem v2 : MertensV2.V2 :=
  MertensV2.root_of (MertensV2Proof.arith_of_pins Band.vsumPins) v1

theorem v2NonVac : MertensV2.V2NonVac := MertensV2Proof.nonvac_of_pins Band.vsumPins

/-- On a band given by the paper's formula, `V_i` of `sec:dirty` is the band sum of Mertens. -/
lemma vb_eq (X : Data) (i : Fin X.K) (c : ℝ)
    (h : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) :
    Vb X i = Band.Vsum c (X.w i) := by
  show ∑ p ∈ (X.band i).filter Nat.Prime, (1 : ℝ) / p = _
  rw [h, Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.1 hp).2.1)]
  rfl

/-- Membership in a band given by the paper's formula. -/
lemma mem_of_eq (X : Data) (i : Fin X.K) (c : ℝ)
    (h : X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) (p : ℕ) :
    p ∈ X.band i ↔ p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  rw [h]
  exact Band.mem_band c (X.w i) p

/-- Disjointness from separation: if `c w_i < w_j` whenever `i < j`, the paper's bands are disjoint. -/
lemma disjoint_of_sep (X : Data) (c : ℝ)
    (h : ∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsep : ∀ i j, i < j → c * X.w i ≤ X.w j) :
    ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j) := by
  have key : ∀ i j, i < j → ∀ p, p ∈ X.band i → p ∈ X.band j → False := by
    intro i j hij p hpi hpj
    have h1 := ((mem_of_eq X i c (h i) p).1 hpi).2.2
    have h2 := ((mem_of_eq X j c (h j) p).1 hpj).2.1
    have h3 : Real.exp (c * X.w i) ≤ Real.exp (X.w j) := Real.exp_le_exp.2 (hsep i j hij)
    linarith
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt p hpi hpj
  · exact key j i hlt p hpj hpi

/-- From the paper's `w_{i+1} > c w_i` (line 640), with `c ≥ 1` and `w_i ≥ 0`: `c w_i < w_j` whenever `i < j`. -/
lemma sep_of_succ (X : Data) (c : ℝ) (hc1 : 1 ≤ c) (hw0 : ∀ i, 0 ≤ X.w i)
    (hs : ∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) :
    ∀ i j : Fin X.K, i < j → c * X.w i < X.w j := by
  have key : ∀ n : ℕ, ∀ i j : Fin X.K, (i : ℕ) + 1 + n = j → c * X.w i < X.w j := by
    intro n
    induction n with
    | zero => intro i j h; exact hs i j (by simpa using h)
    | succ n ih =>
      intro i j h
      have hlt : (i : ℕ) + 1 + n < X.K := by have := j.isLt; omega
      have h1 := ih i ⟨(i : ℕ) + 1 + n, hlt⟩ rfl
      have h2 := hs ⟨(i : ℕ) + 1 + n, hlt⟩ j (by show (i : ℕ) + 1 + n + 1 = j; omega)
      have h3 : X.w ⟨(i : ℕ) + 1 + n, hlt⟩ ≤ c * X.w ⟨(i : ℕ) + 1 + n, hlt⟩ :=
        le_mul_of_one_le_left (hw0 _) hc1
      linarith
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  exact key ((j : ℕ) - (i : ℕ) - 1) i j (by omega)

/-- Line 640's `V_i = log c + o(1)` for the paper's bands at the parameters of [LWW] (`c = 2`,
`w_i = L^{a_i}`), uniformly in `i`: `|V_i - log 2| ≤ ε` for every `i` once `L` is large. -/
theorem vb_lww_asymp (K : ℕ) (hK : 1 ≤ K) (a : Fin K → ℝ) (ha : StrictMono a)
    (ha' : ∀ i, (1 / 10 : ℝ) < a i ∧ a i < 1 / 5) (ε : ℝ) (hε : 0 < ε) :
    ∃ L5 : ℝ, ∀ (X : Data) (L : ℝ) (hXK : X.K = K), L5 ≤ L →
      (∀ i, X.w i = L ^ (a (Fin.cast hXK i))) →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      ∀ i, |Vb X i - Real.log 2| ≤ ε := by
  obtain ⟨W0, hW0⟩ := v3.2.2 2 (by norm_num) ε hε
  obtain ⟨v0, L4, -, hL4⟩ := v2.2.2 K hK a ha ha'
  have hm0 : (0 : ℝ) ≤ max W0 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨max L4 ((max W0 1) ^ (10 : ℕ)), ?_⟩
  intro X L hXK hL hw hband i
  have hLm : (max W0 1) ^ (10 : ℕ) ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hi, -, -, -⟩ := hL4 L (le_trans (le_max_left _ _) hL)
  have h1 : max W0 1 ≤ L ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg hm0 10) hLm (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have he : ((max W0 1) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = max W0 1 := by
      rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hm0 (by norm_num)
    rwa [he] at h
  have h2 : L ^ (1 / 10 : ℝ) ≤ X.w i := by
    rw [hw i]
    have := hi (Fin.cast hXK i)
    rwa [Real.log_exp] at this
  rw [vb_eq X i 2 (hband i)]
  exact hW0 _ (le_trans (le_max_left _ _) (le_trans h1 h2))

/-- The [LWW] corollary for the paper's bands (`c = 2`, `w_i = L^{a_i}`): Mertens is proved, not assumed. -/
theorem lww_corollary_bands (K : ℕ) (G A0 cY cθ ηm : ℝ) (ψ : ℝ → ℝ) (a : Fin K → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hG : 0 < G) (hA0 : G + 3 < A0) (hK : 200 * (G + 3) < (K : ℝ)) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (ha : StrictMono a) (ha' : ∀ i, (1 / 10 : ℝ) < a i ∧ a i < 1 / 5) :
    ∃ Lstar : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ) (hXK : X.K = K),
      Lstar ≤ L → f = Real.exp (L ^ (1 / 10 : ℝ)) → X.J = ⌊L ^ (0.01 : ℝ)⌋₊ →
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
      1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.w i = L ^ (a (Fin.cast hXK i))) →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).im = 0 ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ≤
          L ^ (-(2 * (R : ℝ) * G)) := by
  have hK1 : 1 ≤ K := by
    have h : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast h
  obtain ⟨v0, L4, hv0, hL4⟩ := v2.2.2 K hK1 a ha ha'
  obtain ⟨Lc, hcor⟩ :=
    AuditMainFinal.lww_corollary_smooth K G A0 cY cθ v0 ηm ψ hs hc hG hA0 hK hcY hcθ hv0
  refine ⟨max Lc L4, ?_⟩
  intro X k L f R hXK hL hf hJ hR hY hfY hlogY hcmp hw hband hη hηs hψ
  obtain ⟨hi, hii, -, hiv⟩ := hL4 L (le_trans (le_max_right _ _) hL)
  have hsep : ∀ i j, i < j → 2 * X.w i ≤ X.w j := by
    intro i j hij
    have hc' : Fin.cast hXK i < Fin.cast hXK j := hij
    rw [hw i, hw j]
    exact (hii _ _ hc').le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((mem_of_eq X i 2 (hband i) p).1 hp).1, ((mem_of_eq X i 2 (hband i) p).1 hp).2.1⟩,
      disjoint_of_sep X 2 hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [vb_eq X i 2 (hband i), hw i]
    exact hiv _
  have hwf : ∀ i, Real.log f ≤ X.w i := by
    intro i
    rw [hf, hw i]
    exact hi _
  exact hcor X k L f R hXK (le_trans (le_max_left _ _) hL) hf hJ hR hY hfY hlogY hcmp hBand hV hwf
    hη hηs hψ

/-- (eq:main) for the paper's bands at a fixed `c ≥ 2`: Mertens is proved, not assumed. -/
theorem eq_main_bands (K : ℕ) (A0 C θ cY cθ ηm c : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY)
    (hcθ : 0 < cθ) (hc2 : 2 ≤ c) :
    ∃ Cmain L0 : ℝ, ∀ (X : Data) (k : Kern) (L f : ℝ) (R : ℕ),
      X.K = K → L0 ≤ L → 1 ≤ R → (R : ℝ) ≤ L ^ C → (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 →
      L ^ (4 * C * K + 1) ≤ f → 1 ≤ k.Y → f ≤ cY * k.Y → Real.log k.Y ≤ cθ * L ^ θ →
      k.cmp = cmpM1 L A0 k.Y →
      (∀ i, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i j : Fin X.K, (i : ℕ) + 1 = j → c * X.w i < X.w j) → (∀ i, Real.log f ≤ X.w i) →
      (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) → k.ψ1 = ψ →
      moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R =
          (((moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re : ℝ) : ℂ) ∧
        0 ≤ (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ∧
        (moment (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R).re ^ ((1 : ℝ) / (2 * R)) ≤
          Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹) +
            L ^ (C * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) := by
  obtain ⟨v0, W0, hv0, hW0⟩ := v1.2.2 c hc2
  obtain ⟨Cmain, L0', h⟩ :=
    AuditMainFinal.eq_main_smooth K A0 C θ cY cθ v0 ηm ψ hs hc hK hA0 hC hθ0 hθ1 hcY hcθ hv0
  refine ⟨Cmain, max L0' (max 1 (Real.exp W0)), ?_⟩
  intro X k L f R hXK hL hR hRL hq hfL hY hfY hlogY hcmp hband hsucc hw hη hηs hψ
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLW : Real.exp W0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have h1e : (1 : ℝ) ≤ 4 * C * K + 1 := by
    have : (0 : ℝ) ≤ 4 * C * K := mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)
    linarith
  have hLf : L ≤ f := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 h1e
    rw [Real.rpow_one] at this
    exact le_trans this hfL
  have hW0f : W0 ≤ Real.log f := by
    have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
    have h1 : W0 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos W0) hLW
      rwa [Real.log_exp] at this
    exact le_trans h1 (Real.log_le_log hL0 hLf)
  have hw0 : ∀ i, 0 ≤ X.w i := fun i =>
    le_trans (Real.log_nonneg (le_trans hL1 hLf)) (hw i)
  have hsep : ∀ i j, i < j → c * X.w i ≤ X.w j := fun i j hij =>
    (sep_of_succ X c (by linarith) hw0 hsucc i j hij).le
  have hBand : BandHyp X :=
    ⟨fun i p hp => ⟨((mem_of_eq X i c (hband i) p).1 hp).1, ((mem_of_eq X i c (hband i) p).1 hp).2.1⟩,
      disjoint_of_sep X c hband hsep⟩
  have hV : ∀ i, v0 ≤ Vb X i := by
    intro i
    rw [vb_eq X i c (hband i)]
    exact hW0 _ (le_trans hW0f (hw i))
  exact h X k L f R hXK (le_trans (le_max_left _ _) hL) hR hRL hq hfL hY hfY hlogY hcmp hBand hV hw
    hη hηs hψ

end AuditMertensFinal
end

#print axioms AuditClean.c3
#print axioms AuditMain.m1
#print axioms AuditMain.m2
#print axioms AuditMain.m3
#print axioms AuditMain.m4
#print axioms AuditMertensFinal.eq_main_bands
#print axioms AuditMertensFinal.lww_corollary_bands
