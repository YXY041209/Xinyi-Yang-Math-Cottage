module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 PairTargets
section
/-! Target shapes for Pairing. -/

namespace EnginePair

open Reg Count Dirty Engine EngineRoot Matrix

/-- N: (eq:fnorm) for every bounded `f`, when a prime fixes its site (the bands are disjoint). -/
def N : Prop :=
  ∃ Cn : ℝ, ∀ (X : Data) (A B S : ℝ) (f : AState X A B → ℂ),
    1 ≤ A → 1 ≤ B → (∀ q q' : Site X, val q = val q' → q = q') → (∀ x, ‖f x‖ ≤ S) →
    normStar X f ≤ Cn * A * B * S ^ 2

/-- G: (eq:goodremoved), exact form: removing the good-state restriction costs at most `S^2` times the two
edge masses of (eq:rootedge). -/
def G : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B S : ℝ) (f : AState X A B → ℂ),
    (∀ x, ‖f x‖ ≤ S) →
    ‖pairStar X (KK X k L A0 ν A B) f - pairStar X (AAnu X k L A0 ν A B) f‖ ≤
      S ^ 2 * (edgeMass X k ν A B (kNuRaw X k ν A B) + edgeMass X k ν A B (kNuComp X k L A0 ν A B))

/-- PBody: (eq:pairing) for every bounded `f`. This is the statement to audit against the paper. -/
def PBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Cp x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (AAnu X k (Real.log x) A0 ν A B) f‖ ≤
          Cp * (A * B) * S ^ 2 * Real.log x ^ (-E0)

/-- P: `PBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def P : Prop := Inputs → PBody

end EnginePair
end


-- 原模块 PairGProof541
section
/-! unit audit : G (eq:goodremoved, the paper lines 1027-1030), exact form.
Proof of the frozen EnginePair.G (n17) by the triangle inequality. -/

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

namespace PairGProof541

set_option maxHeartbeats 2500000 in
theorem pair_sub (X : Data) {A B : ℝ} (M M' : Matrix (AState X A B) (AState X A B) ℂ)
    (f : AState X A B → ℂ) : pairStar X (M - M') f = pairStar X M f - pairStar X M' f := by
  unfold pairStar
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← map_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply, sub_mul]

theorem kk_sub_aanu (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) :
    KK X k L A0 ν A B x y - AAnu X k L A0 ν A B x y =
      KK X k L A0 ν A B x y * (badPair X k ν A B x y : ℂ) := by
  unfold AAnu badPair
  split_ifs <;> simp

theorem G_local : EnginePair.G := by
  intro X k L A0 ν A B S f hf
  rw [← pair_sub]
  set M := KK X k L A0 ν A B - AAnu X k L A0 ν A B with hM
  have hb0 : ∀ x y, 0 ≤ badPair X k ν A B x y := fun x y => by
    unfold badPair; split_ifs <;> norm_num
  have hMe : ∀ x y, ‖M x y‖ ≤
      (‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) * badPair X k ν A B x y := by
    intro x y
    rw [hM, Matrix.sub_apply, kk_sub_aanu, norm_mul]
    have hb : ‖(badPair X k ν A B x y : ℂ)‖ = badPair X k ν A B x y := by
      unfold badPair; split_ifs <;> simp
    rw [hb]
    apply mul_le_mul_of_nonneg_right _ (hb0 x y)
    unfold KK; exact norm_sub_le _ _
  rcases isEmpty_or_nonempty (AState X A B) with hE | ⟨⟨x0⟩⟩
  · simp [pairStar, edgeMass]
  · have hS : 0 ≤ S := le_trans (norm_nonneg _) (hf x0)
    unfold pairStar edgeMass
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have key : ‖∑ x, f x * (starRingEnd ℂ) (∑ y, M x y * f y)‖ ≤
        ∑ x, ∑ y, S ^ 2 * ((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
          badPair X k ν A B x y) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, RCLike.norm_conj]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul]
      have h3 := hMe x y
      have h4 := le_trans (norm_nonneg _) h3
      calc ‖f x‖ * (‖M x y‖ * ‖f y‖)
          ≤ S * (((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
              badPair X k ν A B x y) * S) := by
            apply mul_le_mul (hf x) _ (by positivity) hS
            exact mul_le_mul h3 (hf y) (norm_nonneg _) h4
        _ = S ^ 2 * ((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
              badPair X k ν A B x y) := by ring
    calc C (setup X) ^ 2 * ‖∑ x, f x * (starRingEnd ℂ) (∑ y, M x y * f y)‖
        ≤ C (setup X) ^ 2 * ∑ x, ∑ y, S ^ 2 * ((‖kNuRaw X k ν A B x y‖ +
            ‖kNuComp X k L A0 ν A B x y‖) * badPair X k ν A B x y) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = S ^ 2 * (C (setup X) ^ 2 * ∑ x, ∑ y, ‖kNuRaw X k ν A B x y‖ * badPair X k ν A B x y +
            C (setup X) ^ 2 * ∑ x, ∑ y, ‖kNuComp X k L A0 ν A B x y‖ * badPair X k ν A B x y) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end PairGProof541
end


-- 原模块 PairI
section
/-!
# I (the paper line 1013): the interval partition for `P_2/P_1`

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Locality. A nonzero entry of `𝒦 = KK` between two states forces the window `d0 ≤ D < 2 d0` and
`ψ_1(-(t/Y)/ν) ≠ 0` (the frozen `envNu`), hence `|det(P,Q)| ≤ 2 max(T0,0) |ν| d0 Y`, hence
`|P_2/P_1 - Q_2/Q_1| ≤ 2 max(T0,0) |ν| ℓ` (as `P_1, Q_1 ≥ A`), so the interval indices differ by at most
`2 max(T0,0) |ν| + 1`. Only the support of `ψ_1` enters (the support of `η` is not needed).
(b) `𝒜 = AAnu` vanishes wherever `𝒦` does.
(c) Count. Two positions of the box in one interval have `|det(P,Q)| < 256 d0 Y`, and the solutions `Q`
of `det(P,Q) = j` in the box differ by `m P` with `|m| ≤ 15`; so each interval holds at most
`31 (512 d0 Y + 1)` primitive positions of the box (`≤ 15934 d0 Y` once `d0 Y ≥ 1/2`).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- I: locality of `KK` and `AAnu` with respect to the intervals, and the number of positions per interval. -/
def I : Prop :=
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T0 : ℝ) (x y : AState X A B),
    ν ≠ 0 → 0 < A → 0 < k.Y → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    KK X k L A0 ν A B x y ≠ 0 →
    ((|ivl k A (posA x) - ivl k A (posA y)| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    AAnu X k L A0 ν A B x y ≠ 0 → KK X k L A0 ν A B x y ≠ 0) ∧
  (∀ (k : Kern) (A B : ℝ) (j : ℤ), 0 < A → 0 < k.d0 → 0 < k.Y →
    (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤ 31 * (512 * (k.d0 * k.Y) + 1))

end EnginePairPlan
end


-- 原模块 PairH
section
/-!
# H (the paper lines 1013-1015): the moment bound on the states over one interval

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Spectral step, from the closed `Engine.H` (c): for every matrix `M` on the arithmetic states (the paper's
`𝒜`), `𝔅 = M M^*`, `R ≥ 1`, every set `T` of positions (the paper's interval `I_j`) and every `f` with
`|f| ≤ S`, the restriction `f_T` satisfies `Re ⟨f_T, 𝔅^R f_T⟩_* ≤ C_*^2 tr_T #_T S^2`, with
`tr_T = ∑_{posA x ∈ T} Re 𝔅^R(x,x)` and `#_T` the number of states over `T`. (`𝔅^R` is positive
semidefinite, so the pairing is real; the statement bounds its real part.)
(b) Count: `#_T ≤ #(box ∩ T) · (log_2 (16 A))^(K (J+1))`. A state over `P` is a list with `J+1` primes in each
band, all dividing `P_1 ≤ 16 A`; each band has at most `ω(P_1) ≤ log_2 (16 A)` such primes.
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

open Classical in
/-- H: the per-interval spectral bound (from `Engine.H`) and the number of states per interval. -/
def H : Prop :=
  (Engine.H →
    ∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ) (R : ℕ) (T : Set Vec)
      (S : ℝ) (f : AState X A B → ℂ),
      1 ≤ R → (∀ x, ‖f x‖ ≤ S) →
      (pairStar X ((M * Mᴴ) ^ R) (restr T f)).re ≤
        C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2) ∧
  (∀ (X : Data) (A B : ℝ) (T : Set Vec), 1 ≤ A →
    (nOver X A B T : ℝ) ≤
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) * Real.logb 2 (16 * A) ^ (X.K * (X.J + 1)))

end EnginePairPlan
end


-- 原模块 PairLoc
section
/-!
# Loc (the paper lines 1013-1023): localized moments to pairings, for any banded matrix

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

For a matrix `M` on the arithmetic states that is banded for a block index `blk` (a nonzero entry joins
blocks at distance `≤ W`), blocks of at most `Nb` states, `R ≥ 1` and `|f| ≤ S`:
`|⟨f, M f⟩_*| ≤ (2W+1)^(1/2) ‖f‖_*^(2 - 1/R) |C_*^2 tr (M M^*)^R|^(1/(2R)) (Nb S^2)^(1/(2R))`.
Proof plan (lines 1013-1023): `f = ∑_j f_j`; `⟨f_j, M f⟩ = ⟨f_j, M h_j⟩` with `h_j` the restriction to blocks
within `W` of `j`; `Engine.H` (b) bounds each term by `‖h_j‖ ‖f_j‖^(1-1/R) m_j^(1/(2R))`; node H (a) gives
`m_j ≤ tr_j #_j S^2`; node Hol sums over `j`; `∑_j ‖h_j‖^2 ≤ (2W+1) ‖f‖^2`, `∑_j ‖f_j‖^2 = ‖f‖^2`,
`∑_j tr_j = tr`. For `M = AAnu` the trace term is exactly `momentA` (by definition).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- Loc: the pairing of a banded matrix is bounded by the norm, the moment and the block size. -/
def Loc : Prop :=
  Engine.H →
  ∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ) (blk : AState X A B → ℤ)
    (W R : ℕ) (S Nb : ℝ) (f : AState X A B → ℂ),
    1 ≤ R → (∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ)) → (∀ x, ‖f x‖ ≤ S) →
    (∀ j : ℤ, ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) →
    ‖pairStar X M f‖ ≤
      Real.sqrt (2 * (W : ℝ) + 1) * normStar X f ^ (1 - 1 / (2 * (R : ℝ))) *
        ‖((C (setup X) ^ 2 : ℝ) : ℂ) * ∑ x, ((M * Mᴴ) ^ R) x x‖ ^ (1 / (2 * (R : ℝ))) *
          (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))

end EnginePairPlan
end


-- 原模块 PairPar
section
/-!
# Par (the paper lines 1015, 1023): `(max_j #_j)^(1/(2R)) ≤ e` at `R = ⌈L^(θ+2κ)⌉`, explicit threshold

Imports the frozen `PairPlanDefs` by name (for the namespace only). Statement only; no proof.

With `λ = θ + 2κ` and `δ = (θ+κ)/2`, and `L ≥ parL0 = max(2, 20^(1/λ), (4K0)^(1/κ), (2cθ)^(1/(2κ)),
(4 K0 5^δ/δ)^(1/δ))`: `log(31·514) ≤ L^λ/2`, `2 K0 L^(κ+θ) ≤ L^λ/2`, `cθ L^θ ≤ L^λ/2` and
`2 K0 L^κ log(5L) ≤ L^λ/2` (from `log y < y^δ/δ`), so with `log d0 ≤ K0 (J+1) L^θ` (an omission in the window,
node RH), `log Y ≤ cθ L^θ` (RootHyp), `log A ≤ 2L` (`A ≤ x^2`), `J ≤ L^κ` and `log_2(16A) ≤ 5L`, the block size
`31 (512 d0 Y + 1) (log_2 (16 A))^(K0 (J+1))` (nodes I and H) is at most `e^(2R)`. Also `R ≥ 2`.
-/

namespace EnginePairPlan

/-- The explicit threshold for `L = log x`. -/
noncomputable def parL0 (K0 : ℕ) (κ θ cθ : ℝ) : ℝ :=
  max (max 2 ((20 : ℝ) ^ (1 / (θ + 2 * κ))))
    (max (max ((4 * (K0 : ℝ)) ^ (1 / κ)) ((2 * cθ) ^ (1 / (2 * κ))))
      ((4 * (K0 : ℝ) * (5 : ℝ) ^ ((θ + κ) / 2) / ((θ + κ) / 2)) ^ (1 / ((θ + κ) / 2))))

/-- Par: the block size is at most `exp(2R)` beyond the explicit threshold, and `R ≥ 2`. -/
def Par : Prop :=
  ∀ (K0 : ℕ) (κ θ cθ L d0 Y A : ℝ) (J R : ℕ),
    1 ≤ K0 → 0 < κ → 0 < θ → 0 < cθ → parL0 K0 κ θ cθ ≤ L →
    J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
    1 / 2 < d0 → Real.log d0 ≤ (K0 : ℝ) * ((J : ℝ) + 1) * L ^ θ →
    1 ≤ Y → Real.log Y ≤ cθ * L ^ θ →
    1 ≤ A → Real.log A ≤ 2 * L →
    2 ≤ R ∧
      31 * (512 * (d0 * Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) ≤ Real.exp (2 * (R : ℝ))

end EnginePairPlan
end


-- 原模块 PairComposeTools546
section
/-! Scalar bookkeeping for the paper lines 1023–1024. No stage assumptions. -/
namespace PairCompose546

lemma complementary_powers (z t : ℝ) (hz : 0 ≤ z) :
    z ^ (1 - t) * z ^ t = z := by
  calc
    _ = z ^ ((1 - t) + t) := (Real.rpow_add' hz (by ring_nf; norm_num)).symm
    _ = z := by simp

lemma scalar_bound (D N M V cn c0 U Z L E r : ℝ)
    (hD : 0 ≤ D) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hcn : 1 ≤ cn) (hc0 : 1 ≤ c0) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hL : 0 ≤ L) (hr : 1 / 2 ≤ r)
    (hN : N ≤ cn * U * Z)
    (hM : M ≤ U * c0 * L ^ (-(2 * r * E))) (hV : V ≤ Real.exp (2 * r)) :
    D * N ^ (1 - 1 / (2 * r)) * M ^ (1 / (2 * r)) * (V * Z) ^ (1 / (2 * r)) ≤
      (D * cn * c0 * Real.exp 1) * U * Z * L ^ (-E) := by
  have hr0 : 0 < r := by linarith
  have hden : 2 * r ≠ 0 := by positivity
  have ht : 0 < 1 / (2 * r) := by positivity
  have ht1 : 1 / (2 * r) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hp : 0 ≤ 1 - 1 / (2 * r) := by linarith
  have hcn0 : 0 ≤ cn := by linarith
  have hc00 : 0 ≤ c0 := by linarith
  have he : Real.exp (2 * r) ^ (1 / (2 * r)) = Real.exp 1 := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hpow : (L ^ (-(2 * r * E))) ^ (1 / (2 * r)) = L ^ (-E) := by
    rw [← Real.rpow_mul hL]
    congr 1
    field_simp
  calc
    _ ≤ D * (cn * U * Z) ^ (1 - 1 / (2 * r)) *
        (U * c0 * L ^ (-(2 * r * E))) ^ (1 / (2 * r)) *
        (Real.exp (2 * r) * Z) ^ (1 / (2 * r)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0 hN hp) hD
        · exact Real.rpow_le_rpow hM0 hM ht.le
        · positivity
        · positivity
      · exact Real.rpow_le_rpow (mul_nonneg hV0 hZ) (mul_le_mul_of_nonneg_right hV hZ) ht.le
      · positivity
      · positivity
    _ = (D * cn ^ (1 - 1 / (2 * r)) * c0 ^ (1 / (2 * r)) * Real.exp 1) *
        U * Z * L ^ (-E) := by
      rw [Real.mul_rpow (mul_nonneg hcn0 hU) hZ, Real.mul_rpow hcn0 hU,
        Real.mul_rpow (mul_nonneg hU hc00) (Real.rpow_nonneg hL _),
        Real.mul_rpow hU hc00, Real.mul_rpow (Real.exp_pos _).le hZ, he, hpow]
      calc
        _ = (D * cn ^ (1 - 1 / (2 * r)) * c0 ^ (1 / (2 * r)) * Real.exp 1) *
            (U ^ (1 - 1 / (2 * r)) * U ^ (1 / (2 * r))) *
            (Z ^ (1 - 1 / (2 * r)) * Z ^ (1 / (2 * r))) * L ^ (-E) := by ring
        _ = _ := by rw [complementary_powers U _ hU, complementary_powers Z _ hZ]
    _ ≤ _ := by
      gcongr
      · exact Real.rpow_le_self_of_one_le hcn (by linarith)
      · exact Real.rpow_le_self_of_one_le hc0 ht1

end PairCompose546
end


-- 原模块 PairCompose546
section
/-!
# Composition proof (the paper lines 1011-1024): P from N, I, H, Loc, Par, RH.
Composition assumes exactly the six frozen plan statements; no leaf proofs are copied.
Hol enters through Loc (`pg lean nLoc --uses nH --uses nHol`).
-/

namespace PairCompose546

open EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

theorem compose (hN : EnginePair.N) (hI : EnginePairPlan.I) (hH : EnginePairPlan.H) (hLoc : EnginePairPlan.Loc) (hPar : EnginePairPlan.Par) (hRH : EnginePairPlan.RH) :
    EnginePair.P := by
  classical
  intro hInp
  obtain ⟨hEH, hZ, hEW, hMAR⟩ := hInp
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ hθκ hE0 hA0 hKE
    hCf hcY hcθ
  obtain ⟨Cpos0, hM⟩ := hMAR ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ
    hθκ hE0 hA0 hKE hCf hcY hcθ
  obtain ⟨x1, hx1⟩ := hM (max Cpos0 2) (le_max_left _ _)
  obtain ⟨Cn, hCn⟩ := hN
  -- the band width of I (a) and the constant of MomentAR
  set W : ℕ := ⌈2 * max T0 0 * |(ν : ℝ)| + 1⌉₊ with hW
  set c0 : ℝ := (MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1 with hc0
  refine ⟨Real.sqrt (2 * (W : ℝ) + 1) * max Cn 1 * c0 * Real.exp 1,
    max x1 (Real.exp (parL0 K0 κ θ cθ)), ?_⟩
  intro x hx X hX k A B S f hRoot hJ hAx hBx hAu hf
  have hexple : Real.exp (parL0 K0 κ θ cθ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hexple
  set L := Real.log x with hL
  have hLge : parL0 K0 κ θ cθ ≤ L := (Real.le_log_iff_exp_le hxpos).2 hexple
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLge
  have hLpos : 0 < L := by linarith
  have hxone : 1 ≤ x := by
    calc
      1 ≤ Real.exp L := Real.one_le_exp hLpos.le
      _ = x := Real.exp_log hxpos
  have hAone : 1 ≤ A := (Real.one_le_rpow hxone (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans hAx
  have hBone : 1 ≤ B := (Real.one_le_rpow hxone (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans hBx
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hY : 1 ≤ k.Y := hRoot.1.2.2.2.2.1
  have hYpos : 0 < k.Y := by linarith
  have hc01 : 1 ≤ c0 := by
    have : 0 ≤ (MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) := by positivity
    dsimp only [c0]
    linarith
  have hcn1 : 1 ≤ max Cn 1 := le_max_right _ _
  have hCp : 0 ≤ Real.sqrt (2 * (W : ℝ) + 1) * max Cn 1 * c0 * Real.exp 1 := by positivity
  set R : ℕ := ⌈L ^ (θ + 2 * κ)⌉₊ with hRdef
  have hRreal : 1 ≤ (R : ℝ) := by
    exact (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by linarith : 0 ≤ θ + 2 * κ)).trans (Nat.le_ceil _)
  have hR1 : 1 ≤ R := by exact_mod_cast hRreal
  have htpos : 0 < 1 / (2 * (R : ℝ)) := by positivity
  have hpowbase : 0 ≤ Real.logb 2 (16 * A) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg (by norm_num))
  -- I (a), (b): AAnu is banded for the interval index, width W
  have hband : ∀ x y : AState X A B, AAnu X k L A0 ν A B x y ≠ 0 →
      |ivl k A (posA x) - ivl k A (posA y)| ≤ (W : ℤ) := by
    intro a b hab
    have hsupp : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0 := by
      rw [hRoot.2.2.2.2.2.2]
      exact hT0
    have hb := hI.1 X k L A0 ν A B T0 a b hν hApos hYpos hsupp
      (hI.2.1 X k L A0 ν A B a b hab)
    have hbW : ((|ivl k A (posA a) - ivl k A (posA b)| : ℤ) : ℝ) ≤ (W : ℝ) :=
      hb.trans (Nat.le_ceil _)
    exact_mod_cast hbW
  -- the trace term of Loc at M = AAnu is momentA, by definition
  have htr : ((C (setup X) ^ 2 : ℝ) : ℂ) *
      ∑ x, ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x = momentA X k L A0 ν A B R := rfl
  by_cases hNW : NoOmissionWindow461 X k
  · -- empty window: momentA = 0 (EmptyWindow461), and Loc gives 0
    have hmom0 : momentA X k L A0 ν A B R = 0 := (hEW X k ν A B L A0 R hNW hR1).1
    have hloc := hLoc hEH X A B (AAnu X k L A0 ν A B) (fun x => ivl k A (posA x)) W R S
      (Fintype.card (AState X A B) : ℝ) f hR1 hband hf (by
        intro j
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)))
    rw [htr, hmom0] at hloc
    have hzero : ‖pairStar X (AAnu X k L A0 ν A B) f‖ ≤ 0 := by
      simpa only [norm_zero, Real.zero_rpow (ne_of_gt htpos), mul_zero, zero_mul] using hloc
    exact hzero.trans (by positivity)
  · -- an omission in the window: 1/2 < d0 and log d0 ≤ K (J+1) L^θ (RH (b)); Z gives the root data;
    -- MomentAR bounds momentA; N (with RH (a)) bounds normStar; I (c), H (b), Par bound the block size.
    have hd0 : 1 / 2 < k.d0 ∧ Real.log k.d0 ≤ (K0 : ℝ) * ((X.J : ℝ) + 1) * L ^ θ := by
      unfold NoOmissionWindow461 at hNW
      push Not at hNW
      obtain ⟨G, hG, Dd, hDd, hdlo, hdhi⟩ := hNW
      have hsize := (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k hRoot).2 G hG Dd hDd
      have hDone : (1 : ℝ) ≤ Dd := by exact_mod_cast hsize.1
      have hdgt : 1 / 2 < k.d0 := by linarith
      refine ⟨hdgt, (Real.log_le_iff_le_exp (by linarith)).2 ?_⟩
      rw [hX] at hsize
      exact hdlo.trans hsize.2
    have hfam : ∃ Xf : ℝ → ℝ → ℝ → Data, ∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r →
        r < 1 → IsRootData X ν A B (max Cpos0 2 * R * k.d0 * k.Y) s t0 r (Xf s t0 r) := by
      have hCR : 2 ≤ max Cpos0 2 * (R : ℝ) := by
        calc
          2 = 2 * (1 : ℝ) := by ring
          _ ≤ max Cpos0 2 * (R : ℝ) := mul_le_mul (le_max_right _ _) hRreal (by norm_num) (by positivity)
      have hCRd : 1 ≤ max Cpos0 2 * (R : ℝ) * k.d0 := by nlinarith [hd0.1]
      have hT : 1 ≤ max Cpos0 2 * (R : ℝ) * k.d0 * k.Y :=
        hCRd.trans (le_mul_of_one_le_right (by positivity) hY)
      have hp : ∀ s t0 r : ℝ, ∃ Xr : Data, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (max Cpos0 2 * R * k.d0 * k.Y) s t0 r Xr := by
        intro s t0 r
        by_cases hg : 1 ≤ s ∧ s ≤ 16 ∧ 1 ≤ t0 ∧ t0 ≤ 2 ∧ 0 ≤ r ∧ r < 1
        · obtain ⟨Xr, hr⟩ := (hZ.1 ν A B _ s t0 r hν hApos hBpos hT
            hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2).2.2.2 X
          exact ⟨Xr, fun _ _ _ _ _ _ => hr⟩
        · exact ⟨X, by tauto⟩
      choose Xf hXf using hp
      exact ⟨Xf, hXf⟩
    obtain ⟨Xf, hXf⟩ := hfam
    have hmom := hx1 x (le_trans (le_max_left _ _) hx) X hX k A B R Xf hRoot hJ rfl hAx hBx hXf
    have hdisj : ∀ q q' : Site X, val q = val q' → q = q' :=
      (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k hRoot).1 hc (by nlinarith) (by linarith)
    have hnorm := hCn X A B S f hAone hBone hdisj hf
    set Nb : ℝ := 31 * (512 * (k.d0 * k.Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (X.J + 1)) with hNb
    have hblk : ∀ j : ℤ, ((Finset.univ.filter (fun x : AState X A B => ivl k A (posA x) = j)).card : ℝ)
        ≤ Nb := by
      intro j
      have hs := hH.2 X A B {P | ivl k A P = j} hAone
      simp only [Set.mem_ofPred_eq] at hs
      have hp := hI.2.2 k A B j hApos (by linarith [hd0.1]) hYpos
      have hb := hs.trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hpowbase (X.K * (X.J + 1))))
      simpa only [nOver, Set.mem_ofPred_eq, hX] using hb
    have hlogA : Real.log A ≤ 2 * L := by
      have hh := Real.log_le_log hApos hAu
      simpa only [Real.log_rpow hxpos, mul_comm, hL] using hh
    have hpar := hPar K0 κ θ cθ L k.d0 k.Y A X.J R hK0 hκ hθ hcθ hLge hJ rfl hd0.1 hd0.2 hY hRoot.2.2.1
      hAone hlogA
    have hloc := hLoc hEH X A B (AAnu X k L A0 ν A B) (fun x => ivl k A (posA x)) W R S Nb f hR1
      hband hf hblk
    rw [htr] at hloc
    have hn0 : 0 ≤ normStar X f := by unfold normStar; positivity
    have hdpos : 0 < k.d0 := by linarith [hd0.1]
    have hNb0 : 0 ≤ Nb := by dsimp only [Nb]; positivity
    have hn : normStar X f ≤ max Cn 1 * (A * B) * S ^ 2 := by
      calc
        _ ≤ Cn * A * B * S ^ 2 := hnorm
        _ = Cn * (A * B) * S ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cn 1) (by positivity)) (sq_nonneg S)
    exact hloc.trans (scalar_bound (Real.sqrt (2 * (W : ℝ) + 1)) (normStar X f)
      ‖momentA X k L A0 ν A B R‖ Nb (max Cn 1) c0 (A * B) (S ^ 2) L E0 (R : ℝ)
      (Real.sqrt_nonneg _) hn0 (norm_nonneg _) hNb0 hcn1 hc01 (by positivity) (sq_nonneg S)
      hLpos.le (by linarith) hn hmom hpar.2)

end PairCompose546
end


-- 原模块 NBand559
section
/-!
# `m! * e_m(x) ≤ (∑ x)^m` for nonnegative `x` on a finset
-/

namespace PairNorm559

open Finset

/-- `X^(k+1) + (k+1) X^k y ≤ (X+y)^(k+1)` for `X, y ≥ 0`. -/
theorem pow_add_ge (X y : ℝ) (hX : 0 ≤ X) (hy : 0 ≤ y) (k : ℕ) :
    X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y ≤ (X + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (X + y) * (X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y) ≤ (X + y) ^ (k + 1 + 1) := by
      rw [pow_succ' (X + y) (k + 1)]
      exact mul_le_mul_of_nonneg_left ih (add_nonneg hX hy)
    have h2 : (X + y) * (X ^ (k + 1) + ((k : ℝ) + 1) * X ^ k * y) =
        X ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * X ^ (k + 1) * y + ((k : ℝ) + 1) * X ^ k * y ^ 2 := by
      push_cast
      ring
    have h3 : 0 ≤ ((k : ℝ) + 1) * X ^ k * y ^ 2 := by positivity
    linarith

/-- Splitting the `(k+1)`-subsets of `insert a s` by whether they contain `a`. -/
theorem sum_powersetCard_insert {α : Type*} [DecidableEq α] (x : α → ℝ) (a : α) (s : Finset α)
    (ha : a ∉ s) (k : ℕ) :
    ∑ T ∈ (insert a s).powersetCard (k + 1), ∏ p ∈ T, x p =
      ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p := by
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun h => ha ((mem_powersetCard.mp hT).1 h)
    rw [prod_insert haT]
  · intro T hT U hU hTU
    have haT : a ∉ T := fun h => ha ((mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h)
    have haU : a ∉ U := fun h => ha ((mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
    rw [← erase_insert haT, ← erase_insert haU]
    exact congrArg (fun W => erase W a) hTU
  · rw [disjoint_left]
    intro T hT hT'
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT'
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self a U))

/-- `m! * e_m(x) ≤ (∑_{p ∈ s} x p)^m` for `x ≥ 0` on `s`, every `m`. -/
theorem factorial_mul_esymm_le {α : Type*} [DecidableEq α] (x : α → ℝ) (s : Finset α)
    (hx : ∀ p ∈ s, 0 ≤ x p) (m : ℕ) :
    (m.factorial : ℝ) * ∑ T ∈ s.powersetCard m, ∏ p ∈ T, x p ≤ (∑ p ∈ s, x p) ^ m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a s ha ih =>
    have hxs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have hX : 0 ≤ ∑ p ∈ s, x p := sum_nonneg hxs
    cases m with
    | zero => simp
    | succ k =>
      rw [sum_powersetCard_insert x a s ha k, sum_insert ha]
      have ih1 := ih hxs (k + 1)
      have ih0 := ih hxs k
      have hE0 : 0 ≤ ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p :=
        sum_nonneg fun T hT => prod_nonneg fun p hp => hxs p ((mem_powersetCard.mp hT).1 hp)
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have key := pow_add_ge (∑ p ∈ s, x p) (x a) hX hxa k
      have h2 : ((k : ℝ) + 1) * x a * ((k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p) ≤
          ((k : ℝ) + 1) * x a * (∑ p ∈ s, x p) ^ k :=
        mul_le_mul_of_nonneg_left ih0 (by positivity)
      calc ((k + 1).factorial : ℝ) *
            (∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p)
          = ((k + 1).factorial : ℝ) * ∑ T ∈ s.powersetCard (k + 1), ∏ p ∈ T, x p +
              ((k : ℝ) + 1) * x a * ((k.factorial : ℝ) * ∑ T ∈ s.powersetCard k, ∏ p ∈ T, x p) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ s, x p) ^ (k + 1) + ((k : ℝ) + 1) * x a * (∑ p ∈ s, x p) ^ k := add_le_add ih1 h2
        _ ≤ (∑ p ∈ s, x p + x a) ^ (k + 1) := by linarith
        _ = (x a + ∑ p ∈ s, x p) ^ (k + 1) := by rw [add_comm]

end PairNorm559
end


-- 原模块 NFactor559
section
/-!
# The sum over `G` with `IsG` factorizes over the bands
-/

namespace PairNorm559

open Reg Finset

variable (D : Setup)

/-- If `x j ⊆ P_j` for every band `j`, the part of `⋃_j x j` in band `i` is `x i`. -/
theorem filter_biUnion_band (x : Fin D.K → Finset D.S)
    (hx : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j)) (i : Fin D.K) :
    (univ.biUnion x).filter (fun p => D.band p = i) = x i := by
  ext p
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hb⟩
    have hbj : D.band p = j := (mem_filter.mp (hx j hj)).2
    rw [← hb, hbj]
    exact hj
  · intro hp
    exact ⟨⟨i, hp⟩, (mem_filter.mp (hx i hp)).2⟩

/-- `∑_{G : IsG} ∏_i f_i(G_i) = ∏_i ∑_{T ⊆ P_i, |T| = J+1} f_i(T)`. -/
theorem sum_isG_prod {M : Type*} [CommSemiring M] (f : Fin D.K → Finset D.S → M) :
    ∑ G ∈ univ.filter (IsG D), ∏ i, f i (G.filter (fun p => D.band p = i)) =
      ∏ i, ∑ T ∈ (univ.filter (fun p => D.band p = i)).powersetCard (D.J + 1), f i T := by
  rw [prod_univ_sum]
  refine sum_nbij' (fun G i => G.filter (fun p => D.band p = i)) (fun x => univ.biUnion x)
    ?_ ?_ ?_ ?_ ?_
  · intro G hG
    have hG' : IsG D G := (mem_filter.mp hG).2
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_powersetCard]
    exact ⟨filter_subset_filter _ (subset_univ G), hG' i⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hsub : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j) :=
      fun j => (mem_powersetCard.mp (hx j)).1
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro i
    rw [filter_biUnion_band D x hsub i]
    exact (mem_powersetCard.mp (hx i)).2
  · intro G _
    ext p
    simp
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hsub : ∀ j, x j ⊆ univ.filter (fun p => D.band p = j) :=
      fun j => (mem_powersetCard.mp (hx j)).1
    funext i
    exact filter_biUnion_band D x hsub i
  · intro G _
    rfl

end PairNorm559
end


-- 原模块 NMass559
section
set_option backward.isDefEq.respectTransparency false

namespace PairNorm559
open Reg Count Dirty Engine EngineRoot Finset
open Classical

noncomputable def lists (X : Data) : Finset (Finset (Site X)) :=
  univ.filter (IsG (setup X))

noncomputable def densG (X : Data) (G : Finset (Site X)) : ℝ :=
  ∏ q ∈ G, (Dirty.val q : ℝ)⁻¹

noncomputable def S (X : Data) (i : Fin X.K) : Finset (Site X) :=
  univ.filter (fun q => q.1 = i)

noncomputable def a {X : Data} (q : Site X) : ℝ := (Dirty.val q : ℝ)⁻¹

theorem a_nonneg {X : Data} (q : Site X) : 0 ≤ a q := by
  unfold a
  positivity

theorem band_sum (X : Data) (i : Fin X.K) (f : ℕ → ℝ) :
    ∑ q ∈ S X i, f (Dirty.val q) = ∑ p ∈ P X i, f p := by
  apply sum_bij (fun q _ => Dirty.val q)
  · intro q hq
    have hi := (mem_filter.mp hq).2
    rcases q with ⟨j,p,hp⟩
    dsimp at hi ⊢
    subst j
    exact hp
  · intro q hq r hr he
    have hq' := (mem_filter.mp hq).2
    have hr' := (mem_filter.mp hr).2
    rcases q with ⟨j,⟨p,hp⟩⟩
    rcases r with ⟨j',⟨p',hp'⟩⟩
    dsimp [Dirty.val] at he
    dsimp at hq' hr'
    subst j
    subst j'
    subst p'
    rfl
  · intro p hp
    exact ⟨⟨i,⟨p,hp⟩⟩, by simp [S], rfl⟩
  · intro q _
    rfl

theorem V_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  exact sum_nonneg (fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem sum_a_le_V (X : Data) (i : Fin X.K) : ∑ q ∈ S X i, a q ≤ Vb X i := by
  apply le_of_eq
  simpa only [a, Vb, one_div] using band_sum X i (fun p => (p : ℝ)⁻¹)

theorem band_normalized (X : Data) (i : Fin X.K) :
    0 ≤ Vb X i ∧ ∑ q ∈ S X i, (Vb X i * (Dirty.val q : ℝ))⁻¹ ≤ 1 := by
  refine ⟨V_nonneg X i, ?_⟩
  simp_rw [mul_inv_rev]
  rw [← sum_mul]
  by_cases h : Vb X i = 0
  · simp [h]
  · calc (∑ q ∈ S X i, a q) * (Vb X i)⁻¹
        ≤ Vb X i * (Vb X i)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_a_le_V X i) (inv_nonneg.mpr (V_nonneg X i))
      _ = 1 := mul_inv_cancel₀ h

theorem C_sq (X : Data) : C (setup X)^2 =
    ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ)) := by
  unfold C
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)

theorem full_mass (X : Data) : C (setup X)^2 * ∑ G ∈ lists X, densG X G ≤ 1 := by
  have heq : C (setup X)^2 * ∑ G ∈ lists X, densG X G =
      ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ *
        ((X.J+1).factorial : ℝ) *
          ∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q) := by
    rw [C_sq]
    have hfactor : ∀ G : Finset (Site X),
        densG X G = ∏ i : Fin X.K, ∏ q ∈ G.filter (fun q => q.1 = i), a q := by
      intro G
      exact (prod_fiberwise G (fun q : Site X => q.1) a).symm
    simp_rw [hfactor]
    have hh := PairNorm559.sum_isG_prod (setup X) (fun _ T => ∏ q ∈ T, a q)
    unfold IsG at hh
    dsimp only [Dirty.setup] at hh
    have hlists : lists X = univ.filter (fun G : Finset (Site X) =>
        ∀ i : Fin X.K, (G.filter (fun q => q.1=i)).card = X.J+1) := by
      ext G
      unfold lists IsG
      dsimp only [Dirty.setup]
      simp only [mem_filter, mem_univ, true_and]
    rw [hlists, hh, ← prod_mul_distrib]
    rfl
  rw [heq]
  apply prod_le_one₀
  · intro i _
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _))
      (Nat.cast_nonneg _)) (sum_nonneg fun T _ => prod_nonneg fun q _ => a_nonneg q)
  · intro i _
    have h := (PairNorm559.factorial_mul_esymm_le a (S X i)
      (fun q _ => a_nonneg q) (X.J+1)).trans
      (pow_le_pow_left₀ (sum_nonneg fun q _ => a_nonneg q) (sum_a_le_V X i) (X.J+1))
    by_cases hz : Vb X i = 0
    · simp [hz]
    · have hp : 0 < Vb X i ^ (X.J+1) := pow_pos (lt_of_le_of_ne (V_nonneg X i) (Ne.symm hz)) _
      calc (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
            (∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q)
          = (Vb X i ^ (X.J+1))⁻¹ *
            (((X.J+1).factorial : ℝ) * ∑ T ∈ (S X i).powersetCard (X.J+1), ∏ q ∈ T, a q) := by ring
        _ ≤ (Vb X i ^ (X.J+1))⁻¹ * (Vb X i ^ (X.J+1)) :=
          mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr hp))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hp)

end PairNorm559
end


-- 原模块 NCount559
section
set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot Finset
open Classical

noncomputable def d (X : Data) (G : Finset (Site X)) : ℕ := ∏ q ∈ G, Dirty.val q

lemma val_prime {X : Data} (q : Site X) : Nat.Prime (Dirty.val q) :=
  (mem_filter.mp q.2.property).2

lemma d_pos (X : Data) (G : Finset (Site X)) : 0 < d X G :=
  prod_pos fun q _ => (val_prime q).pos

lemma d_dvd (X : Data) (G : Finset (Site X)) (n : ℤ)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q')
    (h : ∀ q ∈ G, (Dirty.val q : ℤ) ∣ n) : (d X G : ℤ) ∣ n := by
  unfold d
  push_cast
  apply Finset.prod_dvd_of_coprime ?_ h
  intro q hq r hr hne
  exact Nat.Coprime.isCoprime ((Nat.coprime_primes (val_prime q) (val_prime r)).mpr
    (fun he => hne (hinj q r he)))

lemma dens_eq (X : Data) (G : Finset (Site X)) : densG X G = (d X G : ℝ)⁻¹ := by
  simp [densG, d, a, Finset.prod_inv_distrib]

noncomputable def pts (X : Data) (A B : ℝ) (G : Finset (Site X)) : Finset Vec :=
  (boxPts A B).filter (fun P => ∀ q ∈ G, (Dirty.val q : ℤ) ∣ P.1)

lemma box_bounds {A B : ℝ} {P : Vec} (hP : P ∈ boxPts A B) :
    A ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16*A ∧ B ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2*B := by
  obtain ⟨hP, _⟩ := mem_filter.mp hP
  obtain ⟨h1,h2⟩ := mem_product.mp hP
  obtain ⟨h11,h12⟩ := mem_Icc.mp h1
  obtain ⟨h21,h22⟩ := mem_Icc.mp h2
  exact ⟨(Int.ceil_le).mp h11, (Int.le_floor).mp h12,
    (Int.ceil_le).mp h21, (Int.le_floor).mp h22⟩

lemma interval_card (T : ℝ) (hT : 0 ≤ T) : ((Icc (1:ℤ) ⌊T⌋).card : ℝ) ≤ T := by
  rw [Int.card_Icc]
  simp only [add_sub_cancel_right]
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT
  have he : (⌊T⌋.toNat : ℝ) = (⌊T⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hf
  rw [he]
  exact Int.floor_le T

lemma pts_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q')
    (G : Finset (Site X)) :
    ((pts X A B G).card : ℝ) ≤ 32*A*B*densG X G := by
  have hd : 0 < (d X G : ℤ) := by exact_mod_cast d_pos X G
  have hdr : 0 < (d X G : ℝ) := by exact_mod_cast d_pos X G
  let t : Finset Vec := (Icc (1:ℤ) ⌊16*A/(d X G : ℝ)⌋) ×ˢ (Icc (1:ℤ) ⌊2*B⌋)
  let f : Vec → Vec := fun P => (P.1 / (d X G : ℤ), P.2)
  have mapmem (P : Vec) (hP : P ∈ pts X A B G) : f P ∈ t := by
    obtain ⟨hb,hm⟩ := mem_filter.mp hP
    obtain ⟨h1,h2,h3,h4⟩ := box_bounds hb
    have hdiv := d_dvd X G P.1 hinj hm
    have hpos : 0 < P.1 := by exact_mod_cast (show (0:ℝ) < P.1 by linarith)
    have he : ((P.1 / (d X G : ℤ) : ℤ) : ℝ) * (d X G : ℝ) = (P.1 : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hdiv
    dsimp [t,f]
    rw [mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact Int.ediv_pos_of_pos_of_dvd hpos hd.le hdiv
    · apply Int.le_floor.mpr
      apply (le_div_iff₀ hdr).mpr
      linarith
    · apply Int.cast_le.mp (show ((1:ℤ):ℝ) ≤ (P.2:ℝ) by norm_num; linarith)
    · exact Int.le_floor.mpr h4
  have finj : Set.InjOn f (pts X A B G) := by
    intro P hP Q hQ he
    have hp := d_dvd X G P.1 hinj (mem_filter.mp hP).2
    have hq := d_dvd X G Q.1 hinj (mem_filter.mp hQ).2
    have he1 : P.1 / (d X G : ℤ) = Q.1 / (d X G : ℤ) := congrArg Prod.fst he
    have he2 := congrArg (fun v : Vec => v.2) he
    change P.2 = Q.2 at he2
    apply Prod.ext ?_ he2
    calc P.1 = P.1 / (d X G : ℤ) * (d X G : ℤ) := (Int.ediv_mul_cancel hp).symm
      _ = Q.1 / (d X G : ℤ) * (d X G : ℤ) := by rw [he1]
      _ = Q.1 := Int.ediv_mul_cancel hq
  have hc : ((pts X A B G).card : ℝ) ≤ (t.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn f mapmem finj
  calc ((pts X A B G).card : ℝ) ≤ (t.card : ℝ) := hc
    _ = ((Icc (1:ℤ) ⌊16*A/(d X G : ℝ)⌋).card : ℝ) * ((Icc (1:ℤ) ⌊2*B⌋).card : ℝ) := by
      simp only [t, card_product, Nat.cast_mul]
    _ ≤ (16*A/(d X G : ℝ))*(2*B) := mul_le_mul
      (interval_card _ (by positivity)) (interval_card _ (by linarith))
      (Nat.cast_nonneg _) (by positivity)
    _ = 32*A*B*densG X G := by rw [dens_eq]; ring

end PairNorm559
end


-- 原模块 NStates559
section
set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot Finset
open Classical

lemma fiber_card (X : Data) (A B : ℝ) (G : Finset (Site X))
    (hG : G ∈ lists X) :
    ((univ : Finset (AState X A B)).filter (fun x => grpA x = G)).card =
      (pts X A B G).card := by
  have hG' : IsG (setup X) G := (mem_filter.mp hG).2
  apply card_bij (fun x _ => posA x)
  · intro x hx
    have hg := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨x.1.1.property, ?_⟩
    intro q hq
    apply x.property.2 q
    change q ∈ grpA x
    rw [hg]
    exact hq
  · intro x hx y hy hpos
    have hgx := (mem_filter.mp hx).2
    have hgy := (mem_filter.mp hy).2
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext hpos
    · exact hgx.trans hgy.symm
  · intro P hP
    obtain ⟨hb,hd⟩ := mem_filter.mp hP
    let x : AState X A B := ⟨(⟨P,hb⟩,G),hG',hd⟩
    refine ⟨x,?_,rfl⟩
    simp only [mem_filter,mem_univ,true_and]
    rfl

lemma state_card (X : Data) (A B : ℝ) :
    Fintype.card (AState X A B) = ∑ G ∈ lists X, (pts X A B G).card := by
  have hc : (univ : Finset (AState X A B)).card =
      ∑ G ∈ lists X, ((univ : Finset (AState X A B)).filter (fun x => grpA x = G)).card := by
    apply card_eq_sum_card_fiberwise
    intro x _
    exact mem_filter.mpr ⟨mem_univ _, x.property.1⟩
  calc Fintype.card (AState X A B) = (univ : Finset (AState X A B)).card := rfl
    _ = _ := hc.trans (sum_congr rfl fun G hG => fiber_card X A B G hG)

lemma state_card_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q') :
    (Fintype.card (AState X A B) : ℝ) ≤ 32*A*B * ∑ G ∈ lists X, densG X G := by
  rw [state_card, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun G _ => pts_bound X A B hA hB hinj G

lemma norm_card_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q') :
    C (setup X)^2 * (Fintype.card (AState X A B) : ℝ) ≤ 32*A*B := by
  calc C (setup X)^2 * (Fintype.card (AState X A B) : ℝ)
      ≤ C (setup X)^2 * (32*A*B * ∑ G ∈ lists X, densG X G) :=
        mul_le_mul_of_nonneg_left (state_card_bound X A B hA hB hinj) (sq_nonneg _)
    _ = (32*A*B) * (C (setup X)^2 * ∑ G ∈ lists X, densG X G) := by ring
    _ ≤ (32*A*B)*1 := mul_le_mul_of_nonneg_left (full_mass X) (by positivity)
    _ = 32*A*B := mul_one _

end PairNorm559
end


-- 原模块 NProof559
section
set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot EnginePair Finset
open Classical

/-- The frozen norm bound, with the sharp absolute constant. -/
theorem norm_bound : EnginePair.N := by
  refine ⟨32,?_⟩
  intro X A B S f hA hB hinj hf
  have hs : (∑ x : AState X A B, ‖f x‖^2) ≤
      (Fintype.card (AState X A B) : ℝ) * S^2 := by
    calc (∑ x : AState X A B, ‖f x‖^2) ≤ ∑ _x : AState X A B, S^2 :=
        sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = _ := by simp
  calc normStar X f ≤ C (setup X)^2 *
        ((Fintype.card (AState X A B) : ℝ) * S^2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (C (setup X)^2 * (Fintype.card (AState X A B) : ℝ))*S^2 := by ring
    _ ≤ (32*A*B)*S^2 := mul_le_mul_of_nonneg_right
      (norm_card_bound X A B hA hB hinj) (sq_nonneg _)

end PairNorm559
end


-- 原模块 PairPins537
section
namespace EnginePair
open Reg Count Dirty Engine EngineRoot Matrix
open scoped ContDiff

/-- Exact conclusion type copied from the top-level audit's probe theorem PairProbe.momentar,
sha256 c532cfc098755274d9e2d09c269ede1c967f9df00ca4543e98883496cb08814f,
lines 198-214 of the probe, after its three closed-result hypotheses.
No proof, axiom or closed-result assumption is imported. -/
def OwnerMomentType537 : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ),
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0))

noncomputable def pinOneF537 (X : Data) : AState X (1/8) 1 → ℂ := fun _ => 1 + 2 * Complex.I
noncomputable def pinOneM537 (X : Data) : Matrix (AState X (1/8) 1) (AState X (1/8) 1) ℂ :=
  fun _ _ => 2 + 3 * Complex.I

noncomputable def pinTwoF537 (X : Data) : AState X (1/8) 3 → ℂ :=
  fun x => if (posA x).2 = 3 then 1 + Complex.I else 2 - Complex.I
noncomputable def pinTwoM537 (X : Data) : Matrix (AState X (1/8) 3) (AState X (1/8) 3) ℂ :=
  fun x y => if (posA x).2 = 3 then
    (if (posA y).2 = 3 then 1 + Complex.I else 2)
  else (if (posA y).2 = 3 then 3 * Complex.I else -1 + 2 * Complex.I)

open Classical in
/-- Conclusions only, with actual nonempty arithmetic state types and normalization 2.
Paper lines 928-930 and 934-940; MomentAR is eq:momentar, lines 1008-1009.
The two finite calculations were independently performed using Fraction and PARI/GP. -/
def Pins537 : Prop :=
  (∃ X : Data,
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    C (setup X) ^ 2 = 2 ∧
    Fintype.card (AState X (1/8) 1) = 1 ∧
    Fintype.card (AState X (1/8) 3) = 2 ∧
    (∃ x : AState X (1/8) 1, posA x = (2,1)) ∧
    (∃ x y : AState X (1/8) 3, posA x = (2,3) ∧ posA y = (2,5) ∧ x ≠ y) ∧
    normStar X (pinOneF537 X) = 10 ∧
    pairStar X (pinOneM537 X) (pinOneF537 X) = 20 - 30 * Complex.I ∧
    normStar X (pinTwoF537 X) = 14 ∧
    pairStar X (pinTwoM537 X) (pinTwoF537 X) = -20 - 18 * Complex.I) ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ),
    pairStar X 1 f = (normStar X f : ℂ)) ∧
  MomentAR = OwnerMomentType537

end EnginePair
end


-- 原模块 PairPinsProof537
section
namespace PairPinsProof537
open Reg Count Dirty Engine EngineRoot EnginePair Matrix
noncomputable section

-- The singleton model fixture follows the construction used in RootStatePinsProof,
-- in a fresh namespace. Arithmetic states below use the original frozen AState.
def point : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst z
    norm_num [Primitive, e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z
    subst z'
    norm_num [tau, e1]

def fixture : Data where
  K := 1
  J := 0
  band := fun _ => {2}
  w := fun _ => 0
  ρ := 0
  Zz := point
  W := ⟨fun _ => (0, 1), by
    intro z
    have hz : z.val = e1 := by simpa [point] using z.property
    simp [hz, Count.det, e1]⟩

def site : Site fixture :=
  ⟨⟨0, by decide⟩, 2, by change 2 ∈ ({2} : Finset ℕ).filter Nat.Prime; norm_num⟩

theorem index_eq (i : Fin fixture.K) : i = site.1 := by
  apply Fin.ext
  have hi := i.isLt
  change i.val < 1 at hi
  change i.val = 0
  omega

theorem site_eq (q : Site fixture) : q = site := by
  rcases q with ⟨i, p, hp⟩
  have hi := index_eq i
  cases hi
  change p ∈ ({2} : Finset ℕ).filter Nat.Prime at hp
  have hp2 : p = 2 := (Finset.mem_filter.mp hp).1 |> Finset.mem_singleton.mp
  subst p
  rfl

theorem singleton_isG : IsG (setup fixture) {site} := by
  change ∀ i : Fin fixture.K,
    (({site} : Finset (Site fixture)).filter (fun q => q.1 = i)).card = 1
  intro i
  have hi := index_eq i
  have hf : (({site} : Finset (Site fixture)).filter (fun q => q.1 = i)) = {site} := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hqs : q = site := Finset.mem_singleton.mp hq
    subst q
    exact hi.symm
  exact (congrArg Finset.card hf).trans (Finset.card_singleton site)

def mkState {B : ℝ} (b : ℤ) (hp : (2, b) ∈ boxPts (1/8) B) : AState fixture (1/8) B :=
  ⟨(⟨(2, b), hp⟩, {site}), singleton_isG, by
    intro q hq
    have hqs : q = site := Finset.mem_singleton.mp hq
    subst q
    change (2 : ℤ) ∣ 2
    decide⟩

def s1 : AState fixture (1/8) 1 := mkState 1 (by norm_num [boxPts, Primitive])
def s3 : AState fixture (1/8) 3 := mkState 3 (by norm_num [boxPts, Primitive])
def s5 : AState fixture (1/8) 3 := mkState 5 (by norm_num [boxPts, Primitive])

theorem group_eq {A B : ℝ} (x : AState fixture A B) : grpA x = {site} := by
  have h := x.property.1 site.1
  change ((grpA x).filter (fun q => q.1 = site.1)).card = 1 at h
  have hf : (grpA x).filter (fun q => q.1 = site.1) = grpA x := by
    apply Finset.filter_eq_self.mpr
    intro q _
    exact index_eq q.1
  rw [hf] at h
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (grpA x).card by omega)
  have hs : site ∈ grpA x := (site_eq q) ▸ hq
  ext q
  rw [site_eq q]
  simp [hs]

theorem pos_injective {A B : ℝ} (x y : AState fixture A B)
    (h : posA x = posA y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext h
  · exact (group_eq x).trans (group_eq y).symm

theorem first_coord {B : ℝ} (x : AState fixture (1/8) B) : (posA x).1 = 2 := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlo := hp.1.1.1
  have hhi := hp.1.1.2
  norm_num at hlo hhi
  have hmem : site ∈ grpA x := by rw [group_eq]; simp
  have hd := x.property.2 site hmem
  change (2 : ℤ) ∣ (posA x).1 at hd
  change (1 : ℤ) ≤ (posA x).1 at hlo
  change (posA x).1 ≤ (2 : ℤ) at hhi
  omega

theorem pos_one (x : AState fixture (1/8) 1) : posA x = (2, 1) := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlow := hp.1.2.1
  have hhigh := hp.1.2.2
  have hprim := hp.2
  change Int.gcd (posA x).1 (posA x).2 = 1 at hprim
  rw [first_coord x] at hprim
  norm_num at hlow hhigh
  change (1 : ℤ) ≤ (posA x).2 at hlow
  change (posA x).2 ≤ (2 : ℤ) at hhigh
  have hb : (posA x).2 = 1 := by
    have hcases : (posA x).2 = 1 ∨ (posA x).2 = 2 := by omega
    rcases hcases with h | h
    · exact h
    · rw [h] at hprim; norm_num at hprim
  exact Prod.ext (first_coord x) hb

theorem pos_two (x : AState fixture (1/8) 3) : posA x = (2, 3) ∨ posA x = (2, 5) := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlow := hp.1.2.1
  have hhigh := hp.1.2.2
  have hprim := hp.2
  change Int.gcd (posA x).1 (posA x).2 = 1 at hprim
  rw [first_coord x] at hprim
  norm_num at hlow hhigh
  change (3 : ℤ) ≤ (posA x).2 at hlow
  change (posA x).2 ≤ (6 : ℤ) at hhigh
  have hc : (posA x).2 = 3 ∨ (posA x).2 = 4 ∨ (posA x).2 = 5 ∨ (posA x).2 = 6 := by omega
  rcases hc with h | h | h | h
  · exact Or.inl (Prod.ext (first_coord x) h)
  · rw [h] at hprim; norm_num at hprim
  · exact Or.inr (Prod.ext (first_coord x) h)
  · rw [h] at hprim; norm_num at hprim

open Classical in
theorem univ_one : (Finset.univ : Finset (AState fixture (1/8) 1)) = {s1} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  apply pos_injective
  exact pos_one x

theorem s3_ne_s5 : s3 ≠ s5 := by
  intro h
  have := congrArg posA h
  norm_num [s3, s5, mkState, posA] at this

open Classical in
theorem univ_two : (Finset.univ : Finset (AState fixture (1/8) 3)) = {s3, s5} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases pos_two x with h | h
  · exact Or.inl (pos_injective x s3 h)
  · exact Or.inr (pos_injective x s5 h)

theorem scale : C (setup fixture) ^ 2 = 2 := by
  have hV : ∀ i : Fin fixture.K, Vb fixture i = (1/2 : ℝ) := by
    intro i
    change (∑ p ∈ ({2} : Finset ℕ).filter Nat.Prime, (1 : ℝ) / p) = 1/2
    norm_num [Finset.filter_singleton]
  unfold Reg.C
  change (∏ i : Fin fixture.K, Real.sqrt (((Vb fixture i) ^ (fixture.J + 1))⁻¹ *
    ((fixture.J + 1).factorial : ℝ))) ^ 2 = 2
  simp_rw [hV]
  change (∏ i : Fin 1, Real.sqrt (((1/2 : ℝ) ^ (0+1 : ℕ))⁻¹ *
    ((0+1 : ℕ).factorial : ℝ))) ^ 2 = 2
  norm_num [Fin.prod_univ_succ, Real.sq_sqrt]

theorem norm_one : normStar fixture (pinOneF537 fixture) = 10 := by
  rw [normStar, scale, univ_one]
  norm_num [pinOneF537, Complex.sq_norm, Complex.normSq_apply]

theorem pair_one : pairStar fixture (pinOneM537 fixture) (pinOneF537 fixture) =
    20 - 30 * Complex.I := by
  rw [pairStar, scale, univ_one]
  norm_num [pinOneF537, pinOneM537]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem norm_two : normStar fixture (pinTwoF537 fixture) = 14 := by
  rw [normStar, scale, univ_two]
  norm_num [s3_ne_s5, pinTwoF537, s3, s5, mkState, posA, Complex.sq_norm, Complex.normSq_apply]

theorem pair_two : pairStar fixture (pinTwoM537 fixture) (pinTwoF537 fixture) =
    -20 - 18 * Complex.I := by
  rw [pairStar, scale, univ_two]
  norm_num [s3_ne_s5, pinTwoF537, pinTwoM537, s3, s5, mkState, posA]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

open Classical in
theorem identity_pin (X : Data) (A B : ℝ) (f : AState X A B → ℂ) :
    pairStar X 1 f = (normStar X f : ℂ) := by
  simp [pairStar, normStar, Matrix.one_apply, Complex.mul_conj', Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem owner_type : MomentAR = OwnerMomentType537 := rfl

theorem pins : Pins537 := by
  classical
  refine ⟨?_, identity_pin, owner_type⟩
  refine ⟨fixture, rfl, rfl, (fun _ => rfl), (fun _ => rfl), rfl, rfl,
    (fun _ => rfl), scale, ?_, ?_, ⟨s1, rfl⟩, ⟨s3, s5, rfl, rfl, s3_ne_s5⟩,
    norm_one, pair_one, norm_two, pair_two⟩
  · rw [← Finset.card_univ, univ_one]; simp
  · rw [← Finset.card_univ, univ_two]; simp [s3_ne_s5]

end
end PairPinsProof537
end


-- 原模块 PairPlanPinsProof
section
/-!
# Proof of the closed pins `EnginePairPlan.DefsPins` of the frozen `PairPlanDefs` (n23)

Imports the frozen `PairPlanDefs` by name. Fresh namespace `EnginePairPlanPinsProof`.
-/

namespace EnginePairPlanPinsProof

open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan

/-- `EnginePairPlan.DefsPins`. -/
theorem defsPins : EnginePairPlan.DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `3 * 2 / 6 ^ 2 = 1 / 6`
    simp only [ivlLen]
    norm_num
  · -- `⌊(7/4) / (1/6)⌋ = ⌊21/2⌋ = 10`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `⌊(-7/4) / (1/6)⌋ = ⌊-21/2⌋ = -11`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `⌊(4/7) / (1/6)⌋ = ⌊24/7⌋ = 3`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `P_1 = 0`: `5 / 0 = 0`
    simp [ivl, ivlLen]
  · -- `A = 0`: `6 / 0 = 0`
    simp [ivlLen]
  · -- `A = 0`: `(7/4) / 0 = 0`
    simp [ivl, ivlLen]
  · intro X A B f
    funext x
    simp [restr]
  · intro X A B f
    funext x
    simp [restr]
  · intro X A B
    simp [nOver]
  · intro X A B M
    simp [trOver]
  · intro X A B
    simp [nOver, Finset.card_univ]

end EnginePairPlanPinsProof
end


-- 原模块 PairIProof
section
/-!
# Proof of `EnginePairPlan.I` (the paper line 1013)

Imports the frozen `PairI` (and through it `PairPlanDefs`, `PairDefs`, `RootDefs`, ...) by name.
Fresh namespace `EnginePairPlanIProof`; nothing of the frozen files is restated.

(a) A nonzero entry of `KK` has a nonzero common factor `envNu`, which forces `Dd ∣ det`,
`d0 ≤ Dd < 2 d0` and `ψ_1(-(t/Y)/ν) ≠ 0`; so `|t| ≤ T0 Y |ν|`, `|det| ≤ 2 d0 T0 Y |ν|`, and the slopes
differ by `|det|/(P_1 Q_1) ≤ 2 T0 |ν| ℓ`; floors of reals at distance `δ` differ by less than `δ + 1`.
(b) `AAnu` is `KK` or `0`.
(c) Two box positions with the same index have `|det| < 256 d0 Y`; for a fixed primitive `P0` of the
box, the box positions `Q` with `det(P0,Q) = v` are determined by `(Q_1 - Q0_1)/P0_1 ∈ [-15, 15]`.
-/

namespace EnginePairPlanIProof

open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan

/-- A nonzero common factor `envNu` forces `Dd ∣ det`, the window `d0 ≤ Dd < 2 d0` and a nonzero
value of `ψ_1`. -/
theorem envNu_support {k : Kern} {ν : ℤ} {z z' : Vec} {Dd a b : ℕ}
    (h : envNu k ν z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 ∧
      k.ψ1 (-((((det z z' / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ))) ≠ 0 := by
  unfold envNu at h
  split_ifs at h with h1 h2
  · refine ⟨h1, h2.1, h2.2, ?_⟩
    intro h3
    apply h
    rw [h3, mul_zero]
  · exfalso
    apply h
    ring
  · exact absurd rfl h

/-- A nonzero entry of `KK` has a nonzero common factor `envNu`. -/
theorem envNu_of_KK {X : Data} {k : Kern} {L A0 : ℝ} {ν : ℤ} {A B : ℝ} {x y : AState X A B}
    (h : KK X k L A0 ν A B x y ≠ 0) :
    envNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y)) (aprodG X (grpA x) (grpA y))
      (bprodG X (grpA x) (grpA y)) ≠ 0 := by
  intro h0
  apply h
  unfold KK kNuRaw kNuComp PsiRawNu PsiCompNu
  rw [h0]
  split_ifs <;> simp

/-- Floor values of two reals differ by less than their distance plus one. -/
theorem floor_sub_floor_abs (u v : ℝ) :
    ((|⌊u⌋ - ⌊v⌋| : ℤ) : ℝ) < |u - v| + 1 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  have h5 := neg_abs_le (u - v)
  have h6 := le_abs_self (u - v)
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- Membership in the box: `A ≤ P_1 ≤ 16 A` and `P` primitive. -/
theorem mem_box {A B : ℝ} {P : Vec} (h : P ∈ boxPts A B) :
    A ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * A ∧ Primitive P := by
  classical
  unfold boxPts at h
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, hp⟩ := h
  exact ⟨Int.ceil_le.mp h1, Int.le_floor.mp h2, hp⟩

/-- The difference of slopes in terms of the determinant. -/
theorem slope_sub {P Q : Vec} (hP : (P.1 : ℝ) ≠ 0) (hQ : (Q.1 : ℝ) ≠ 0) :
    (P.2 : ℝ) / P.1 - (Q.2 : ℝ) / Q.1 = -((det P Q : ℤ) : ℝ) / ((P.1 : ℝ) * Q.1) := by
  unfold det
  push_cast
  field_simp
  ring

/-- `|u/ℓ - v/ℓ|` for the slopes of two positions with positive first coordinates. -/
theorem abs_slope_div {P Q : Vec} {l : ℝ} (hP : (0 : ℝ) < P.1) (hQ : (0 : ℝ) < Q.1) (hl : 0 < l) :
    |(P.2 : ℝ) / P.1 / l - (Q.2 : ℝ) / Q.1 / l| = |((det P Q : ℤ) : ℝ)| / ((P.1 : ℝ) * Q.1 * l) := by
  rw [← sub_div, slope_sub hP.ne' hQ.ne', abs_div, abs_div, abs_neg, abs_of_pos hl,
    abs_of_pos (mul_pos hP hQ), div_div]

/-- The core of (a), for positions and a divisor. -/
theorem locality_core {k : Kern} {ν : ℤ} {A T0 : ℝ} {P Q : Vec} {Dd : ℕ}
    (hν : ν ≠ 0) (hA : 0 < A) (hY : 0 < k.Y) (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hP1 : A ≤ (P.1 : ℝ)) (hQ1 : A ≤ (Q.1 : ℝ))
    (hdvd : (Dd : ℤ) ∣ det P Q) (hd1 : k.d0 ≤ Dd) (hd2 : (Dd : ℝ) < 2 * k.d0)
    (hψne : k.ψ1 (-((((det P Q / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ))) ≠ 0) :
    ((|ivl k A P - ivl k A Q| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1 := by
  -- the support of `ψ_1`
  have hu : |(-((((det P Q / Dd : ℤ) : ℝ) / k.Y) / (ν : ℝ)))| ≤ T0 := by
    by_contra hc
    exact hψne (hψ _ (lt_of_not_ge hc))
  have hT0 : 0 ≤ T0 := le_trans (abs_nonneg _) hu
  have hνR : (0 : ℝ) < |(ν : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hν
  have htb : |(((det P Q / Dd : ℤ) : ℝ))| ≤ T0 * k.Y * |(ν : ℝ)| := by
    rw [abs_neg, abs_div, abs_div, abs_of_pos hY, div_div, div_le_iff₀ (by positivity)] at hu
    linarith
  -- the window gives `0 < d0 ≤ Dd`
  have hd0 : 0 < k.d0 := by linarith
  have hDpos : (0 : ℝ) < Dd := lt_of_lt_of_le hd0 hd1
  -- `det = Dd t`
  have hdet : det P Q = (Dd : ℤ) * (det P Q / Dd) := (Int.mul_ediv_cancel' hdvd).symm
  have hdetR : |((det P Q : ℤ) : ℝ)| ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := by
    rw [hdet]
    push_cast
    rw [abs_mul, abs_of_pos hDpos]
    calc (Dd : ℝ) * |(((det P Q / Dd : ℤ) : ℝ))| ≤ Dd * (T0 * k.Y * |(ν : ℝ)|) :=
          mul_le_mul_of_nonneg_left htb hDpos.le
      _ ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := by
          apply mul_le_mul_of_nonneg_right hd2.le
          positivity
  -- the slopes
  have hP0 : (0 : ℝ) < P.1 := lt_of_lt_of_le hA hP1
  have hQ0 : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA hQ1
  have hl : 0 < ivlLen k A := by
    unfold ivlLen
    positivity
  have hAA : A * A ≤ (P.1 : ℝ) * Q.1 := mul_le_mul hP1 hQ1 hA.le hP0.le
  have key : |(P.2 : ℝ) / P.1 / ivlLen k A - (Q.2 : ℝ) / Q.1 / ivlLen k A| ≤
      2 * T0 * |(ν : ℝ)| := by
    rw [abs_slope_div hP0 hQ0 hl, div_le_iff₀ (by positivity)]
    calc |((det P Q : ℤ) : ℝ)| ≤ 2 * k.d0 * (T0 * k.Y * |(ν : ℝ)|) := hdetR
      _ = 2 * T0 * |(ν : ℝ)| * (A * A * ivlLen k A) := by
          unfold ivlLen
          field_simp
      _ ≤ 2 * T0 * |(ν : ℝ)| * ((P.1 : ℝ) * Q.1 * ivlLen k A) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hAA hl.le
  have hfl := floor_sub_floor_abs ((P.2 : ℝ) / P.1 / ivlLen k A) ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  have hmax : 2 * T0 * |(ν : ℝ)| ≤ 2 * max T0 0 * |(ν : ℝ)| := by
    have := le_max_left T0 0
    have h2 : T0 * |(ν : ℝ)| ≤ max T0 0 * |(ν : ℝ)| := mul_le_mul_of_nonneg_right this hνR.le
    linarith
  unfold ivl
  linarith

/-- Part (a) of `I`. -/
theorem partA : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T0 : ℝ) (x y : AState X A B),
    ν ≠ 0 → 0 < A → 0 < k.Y → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    KK X k L A0 ν A B x y ≠ 0 →
    ((|ivl k A (posA x) - ivl k A (posA y)| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1 := by
  intro X k L A0 ν A B T0 x y hν hA hY hψ hK
  obtain ⟨hdvd, hd1, hd2, hψne⟩ := envNu_support (envNu_of_KK hK)
  have hx : posA x ∈ boxPts A B := x.1.1.2
  have hy : posA y ∈ boxPts A B := y.1.1.2
  exact locality_core hν hA hY hψ (mem_box hx).1 (mem_box hy).1 hdvd hd1 hd2 hψne

/-- Part (b) of `I`. -/
theorem partB : ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    AAnu X k L A0 ν A B x y ≠ 0 → KK X k L A0 ν A B x y ≠ 0 := by
  intro X k L A0 ν A B x y h
  unfold AAnu at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

/-- Two positions of the box with the same index have `|det| < 256 d0 Y`. -/
theorem det_lt_of_same_ivl {k : Kern} {A B : ℝ} {P Q : Vec} (hA : 0 < A) (hd0 : 0 < k.d0)
    (hY : 0 < k.Y) (hP : P ∈ boxPts A B) (hQ : Q ∈ boxPts A B) (hPQ : ivl k A P = ivl k A Q) :
    |((det P Q : ℤ) : ℝ)| < 256 * (k.d0 * k.Y) := by
  obtain ⟨hP1, hP16, -⟩ := mem_box hP
  obtain ⟨hQ1, hQ16, -⟩ := mem_box hQ
  have hP0 : (0 : ℝ) < P.1 := lt_of_lt_of_le hA hP1
  have hQ0 : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA hQ1
  have hl : 0 < ivlLen k A := by
    unfold ivlLen
    positivity
  unfold ivl at hPQ
  have h1 := Int.floor_le ((P.2 : ℝ) / P.1 / ivlLen k A)
  have h2 := Int.lt_floor_add_one ((P.2 : ℝ) / P.1 / ivlLen k A)
  have h3 := Int.floor_le ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  have h4 := Int.lt_floor_add_one ((Q.2 : ℝ) / Q.1 / ivlLen k A)
  rw [hPQ] at h1 h2
  have hlt : |(P.2 : ℝ) / P.1 / ivlLen k A - (Q.2 : ℝ) / Q.1 / ivlLen k A| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_slope_div hP0 hQ0 hl, div_lt_one (by positivity)] at hlt
  calc |((det P Q : ℤ) : ℝ)| < (P.1 : ℝ) * Q.1 * ivlLen k A := hlt
    _ ≤ (16 * A) * (16 * A) * ivlLen k A := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        exact mul_le_mul hP16 hQ16 hQ0.le (by linarith)
    _ = 256 * (k.d0 * k.Y) := by
        unfold ivlLen
        field_simp
        ring

/-- For a position `P0` of the box (`A > 0`), at most `31` positions `Q` of the box satisfy
`det(P0, Q) = v`: they are determined by `(Q_1 - Q0_1)/P0_1 ∈ [-15, 15]`. -/
theorem fibre_card {A B : ℝ} (hA : 0 < A) {P0 : Vec} (hP0 : P0 ∈ boxPts A B) (s : Finset Vec)
    (hs : s ⊆ boxPts A B) (v : ℤ) :
    (s.filter (fun Q => det P0 Q = v)).card ≤ 31 := by
  obtain ⟨hP1, -, hprim⟩ := mem_box hP0
  have hP0pos : (0 : ℝ) < P0.1 := lt_of_lt_of_le hA hP1
  have hP0ne : P0.1 ≠ 0 := by
    intro h
    rw [h] at hP0pos
    simp at hP0pos
  have hcop : IsCoprime P0.1 P0.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim
  by_cases hne : (s.filter (fun Q => det P0 Q = v)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp
  obtain ⟨Q0, hQ0⟩ := hne
  rw [Finset.mem_filter] at hQ0
  obtain ⟨hQ0s, hQ0v⟩ := hQ0
  obtain ⟨hQ01, hQ016, -⟩ := mem_box (hs hQ0s)
  -- every `Q` of the fibre has `P0_1 ∣ Q_1 - Q0_1`
  have hdiv : ∀ Q ∈ s.filter (fun Q => det P0 Q = v), P0.1 ∣ Q.1 - Q0.1 := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ
    have hQv := hQ.2
    have h1 : P0.1 * (Q.2 - Q0.2) = P0.2 * (Q.1 - Q0.1) := by
      unfold det at hQv hQ0v
      linear_combination hQv - hQ0v
    exact hcop.dvd_of_dvd_mul_left ⟨Q.2 - Q0.2, h1.symm⟩
  have hmaps : Set.MapsTo (fun Q : Vec => (Q.1 - Q0.1) / P0.1)
      (s.filter (fun Q => det P0 Q = v) : Set Vec) (Finset.Icc (-15 : ℤ) 15 : Set ℤ) := by
    intro Q hQ
    rw [Finset.mem_coe] at hQ
    obtain ⟨m, hm⟩ := hdiv Q hQ
    simp only [Finset.mem_coe]
    rw [hm, Int.mul_ediv_cancel_left _ hP0ne]
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ1, hQ16, -⟩ := mem_box (hs hQ.1)
    have hmR : ((Q.1 : ℝ) - Q0.1) = (P0.1 : ℝ) * m := by exact_mod_cast hm
    have h1 : |(P0.1 : ℝ) * m| ≤ 15 * A := by
      rw [← hmR, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hP0pos] at h1
    have hb : |(m : ℝ)| ≤ 15 := by
      by_contra hc
      replace hc := lt_of_not_ge hc
      have h2 : A * 15 < (P0.1 : ℝ) * |(m : ℝ)| :=
        calc A * 15 < A * |(m : ℝ)| := mul_lt_mul_of_pos_left hc hA
          _ ≤ (P0.1 : ℝ) * |(m : ℝ)| := mul_le_mul_of_nonneg_right hP1 (abs_nonneg _)
      linarith
    have hb' : |m| ≤ 15 := by exact_mod_cast hb
    rw [abs_le] at hb'
    exact Finset.mem_Icc.mpr hb'
  have hinj : Set.InjOn (fun Q : Vec => (Q.1 - Q0.1) / P0.1)
      (s.filter (fun Q => det P0 Q = v) : Set Vec) := by
    intro Q hQ Q' hQ' hg
    simp only at hg
    rw [Finset.mem_coe] at hQ hQ'
    obtain ⟨m, hm⟩ := hdiv Q hQ
    obtain ⟨m', hm'⟩ := hdiv Q' hQ'
    rw [hm, hm', Int.mul_ediv_cancel_left _ hP0ne, Int.mul_ediv_cancel_left _ hP0ne] at hg
    have e1 : Q.1 = Q'.1 := by
      rw [hg] at hm
      linarith
    rw [Finset.mem_filter] at hQ hQ'
    have hd := hQ.2.trans hQ'.2.symm
    unfold det at hd
    rw [e1] at hd
    have e2 : Q.2 = Q'.2 := by
      have h3 : P0.1 * Q.2 = P0.1 * Q'.2 := by linarith
      exact mul_left_cancel₀ hP0ne h3
    exact Prod.ext e1 e2
  calc (s.filter (fun Q => det P0 Q = v)).card ≤ (Finset.Icc (-15 : ℤ) 15).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 31 := by simp

/-- Part (c) of `I`. -/
theorem partC : ∀ (k : Kern) (A B : ℝ) (j : ℤ), 0 < A → 0 < k.d0 → 0 < k.Y →
    (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤ 31 * (512 * (k.d0 * k.Y) + 1) := by
  intro k A B j hA hd0 hY
  have hSbox : (boxPts A B).filter (fun P => ivl k A P = j) ⊆ boxPts A B :=
    Finset.filter_subset _ _
  by_cases hne : ((boxPts A B).filter (fun P => ivl k A P = j)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨P0, hP0⟩ := hne
  have hP0box := hSbox hP0
  have hP0j : ivl k A P0 = j := (Finset.mem_filter.mp hP0).2
  have hmaps : ∀ Q ∈ (boxPts A B).filter (fun P => ivl k A P = j),
      det P0 Q ∈ Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉ := by
    intro Q hQ
    have hQj : ivl k A Q = j := (Finset.mem_filter.mp hQ).2
    have hlt := det_lt_of_same_ivl hA hd0 hY hP0box (hSbox hQ) (hP0j.trans hQj.symm)
    have hc : 256 * (k.d0 * k.Y) ≤ ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) := Int.le_ceil _
    rw [abs_lt] at hlt
    rw [Finset.mem_Ioo]
    constructor
    · have h1 : (-((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ)) < ((det P0 Q : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
    · have h1 : ((det P0 Q : ℤ) : ℝ) < ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
  have hcard1 : ((boxPts A B).filter (fun P => ivl k A P = j)).card ≤
      31 * (Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 31
      (fun v _ => fibre_card hA hP0box _ hSbox v)
  have hN1 : 1 ≤ ⌈256 * (k.d0 * k.Y)⌉ := by
    rw [Int.one_le_ceil_iff]
    positivity
  have hNlt : ((⌈256 * (k.d0 * k.Y)⌉ : ℤ) : ℝ) < 256 * (k.d0 * k.Y) + 1 := Int.ceil_lt_add_one _
  have hIoo : ((Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card : ℝ) ≤
      512 * (k.d0 * k.Y) + 1 := by
    rw [Int.card_Ioo]
    have h1 : (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1).toNat : ℕ) : ℤ) =
        ⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1 := Int.toNat_of_nonneg (by linarith)
    have h2 : (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1).toNat : ℕ) : ℝ) =
        (((⌈256 * (k.d0 * k.Y)⌉ - -⌈256 * (k.d0 * k.Y)⌉ - 1 : ℤ)) : ℝ) := by
      exact_mod_cast h1
    rw [h2]
    push_cast
    linarith
  have h3 : (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤
      31 * ((Finset.Ioo (-⌈256 * (k.d0 * k.Y)⌉) ⌈256 * (k.d0 * k.Y)⌉).card : ℝ) := by
    exact_mod_cast hcard1
  linarith

/-- `EnginePairPlan.I`. -/
theorem I_holds : EnginePairPlan.I := ⟨partA, partB, partC⟩

end EnginePairPlanIProof
end


-- 原模块 PairHPf
section
/-!
# Proof of `EnginePairPlan.H` (node n26; the paper lines 1013-1015)

(a) From `Engine.H` (c) on the finite set of states over `T`, with `f_T = restr T f`:
`Re ⟨f_T, 𝔅^R f_T⟩_* = C_*^2 Re (f_T^* 𝔅^R f_T)` (the pairing is the conjugate of the quadratic form, and
`C_*^2` is real), `Re (f_T^* 𝔅^R f_T) ≤ tr_T · ∑_{x over T} |f x|^2` (Engine.H (c)),
`∑_{x over T} |f x|^2 ≤ #_T S^2`, and `tr_T ≥ 0` (Engine.H nonnegativity at the unit vectors).
(b) Fibres of `posA`: the states over one position `P` inject (by their list) into the lists `G` with `IsG`
and every prime dividing `P_1`; these inject (by `G ↦ (G_i)_i`) into `∏_i powersetCard (J+1) S_i` with
`S_i` the sites of band `i` whose prime divides `P_1`; `#S_i ≤ ω(P_1) ≤ log_2 P_1 ≤ log_2 ⌊16 A⌋`
(`2^ω(n) ≤ ∏_{p ∣ n} p ≤ n`), and `C(s, J+1) ≤ s^(J+1)`.
Fresh namespace `PairHPf`; nothing of the frozen files is restated.
-/

namespace PairHPf

open Reg Count Dirty EngineRoot EnginePair EnginePairPlan Matrix

/-! ## (a) -/

/-- The real part of the pairing is `C_*^2` times the real part of the quadratic form. -/
theorem pair_re (X : Data) {A B : ℝ} (N : Matrix (AState X A B) (AState X A B) ℂ)
    (g : AState X A B → ℂ) :
    (pairStar X N g).re = C (setup X) ^ 2 * (star g ⬝ᵥ (N *ᵥ g)).re := by
  have hs : (∑ x : AState X A B, g x * (starRingEnd ℂ) (∑ y : AState X A B, N x y * g y)).re =
      (star g ⬝ᵥ (N *ᵥ g)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
    ring
  unfold pairStar
  rw [Complex.re_ofReal_mul, hs]

/-- The diagonal of the quadratic form at a unit vector. -/
theorem quad_single {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (i : ι) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ (N *ᵥ Pi.single i 1) = N i i := by
  rw [Matrix.mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

open Classical in
theorem partA (hE : Engine.H) (X : Data) (A B : ℝ)
    (M : Matrix (AState X A B) (AState X A B) ℂ) (R : ℕ) (T : Set Vec) (S : ℝ)
    (f : AState X A B → ℂ) (hR : 1 ≤ R) (hf : ∀ x, ‖f x‖ ≤ S) :
    (pairStar X ((M * Mᴴ) ^ R) (restr T f)).re ≤
      C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2 := by
  classical
  obtain ⟨hmain, -⟩ := hE
  -- the trace over `T` is nonnegative
  have hdiag : ∀ i : AState X A B, 0 ≤ (((M * Mᴴ) ^ R) i i).re := by
    intro i
    have h := hmain (AState X A B) M (Pi.single i 1) (Pi.single i 1) R hR
    dsimp only at h
    obtain ⟨-, -, -, -, hnn, -⟩ := h
    rw [quad_single] at hnn
    exact hnn
  have htr : 0 ≤ trOver X A B T ((M * Mᴴ) ^ R) := by
    unfold trOver
    exact Finset.sum_nonneg (fun i _ => hdiag i)
  -- the spectral step on the states over `T`
  have h := hmain (AState X A B) M (restr T f) (restr T f) R hR
  dsimp only at h
  obtain ⟨-, -, hc, -⟩ := h
  have hc' := hc (Finset.univ.filter (fun x : AState X A B => posA x ∈ T)) (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [restr, hi])
  have hsq : ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), ‖restr T f i‖ ^ 2 ≤
      (nOver X A B T : ℝ) * S ^ 2 := by
    unfold nOver
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [restr, hi, ite_true]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
  have hC2 : 0 ≤ C (setup X) ^ 2 := sq_nonneg _
  rw [pair_re]
  have htr' : trOver X A B T ((M * Mᴴ) ^ R) =
      ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), (((M * Mᴴ) ^ R) i i).re := rfl
  calc C (setup X) ^ 2 * (star (restr T f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ restr T f)).re
      ≤ C (setup X) ^ 2 * (trOver X A B T ((M * Mᴴ) ^ R) *
          ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), ‖restr T f i‖ ^ 2) := by
        rw [htr']
        exact mul_le_mul_of_nonneg_left hc' hC2
    _ ≤ C (setup X) ^ 2 * (trOver X A B T ((M * Mᴴ) ^ R) * ((nOver X A B T : ℝ) * S ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC2
        exact mul_le_mul_of_nonneg_left hsq htr
    _ = C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2 := by
        ring

/-! ## (b) -/

open Classical in
/-- The lists over a position `P`: `IsG`, and every prime of the list divides `P_1`. -/
noncomputable def validG (X : Data) (P : Vec) : Finset (Finset (Site X)) :=
  (Finset.univ : Finset (Finset (Site X))).filter
    (fun G => IsG (setup X) G ∧ ∀ q ∈ G, ((val q : ℕ) : ℤ) ∣ P.1)

open Classical in
/-- The sites of band `i` whose prime divides `P_1`. -/
noncomputable def bandDiv (X : Data) (P : Vec) (i : Fin X.K) : Finset (Site X) :=
  (Finset.univ : Finset (Site X)).filter (fun q => q.1 = i ∧ ((val q : ℕ) : ℤ) ∣ P.1)

theorem bandDiv_card_le (X : Data) (P : Vec) (hP : 1 ≤ P.1) (i : Fin X.K) :
    (bandDiv X P i).card ≤ (P.1.toNat).primeFactors.card := by
  classical
  have hm : ((P.1.toNat : ℕ) : ℤ) = P.1 := Int.toNat_of_nonneg (by omega)
  apply Finset.card_le_card_of_injOn (fun q : Site X => val q)
  · intro q hq
    have hq' := Finset.mem_coe.1 hq
    simp only [bandDiv, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    obtain ⟨-, hdvd⟩ := hq'
    simp only [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨?_, ?_, ?_⟩
    · have h2 := q.2.2
      simp only [Dirty.P, Finset.mem_filter] at h2
      exact h2.2
    · rw [← hm] at hdvd
      exact Int.natCast_dvd_natCast.mp hdvd
    · omega
  · intro q hq q' hq' hval
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
    obtain ⟨i1, p1, hp1⟩ := q
    obtain ⟨i2, p2, hp2⟩ := q'
    try dsimp only at h1 h2 hval
    subst h1
    subst h2
    simp only [val] at hval
    subst hval
    rfl

theorem card_primeFactors_le_log (m : ℕ) (hm : m ≠ 0) : m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem validG_card_le (X : Data) (P : Vec) (hP : 1 ≤ P.1) (N : ℕ) (hPN : P.1.toNat ≤ N) :
    (validG X P).card ≤ (Nat.log 2 N) ^ (X.K * (X.J + 1)) := by
  classical
  have hband : ∀ i, (bandDiv X P i).card ≤ Nat.log 2 N := fun i =>
    (bandDiv_card_le X P hP i).trans
      ((card_primeFactors_le_log _ (by omega)).trans (Nat.log_mono_right hPN))
  have hinj : (validG X P).card ≤
      (Fintype.piFinset (fun i : Fin X.K => (bandDiv X P i).powersetCard (X.J + 1))).card := by
    apply Finset.card_le_card_of_injOn
      (fun G : Finset (Site X) => fun i : Fin X.K => G.filter (fun q => q.1 = i))
    · intro G hG
      have hG' := Finset.mem_coe.1 hG
      simp only [validG, Finset.mem_filter, Finset.mem_univ, true_and] at hG'
      obtain ⟨hIsG, hdvd⟩ := hG'
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powersetCard]
      intro i
      refine ⟨?_, ?_⟩
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [bandDiv, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.2, hdvd q hq.1⟩
      · exact hIsG i
    · intro G _ G' _ hGG'
      ext q
      have h := congrFun hGG' q.1
      have h2 := Finset.ext_iff.1 h q
      simpa using h2
  rw [Fintype.card_piFinset] at hinj
  calc (validG X P).card ≤ ∏ i : Fin X.K, ((bandDiv X P i).powersetCard (X.J + 1)).card := hinj
    _ = ∏ i : Fin X.K, (bandDiv X P i).card.choose (X.J + 1) := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∏ i : Fin X.K, (bandDiv X P i).card ^ (X.J + 1) :=
        Finset.prod_le_prod (fun i _ => Nat.choose_le_pow _ _)
    _ ≤ ∏ _i : Fin X.K, (Nat.log 2 N) ^ (X.J + 1) :=
        Finset.prod_le_prod (fun i _ => Nat.pow_le_pow_left (hband i) _)
    _ = (Nat.log 2 N) ^ (X.K * (X.J + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

open Classical in
theorem partB (X : Data) (A B : ℝ) (T : Set Vec) (hA : 1 ≤ A) :
    (nOver X A B T : ℝ) ≤
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) *
        Real.logb 2 (16 * A) ^ (X.K * (X.J + 1)) := by
  set N : ℕ := ⌊16 * A⌋₊ with hN
  set m0 : ℕ := Nat.log 2 N with hm0
  have hbox : ∀ P ∈ boxPts A B, 1 ≤ P.1 ∧ P.1.toNat ≤ N := by
    intro P hP
    unfold boxPts at hP
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hP
    obtain ⟨⟨⟨hlo, hhi⟩, -⟩, -⟩ := hP
    have h1 : (1 : ℝ) ≤ (P.1 : ℝ) :=
      le_trans hA (le_trans (Int.le_ceil A) (by exact_mod_cast hlo))
    have h1' : (1 : ℤ) ≤ P.1 := by exact_mod_cast h1
    refine ⟨h1', ?_⟩
    have h2 : (P.1 : ℝ) ≤ 16 * A := Int.le_floor.mp hhi
    apply Nat.le_floor
    have hm : ((P.1.toNat : ℕ) : ℤ) = P.1 := Int.toNat_of_nonneg (by omega)
    have h3 : ((P.1.toNat : ℕ) : ℝ) = (P.1 : ℝ) := by exact_mod_cast hm
    rw [h3]
    exact h2
  have hmain : nOver X A B T ≤
      m0 ^ (X.K * (X.J + 1)) * ((boxPts A B).filter (fun P => P ∈ T)).card := by
    unfold nOver
    apply Finset.card_le_mul_card_image_of_maps_to (f := (posA : AState X A B → Vec))
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨x.1.1.2, hx.2⟩
    · intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨hPbox, -⟩ := hP
      obtain ⟨hP1, hPN⟩ := hbox P hPbox
      refine le_trans ?_ (validG_card_le X P hP1 N hPN)
      apply Finset.card_le_card_of_injOn (grpA : AState X A B → Finset (Site X))
      · intro x hx
        have hx' := Finset.mem_coe.1 hx
        rw [Finset.mem_filter] at hx'
        obtain ⟨-, hxP⟩ := hx'
        rw [Finset.mem_coe]
        simp only [validG, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨x.2.1, ?_⟩
        intro q hq
        have h4 := x.2.2 q hq
        rw [← hxP]
        exact h4
      · intro x hx y hy hxy
        have hx' := Finset.mem_coe.1 hx
        have hy' := Finset.mem_coe.1 hy
        rw [Finset.mem_filter] at hx' hy'
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact hx'.2.trans hy'.2.symm
        · exact hxy
  have hfl : N ≠ 0 := by
    rw [hN]
    exact (Nat.floor_pos.mpr (by linarith)).ne'
  have h2 : 2 ^ m0 ≤ N := Nat.pow_log_le_self 2 hfl
  have h3 : (2 : ℝ) ^ m0 ≤ 16 * A := by
    have h4 : ((2 ^ m0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    have h5 : (N : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
    push_cast at h4
    linarith
  have hm0le : (m0 : ℝ) ≤ Real.logb 2 (16 * A) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < 16 * A)]
    rw [Real.rpow_natCast]
    exact h3
  have hcast : (nOver X A B T : ℝ) ≤ ((m0 : ℝ) ^ (X.K * (X.J + 1))) *
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := by
    exact_mod_cast hmain
  calc (nOver X A B T : ℝ) ≤ ((m0 : ℝ) ^ (X.K * (X.J + 1))) *
        (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := hcast
    _ ≤ (Real.logb 2 (16 * A)) ^ (X.K * (X.J + 1)) *
        (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm0le _
    _ = _ := by ring

/-- `EnginePairPlan.H` (node n26). -/
theorem main : EnginePairPlan.H :=
  ⟨fun hE X A B M R T S f hR hf => partA hE X A B M R T S f hR hf,
   fun X A B T hA => partB X A B T hA⟩

end PairHPf
end


-- 原模块 PairHolder
section
/-!
# Hol (the paper line 1023): Hölder over the intervals with the exponents 2, 2R/(R-1), 2R

Imports the frozen `PairPlanDefs` by name (for the namespace only). Statement only; no proof.

Written for the weights `a_j = ‖h_j‖^2`, `b_j = ‖f_j‖^2`, `c_j = ⟨f_j, 𝔅^R f_j⟩`:
`∑ a_j^(1/2) b_j^((R-1)/(2R)) c_j^(1/(2R)) ≤ (∑ a_j)^(1/2) (∑ b_j)^((R-1)/(2R)) (∑ c_j)^(1/(2R))`.
At `R = 1` the middle exponent is `0` and `x^0 = 1` also at `x = 0` (Lean's `0^0 = 1`), and the statement is
Cauchy-Schwarz; it is required for every `R ≥ 1`.
-/

namespace EnginePairPlan

/-- Hol: three-term Hölder in weight form, for every finite index set and every `R ≥ 1`. -/
def Hol : Prop :=
  ∀ (s : Finset ℤ) (a b c : ℤ → ℝ) (R : ℕ), 1 ≤ R →
    (∀ j ∈ s, 0 ≤ a j) → (∀ j ∈ s, 0 ≤ b j) → (∀ j ∈ s, 0 ≤ c j) →
    ∑ j ∈ s, a j ^ (1 / 2 : ℝ) * b j ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) * c j ^ (1 / (2 * (R : ℝ))) ≤
      (∑ j ∈ s, a j) ^ (1 / 2 : ℝ) * (∑ j ∈ s, b j) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ j ∈ s, c j) ^ (1 / (2 * (R : ℝ)))

end EnginePairPlan
end


-- 原模块 PairHolPf
section
/-!
# Proof of `EnginePairPlan.Hol` (node n27; the paper line 1023)

Three-term Hölder inequality in weight form, with the weights `1/2`, `(R-1)/(2R)`, `1/(2R)`.
Route: weighted AM-GM (`Real.geom_mean_le_arith_mean3_weighted`) applied to the normalized terms
`a_j/A`, `b_j/B`, `c_j/C` when all three sums are positive. Edge cases:
* `A = 0` or `C = 0`: every term has a factor `0^w` with `w > 0`, so the left side is `0`;
* `B = 0` and `R ≥ 2`: same, the middle weight is positive;
* `B = 0` and `R = 1`: the middle weight is `0`, every `x^0 = 1` (also at `x = 0`), and the
 statement is the same as with `b` replaced by `a`, which has positive sum.
Fresh namespace `PairHolPf`; nothing of the frozen files is restated.
-/

namespace PairHolPf

open Finset

/-- Weight-form Hölder for three families with positive sums and weights summing to one. -/
theorem hol3_pos (s : Finset ℤ) (a b c : ℤ → ℝ) (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hw : α + β + γ = 1)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (hA : 0 < ∑ j ∈ s, a j) (hB : 0 < ∑ j ∈ s, b j) (hC : 0 < ∑ j ∈ s, c j) :
    ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ ≤
      (∑ j ∈ s, a j) ^ α * (∑ j ∈ s, b j) ^ β * (∑ j ∈ s, c j) ^ γ := by
  set A := ∑ j ∈ s, a j with hAdef
  set B := ∑ j ∈ s, b j with hBdef
  set C := ∑ j ∈ s, c j with hCdef
  have hAa : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  have hBb : 0 < B ^ β := Real.rpow_pos_of_pos hB β
  have hCc : 0 < C ^ γ := Real.rpow_pos_of_pos hC γ
  have hP : 0 < A ^ α * B ^ β * C ^ γ := by positivity
  have key : ∀ j ∈ s, a j ^ α * b j ^ β * c j ^ γ ≤
      (A ^ α * B ^ β * C ^ γ) * (α * (a j / A) + β * (b j / B) + γ * (c j / C)) := by
    intro j hj
    have h1 := Real.geom_mean_le_arith_mean3_weighted hα hβ hγ (div_nonneg (ha j hj) hA.le)
      (div_nonneg (hb j hj) hB.le) (div_nonneg (hc j hj) hC.le) hw
    rw [Real.div_rpow (ha j hj) hA.le, Real.div_rpow (hb j hj) hB.le,
      Real.div_rpow (hc j hj) hC.le] at h1
    have e : a j ^ α * b j ^ β * c j ^ γ = (A ^ α * B ^ β * C ^ γ) *
        (a j ^ α / A ^ α * (b j ^ β / B ^ β) * (c j ^ γ / C ^ γ)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hP.le
  have hsum : ∑ j ∈ s, (α * (a j / A) + β * (b j / B) + γ * (c j / C)) =
      α * (A / A) + β * (B / B) + γ * (C / C) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
  calc ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ
      ≤ ∑ j ∈ s, (A ^ α * B ^ β * C ^ γ) * (α * (a j / A) + β * (b j / B) + γ * (c j / C)) :=
        Finset.sum_le_sum key
    _ = (A ^ α * B ^ β * C ^ γ) * (α * (A / A) + β * (B / B) + γ * (C / C)) := by
        rw [← Finset.mul_sum, hsum]
    _ = A ^ α * B ^ β * C ^ γ := by
        rw [div_self hA.ne', div_self hB.ne', div_self hC.ne', mul_one, mul_one, mul_one, hw,
          mul_one]

/-- If a nonnegative family has sum zero, it vanishes on `s`. -/
theorem zero_of_sum_zero (s : Finset ℤ) (a : ℤ → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (h : ∑ j ∈ s, a j = 0) : ∀ j ∈ s, a j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg ha).1 h

/-- `Hol`, for every natural `R ≥ 1` (including `R = 1`). -/
theorem hol : EnginePairPlan.Hol := by
  intro s a b c R hR ha hb hc
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set α : ℝ := 1 / 2 with hαdef
  set β : ℝ := ((R : ℝ) - 1) / (2 * (R : ℝ)) with hβdef
  set γ : ℝ := 1 / (2 * (R : ℝ)) with hγdef
  have hα : 0 < α := by norm_num [hαdef]
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hw : α + β + γ = 1 := by
    rw [hαdef, hβdef, hγdef]
    field_simp
    ring
  have hA0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha
  have hB0 : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg hb
  have hC0 : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg hc
  have hRHS : 0 ≤ (∑ j ∈ s, a j) ^ α * (∑ j ∈ s, b j) ^ β * (∑ j ∈ s, c j) ^ γ := by
    have h1 : 0 ≤ (∑ j ∈ s, a j) ^ α := Real.rpow_nonneg hA0 α
    have h2 : 0 ≤ (∑ j ∈ s, b j) ^ β := Real.rpow_nonneg hB0 β
    have h3 : 0 ≤ (∑ j ∈ s, c j) ^ γ := Real.rpow_nonneg hC0 γ
    positivity
  by_cases hA : ∑ j ∈ s, a j = 0
  · have hz := zero_of_sum_zero s a ha hA
    have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j hj, Real.zero_rpow hα.ne']
      ring
    rw [hL]
    exact hRHS
  by_cases hC : ∑ j ∈ s, c j = 0
  · have hz := zero_of_sum_zero s c hc hC
    have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j hj, Real.zero_rpow hγ.ne']
      ring
    rw [hL]
    exact hRHS
  have hApos : 0 < ∑ j ∈ s, a j := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hCpos : 0 < ∑ j ∈ s, c j := lt_of_le_of_ne hC0 (Ne.symm hC)
  by_cases hB : ∑ j ∈ s, b j = 0
  · have hz := zero_of_sum_zero s b hb hB
    rcases eq_or_lt_of_le hβ with hβ0 | hβpos
    · -- `R = 1`: the middle weight is `0`; replace `b` by `a`.
      have e1 : ∀ x : ℝ, x ^ β = 1 := fun x => by rw [← hβ0, Real.rpow_zero]
      have h := hol3_pos s a a c α β γ hα.le hβ hγ.le hw ha ha hc hApos hApos hCpos
      simp only [e1] at h ⊢
      exact h
    · have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hz j hj, Real.zero_rpow hβpos.ne']
        ring
      rw [hL]
      exact hRHS
  · exact hol3_pos s a b c α β γ hα.le hβ hγ.le hw ha hb hc hApos
      (lt_of_le_of_ne hB0 (Ne.symm hB)) hCpos

end PairHolPf
end


-- 原模块 LocBlocks557
section
namespace Loc557
open Matrix
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cut (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) : ι → ℂ :=
  fun x => if blk x = j then f x else 0
noncomputable def near (blk : ι → ℤ) (W : ℕ) (j : ℤ) (f : ι → ℂ) : ι → ℂ :=
  fun x => if |j - blk x| ≤ (W : ℤ) then f x else 0
noncomputable def blocks (blk : ι → ℤ) : Finset ℤ := Finset.univ.image blk
noncomputable def tr (blk : ι → ℤ) (j : ℤ) (D : Matrix ι ι ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => blk x = j), (D x x).re

theorem ns_nonneg (f : ι → ℂ) : 0 ≤ Reg.normSq f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sum_fibers {α : Type*} [AddCommMonoid α] (blk : ι → ℤ) (v : ι → α) :
    ∑ j ∈ blocks blk, ∑ x, (if blk x = j then v x else 0) = ∑ x, v x := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (blk x)]
  · simp
  · intro j _ h
    exact ite_eq_right (Ne.symm h)
  · intro hn
    exact False.elim (hn (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))

theorem sum_cut (blk : ι → ℤ) (f : ι → ℂ) :
    ∑ j ∈ blocks blk, Reg.normSq (cut blk j f) = Reg.normSq f := by
  classical
  simpa only [Reg.normSq, cut, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow (by decide : 2 ≠ 0)]
    using sum_fibers blk (fun x => ‖f x‖ ^ 2)

theorem sum_tr (blk : ι → ℤ) (D : Matrix ι ι ℂ) :
    ∑ j ∈ blocks blk, tr blk j D = ∑ x, (D x x).re := by
  classical
  simpa only [tr, Finset.sum_filter] using sum_fibers blk (fun x => (D x x).re)

theorem sum_near (blk : ι → ℤ) (W : ℕ) (f : ι → ℂ) :
    ∑ j ∈ blocks blk, Reg.normSq (near blk W j f) ≤ (2 * (W : ℝ) + 1) * Reg.normSq f := by
  classical
  simp only [Reg.normSq, near, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let t := (blocks blk).filter (fun j => |j - blk x| ≤ (W : ℤ))
  have ht : t ⊆ Finset.Icc (blk x - (W : ℤ)) (blk x + (W : ℤ)) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rw [abs_le] at hj'
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (t.card : ℝ) ≤ 2 * (W : ℝ) + 1 := by
    have h := Finset.card_le_card ht
    have hi : (Finset.Icc (blk x - (W : ℤ)) (blk x + (W : ℤ))).card = 2 * W + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hi] at h
    exact_mod_cast h
  calc
    _ = (t.card : ℝ) * ‖f x‖ ^ 2 := by
      rw [← Finset.sum_filter]
      simp [t]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem cut_supported (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) (x : ι)
    (hx : x ∉ Finset.univ.filter (fun x => blk x = j)) : cut blk j f x = 0 := by
  classical
  simpa [cut] using (ite_eq_right (show blk x ≠ j by simpa using hx) :
    (if blk x = j then f x else 0) = 0)

theorem pairing_decomp (blk : ι → ℤ) (W : ℕ) (M : Matrix ι ι ℂ) (f : ι → ℂ)
    (hband : ∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ)) :
    star f ⬝ᵥ (M *ᵥ f) =
      ∑ j ∈ blocks blk, star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f) := by
  classical
  symm
  calc
    _ = ∑ j ∈ blocks blk, ∑ x, if blk x = j then star (f x) * (M *ᵥ f) x else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : blk x = j
      · simp only [Pi.star_apply, cut, hx, ite_true]
        congr 1
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : |j - blk y| ≤ (W : ℤ)
        · simp [near, hy]
        · have hz : M x y = 0 := by
            by_contra hn
            exact hy (hx ▸ hband x y hn)
          simp [near, hy, hz]
      · simp [cut, hx]
    _ = _ := sum_fibers blk _

end Loc557
end


-- 原模块 LocEstimate557
section
namespace Loc557
open Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diag_re_nonneg (M : Matrix ι ι ℂ) (R : ℕ) (x : ι) :
    0 ≤ (((M * Mᴴ) ^ R) x x).re :=
  (Complex.nonneg_iff.mp ((Matrix.posSemidef_self_mul_conjTranspose M).pow R).diag_nonneg).1

theorem tr_nonneg (blk : ι → ℤ) (j : ℤ) (M : Matrix ι ι ℂ) (R : ℕ) :
    0 ≤ tr blk j ((M * Mᴴ) ^ R) :=
  Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)

theorem cut_sq_bound (blk : ι → ℤ) (j : ℤ) (f : ι → ℂ) (S Nb : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    (∑ x ∈ Finset.univ.filter (fun x => blk x = j), ‖cut blk j f x‖ ^ 2) ≤ Nb * S ^ 2 := by
  classical
  calc
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x => blk x = j), S ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      simp only [cut, he, ite_true]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) * S ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hNb (sq_nonneg _)

theorem per_block (hE : Engine.H) (blk : ι → ℤ) (j : ℤ) (W R : ℕ)
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (S Nb : ℝ) (hR : 1 ≤ R)
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    ‖star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ ≤
      Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h := hE.1 ι M (cut blk j f) (near blk W j f) R hR
  have hm := h.2.2.1 (Finset.univ.filter (fun x => blk x = j)) (cut_supported blk j f)
  have ht := tr_nonneg blk j M R
  have hm' : (star (cut blk j f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ cut blk j f)).re ≤
      tr blk j ((M * Mᴴ) ^ R) * (Nb * S ^ 2) :=
    hm.trans (mul_le_mul_of_nonneg_left (cut_sq_bound blk j f S Nb hf hNb) ht)
  have he : (1 - 1 / (R : ℝ)) / 2 = ((R : ℝ) - 1) / (2 * (R : ℝ)) := by
    field_simp
    <;> ring
  have hNb0 : 0 ≤ Nb := le_trans (Nat.cast_nonneg _) hNb
  calc
    _ ≤ _ := h.2.1
    _ = Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (star (cut blk j f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ cut blk j f)).re ^
          (1 / (2 * (R : ℝ))) := by rw [Real.sqrt_eq_rpow, he]
    _ ≤ Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (tr blk j ((M * Mᴴ) ^ R) * (Nb * S ^ 2)) ^ (1 / (2 * (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow h.2.2.2.2.1 hm' (by positivity)
      · exact mul_nonneg (Real.rpow_nonneg (ns_nonneg _) _) (Real.rpow_nonneg (ns_nonneg _) _)
    _ = _ := by rw [Real.mul_rpow ht (mul_nonneg hNb0 (sq_nonneg _))]; ring

theorem raw_estimate (hE : Engine.H) (hHol : EnginePairPlan.Hol)
    (blk : ι → ℤ) (W R : ℕ) (M : Matrix ι ι ℂ) (f : ι → ℂ) (S Nb : ℝ)
    (hR : 1 ≤ R) (hband : ∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ))
    (hf : ∀ x, ‖f x‖ ≤ S)
    (hNb : ∀ j : ℤ, ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) :
    ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤
      Real.sqrt (2 * (W : ℝ) + 1) * Reg.normSq f ^ (1 - 1 / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
  classical
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hn := ns_nonneg f
  have hN : 0 ≤ 2 * (W : ℝ) + 1 := by positivity
  have hNb0 : 0 ≤ Nb := le_trans (Nat.cast_nonneg _) (hNb 0)
  have hD : 0 ≤ Nb * S ^ 2 := mul_nonneg hNb0 (sq_nonneg _)
  have hT : 0 ≤ ∑ x, (((M * Mᴴ) ^ R) x x).re :=
    Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)
  have hp : 0 ≤ ((R : ℝ) - 1) / (2 * (R : ℝ)) := by positivity
  have hhol := hHol (blocks blk) (fun j => Reg.normSq (near blk W j f))
    (fun j => Reg.normSq (cut blk j f)) (fun j => tr blk j ((M * Mᴴ) ^ R)) R hR
    (fun j _ => ns_nonneg _) (fun j _ => ns_nonneg _) (fun j _ => tr_nonneg blk j M R)
  rw [sum_cut, sum_tr] at hhol
  calc
    _ = ‖∑ j ∈ blocks blk, star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ := by
      rw [pairing_decomp blk W M f hband]
    _ ≤ ∑ j ∈ blocks blk, ‖star (cut blk j f) ⬝ᵥ (M *ᵥ near blk W j f)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ blocks blk,
        (Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))) :=
      Finset.sum_le_sum (fun j _ => per_block hE blk j W R M f S Nb hR hf (hNb j))
    _ = (∑ j ∈ blocks blk,
        Reg.normSq (near blk W j f) ^ (1 / 2 : ℝ) *
        Reg.normSq (cut blk j f) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        tr blk j ((M * Mᴴ) ^ R) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ j ∈ blocks blk, Reg.normSq (near blk W j f)) ^ (1 / 2 : ℝ) *
        Reg.normSq f ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) :=
      mul_le_mul_of_nonneg_right hhol (Real.rpow_nonneg hD _)
    _ ≤ (((2 * (W : ℝ) + 1) * Reg.normSq f) ^ (1 / 2 : ℝ) *
        Reg.normSq f ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ)))) *
        (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hT _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn _)
      exact Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => ns_nonneg _)) (sum_near blk W f) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hN hn, Real.sqrt_eq_rpow]
      have he : (1 / 2 : ℝ) + ((R : ℝ) - 1) / (2 * (R : ℝ)) = 1 - 1 / (2 * (R : ℝ)) := by
        field_simp
        <;> ring
      rw [← he, Real.rpow_add_of_nonneg hn (by norm_num) hp]
      ring

end Loc557
end


-- 原模块 LocProof557
section
namespace Loc557
open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan Matrix
open scoped BigOperators ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_norm (M : Matrix ι ι ℂ) (R : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    ‖(k : ℂ) * ∑ x, ((M * Mᴴ) ^ R) x x‖ =
      k * ∑ x, (((M * Mᴴ) ^ R) x x).re := by
  have hd := (Matrix.posSemidef_self_mul_conjTranspose M).pow R
  have ht : 0 ≤ ∑ x, (((M * Mᴴ) ^ R) x x).re :=
    Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x)
  have he : (∑ x, ((M * Mᴴ) ^ R) x x) =
      ((∑ x, (((M * Mᴴ) ^ R) x x).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.im_sum, Complex.ofReal_im]
      apply Finset.sum_eq_zero
      intro x _
      exact (Complex.nonneg_iff.mp (hd.diag_nonneg (i := x))).2.symm
  rw [he, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hk ht)]

theorem pair_norm (X : Data) (A B : ℝ)
    (M : Matrix (AState X A B) (AState X A B) ℂ) (f : AState X A B → ℂ) :
    ‖pairStar X M f‖ = C (setup X) ^ 2 * ‖star f ⬝ᵥ (M *ᵥ f)‖ := by
  have he : pairStar X M f =
      ((C (setup X) ^ 2 : ℝ) : ℂ) * star (star f ⬝ᵥ (M *ᵥ f)) := by
    change ((C (setup X) ^ 2 : ℝ) : ℂ) * (f ⬝ᵥ star (M *ᵥ f)) = _
    rw [dotProduct_star, dotProduct_comm (M *ᵥ f) (star f)]
  rw [he, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

theorem rescale (k n t d a q : ℝ) (hk : 0 ≤ k) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    k * (a * n ^ (1 - q) * t ^ q * d ^ q) =
      a * (k * n) ^ (1 - q) * (k * t) ^ q * d ^ q := by
  rw [Real.mul_rpow hk hn, Real.mul_rpow hk ht]
  have hp : k ^ (1 - q) * k ^ q = k := by
    rw [← Real.rpow_add' hk (show 1 - q + q ≠ 0 by ring_nf; norm_num), sub_add_cancel,
      Real.rpow_one]
  calc
    _ = a * (k ^ (1 - q) * k ^ q) * n ^ (1 - q) * t ^ q * d ^ q := by rw [hp]; ring
    _ = _ := by ring

/-- Localized moments-to-pairings, with the frozen hypotheses in gate order. -/
theorem loc (hH : EnginePairPlan.H) (hHol : EnginePairPlan.Hol) : EnginePairPlan.Loc := by
  classical
  intro hE X A B M blk W R S Nb f hR hband hf hNb
  have hraw := raw_estimate hE hHol blk W R M f S Nb hR hband hf hNb
  have hscale := mul_le_mul_of_nonneg_left hraw (sq_nonneg (C (setup X)))
  rw [pair_norm X A B M f, trace_norm M R _ (sq_nonneg _)]
  change C (setup X) ^ 2 * ‖star f ⬝ᵥ (M *ᵥ f)‖ ≤
    Real.sqrt (2 * (W : ℝ) + 1) * (C (setup X) ^ 2 * Reg.normSq f) ^ (1 - 1 / (2 * (R : ℝ))) *
      (C (setup X) ^ 2 * ∑ x, (((M * Mᴴ) ^ R) x x).re) ^ (1 / (2 * (R : ℝ))) *
      (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))
  rw [← rescale (C (setup X) ^ 2) (Reg.normSq f)
    (∑ x, (((M * Mᴴ) ^ R) x x).re) (Nb * S ^ 2) (Real.sqrt (2 * (W : ℝ) + 1))
    (1 / (2 * (R : ℝ))) (sq_nonneg _) (ns_nonneg f)
    (Finset.sum_nonneg (fun x _ => diag_re_nonneg M R x))]
  exact hscale

end Loc557
end


-- 原模块 PairParProof553
section
namespace EnginePairPlan

lemma par_log_constant : Real.log (31 * 514) ≤ 10 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (10 : ℝ)) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at hs
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)

lemma par_logb_bound {A L : ℝ} (hA : 1 ≤ A) (hL : 2 ≤ L)
    (ha : Real.log A ≤ 2 * L) :
    0 < Real.logb 2 (16 * A) ∧ Real.logb 2 (16 * A) ≤ 5 * L := by
  have hApos : 0 < A := by linarith
  have hl2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2pos : 0 < Real.log 2 := by linarith
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 4
    norm_num at h
    exact h
  have hid : Real.logb 2 (16 * A) = 4 + Real.log A / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) hApos.ne', h16]
    field_simp
  have hd : Real.log A / Real.log 2 ≤ 3 * L := by
    apply (div_le_iff₀ hl2pos).mpr
    have hm := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ L by linarith)
    nlinarith
  have hd0 : 0 ≤ Real.log A / Real.log 2 :=
    div_nonneg (Real.log_nonneg hA) hl2pos.le
  rw [hid]
  constructor <;> linarith

theorem par_main : Par := by
  intro K0 κ θ cθ L d0 Y A J R hK hκ hθ hc hL hJ hR hd hdlog hY hYlog hA hAlog
  have hKr : (1 : ℝ) ≤ K0 := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < K0 := by linarith
  let δ : ℝ := (θ + κ) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hLam : 0 < θ + 2 * κ := by positivity
  rcases max_le_iff.mp hL with ⟨ha, hb⟩
  rcases max_le_iff.mp ha with ⟨hL2, h20root⟩
  rcases max_le_iff.mp hb with ⟨hc1, hδroot⟩
  rcases max_le_iff.mp hc1 with ⟨hKroot, hcroot⟩
  have hLp : 0 < L := by linarith
  have h20 : (20 : ℝ) ≤ L ^ (θ + 2 * κ) :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) hLp.le hLam).mp
      (by simpa only [one_div] using h20root)
  have h4K : 4 * (K0 : ℝ) ≤ L ^ κ :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le hκ).mp
      (by simpa only [one_div] using hKroot)
  have h2c : 2 * cθ ≤ L ^ (2 * κ) :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le (by positivity)).mp
      (by simpa only [one_div] using hcroot)
  have h4δ : 4 * (K0 : ℝ) * (5 : ℝ) ^ δ / δ ≤ L ^ δ :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hLp.le hδ).mp
      (by simpa only [δ, one_div] using hδroot)
  have hκ0 : 0 ≤ L ^ κ := (Real.rpow_pos_of_pos hLp _).le
  have hθ0 : 0 ≤ L ^ θ := (Real.rpow_pos_of_pos hLp _).le
  have hδ0 : 0 ≤ L ^ δ := (Real.rpow_pos_of_pos hLp _).le
  have hκ1 : 1 ≤ L ^ κ := by linarith
  have hJle : (J : ℝ) ≤ L ^ κ := by
    rw [hJ]
    exact Nat.floor_le hκ0
  have hJ1 : (J : ℝ) + 1 ≤ 2 * L ^ κ := by linarith
  have hn : (K0 : ℝ) * ((J : ℝ) + 1) ≤ 2 * K0 * L ^ κ := by
    nlinarith [mul_le_mul_of_nonneg_left hJ1 hK0]
  have hRle : L ^ (θ + 2 * κ) ≤ (R : ℝ) := by
    rw [hR]
    exact Nat.le_ceil _
  have hp1 : L ^ (κ + θ) * L ^ κ = L ^ (θ + 2 * κ) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  have hp2 : L ^ θ * L ^ (2 * κ) = L ^ (θ + 2 * κ) :=
    (Real.rpow_add hLp _ _).symm
  have hp3 : L ^ κ * L ^ δ * L ^ δ = L ^ (θ + 2 * κ) := by
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    congr 1
    dsimp [δ]
    ring
  have ht1 : Real.log (31 * 514) ≤ L ^ (θ + 2 * κ) / 2 := by
    exact par_log_constant.trans (by linarith only [h20])
  have ht2 : 2 * (K0 : ℝ) * L ^ (κ + θ) ≤ L ^ (θ + 2 * κ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left h4K
      (show 0 ≤ L ^ (κ + θ) from (Real.rpow_pos_of_pos hLp _).le)
    nlinarith only [hm, hp1]
  have ht3 : cθ * L ^ θ ≤ L ^ (θ + 2 * κ) / 2 := by
    have hm := mul_le_mul_of_nonneg_left h2c hθ0
    nlinarith only [hm, hp2]
  have hlog5 : Real.log (5 * L) ≤ (5 : ℝ) ^ δ * L ^ δ / δ := by
    have ht := Real.log_le_rpow_div (show 0 ≤ 5 * L by positivity) hδ
    rwa [Real.mul_rpow (by norm_num) hLp.le] at ht
  have ht4 : 2 * (K0 : ℝ) * L ^ κ * Real.log (5 * L) ≤
      L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ 2 * (K0 : ℝ) * L ^ κ * ((5 : ℝ) ^ δ * L ^ δ / δ) :=
        mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = (4 * (K0 : ℝ) * (5 : ℝ) ^ δ / δ) * (L ^ κ * L ^ δ) / 2 := by ring
      _ ≤ L ^ δ * (L ^ κ * L ^ δ) / 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4δ (by positivity)) (by norm_num)
      _ = L ^ (θ + 2 * κ) / 2 := by rw [← hp3]; ring
  have hlog5pos : 0 ≤ Real.log (5 * L) := Real.log_nonneg (by linarith)
  have ht2' : (K0 : ℝ) * ((J : ℝ) + 1) * L ^ θ ≤ L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ 2 * K0 * L ^ κ * L ^ θ := mul_le_mul_of_nonneg_right hn hθ0
      _ = 2 * (K0 : ℝ) * L ^ (κ + θ) := by rw [Real.rpow_add hLp]; ring
      _ ≤ _ := ht2
  obtain ⟨hbpos, hble⟩ := par_logb_bound hA hL2 hAlog
  have hblog : Real.log (Real.logb 2 (16 * A)) ≤ Real.log (5 * L) :=
    Real.log_le_log hbpos hble
  have ht4' : (K0 : ℝ) * ((J : ℝ) + 1) * Real.log (Real.logb 2 (16 * A)) ≤
      L ^ (θ + 2 * κ) / 2 := by
    calc
      _ ≤ (K0 : ℝ) * ((J : ℝ) + 1) * Real.log (5 * L) :=
        mul_le_mul_of_nonneg_left hblog (by positivity)
      _ ≤ 2 * K0 * L ^ κ * Real.log (5 * L) :=
        mul_le_mul_of_nonneg_right hn hlog5pos
      _ ≤ _ := ht4
  have hdpos : 0 < d0 := by linarith
  have hYpos : 0 < Y := by linarith
  have hp : 1 / 2 < d0 * Y := by
    nlinarith only [mul_le_mul_of_nonneg_left hY hdpos.le, hd]
  have hupper :
      31 * (512 * (d0 * Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) ≤
      (31 * 514) * d0 * Y * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [hp]
  have hlogupper : Real.log
      ((31 * 514) * d0 * Y * Real.logb 2 (16 * A) ^ (K0 * (J + 1))) ≤ 2 * (R : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hYpos.ne',
      Real.log_mul (by norm_num) hdpos.ne', Real.log_pow]
    push_cast
    calc
      _ ≤ L ^ (θ + 2 * κ) / 2 + L ^ (θ + 2 * κ) / 2 +
          L ^ (θ + 2 * κ) / 2 + L ^ (θ + 2 * κ) / 2 :=
        add_le_add (add_le_add (add_le_add ht1 (hdlog.trans ht2')) (hYlog.trans ht3)) ht4'
      _ = 2 * L ^ (θ + 2 * κ) := by ring
      _ ≤ 2 * (R : ℝ) := mul_le_mul_of_nonneg_left hRle (by norm_num)
  constructor
  · have hr : (2 : ℝ) ≤ R := by linarith only [h20, hRle]
    exact_mod_cast hr
  · exact hupper.trans ((Real.log_le_iff_le_exp (by positivity)).mp hlogupper)

end EnginePairPlan
end


-- 原模块 PairRHProof553
section
namespace EnginePairPlan
open Reg Count Dirty Engine EngineRoot

lemma rh_prime {X : Data} (q : Site X) : (val q).Prime :=
  (Finset.mem_filter.mp q.2.property).2

lemma rh_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (h : BHyp K0 hK0 c κ Cflat cY L X hX k) (q : Site X) :
    Real.exp (X.w q.1) < (val q : ℝ) ∧
      (val q : ℝ) ≤ Real.exp (c * X.w q.1) := by
  have hm := (Finset.mem_filter.mp q.2.property).1
  change val q ∈ X.band q.1 at hm
  rw [h.1 q.1] at hm
  obtain ⟨hr, hp, hl⟩ := Finset.mem_filter.mp hm
  refine ⟨hl, ?_⟩
  have hn : val q ≤ ⌊Real.exp (c * X.w q.1)⌋₊ := by
    have := Finset.mem_range.mp hr
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)

lemma rh_mono {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → w i ≤ w j) : Monotone w := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl

lemma rh_card {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G) :
    G.card = X.K * (X.J + 1) := by
  classical
  calc
    G.card = ∑ i : Fin X.K, (G.filter (fun q => q.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ _i : Fin X.K, (X.J + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hG i
    _ = X.K * (X.J + 1) := by simp

theorem rh_main : RH := by
  classical
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k h
  have hb := h.1
  constructor
  · intro hc hC hL
    have hw : ∀ i : Fin X.K, 0 < X.w i := by
      intro i
      exact lt_of_lt_of_le (mul_pos hC (Real.log_pos hL)) (hb.2.2.1 i)
    have hm : Monotone X.w := rh_mono (fun i j hij => by
      have hs := hb.2.1 i j hij
      have hi := hw i
      nlinarith)
    have hsep : ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
      intro i j hij
      let t : Fin X.K := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt hij this⟩
      have hs := hb.2.1 i t rfl
      have ht : t ≤ j := hij
      have hm' := hm ht
      have hi := hw i
      have hcw : 0 ≤ c * X.w i := mul_nonneg (by linarith) hi.le
      linarith
    intro q q' heq
    have hq := rh_bounds hb q
    have hq' := rh_bounds hb q'
    have hi : q.1 = q'.1 := by
      rcases lt_trichotomy q.1 q'.1 with hlt | he | hgt
      · have hs := Real.exp_le_exp.mpr (hsep q.1 q'.1 hlt)
        have hv : (val q : ℝ) = (val q' : ℝ) := congrArg Nat.cast heq
        linarith
      · exact he
      · have hs := Real.exp_le_exp.mpr (hsep q'.1 q.1 hgt)
        have hv : (val q : ℝ) = (val q' : ℝ) := congrArg Nat.cast heq
        linarith
    rcases q with ⟨i, p⟩
    rcases q' with ⟨j, p'⟩
    dsimp at hi
    subst j
    have hp : p = p' := Subtype.ext heq
    exact congrArg (Sigma.mk i) hp
  · intro G hG Dd ho
    obtain ⟨o, ho, rfl⟩ := ho
    have hv : ∀ q : Site X, 1 ≤ val q := fun q => (rh_prime q).one_le
    constructor
    · exact Finset.one_le_prod (fun q _ => hv q)
    · have hsub : G \ Finset.univ.image o ⊆ G := Finset.sdiff_subset
      have hprod : (∏ q ∈ G \ Finset.univ.image o, (val q : ℝ)) ≤
          ∏ q ∈ G, (val q : ℝ) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub
          (fun q _ => Nat.cast_nonneg _) (fun q _ _ => by exact_mod_cast hv q)
      have hbnd : ∀ q : Site X, (val q : ℝ) ≤ Real.exp (L ^ θ) := by
        intro q
        exact (rh_bounds hb q).2.trans (Real.exp_le_exp.mpr (h.2.1 q.1))
      have hprod' : (∏ q ∈ G, (val q : ℝ)) ≤ Real.exp (L ^ θ) ^ G.card := by
        calc
          _ ≤ ∏ _q ∈ G, Real.exp (L ^ θ) :=
            Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _) (fun q _ => hbnd q)
          _ = _ := by simp
      push_cast
      calc
        _ ≤ Real.exp (L ^ θ) ^ G.card := hprod.trans hprod'
        _ = Real.exp ((X.K : ℝ) * ((X.J : ℝ) + 1) * L ^ θ) := by
          rw [← Real.exp_nat_mul, rh_card hG]
          push_cast
          rfl

end EnginePairPlan
end


-- 原模块 AuditPair
section
/-!
Outside audit of Pairing. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses`, in the order of the gate's `hypotheses`.
-/
namespace AuditPair

theorem n17 : EnginePair.G := PairGProof541.G_local
theorem n20 : EnginePair.N := PairNorm559.norm_bound
theorem n22 : EnginePair.Pins537 := PairPinsProof537.pins
theorem n23 : EnginePairPlan.DefsPins := EnginePairPlanPinsProof.defsPins
theorem n25 : EnginePairPlan.I := EnginePairPlanIProof.I_holds
theorem n26 : EnginePairPlan.H := PairHPf.main
theorem n27 : EnginePairPlan.Hol := PairHolPf.hol
theorem n28 : EnginePairPlan.Loc := Loc557.loc n26 n27
theorem n29 : EnginePairPlan.Par := EnginePairPlan.par_main
theorem n32 : EnginePairPlan.RH := EnginePairPlan.rh_main
theorem n19 : EnginePair.P := PairCompose546.compose n20 n25 n26 n28 n29 n32

end AuditPair
end

#print axioms AuditPair.n19
