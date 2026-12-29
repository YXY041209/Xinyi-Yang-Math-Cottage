module

public import Predecessors.HughesDefs
public import Predecessors.HughesMertens
public import Predecessors.HughesRoot1
public import Predecessors.HughesRoot2
public import Predecessors.HughesRoot3

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 RootPathMass479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen PathMass; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathMass : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (T L A0 ηm ψm v0 Pmax : ℝ) (R : ℕ),
    k.cmp = cmpM1 L A0 k.Y → (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) →
    0 < v0 → (∀ i, v0 ≤ Vb X i) → 1 ≤ Pmax → (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) → 0 ≤ T →
    C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤
      massExpl X.K X.J R v0 Pmax T ηm ψm

end RootDecomp479
end


-- 原模块 PathMassProof513
section
/-!
# Proof of the frozen `RootDecomp479.PathMass` (node n73), unit.

The bound is the product of five elementary estimates:
1. `C(setup X)^2 ≤ (v0⁻¹^(J+1) (J+1)!)^K`, from `Vb X i ≥ v0 > 0`;
2. `0 ≤ edgeC X ≤ v0⁻¹^K`;
3. `‖cmpM1 L A0 Y n‖ ≤ vol(M1) ≤ 1`, since `M1 ⊆ [0,1)` (no integrability needed);
4. `|env| ≤ ηm^2 ψm` (the window `d0 ≤ D < 2 d0` forces `0 < d0/D ≤ 1`), so
 `‖Psi‖ ≤ 2 ηm^2 ψm`, `‖stepW‖ ≤ v0⁻¹^K (2 ηm^2 ψm)` and `‖pathW‖ ≤ (v0⁻¹^K (2 ηm^2 ψm))^(2R)`;
5. `#closedPaths ≤ #nodeSet^(2R+1)`, `#boxT T ≤ (2T+1)^2`, and the lists number at most
 `(#sites)^(K(J+1)) ≤ (K Pmax)^(K(J+1))`.
-/

namespace PathMassProof513

open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479

/-- Step 3: the comparison coefficient has norm at most `1`. -/
theorem norm_cmpM1_le (L A0 Y : ℝ) (n : ℤ) : ‖cmpM1 L A0 Y n‖ ≤ 1 := by
  unfold cmpM1
  have hsub : M1 L A0 Y ⊆ Set.Ico (0 : ℝ) 1 := fun θ h => ⟨h.1, h.2.1⟩
  have hvol : MeasureTheory.volume (M1 L A0 Y) ≤ 1 := by
    calc MeasureTheory.volume (M1 L A0 Y) ≤ MeasureTheory.volume (Set.Ico (0 : ℝ) 1) :=
          MeasureTheory.measure_mono hsub
      _ = 1 := by rw [Real.volume_Ico]; simp
  calc ‖∫ θ in M1 L A0 Y, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))‖
      ≤ ∫ θ in M1 L A0 Y, ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ θ in M1 L A0 Y, (1 : ℝ) := by
        congr 1
        funext θ
        have h : (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
            ((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = (MeasureTheory.volume (M1 L A0 Y)).toReal := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hvol)

/-- Step 4a: the common factor of the kernel is at most `ηm^2 ψm` in absolute value. -/
theorem abs_env_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := by positivity
  unfold env
  split_ifs with hdiv hwin
  · obtain ⟨h1, h2⟩ := hwin
    have hD0 : (0 : ℝ) ≤ (Dd : ℝ) := Nat.cast_nonneg _
    have hd0 : 0 < k.d0 := by linarith
    have hDpos : (0 : ℝ) < (Dd : ℝ) := lt_of_lt_of_le hd0 h1
    have hq : |k.d0 / (Dd : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos hd0 hDpos)]
      exact (div_le_one hDpos).2 h1
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_one, mul_one]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| *
          |k.ψ1 (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by
          apply mul_le_mul _ (hψ _) (abs_nonneg _) (by positivity)
          apply mul_le_mul _ (hη _) (abs_nonneg _) (by positivity)
          exact mul_le_mul hq (hη _) (abs_nonneg _) zero_le_one
      _ = ηm ^ 2 * ψm := by ring
  · simpa using h0
  · simpa using h0

/-- Step 4b: with the paper's comparison coefficient, `‖Psi‖ ≤ 2 ηm^2 ψm`. -/
theorem norm_Psi_le (k : Kern) (L A0 ηm ψm : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖Psi k z z' Dd a b‖ ≤ 2 * ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := by positivity
  unfold Psi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbr : ‖(if det z z' / (Dd : ℤ) = (b : ℤ) - (a : ℤ) then (1 : ℂ) else 0) -
      k.cmp (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖ ≤ 2 := by
    calc _ ≤ ‖(if det z z' / (Dd : ℤ) = (b : ℤ) - (a : ℤ) then (1 : ℂ) else 0)‖ +
          ‖k.cmp (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          apply add_le_add
          · split_ifs <;> simp
          · rw [hcmp]; exact norm_cmpM1_le _ _ _ _
      _ = 2 := by norm_num
  calc |env k z z' Dd a b| * _ ≤ (ηm ^ 2 * ψm) * 2 :=
        mul_le_mul (abs_env_le k ηm ψm hη hψ z z' Dd a b) hbr (norm_nonneg _) h0
    _ = 2 * ηm ^ 2 * ψm := by ring

/-- Step 2: `0 ≤ edgeC X ≤ v0⁻¹^K`. -/
theorem edgeC_bounds (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) :
    0 ≤ edgeC X ∧ edgeC X ≤ v0⁻¹ ^ X.K := by
  unfold edgeC
  have hJ : (1 : ℝ) ≤ (X.J : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) X.J; linarith
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin X.K)), 0 ≤ (Vb X i * ((X.J : ℝ) + 1))⁻¹ := by
    intro i _
    have : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
    positivity
  refine ⟨Finset.prod_nonneg hf, ?_⟩
  calc ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ ≤ ∏ _i : Fin X.K, v0⁻¹ := by
        apply Finset.prod_le_prod₀ hf
        intro i _
        have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
        apply inv_anti₀ hv0
        calc v0 ≤ Vb X i := hV i
          _ = Vb X i * 1 := (mul_one _).symm
          _ ≤ Vb X i * ((X.J : ℝ) + 1) := mul_le_mul_of_nonneg_left hJ hVi.le
    _ = v0⁻¹ ^ X.K := by simp

/-- Steps 2 and 4: every step weight is at most `v0⁻¹^K (2 ηm^2 ψm)`. -/
theorem norm_stepW_le (X : Data) (k : Kern) (L A0 ηm ψm v0 : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (z z' : Vec) (G G' : Finset (Site X)) :
    ‖stepW X k z z' G G'‖ ≤ v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm) := by
  unfold stepW
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨he0, he1⟩ := edgeC_bounds X v0 hv0 hV
  rw [abs_of_nonneg he0]
  exact mul_le_mul he1 (norm_Psi_le k L A0 ηm ψm hcmp hη hψ _ _ _ _ _) (norm_nonneg _)
    (pow_nonneg (inv_nonneg.2 hv0.le) _)

/-- Step 4c: a path weight is at most the `2R`-th power of a step bound. -/
theorem norm_pathW_le (X : Data) (k : Kern) (R : ℕ) (B : ℝ)
    (hB : ∀ z z' G G', ‖stepW X k z z' G G'‖ ≤ B) (p : PathV X R) :
    ‖pathW X k R p‖ ≤ B ^ (2 * R) := by
  unfold pathW
  rw [norm_prod]
  calc ∏ j : Fin (2 * R), ‖(if (j : ℕ) % 2 = 0 then
          stepW X k (p j.castSucc).1 (p j.succ).1 (p j.castSucc).2 (p j.succ).2
        else star (stepW X k (p j.succ).1 (p j.castSucc).1 (p j.succ).2 (p j.castSucc).2))‖
      ≤ ∏ _j : Fin (2 * R), B := by
        apply Finset.prod_le_prod₀
        · intro j _; exact norm_nonneg _
        · intro j _
          split_ifs
          · exact hB _ _ _ _
          · rw [norm_star]; exact hB _ _ _ _
    _ = B ^ (2 * R) := by simp

/-- Step 1: `C(setup X)^2 ≤ (v0⁻¹^(J+1) (J+1)!)^K`. -/
theorem C_sq_le (X : Data) (v0 : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) :
    C (setup X) ^ 2 ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K := by
  unfold C
  show (∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ))) ^ 2 ≤ _
  rw [← Finset.prod_pow]
  have hfac : (0 : ℝ) < ((X.J + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc ∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) ^ 2
      = ∏ i : Fin X.K, ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) := by
        apply Finset.prod_congr rfl
        intro i _
        have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
        rw [Real.sq_sqrt]
        positivity
    _ ≤ ∏ _i : Fin X.K, (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
          positivity
        · intro i _
          have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
          apply mul_le_mul_of_nonneg_right _ hfac.le
          rw [← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.2 hVi.le) (inv_anti₀ hv0 (hV i)) _
    _ = _ := by simp

/-- Step 5a: the box `boxT T` has at most `(2T+1)^2` points for `T ≥ 0`. -/
theorem card_boxT_le (T : ℝ) (hT : 0 ≤ T) : ((boxT T).card : ℝ) ≤ (2 * T + 1) ^ 2 := by
  unfold boxT
  rw [Finset.card_product, Int.card_Icc]
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.2 hT
  have hfl : ((⌊T⌋ : ℤ) : ℝ) ≤ T := Int.floor_le T
  have hfr : (0 : ℝ) ≤ ((⌊T⌋ : ℤ) : ℝ) := by exact_mod_cast hf
  have key : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℝ) = 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 := by
    have h3 : (0 : ℤ) ≤ ⌊T⌋ + 1 - -⌊T⌋ := by omega
    have h4 : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) = ⌊T⌋ + 1 - -⌊T⌋ := Int.toNat_of_nonneg h3
    have h5 : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℝ) =
        ((((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
    rw [h5, h4]
    push_cast
    ring
  rw [Nat.cast_mul, key, ← sq]
  have h1 : 0 ≤ 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 := by linarith
  have h2 : 2 * ((⌊T⌋ : ℤ) : ℝ) + 1 ≤ 2 * T + 1 := by linarith
  exact pow_le_pow_left₀ h1 h2 2

/-- Step 5b: a finite set of lists has at most `(K Pmax)^(K(J+1))` elements. -/
theorem card_lists_le (X : Data) (Pmax : ℝ) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax)
    (S : Finset (Finset (Site X))) (hS : ∀ G ∈ S, IsG (setup X) G) :
    (S.card : ℝ) ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
  classical
  -- every list has exactly `K (J+1)` sites
  have hcard : ∀ G ∈ S, G.card = X.K * (X.J + 1) := by
    intro G hG
    have hGi := hS G hG
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1)
      (t := (Finset.univ : Finset (Fin X.K))) (fun q _ => Finset.mem_univ _)]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
        (G.filter (fun q : Site X => q.1 = i)).card = X.J + 1 := fun i _ => hGi i
    rw [Finset.sum_congr rfl h]
    simp
  have hsub : S ⊆ Finset.powersetCard (X.K * (X.J + 1)) (Finset.univ : Finset (Site X)) := by
    intro G hG
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard G hG⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ] at h1
  have h2 := Nat.choose_le_pow (Fintype.card (Site X)) (X.K * (X.J + 1))
  -- each band has at most `Pmax` primes
  have hPi : ∀ i, ((P X i).card : ℝ) ≤ Pmax := by
    intro i
    have hsubP : P X i ⊆ Finset.Icc 1 ⌊Pmax⌋₊ := by
      intro q hq
      rw [P, Finset.mem_filter] at hq
      rw [Finset.mem_Icc]
      exact ⟨hq.2.one_lt.le, Nat.le_floor (hband i q hq.1)⟩
    calc ((P X i).card : ℝ) ≤ ((Finset.Icc 1 ⌊Pmax⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubP
      _ = (⌊Pmax⌋₊ : ℝ) := by simp
      _ ≤ Pmax := Nat.floor_le (by linarith)
  have h3 : (Fintype.card (Site X) : ℝ) ≤ (X.K : ℝ) * Pmax := by
    rw [Fintype.card_sigma]
    push_cast
    calc ∑ i : Fin X.K, (Fintype.card {p // p ∈ P X i} : ℝ) ≤ ∑ _i : Fin X.K, Pmax := by
          apply Finset.sum_le_sum
          intro i _
          rw [Fintype.card_coe]
          exact hPi i
      _ = (X.K : ℝ) * Pmax := by simp
  calc (S.card : ℝ) ≤ ((Fintype.card (Site X) ^ (X.K * (X.J + 1)) : ℕ) : ℝ) := by
        exact_mod_cast le_trans h1 h2
    _ = (Fintype.card (Site X) : ℝ) ^ (X.K * (X.J + 1)) := by push_cast; rfl
    _ ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _

/-- Step 5c: the admissible vertices. -/
theorem card_nodeSet_le (X : Data) (ν : ℤ) (T Pmax : ℝ) (hT : 0 ≤ T) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) :
    ((nodeSet X ν T).card : ℝ) ≤ (2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
  classical
  let S0 : Finset (Finset (Site X)) := Finset.univ.filter (fun G => IsG (setup X) G)
  have hsub : nodeSet X ν T ⊆ (boxT T) ×ˢ S0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 h1).1,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h2).2⟩⟩
  have hc : (nodeSet X ν T).card ≤ (boxT T).card * S0.card := by
    calc (nodeSet X ν T).card ≤ ((boxT T) ×ˢ S0).card := Finset.card_le_card hsub
      _ = (boxT T).card * S0.card := Finset.card_product _ _
  have hS0 : (S0.card : ℝ) ≤ ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) :=
    card_lists_le X Pmax hP hband S0 (fun G hG => (Finset.mem_filter.1 hG).2)
  calc ((nodeSet X ν T).card : ℝ) ≤ ((boxT T).card : ℝ) * (S0.card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul (card_boxT_le T hT) hS0 (Nat.cast_nonneg _) (by positivity)

/-- Step 5d: closed paths are sequences of `2R+1` admissible vertices. -/
theorem card_closedPaths_le (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) :
    (closedPaths X ν T R).card ≤ (nodeSet X ν T).card ^ (2 * R + 1) := by
  classical
  have hsub : closedPaths X ν T R ⊆
      Fintype.piFinset (fun _ : Fin (2 * R + 1) => nodeSet X ν T) := by
    intro p hp
    exact (Finset.mem_filter.1 hp).1
  calc (closedPaths X ν T R).card
      ≤ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => nodeSet X ν T)).card :=
        Finset.card_le_card hsub
    _ = (nodeSet X ν T).card ^ (2 * R + 1) := by simp

/-- The frozen statement `RootDecomp479.PathMass`. -/
theorem pathMass : PathMass := by
  intro X k ν T L A0 ηm ψm v0 Pmax R hcmp hη hψ hv0 hV hP hband hT
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hB0 : 0 ≤ v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm) :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hv0.le) _) (by positivity)
  have hstep := norm_stepW_le X k L A0 ηm ψm v0 hcmp hη hψ hv0 hV
  have hpath := norm_pathW_le X k R _ hstep
  have hsum : ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤
      ((closedPaths X ν T R).card : ℝ) * (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R) := by
    calc _ ≤ ∑ _p ∈ closedPaths X ν T R, (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R) :=
          Finset.sum_le_sum (fun p _ => hpath p)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN0 : 0 ≤ (2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1)) := by
    have : (0 : ℝ) ≤ (X.K : ℝ) * Pmax := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    positivity
  have hcount : ((closedPaths X ν T R).card : ℝ) ≤
      ((2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1))) ^ (2 * R + 1) := by
    calc ((closedPaths X ν T R).card : ℝ) ≤ ((nodeSet X ν T).card : ℝ) ^ (2 * R + 1) := by
          exact_mod_cast card_closedPaths_le X ν T R
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_nodeSet_le X ν T Pmax hT hP hband) _
  have hC := C_sq_le X v0 hv0 hV
  have hC0 : 0 ≤ C (setup X) ^ 2 := sq_nonneg _
  have hCb0 : 0 ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K :=
    pow_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.2 hv0.le) _) (Nat.cast_nonneg _)) _
  calc C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖
      ≤ C (setup X) ^ 2 *
          (((closedPaths X ν T R).card : ℝ) * (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)) :=
        mul_le_mul_of_nonneg_left hsum hC0
    _ ≤ (v0⁻¹ ^ (X.J + 1) * ((X.J + 1).factorial : ℝ)) ^ X.K *
          (((2 * T + 1) ^ 2 * ((X.K : ℝ) * Pmax) ^ (X.K * (X.J + 1))) ^ (2 * R + 1) *
            (v0⁻¹ ^ X.K * (2 * ηm ^ 2 * ψm)) ^ (2 * R)) := by
        apply mul_le_mul hC _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)) hCb0
        exact mul_le_mul_of_nonneg_right hcount (pow_nonneg hB0 _)
    _ = massExpl X.K X.J R v0 Pmax T ηm ψm := by
        unfold massExpl
        ring

end PathMassProof513
end


-- 原模块 RootHypFacts479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen HypFacts; source/hypothesis/edge map and proof price: REPORT479.md. -/
def HypFacts : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 0 < Cflat → 0 < cθ →
    ∃ v0 L0 : ℝ, 0 < v0 ∧ ∀ L : ℝ, L0 ≤ L → ∀ (X : Data) (hX : X.K = K0) (k : Kern),
      RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
      (∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Real.exp (L ^ θ) ∧ ¬ (q : ℤ) ∣ ν) ∧
      (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) ∧
      (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ k.Y ∧ k.Y ≤ Real.exp (cθ * L ^ θ) ∧ (X.J : ℝ) ≤ L ^ κ ∧
      ((∃ G : Finset (Site X), IsG (setup X) G ∧
          ∃ Dd : ℕ, IsOmission X G Dd ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0) →
        1 / 2 < k.d0 ∧ k.d0 ≤ Real.exp (L ^ θ) ^ (K0 * X.J))

end RootDecomp479
end


-- 原模块 HF516Main
section
/-!
unit: proof of the frozen `RootDecomp479.HypFacts` (node n75).

Constants: `v0 = 1/32`, `L0 = exp ((16 + log (|ν| + 1)) / Cflat)`.
* band lower bound: the Chebyshev chain of Mertens (V1, copied in HF516Cheb/Interval/Chain);
 under `BHyp` the Finset `P X i` is exactly the band Finset of `Band.Vsum c (X.w i)`.
* primes `q ∈ X.band i` satisfy `exp (w_i) < q ≤ exp (c w_i) ≤ exp (L^θ)`, and `exp w_i ≥ |ν| + 1`.
* disjointness: `c w_i ≤ w_j` for `i < j` by the spacing `8 c w_i ≤ w_{i+1}` and `w ≥ 0`.
* omission: `|G \ im o| = K (J+1) - K = K J`, each value is a prime `≤ exp (L^θ)`.
-/

namespace HF516

open Reg Count Dirty Engine EngineRoot RootDecomp479 V1Proto

/-- The binding band Finset is the set of primes in `(⌊e^w⌋₊, ⌊e^{cw}⌋₊]` (any real `c`, `w`). -/
lemma band_eq' (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto

lemma exp16' : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith

/-- The band bound (Mertens V1, explicit form): for `c ≥ 2`, `w ≥ 16`,
`1/32 ≤ ∑_{e^w < p ≤ e^{cw}, p prime} 1/p`. -/
theorem band_bound (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p := by
  rw [band_eq' c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16'.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith

/-- Spacing to ordering: with `w ≥ 0`, `c ≥ 2` and `8 c w_i ≤ w_{i+1}`, one has `c w_i ≤ w_j`
for all `i < j`. -/
lemma spacing_lt (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 2 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (hsp : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) :
    ∀ n : ℕ, ∀ i j : Fin K, (j : ℕ) = (i : ℕ) + 1 + n → c * w i ≤ w j := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    have h1 := hsp i j (by omega)
    have h2 := hw i
    nlinarith
  | succ n ih =>
    intro i j hij
    have hj : (j : ℕ) - 1 < K := by omega
    set j' : Fin K := ⟨(j : ℕ) - 1, hj⟩ with hj'
    have h1 := ih i j' (by simp [hj']; omega)
    have h2 := hsp j' j (by simp [hj']; omega)
    have h3 := hw j'
    nlinarith

theorem hypFacts : RootDecomp479.HypFacts := by
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hν hc hκ hθ hCflat hcθ
  set H0 : ℝ := 16 + Real.log (|(ν : ℝ)| + 1) with hH0
  have hlogν : 0 ≤ Real.log (|(ν : ℝ)| + 1) :=
    Real.log_nonneg (by linarith [abs_nonneg (ν : ℝ)])
  refine ⟨1 / 32, Real.exp (H0 / Cflat), by norm_num, ?_⟩
  intro L hL X hX k hRH
  obtain ⟨⟨hband, hspace, hstart, hJ, hY1, _hfirst⟩, hcw, hlogY, _hcmp, _heta, _hetas, _hpsi⟩ :=
    hRH
  -- L is large: Cflat * log L ≥ H0
  have hL0 : 0 < Real.exp (H0 / Cflat) := Real.exp_pos _
  have hLpos : 0 < L := lt_of_lt_of_le hL0 hL
  have hlogL : H0 / Cflat ≤ Real.log L := by
    have := Real.log_le_log hL0 hL
    rwa [Real.log_exp] at this
  have hCL : H0 ≤ Cflat * Real.log L := by
    rw [div_le_iff₀ hCflat] at hlogL
    linarith
  have hw : ∀ i : Fin X.K, H0 ≤ X.w i := fun i => hCL.trans (hstart i)
  have hw16 : ∀ i : Fin X.K, 16 ≤ X.w i := fun i => by linarith [hw i]
  have hw0 : ∀ i : Fin X.K, 0 ≤ X.w i := fun i => by linarith [hw16 i]
  have hexpw : ∀ i : Fin X.K, |(ν : ℝ)| + 1 ≤ Real.exp (X.w i) := by
    intro i
    have h1 : Real.log (|(ν : ℝ)| + 1) ≤ X.w i := by linarith [hw i]
    calc |(ν : ℝ)| + 1 = Real.exp (Real.log (|(ν : ℝ)| + 1)) :=
          (Real.exp_log (by linarith [abs_nonneg (ν : ℝ)])).symm
      _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr h1
  -- band membership
  have hmem : ∀ i : Fin X.K, ∀ q ∈ X.band i,
      q.Prime ∧ Real.exp (X.w i) < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i q hq
    rw [hband i] at hq
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    exact ⟨hq2, hq3, (Nat.le_floor_iff (Real.exp_pos _).le).mp hq1⟩
  have hA : ∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Real.exp (L ^ θ) ∧ ¬ (q : ℤ) ∣ ν := by
    intro i q hq
    obtain ⟨hp, hlo, hhi⟩ := hmem i q hq
    refine ⟨hp, hhi.trans (Real.exp_le_exp.mpr (hcw i)), ?_⟩
    intro hdvd
    have h1 : q ∣ ν.natAbs := Int.natCast_dvd.mp hdvd
    have h2 : q ≤ ν.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hν) h1
    have h3 : (q : ℝ) ≤ (ν.natAbs : ℝ) := by exact_mod_cast h2
    have h4 : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h5 := hexpw i
    linarith
  -- disjointness
  have hord : ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    exact spacing_lt X.K X.w c hc hw0 hspace ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
  have hB : ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    obtain ⟨_, hloi, hhii⟩ := hmem i q hqi
    obtain ⟨_, hloj, hhij⟩ := hmem j q hqj
    rcases lt_or_gt_of_ne hij with h | h
    · have := Real.exp_le_exp.mpr (hord i j h)
      linarith
    · have := Real.exp_le_exp.mpr (hord j i h)
      linarith
  -- Vb
  have hC : ∀ i, (1 : ℝ) / 32 ≤ Vb X i := by
    intro i
    have hP : P X i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
      unfold P
      rw [hband i, Finset.filter_filter]
      apply Finset.filter_congr
      intro p _
      tauto
    unfold Vb
    rw [hP]
    exact band_bound c hc (X.w i) (hw16 i)
  -- Y and J
  have hYpos : 0 < k.Y := lt_of_lt_of_le one_pos hY1
  have hYle : k.Y ≤ Real.exp (cθ * L ^ θ) := (Real.log_le_iff_le_exp hYpos).mp hlogY
  refine ⟨hA, hB, hC, hY1, hYle, hJ, ?_⟩
  -- active omission window
  rintro ⟨G, hG, Dd, hOm, hlo, hhi⟩
  obtain ⟨o, ho, hDd⟩ := hOm
  classical
  -- cardinality of G
  have hGcard : G.card = X.K * (X.J + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
        (G.filter (fun q : Site X => q.1 = i)).card = X.J + 1 := fun i _ => hG i
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hoinj : Function.Injective o := by
    intro i j hij
    have h1 := (ho i).2
    have h2 := (ho j).2
    rw [← h1, ← h2, hij]
  have himcard : (Finset.univ.image o).card = X.K := by
    rw [Finset.card_image_of_injective _ hoinj, Finset.card_univ, Fintype.card_fin]
  have himsub : Finset.univ.image o ⊆ G := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (ho i).1
  have hcard : (G \ Finset.univ.image o).card = X.K * X.J := by
    rw [Finset.card_sdiff_of_subset himsub, hGcard, himcard, Nat.mul_succ, Nat.add_sub_cancel]
  -- each remaining value is a prime at most exp (L^θ)
  have hval : ∀ q : Site X, 1 ≤ (val q : ℝ) ∧ (val q : ℝ) ≤ Real.exp (L ^ θ) := by
    intro q
    have hq : q.2.1 ∈ P X q.1 := q.2.2
    unfold P at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqb, hqp⟩ := hq
    refine ⟨?_, (hA q.1 q.2.1 hqb).2.1⟩
    exact_mod_cast hqp.one_lt.le
  have hDdreal : (Dd : ℝ) = ∏ q ∈ G \ Finset.univ.image o, (val q : ℝ) := by
    rw [hDd, Nat.cast_prod]
  have hDd1 : (1 : ℝ) ≤ Dd := by
    rw [hDdreal]
    exact Finset.one_le_prod₀ (fun q _ => (hval q).1)
  have hDdle : (Dd : ℝ) ≤ Real.exp (L ^ θ) ^ (K0 * X.J) := by
    rw [hDdreal]
    calc ∏ q ∈ G \ Finset.univ.image o, (val q : ℝ)
        ≤ ∏ _q ∈ G \ Finset.univ.image o, Real.exp (L ^ θ) := by
          gcongr with q hq
          exact (hval q).2
      _ = Real.exp (L ^ θ) ^ (K0 * X.J) := by
          rw [Finset.prod_const, hcard, hX]
  constructor
  · linarith
  · exact hlo.trans hDdle

end HF516
end


-- 原模块 RootParam479
section
namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen Param; source/hypothesis/edge map and proof price: REPORT479.md. -/
def Param : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (κ θ cθ ηm ψm Cpos C0 v0 : ℝ),
    1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < cθ → 0 ≤ ηm → 0 ≤ ψm → 0 ≤ Cpos → 0 ≤ C0 →
    0 < v0 →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (Y d0 A B : ℝ),
      (J : ℝ) ≤ L ^ κ → 1 ≤ R → (R : ℝ) ≤ L ^ (θ + 2 * κ) + 1 →
      1 ≤ Y → Y ≤ Real.exp (cθ * L ^ θ) → 1 / 2 < d0 → d0 ≤ Real.exp (L ^ θ) ^ (K0 * J) →
      Real.exp (L / 6) ≤ A → Real.exp (L / 6) ≤ B →
      massExpl K0 J R v0 (Real.exp (L ^ θ)) (Cpos * R * d0 * Y) ηm ψm *
          slabErr C0 A B (Real.exp (L ^ θ) ^ ((2 * R + 1) * K0 * (J + 1))) (Cpos * R * d0 * Y)
            ⌈Real.exp (L / 3600)⌉₊
            (nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp (L ^ θ)⌉₊ ^ (K0 * J + 2 * K0))) ν ≤
        Real.exp (-(L / 4000))

end RootDecomp479
end


-- 原模块 P516Env
section
/-!
unit: envelope lemmas for the frozen `RootDecomp479.Param` (node n76).
`mass_le`: `massExpl` is at most `exp` of an exact exponent built from free bounds on its bases.
`slab_le`: `slabErr` is at most its first summand's bound plus `z` times a polynomial in
`|ν|`, a bound `Tb` on `Z2` and a bound `nb` on `NB`, given `1/M ≤ z`, `1/(AB) ≤ z`, `z ≤ 1`.
-/

namespace P516

open RootDecomp479

lemma pow_le_exp {x c : ℝ} (n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp c) :
    x ^ n ≤ Real.exp (n * c) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx0 hx n

lemma le_exp_log_add_one {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.log (x + 1)) := by
  rw [Real.exp_log (show (0 : ℝ) < x + 1 by linarith)]
  linarith

theorem mass_le (K0 J R : ℕ) (v0 P T ηm ψm lam h e1 t2 kp : ℝ)
    (hv0 : 0 < v0) (hηm : 0 ≤ ηm) (hψm : 0 ≤ ψm) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hlam : v0⁻¹ ≤ Real.exp lam) (hh : 2 * ηm ^ 2 * ψm ≤ Real.exp h)
    (he1 : (J : ℝ) + 1 ≤ Real.exp e1)
    (ht2 : 2 * T + 1 ≤ Real.exp t2)
    (hkp : (K0 : ℝ) * P ≤ Real.exp kp) :
    massExpl K0 J R v0 P T ηm ψm ≤
      Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1)) +
        (2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp) +
        (2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have hq0 : 0 ≤ 2 * ηm ^ 2 * ψm := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm
  -- factor 1
  have f1a : v0⁻¹ ^ (J + 1) ≤ Real.exp (((J : ℝ) + 1) * lam) := by
    have := pow_le_exp (J + 1) hvi hlam
    push_cast at this
    exact this
  have f1b : (((J + 1).factorial : ℕ) : ℝ) ≤ Real.exp (((J : ℝ) + 1) * e1) := by
    have h1 : (((J + 1).factorial : ℕ) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow (J + 1)
    have h2 : (((J + 1) ^ (J + 1) : ℕ) : ℝ) = ((J : ℝ) + 1) ^ (J + 1) := by norm_cast
    have h3 := pow_le_exp (J + 1) (by positivity : (0 : ℝ) ≤ (J : ℝ) + 1) he1
    push_cast at h3
    calc (((J + 1).factorial : ℕ) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := h1
      _ = ((J : ℝ) + 1) ^ (J + 1) := h2
      _ ≤ Real.exp (((J : ℝ) + 1) * e1) := h3
  have f1 : (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K0 ≤
      Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1))) := by
    have hb : v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ) ≤
        Real.exp (((J : ℝ) + 1) * (lam + e1)) := by
      calc v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)
          ≤ Real.exp (((J : ℝ) + 1) * lam) * Real.exp (((J : ℝ) + 1) * e1) :=
            mul_le_mul f1a f1b (by positivity) (Real.exp_pos _).le
        _ = Real.exp (((J : ℝ) + 1) * (lam + e1)) := by rw [← Real.exp_add]; ring_nf
    exact pow_le_exp K0 (mul_nonneg (pow_nonneg hvi _) (Nat.cast_nonneg _)) hb
  -- factor 2
  have f2 : ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) ≤
      Real.exp ((2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp)) := by
    have g1 : (2 * T + 1) ^ 2 ≤ Real.exp (2 * t2) := by
      have := pow_le_exp 2 (by linarith : (0 : ℝ) ≤ 2 * T + 1) ht2
      push_cast at this
      exact this
    have g2 : ((K0 : ℝ) * P) ^ (K0 * (J + 1)) ≤ Real.exp (((K0 : ℝ) * ((J : ℝ) + 1)) * kp) := by
      have := pow_le_exp (K0 * (J + 1)) (mul_nonneg (Nat.cast_nonneg _) hP) hkp
      push_cast at this
      exact this
    have hb : (2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1)) ≤
        Real.exp (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp) := by
      rw [Real.exp_add]
      exact mul_le_mul g1 g2 (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _) (Real.exp_pos _).le
    have := pow_le_exp (2 * R + 1)
      (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)) hb
    push_cast at this
    exact this
  -- factor 3
  have f3 : (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R) ≤
      Real.exp ((2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
    have g1 : v0⁻¹ ^ K0 ≤ Real.exp ((K0 : ℝ) * lam) := pow_le_exp K0 hvi hlam
    have hb : v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm) ≤ Real.exp ((K0 : ℝ) * lam + h) := by
      rw [Real.exp_add]
      exact mul_le_mul g1 hh hq0 (Real.exp_pos _).le
    have := pow_le_exp (2 * R) (mul_nonneg (pow_nonneg hvi _) hq0) hb
    push_cast at this
    exact this
  unfold massExpl
  rw [Real.exp_add, Real.exp_add]
  have hf2 : 0 ≤ ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) :=
    pow_nonneg (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)) _
  have hf3 : 0 ≤ (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R) :=
    pow_nonneg (mul_nonneg (pow_nonneg hvi _) hq0) _
  calc (v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ)) ^ K0 *
        ((2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1))) ^ (2 * R + 1) *
        (v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm)) ^ (2 * R)
      ≤ Real.exp ((K0 : ℝ) * (((J : ℝ) + 1) * (lam + e1))) *
          Real.exp ((2 * (R : ℝ) + 1) * (2 * t2 + ((K0 : ℝ) * ((J : ℝ) + 1)) * kp)) *
          Real.exp ((2 * (R : ℝ)) * ((K0 : ℝ) * lam + h)) := by
        apply mul_le_mul (mul_le_mul f1 f2 hf2 (Real.exp_pos _).le) f3 hf3 (by positivity)

theorem slab_le (C0 A B Smax Z2 : ℝ) (M NB : ℕ) (ν : ℤ) (z s1 Tb nb : ℝ)
    (hZ2 : 0 ≤ Z2) (hZT : Z2 ≤ Tb) (hAB : 0 < A * B)
    (hM : 0 < (M : ℝ)) (hMz : ((M : ℝ))⁻¹ ≤ z) (hABz : (A * B)⁻¹ ≤ z) (hz1 : z ≤ 1)
    (hs1 : 2 * M * C0 * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤ s1)
    (hnb : (NB : ℝ) ≤ nb) :
    slabErr C0 A B Smax Z2 M NB ν ≤
      s1 + z * (48064 * |(ν : ℝ)| * Tb + 34603008 * |(ν : ℝ)| ^ 2 * Tb ^ 2 + 15 * nb) := by
  unfold slabErr
  set n := |(ν : ℝ)| with hn
  have hn0 : 0 ≤ n := abs_nonneg _
  have hu0 : 0 ≤ ((M : ℝ))⁻¹ := inv_nonneg.mpr hM.le
  have hw0 : 0 ≤ (A * B)⁻¹ := inv_nonneg.mpr hAB.le
  have hz0 : 0 ≤ z := le_trans hu0 hMz
  have hTb : 0 ≤ Tb := le_trans hZ2 hZT
  have hx : n * Z2 ≤ n * Tb := mul_le_mul_of_nonneg_left hZT hn0
  have hx0 : 0 ≤ n * Z2 := mul_nonneg hn0 hZ2
  have k1 : 4096 * n * Z2 / M ≤ 4096 * (n * Tb) * z := by
    rw [div_eq_mul_inv]
    have := mul_le_mul hx hMz hu0 (mul_nonneg hn0 hTb)
    nlinarith
  have k1' : 0 ≤ 4096 * n * Z2 / M := by positivity
  have k2 : 512 * n * Z2 / M + 16 * n * Z2 / (A * B) ≤ 528 * (n * Tb) * z := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have a1 := mul_le_mul hx hMz hu0 (mul_nonneg hn0 hTb)
    have a2 := mul_le_mul hx hABz hw0 (mul_nonneg hn0 hTb)
    nlinarith
  have k2' : 0 ≤ 512 * n * Z2 / M + 16 * n * Z2 / (A * B) := by positivity
  have k3 : 15 * (NB : ℝ) / M ≤ 15 * nb * z := by
    rw [div_eq_mul_inv]
    have hnb0 : 0 ≤ nb := le_trans (Nat.cast_nonneg _) hnb
    have := mul_le_mul hnb hMz hu0 hnb0
    nlinarith
  have k4 : 16 * (4096 * n * Z2 / M) * (512 * n * Z2 / M + 16 * n * Z2 / (A * B)) ≤
      34603008 * n ^ 2 * Tb ^ 2 * z := by
    have p1 := mul_le_mul k1 k2 k2' (by positivity)
    have hz2 : z * z ≤ z := by nlinarith
    have hq : 0 ≤ n ^ 2 * Tb ^ 2 := by positivity
    have : 4096 * (n * Tb) * z * (528 * (n * Tb) * z) = 2162688 * (n ^ 2 * Tb ^ 2) * (z * z) := by
      ring
    have p2 : 2162688 * (n ^ 2 * Tb ^ 2) * (z * z) ≤ 2162688 * (n ^ 2 * Tb ^ 2) * z :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    nlinarith
  nlinarith [k1, k2, k3, k4, hs1]

end P516
end


-- 原模块 P523Lem
section
/-!
unit: the steps of the proof of the frozen `RootDecomp479.Param` (node n76), each as a
lemma over opaque reals with only the hypotheses it uses (the one-theorem draft P516Main of
checkpoint n151 ran out of heartbeats in `nlinarith` over a ~50-hypothesis context).
Notation of the assembly: `a = L^κ`, `b = L^θ`, `r = L^(θ+2κ)`, `ℓ = log L`,
`g = a b (1+ℓ)`, `Q = r (a b) (1+ℓ)`.
-/

namespace P523

open RootDecomp479 P516

lemma powfacts {L κ θ : ℝ} (hL1 : 1 ≤ L) (hκ : 0 < κ) (hθ : 0 < θ) (hp : 2 * θ + 3 * κ < 1) :
    1 ≤ L ^ κ ∧ 1 ≤ L ^ θ ∧ 1 ≤ L ^ (θ + 2 * κ) ∧
    L ^ (2 * θ + 3 * κ) = L ^ (θ + 2 * κ) * (L ^ κ * L ^ θ) ∧
    L ^ κ ≤ L ∧ L ^ (θ + 2 * κ) ≤ L := by
  have hLpos : 0 < L := by linarith
  refine ⟨Real.one_le_rpow hL1 hκ.le, Real.one_le_rpow hL1 hθ.le,
    Real.one_le_rpow hL1 (by linarith), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1
    ring
  · have := Real.rpow_le_rpow_of_exponent_le hL1 (show κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  · have := Real.rpow_le_rpow_of_exponent_le hL1 (show θ + 2 * κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this

lemma qfacts {a b r ℓ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r) (hℓ : 0 ≤ ℓ) :
    1 ≤ a * b * (1 + ℓ) ∧ a * b * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) ∧
    ℓ ≤ a * b * (1 + ℓ) ∧ a * b ≤ a * b * (1 + ℓ) ∧ 1 ≤ r * (a * b) * (1 + ℓ) ∧
    a * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) ∧ r ≤ r * (a * b) * (1 + ℓ) ∧
    r * a * b ≤ r * (a * b) * (1 + ℓ) := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have h1ℓ : 1 ≤ 1 + ℓ := by linarith
  have hg : a * b ≤ a * b * (1 + ℓ) := le_mul_of_one_le_right (by linarith) h1ℓ
  have hg1 : 1 ≤ a * b * (1 + ℓ) := le_trans hab hg
  have hgQ : a * b * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r]
    exact le_mul_of_one_le_left (by linarith) hr
  have hℓg : ℓ ≤ a * b * (1 + ℓ) := by
    have : 1 + ℓ ≤ a * b * (1 + ℓ) := le_mul_of_one_le_left (by linarith) hab
    linarith
  have haQ : a * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) := by
    have h1 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
    have h2 : a * (1 + ℓ) ≤ a * b * (1 + ℓ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hrQ : r ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r]
    exact le_mul_of_one_le_right (by linarith) hg1
  have hrab : r * a * b ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r a b]
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) h1ℓ
  exact ⟨hg1, hgQ, hℓg, hg, le_trans hg1 hgQ, haQ, hrQ, hrab⟩

lemma d0_bound (K0 J : ℕ) {d0 a b : ℝ} (hb : 0 ≤ b) (hJ : (J : ℝ) ≤ a)
    (hd0 : d0 ≤ Real.exp b ^ (K0 * J)) : d0 ≤ Real.exp ((K0 : ℝ) * a * b) := by
  rw [← Real.exp_nat_mul] at hd0
  push_cast at hd0
  refine hd0.trans (Real.exp_le_exp.mpr ?_)
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h1 : (K0 : ℝ) * (J : ℝ) ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left hJ hK
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  linarith

lemma T_bound {Cpos R d0 Y K cθ a b r ℓ g μ cT : ℝ}
    (hCpos : 0 ≤ Cpos) (hRr : R ≤ 2 * r) (hd0 : 0 < d0) (hY : 0 < Y)
    (hK : 0 ≤ K) (hcθ : 0 ≤ cθ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr1 : 1 ≤ r)
    (hd0a : d0 ≤ Real.exp (K * a * b)) (hYb : Y ≤ Real.exp (cθ * b))
    (hrL : r ≤ Real.exp ℓ) (habg : a * b ≤ g) (hg1 : 1 ≤ g) (hℓg : ℓ ≤ g)
    (hμ : μ = Real.log (4 * Cpos + 1)) (hcT : cT = μ + 1 + K + cθ) :
    2 * (Cpos * R * d0 * Y) + 1 ≤ Real.exp (cT * g) := by
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have he1 : 1 ≤ Real.exp ((K + cθ) * (a * b)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  have h1 : d0 * Y ≤ Real.exp ((K + cθ) * (a * b)) := by
    rw [show (K + cθ) * (a * b) = K * a * b + cθ * (a * b) by ring, Real.exp_add]
    have hb_ab : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
    have h2 : Real.exp (cθ * b) ≤ Real.exp (cθ * (a * b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb_ab hcθ)
    exact mul_le_mul hd0a (hYb.trans h2) hY.le (Real.exp_pos _).le
  have hT : Cpos * R * d0 * Y ≤ Cpos * (2 * r) * Real.exp ((K + cθ) * (a * b)) := by
    have h2 : Cpos * R ≤ Cpos * (2 * r) := mul_le_mul_of_nonneg_left hRr hCpos
    calc Cpos * R * d0 * Y = Cpos * R * (d0 * Y) := by ring
      _ ≤ Cpos * (2 * r) * Real.exp ((K + cθ) * (a * b)) :=
          mul_le_mul h2 h1 (mul_nonneg hd0.le hY.le) (mul_nonneg hCpos (by linarith))
  have hre : 1 ≤ r * Real.exp ((K + cθ) * (a * b)) := one_le_mul_of_one_le_of_one_le hr1 he1
  have h3 : 2 * (Cpos * R * d0 * Y) + 1 ≤
      (4 * Cpos + 1) * r * Real.exp ((K + cθ) * (a * b)) := by
    linarith
  have h4 : (4 * Cpos + 1) * r * Real.exp ((K + cθ) * (a * b)) ≤
      Real.exp (μ + ℓ + (K + cθ) * (a * b)) := by
    rw [Real.exp_add, Real.exp_add, hμ, Real.exp_log (show (0 : ℝ) < 4 * Cpos + 1 by linarith)]
    have h5 : (4 * Cpos + 1) * r ≤ (4 * Cpos + 1) * Real.exp ℓ :=
      mul_le_mul_of_nonneg_left hrL (by linarith)
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have h6 : μ + ℓ + (K + cθ) * (a * b) ≤ cT * g := by
    have hμ0 : 0 ≤ μ := by rw [hμ]; exact Real.log_nonneg (by linarith)
    have i1 : μ ≤ μ * g := le_mul_of_one_le_right hμ0 hg1
    have i2 : (K + cθ) * (a * b) ≤ (K + cθ) * g := mul_le_mul_of_nonneg_left habg (by linarith)
    rw [hcT]
    linarith
  exact h3.trans (h4.trans (Real.exp_le_exp.mpr h6))

lemma e1_bound {J a L ℓ : ℝ} (hJ : J ≤ a) (haL : a ≤ L) (hL1 : 1 ≤ L) (hL : L = Real.exp ℓ) :
    J + 1 ≤ Real.exp (1 + ℓ) := by
  rw [Real.exp_add, ← hL]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L)
  linarith

lemma kp_bound {K b : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b) :
    K * Real.exp b ≤ Real.exp ((K + 1) * b) := by
  have h1 : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h2 : K * 1 ≤ K * b := mul_le_mul_of_nonneg_left hb hK
  calc K * Real.exp b ≤ Real.exp K * Real.exp b :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (K + b) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((K + 1) * b) := Real.exp_le_exp.mpr (by linarith)

lemma mass_exp {K J R lam h ℓ cT g a b r Q c2 cM : ℝ}
    (hK : 0 ≤ K) (hJ0 : 0 ≤ J) (hR0 : 0 ≤ R) (hlam : 0 ≤ lam) (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ)
    (hcT : 0 ≤ cT) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hJ1 : J + 1 ≤ 2 * a) (h2R1 : 2 * R + 1 ≤ 5 * r) (hRQ : 2 * R ≤ 4 * Q)
    (haQ : a * (1 + ℓ) ≤ Q) (habg : a * b ≤ g) (hrg : r * g = Q)
    (hc2 : c2 = 2 * cT + 2 * K * (K + 1))
    (hcM : cM = 2 * K * (lam + 1) + 5 * c2 + 4 * (K * lam + h)) :
    K * ((J + 1) * (lam + (1 + ℓ))) +
        (2 * R + 1) * (2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b)) +
        (2 * R) * (K * lam + h) ≤ cM * Q := by
  have ha0 : 0 ≤ a := by linarith
  have s2 : lam + (1 + ℓ) ≤ (lam + 1) * (1 + ℓ) := by linarith [mul_nonneg hlam hℓ]
  have tA : K * ((J + 1) * (lam + (1 + ℓ))) ≤ 2 * K * (lam + 1) * Q := by
    have s1 : (J + 1) * (lam + (1 + ℓ)) ≤ (2 * a) * ((lam + 1) * (1 + ℓ)) :=
      mul_le_mul hJ1 s2 (by linarith) (by linarith)
    have s3 : (2 * a) * ((lam + 1) * (1 + ℓ)) ≤ 2 * (lam + 1) * Q := by
      have := mul_le_mul_of_nonneg_left haQ (by linarith : (0 : ℝ) ≤ 2 * (lam + 1))
      linarith
    have := mul_le_mul_of_nonneg_left (s1.trans s3) hK
    linarith
  have tB : (2 * R + 1) * (2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b)) ≤ 5 * c2 * Q := by
    have u1 : (K * (J + 1)) * ((K + 1) * b) ≤ (K * (2 * a)) * ((K + 1) * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1 hK)
        (mul_nonneg (by linarith) hb)
    have u3 : (2 * K * (K + 1)) * (a * b) ≤ (2 * K * (K + 1)) * g :=
      mul_le_mul_of_nonneg_left habg (mul_nonneg (mul_nonneg (by norm_num) hK) (by linarith))
    have s2' : 2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b) ≤ c2 * g := by
      rw [hc2]
      linarith
    have s3 : 0 ≤ 2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b) :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hcT hg))
        (mul_nonneg (mul_nonneg hK (by linarith)) (mul_nonneg (by linarith) hb))
    have s4 := mul_le_mul h2R1 s2' s3 (by linarith)
    have s6 : 5 * r * (c2 * g) = 5 * c2 * Q := by rw [← hrg]; ring
    linarith
  have tC : (2 * R) * (K * lam + h) ≤ 4 * (K * lam + h) * Q := by
    have := mul_le_mul_of_nonneg_right hRQ (add_nonneg (mul_nonneg hK hlam) hh)
    linarith
  rw [hcM]
  linarith

lemma S4_bound (K0 J R : ℕ) {a b r Q : ℝ} (hb : 0 ≤ b)
    (hJ1 : (J : ℝ) + 1 ≤ 2 * a) (h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r) (hrabQ : r * a * b ≤ Q) :
    (Real.exp b ^ ((2 * R + 1) * K0 * (J + 1))) ^ 4 ≤ Real.exp (40 * (K0 : ℝ) * Q) := by
  rw [← pow_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have u1 : (2 * (R : ℝ) + 1) * (K0 : ℝ) * ((J : ℝ) + 1) ≤ 5 * r * (K0 : ℝ) * (2 * a) := by
    have v1 : (2 * (R : ℝ) + 1) * (K0 : ℝ) ≤ 5 * r * (K0 : ℝ) :=
      mul_le_mul_of_nonneg_right h2R1 hK
    exact mul_le_mul v1 hJ1 (by linarith) (mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * r) hK)
  have u3 := mul_le_mul_of_nonneg_right u1 hb
  have u4 := mul_le_mul_of_nonneg_left hrabQ hK
  linarith

lemma M_facts (L : ℝ) (hL : 0 ≤ L) :
    Real.exp (L / 3600) ≤ (⌈Real.exp (L / 3600)⌉₊ : ℝ) ∧
    (⌈Real.exp (L / 3600)⌉₊ : ℝ) ≤ 2 * Real.exp (L / 3600) ∧
    0 < (⌈Real.exp (L / 3600)⌉₊ : ℝ) ∧
    ((⌈Real.exp (L / 3600)⌉₊ : ℕ) : ℝ)⁻¹ ≤ Real.exp (-(L / 3600)) := by
  have hM1 : Real.exp (L / 3600) ≤ (⌈Real.exp (L / 3600)⌉₊ : ℝ) := Nat.le_ceil _
  have hM3 : (⌈Real.exp (L / 3600)⌉₊ : ℝ) < Real.exp (L / 3600) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos (L / 3600)).le
  have h1 : (1 : ℝ) ≤ Real.exp (L / 3600) := Real.one_le_exp (div_nonneg hL (by norm_num))
  refine ⟨hM1, by linarith, lt_of_lt_of_le (Real.exp_pos _) hM1, ?_⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hM1

lemma AB_facts {A B L : ℝ} (hL : 0 ≤ L) (hA : Real.exp (L / 6) ≤ A) (hB : Real.exp (L / 6) ≤ B) :
    0 < A * B ∧ (A * B)⁻¹ ≤ Real.exp (-(L / 3600)) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hB
  refine ⟨mul_pos hApos hBpos, ?_⟩
  rw [Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc Real.exp (L / 3600) ≤ Real.exp (L / 6) * Real.exp (L / 6) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ A * B := mul_le_mul hA hB (Real.exp_pos _).le hApos.le

lemma z_le_one (L : ℝ) (hL : 0 ≤ L) : Real.exp (-(L / 3600)) ≤ 1 := by
  have := Real.exp_le_exp.mpr (show -(L / 3600) ≤ 0 by linarith)
  rwa [Real.exp_zero] at this

lemma first_bound {C0 A B L Q K S : ℝ} (M : ℕ) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hA : Real.exp (L / 6) ≤ A) (hB : Real.exp (L / 6) ≤ B)
    (hM2 : (M : ℝ) ≤ 2 * Real.exp (L / 3600)) (hS0 : 0 ≤ S)
    (hS4 : S ^ 4 ≤ Real.exp (40 * K * Q)) :
    2 * (M : ℝ) * C0 * S ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤
      4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hB
  have hm : 0 < min A B := lt_min hApos hBpos
  have hmin : (min A B) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(L / 600)) := by
    rw [Real.rpow_def_of_pos hm]
    apply Real.exp_le_exp.mpr
    have h1 : Real.exp (L / 6) ≤ min A B := le_min hA hB
    have h2 : L / 6 ≤ Real.log (min A B) := by
      rw [← Real.log_exp (L / 6)]
      exact Real.log_le_log (Real.exp_pos _) h1
    linarith
  have hS40 : 0 ≤ S ^ 4 := by positivity
  have hm0 : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hm.le _
  have hE0 : 0 ≤ Real.exp (L / 3600) := (Real.exp_pos _).le
  have k1 : 2 * (M : ℝ) * C0 ≤ 2 * (2 * Real.exp (L / 3600)) * C0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num)) hC0
  have k0 : 0 ≤ 2 * (2 * Real.exp (L / 3600)) * C0 :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hE0)) hC0
  have k2 : 2 * (M : ℝ) * C0 * S ^ 4 ≤
      2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) :=
    mul_le_mul k1 hS4 hS40 k0
  have k3 : 2 * (M : ℝ) * C0 * S ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤
      2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) * Real.exp (-(L / 600)) :=
    mul_le_mul k2 hmin hm0 (mul_nonneg k0 (Real.exp_pos _).le)
  have k4 : 2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) * Real.exp (-(L / 600)) =
      4 * C0 * Real.exp (L / 3600 + 40 * K * Q + -(L / 600)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have k5 : 4 * C0 * Real.exp (L / 3600 + 40 * K * Q + -(L / 600)) ≤
      4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
  exact k3.trans (k4.le.trans k5)

lemma N_one (k : ℕ) {Y b : ℝ} (hY1 : 1 ≤ Y) :
    (1 : ℝ) ≤ ((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k : ℕ) : ℝ) := by
  have h0 : 0 < ⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k :=
    Nat.mul_pos (Nat.ceil_pos.mpr (by linarith)) (pow_pos (Nat.ceil_pos.mpr (Real.exp_pos b)) k)
  have h1 : 1 ≤ ⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k := Nat.one_le_iff_ne_zero.mpr h0.ne'
  exact_mod_cast h1

lemma mass_nonneg (K0 J R : ℕ) {v0 P T ηm ψm : ℝ} (hv0 : 0 < v0) (hP : 0 ≤ P) (hψm : 0 ≤ ψm) :
    0 ≤ massExpl K0 J R v0 P T ηm ψm := by
  unfold massExpl
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have h1 : 0 ≤ v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ) :=
    mul_nonneg (pow_nonneg hvi _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1)) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)
  have h3 : 0 ≤ v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm) :=
    mul_nonneg (pow_nonneg hvi _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm)
  exact mul_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _)) (pow_nonneg h3 _)

lemma N_bound (K0 J : ℕ) {Y a b cθ cN : ℝ} (hY1 : 1 ≤ Y) (hYb : Y ≤ Real.exp (cθ * b))
    (hcθ : 0 ≤ cθ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hJ : (J : ℝ) ≤ a)
    (hcN : cN = 1 + cθ + 6 * (K0 : ℝ)) :
    (((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0) : ℕ)) : ℝ) ≤ Real.exp (cN * (a * b)) := by
  have hYpos : 0 < Y := by linarith
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have c1 : (⌈Y⌉₊ : ℝ) ≤ Real.exp (1 + cθ * (a * b)) := by
    have h1 := Nat.ceil_lt_add_one hYpos.le
    have h2 : Real.exp (cθ * b) ≤ Real.exp (cθ * (a * b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) ha) hcθ)
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : 1 ≤ Real.exp (cθ * (a * b)) := Real.one_le_exp (mul_nonneg hcθ (by linarith))
    have h5 : 2 * Real.exp (cθ * (a * b)) ≤ Real.exp 1 * Real.exp (cθ * (a * b)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    rw [Real.exp_add]
    linarith
  have c2 : (⌈Real.exp b⌉₊ : ℝ) ≤ Real.exp (2 * b) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos b).le
    have h2 : (2 : ℝ) ≤ Real.exp b := by have := Real.add_one_le_exp b; linarith
    have h3 : Real.exp b * 2 ≤ Real.exp b * Real.exp b :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    rw [two_mul, Real.exp_add]
    linarith
  have c3 : (⌈Real.exp b⌉₊ : ℝ) ^ (K0 * J + 2 * K0) ≤
      Real.exp (((K0 * J + 2 * K0 : ℕ) : ℝ) * (2 * b)) :=
    P516.pow_le_exp _ (Nat.cast_nonneg _) c2
  have c4 : ((K0 * J + 2 * K0 : ℕ) : ℝ) * (2 * b) ≤ 6 * (K0 : ℝ) * (a * b) := by
    push_cast
    have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    have h1 : (K0 : ℝ) * (J : ℝ) ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left hJ hK
    have h2 : (K0 : ℝ) * 1 ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left ha hK
    have h3 : (K0 : ℝ) * (J : ℝ) + 2 * (K0 : ℝ) ≤ 3 * ((K0 : ℝ) * a) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 2 * b)
    linarith
  push_cast
  calc (⌈Y⌉₊ : ℝ) * (⌈Real.exp b⌉₊ : ℝ) ^ (K0 * J + 2 * K0)
      ≤ Real.exp (1 + cθ * (a * b)) * Real.exp (6 * (K0 : ℝ) * (a * b)) :=
        mul_le_mul c1 (c3.trans (Real.exp_le_exp.mpr c4)) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1 + cθ * (a * b) + 6 * (K0 : ℝ) * (a * b)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (cN * (a * b)) := by
        apply Real.exp_le_exp.mpr
        rw [hcN]
        linarith

lemma nb_real {R K n x r : ℝ} (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hn0 : 0 ≤ n) (hx1 : 1 ≤ x)
    (h2R1 : 2 * R + 1 ≤ 5 * r) (hr1 : 1 ≤ r) :
    (2 * R + 1) * ((2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1))) + 4 ≤
      (30 * (K + 1) * (256 * n + 1) + 4) * (r * x ^ 2) := by
  have u1 : 2 * x + 1 ≤ 3 * x := by linarith
  have hnx : 0 ≤ n * x := mul_nonneg hn0 (by linarith)
  have u2 : 2 * (256 * n * x + 1) ≤ 2 * ((256 * n + 1) * x) := by linarith
  have p1 : 0 ≤ (2 * x + 1) * (K + 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ 2 * (256 * n * x + 1) := by linarith
  have u3 : (2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1)) ≤
      (3 * x) * (K + 1) * (2 * ((256 * n + 1) * x)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right u1 (by linarith)) u2 p2
      (mul_nonneg (by linarith) (by linarith))
  have p3 : 0 ≤ (2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1)) := mul_nonneg p1 p2
  have u4 : (2 * R + 1) * ((2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1))) ≤
      (5 * r) * ((3 * x) * (K + 1) * (2 * ((256 * n + 1) * x))) :=
    mul_le_mul h2R1 u3 p3 (by linarith)
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hrx : 1 ≤ r * x ^ 2 := one_le_mul_of_one_le_of_one_le hr1 hx2
  have e : (5 * r) * ((3 * x) * (K + 1) * (2 * ((256 * n + 1) * x))) =
      30 * (K + 1) * (256 * n + 1) * (r * x ^ 2) := by ring
  linarith

lemma nb_bound (ν : ℤ) (K0 R N : ℕ) {r : ℝ} (hN1 : (1 : ℝ) ≤ N)
    (h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r) (hr1 : 1 ≤ r) :
    ((nbBound ν K0 R N : ℕ) : ℝ) ≤
      (30 * ((K0 : ℝ) + 1) * (256 * |(ν : ℝ)| + 1) + 4) * (r * (N : ℝ) ^ 2) := by
  have hnat : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have key := nb_real (Nat.cast_nonneg R) (Nat.cast_nonneg K0) (abs_nonneg (ν : ℝ)) hN1 h2R1 hr1
  unfold nbBound
  push_cast
  try rw [hnat]
  linarith [key]

lemma nb_exp {Bst r x L ℓ cN a b cB Q : ℝ} (hBst1 : 1 ≤ Bst) (hr0 : 0 ≤ r) (hrL : r ≤ L)
    (hL : L = Real.exp ℓ) (hx1 : 1 ≤ x) (hx : x ≤ Real.exp (cN * (a * b))) (hcN : 0 ≤ cN)
    (hQ1 : 1 ≤ Q) (hℓQ : ℓ ≤ Q) (habQ : a * b ≤ Q)
    (hcB : cB = Real.log Bst + 1 + 2 * cN) :
    Bst * (r * x ^ 2) ≤ Real.exp (cB * Q) := by
  have hx2 : x ^ 2 ≤ Real.exp (2 * cN * (a * b)) := by
    have := P516.pow_le_exp 2 (by linarith) hx
    push_cast at this
    calc x ^ 2 ≤ Real.exp (2 * (cN * (a * b))) := this
      _ = Real.exp (2 * cN * (a * b)) := by ring_nf
  have h1 : Bst * (r * x ^ 2) ≤ Real.exp (Real.log Bst + ℓ + 2 * cN * (a * b)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < Bst by linarith), ← hL]
    calc Bst * (r * x ^ 2) = Bst * r * x ^ 2 := by ring
      _ ≤ Bst * L * Real.exp (2 * cN * (a * b)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrL (by linarith)) hx2 (by positivity)
            (mul_nonneg (by linarith) (by linarith))
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hlB : 0 ≤ Real.log Bst := Real.log_nonneg hBst1
  have w1 : Real.log Bst ≤ Real.log Bst * Q := le_mul_of_one_le_right hlB hQ1
  have w3 : 2 * cN * (a * b) ≤ 2 * cN * Q := mul_le_mul_of_nonneg_left habQ (by linarith)
  rw [hcB]
  linarith

lemma slab_final {C0 n K Q cT cB E Cs z L : ℝ} (hC0 : 0 ≤ C0) (hn0 : 0 ≤ n) (hK : 0 ≤ K)
    (hQ1 : 1 ≤ Q) (hcT : 0 ≤ cT) (hcB0 : 0 ≤ cB) (hz : z = Real.exp (-(L / 3600)))
    (hE : E = 40 * K + 2 * cT + cB) (hCs : Cs = 4 * C0 + 48064 * n + 34603008 * n ^ 2 + 15) :
    4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) +
        z * (48064 * n * Real.exp (cT * Q) + 34603008 * n ^ 2 * Real.exp (cT * Q) ^ 2 +
          15 * Real.exp (cB * Q)) ≤
      z * Real.exp ((Cs + E) * Q) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hz0 : 0 ≤ z := by rw [hz]; exact (Real.exp_pos _).le
  have e1 : Real.exp (-(L / 3600) + 40 * K * Q) = z * Real.exp (40 * K * Q) := by
    rw [Real.exp_add, hz]
  rw [e1]
  have b1 : Real.exp (40 * K * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have b2 : Real.exp (cT * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have b3 : Real.exp (cT * Q) ^ 2 ≤ Real.exp (E * Q) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h1 : 2 * cT ≤ E := by rw [hE]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hQ0
    linarith
  have b4 : Real.exp (cB * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have hEQ : 0 < Real.exp (E * Q) := Real.exp_pos _
  have b5 : 4 * C0 * Real.exp (40 * K * Q) + (48064 * n * Real.exp (cT * Q) +
      34603008 * n ^ 2 * Real.exp (cT * Q) ^ 2 + 15 * Real.exp (cB * Q)) ≤
      Cs * Real.exp (E * Q) := by
    have q1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 4 * C0)
    have q2 := mul_le_mul_of_nonneg_left b2 (by linarith : (0 : ℝ) ≤ 48064 * n)
    have q3 := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 34603008 * n ^ 2)
    have q4 := mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ 15)
    rw [hCs]
    linarith
  have b6 : Cs * Real.exp (E * Q) ≤ Real.exp ((Cs + E) * Q) := by
    rw [add_mul, Real.exp_add]
    have hCs0 : 0 ≤ Cs := by rw [hCs]; nlinarith [sq_nonneg n]
    have h1 := Real.add_one_le_exp (Cs * Q)
    have h2 : Cs ≤ Cs * Q := le_mul_of_one_le_right hCs0 hQ1
    have h3 : Cs ≤ Real.exp (Cs * Q) := by linarith
    exact mul_le_mul_of_nonneg_right h3 hEQ.le
  have h7 := mul_le_mul_of_nonneg_left (b5.trans b6) hz0
  linarith

lemma threshold {L θ κ ε ℓ Ctot D Q : ℝ} (hL1 : 1 ≤ L) (hε : 0 < ε)
    (hεdef : ε = (1 - (2 * θ + 3 * κ)) / 2)
    (hℓ : ℓ ≤ L ^ ε / ε) (hQ : Q = L ^ (2 * θ + 3 * κ) * (1 + ℓ)) (hCtot0 : 0 ≤ Ctot)
    (hD : D = Ctot * (1 + 1 / ε)) (hD0 : 0 ≤ D) (hLD : (36000 * D) ^ (1 / ε) ≤ L) :
    Ctot * Q ≤ L / 36000 := by
  have hLpos : 0 < L := by linarith
  have hLε1 : 1 ≤ L ^ ε := Real.one_le_rpow hL1 hε.le
  have h1 : 1 + ℓ ≤ L ^ ε * (1 + 1 / ε) := by
    have : L ^ ε / ε = L ^ ε * (1 / ε) := by ring
    linarith
  have h2 : L ^ (2 * θ + 3 * κ) * L ^ ε * L ^ ε = L := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    have : 2 * θ + 3 * κ + ε + ε = 1 := by rw [hεdef]; ring
    rw [this, Real.rpow_one]
  have h3 : 36000 * D ≤ L ^ ε := by
    have hb0 : 0 ≤ (36000 * D) ^ (1 / ε) := Real.rpow_nonneg (by linarith) _
    have h4 := Real.rpow_le_rpow hb0 hLD hε.le
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ 36000 * D by linarith), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at h4
    exact h4
  have hΛ0 : 0 ≤ L ^ (2 * θ + 3 * κ) := Real.rpow_nonneg hLpos.le _
  have hQle : Q ≤ L ^ (2 * θ + 3 * κ) * L ^ ε * (1 + 1 / ε) := by
    have := mul_le_mul_of_nonneg_left h1 hΛ0
    rw [hQ]
    linarith
  have hΛε : 0 ≤ L ^ (2 * θ + 3 * κ) * L ^ ε := mul_nonneg hΛ0 (Real.rpow_nonneg hLpos.le _)
  calc Ctot * Q ≤ Ctot * (L ^ (2 * θ + 3 * κ) * L ^ ε * (1 + 1 / ε)) :=
        mul_le_mul_of_nonneg_left hQle hCtot0
    _ = D * (L ^ (2 * θ + 3 * κ) * L ^ ε) := by rw [hD]; ring
    _ ≤ (L ^ ε / 36000) * (L ^ (2 * θ + 3 * κ) * L ^ ε) := by
        apply mul_le_mul_of_nonneg_right _ hΛε
        linarith
    _ = (L ^ (2 * θ + 3 * κ) * L ^ ε * L ^ ε) / 36000 := by ring
    _ = L / 36000 := by rw [h2]

end P523
end


-- 原模块 P523Main
section
/-!
unit: proof of the frozen `RootDecomp479.Param` (node n76), assembled from the lemmas of
`P523Lem` and the envelopes `P516.mass_le`, `P516.slab_le` (checkpoint n151).

Constants (all fixed before `L`): `lam = log(1/v0+1)`, `μ = log(4 Cpos+1)`, `h = log(2ηm²ψm+1)`,
`cT = μ+1+K0+cθ`, `c2 = 2cT+2K0(K0+1)`, `cM = 2K0(lam+1)+5c2+4(K0 lam+h)`, `cN = 1+cθ+6K0`,
`Bst = 30(K0+1)(256|ν|+1)+4`, `cB = log Bst+1+2cN`, `E = 40K0+2cT+cB`,
`Cs = 4C0+48064|ν|+34603008|ν|²+15`, `Ctot = cM+Cs+E`, `ε = (1-2θ-3κ)/2`, `D = Ctot(1+1/ε)`,
`L0 = max 1 ((36000 D)^(1/ε))`.
With `a = L^κ`, `b = L^θ`, `r = L^(θ+2κ)`, `ℓ = log L`, `g = a b (1+ℓ)`, `Q = r a b (1+ℓ)`:
`massExpl ≤ exp (cM Q)`, `slabErr ≤ exp (-L/3600) exp ((Cs+E) Q)`, `Ctot Q ≤ L/36000`,
so the product is at most `exp (-L/3600 + L/36000) = exp (-L/4000)`.
-/

namespace P523

open RootDecomp479 P516

theorem param : RootDecomp479.Param := by
  intro ν K0 κ θ cθ ηm ψm Cpos C0 v0 hK0 hκ hθ hp hcθ hηm hψm hCpos hC0 hv0
  have hK1 : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hK : (0 : ℝ) ≤ (K0 : ℝ) := by linarith
  have hn0 : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = (1 - (2 * θ + 3 * κ)) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨lam, hlamdef⟩ : ∃ x : ℝ, x = Real.log (v0⁻¹ + 1) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; exact Real.log_nonneg (by linarith)
  have hlam : v0⁻¹ ≤ Real.exp lam := by rw [hlamdef]; exact le_exp_log_add_one hvi
  obtain ⟨μ, hμdef⟩ : ∃ x : ℝ, x = Real.log (4 * Cpos + 1) := ⟨_, rfl⟩
  have hq0 : 0 ≤ 2 * ηm ^ 2 * ψm := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm
  obtain ⟨h, hhdef⟩ : ∃ x : ℝ, x = Real.log (2 * ηm ^ 2 * ψm + 1) := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hhdef]; exact Real.log_nonneg (by linarith)
  have hh : 2 * ηm ^ 2 * ψm ≤ Real.exp h := by rw [hhdef]; exact le_exp_log_add_one hq0
  have hμ0 : 0 ≤ μ := by rw [hμdef]; exact Real.log_nonneg (by linarith)
  obtain ⟨cT, hcTdef⟩ : ∃ x : ℝ, x = μ + 1 + (K0 : ℝ) + cθ := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcTdef]; linarith
  obtain ⟨c2, hc2def⟩ : ∃ x : ℝ, x = 2 * cT + 2 * (K0 : ℝ) * ((K0 : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨cM, hcMdef⟩ : ∃ x : ℝ,
      x = 2 * (K0 : ℝ) * (lam + 1) + 5 * c2 + 4 * ((K0 : ℝ) * lam + h) := ⟨_, rfl⟩
  have hc20 : 0 ≤ c2 := by
    rw [hc2def]
    have := mul_nonneg hK (by linarith : (0 : ℝ) ≤ (K0 : ℝ) + 1)
    linarith
  have hcM0 : 0 ≤ cM := by
    rw [hcMdef]
    have h1 := mul_nonneg hK hlam0
    have h2 := mul_nonneg hK (by linarith : (0 : ℝ) ≤ lam + 1)
    linarith
  obtain ⟨cN, hcNdef⟩ : ∃ x : ℝ, x = 1 + cθ + 6 * (K0 : ℝ) := ⟨_, rfl⟩
  have hcN0 : 0 ≤ cN := by rw [hcNdef]; linarith
  obtain ⟨Bst, hBstdef⟩ : ∃ x : ℝ,
      x = 30 * ((K0 : ℝ) + 1) * (256 * |(ν : ℝ)| + 1) + 4 := ⟨_, rfl⟩
  have hBst1 : 1 ≤ Bst := by
    rw [hBstdef]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (K0 : ℝ) + 1)
      (by linarith : (0 : ℝ) ≤ 256 * |(ν : ℝ)| + 1)
    linarith
  obtain ⟨cB, hcBdef⟩ : ∃ x : ℝ, x = Real.log Bst + 1 + 2 * cN := ⟨_, rfl⟩
  have hcB0 : 0 ≤ cB := by rw [hcBdef]; linarith [Real.log_nonneg hBst1]
  obtain ⟨E, hEdef⟩ : ∃ x : ℝ, x = 40 * (K0 : ℝ) + 2 * cT + cB := ⟨_, rfl⟩
  obtain ⟨Cs, hCsdef⟩ : ∃ x : ℝ,
      x = 4 * C0 + 48064 * |(ν : ℝ)| + 34603008 * |(ν : ℝ)| ^ 2 + 15 := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; linarith [sq_nonneg |(ν : ℝ)|]
  have hE0 : 0 ≤ E := by rw [hEdef]; linarith
  obtain ⟨Ctot, hCtotdef⟩ : ∃ x : ℝ, x = cM + Cs + E := ⟨_, rfl⟩
  have hCtot0 : 0 ≤ Ctot := by rw [hCtotdef]; linarith
  obtain ⟨D, hDdef⟩ : ∃ x : ℝ, x = Ctot * (1 + 1 / ε) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]; exact mul_nonneg hCtot0 (by have := one_div_pos.mpr hε; linarith)
  refine ⟨max 1 ((36000 * D) ^ (1 / ε)), ?_⟩
  intro L hL J R Y d0 A B hJ hR1 hR hY1 hY hd0l hd0 hA hB
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLD : (36000 * D) ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  obtain ⟨ha1, hb1, hr1, hΛ_eq, ha_le, hr_le⟩ := powfacts hL1 hκ hθ hp
  have hlogε : Real.log L ≤ L ^ ε / ε := Real.log_le_rpow_div hL0 hε
  have hLexp : L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set a : ℝ := L ^ κ with hadef
  set b : ℝ := L ^ θ with hbdef
  set r : ℝ := L ^ (θ + 2 * κ) with hrdef
  set ℓ : ℝ := Real.log L with hℓdef
  clear_value a b r ℓ
  obtain ⟨hg1, hgQ, hℓg, habg, hQ1, haQ, hrQ, hrabQ⟩ := qfacts ha1 hb1 hr1 hℓ0
  set g : ℝ := a * b * (1 + ℓ) with hgdef
  set Q : ℝ := r * (a * b) * (1 + ℓ) with hQdef
  clear_value g Q
  have hrg : r * g = Q := by rw [hgdef, hQdef]; ring
  have hQΛ : Q = L ^ (2 * θ + 3 * κ) * (1 + ℓ) := by rw [hQdef, hΛ_eq]
  -- the later variables
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hJ1 : (J : ℝ) + 1 ≤ 2 * a := by linarith only [hJ, ha1]
  have hRr : (R : ℝ) ≤ 2 * r := by linarith only [hR, hr1]
  have h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r := by linarith only [hR, hr1]
  have hRQ : 2 * (R : ℝ) ≤ 4 * Q := by linarith only [hR, hr1, hrQ]
  have hYpos : 0 < Y := by linarith only [hY1]
  have hd0pos : 0 < d0 := by linarith only [hd0l]
  have hd0a : d0 ≤ Real.exp ((K0 : ℝ) * a * b) := d0_bound K0 J (by linarith only [hb1]) hJ hd0
  have hrL : r ≤ Real.exp ℓ := hr_le.trans_eq hLexp
  -- T = Cpos R d0 Y
  have hT0 : 0 ≤ Cpos * R * d0 * Y :=
    mul_nonneg (mul_nonneg (mul_nonneg hCpos hR0) hd0pos.le) hYpos.le
  have hT2 : 2 * (Cpos * R * d0 * Y) + 1 ≤ Real.exp (cT * g) :=
    T_bound hCpos hRr hd0pos hYpos hK hcθ.le ha1 hb1 hr1 hd0a hY hrL habg hg1 hℓg hμdef hcTdef
  -- massExpl
  have he1 : (J : ℝ) + 1 ≤ Real.exp (1 + ℓ) := e1_bound hJ ha_le hL1 hLexp
  have hkp : (K0 : ℝ) * Real.exp b ≤ Real.exp (((K0 : ℝ) + 1) * b) := kp_bound hK hb1
  have hmass := mass_le K0 J R v0 (Real.exp b) (Cpos * R * d0 * Y) ηm ψm lam h (1 + ℓ) (cT * g)
    (((K0 : ℝ) + 1) * b) hv0 hηm hψm hT0 (Real.exp_pos _).le hlam hh he1 hT2 hkp
  have hmexp := mass_exp hK hJ0 hR0 hlam0 hh0 hℓ0 hcT0 (by linarith only [hg1])
    (by linarith only [hb1]) hJ1 h2R1 hRQ haQ habg hrg hc2def hcMdef
  have hmassQ : massExpl K0 J R v0 (Real.exp b) (Cpos * R * d0 * Y) ηm ψm ≤ Real.exp (cM * Q) :=
    hmass.trans (Real.exp_le_exp.mpr hmexp)
  -- slab parameters
  obtain ⟨hM1, hM2, hMpos, hMz⟩ := M_facts L hL0
  obtain ⟨hAB, hABz⟩ := AB_facts hL0 hA hB
  have hz1 := z_le_one L hL0
  have hS4 := S4_bound K0 J R (by linarith only [hb1]) hJ1 h2R1 hrabQ
  have hs1 := first_bound _ hC0 hL0 hA hB hM2 (by positivity) hS4
  -- the number of boundary slabs
  have hN1 : (1 : ℝ) ≤ ((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0) : ℕ) : ℝ) := N_one _ hY1
  have hN := N_bound K0 J hY1 hY hcθ.le ha1 hb1 hJ hcNdef
  have hNB0 := nb_bound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0)) hN1 h2R1 hr1
  have hNB1 := nb_exp hBst1 (by linarith only [hr1]) hr_le hLexp hN1 hN hcN0 hQ1
    (hℓg.trans hgQ) (habg.trans hgQ) hcBdef
  have hNB : ((nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0)) : ℕ) : ℝ) ≤
      Real.exp (cB * Q) := by
    refine hNB0.trans ?_
    rw [← hBstdef]
    exact hNB1
  -- slabErr
  have hTb : Cpos * R * d0 * Y ≤ Real.exp (cT * Q) := by
    have h1 : Cpos * R * d0 * Y ≤ Real.exp (cT * g) := by linarith only [hT2, hT0]
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgQ hcT0))
  have hslab := slab_le C0 A B (Real.exp b ^ ((2 * R + 1) * K0 * (J + 1))) (Cpos * R * d0 * Y)
    ⌈Real.exp (L / 3600)⌉₊ (nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0))) ν
    (Real.exp (-(L / 3600))) (4 * C0 * Real.exp (-(L / 3600) + 40 * (K0 : ℝ) * Q))
    (Real.exp (cT * Q)) (Real.exp (cB * Q))
    hT0 hTb hAB hMpos hMz hABz hz1 hs1 hNB
  have hfin := slab_final (L := L) hC0 hn0 hK hQ1 hcT0 hcB0 rfl hEdef hCsdef
  have hslabQ := hslab.trans hfin
  -- the product
  have hmass0 := mass_nonneg K0 J R (T := Cpos * R * d0 * Y) (ηm := ηm) hv0 (Real.exp_pos b).le hψm
  have hprod := (mul_le_mul_of_nonneg_left hslabQ hmass0).trans
    (mul_le_mul_of_nonneg_right hmassQ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hthr : Ctot * Q ≤ L / 36000 := threshold hL1 hε hεdef hlogε hQΛ hCtot0 hDdef hD0 hLD
  refine hprod.trans ?_
  calc Real.exp (cM * Q) * (Real.exp (-(L / 3600)) * Real.exp ((Cs + E) * Q))
      = Real.exp (-(L / 3600) + Ctot * Q) := by
        rw [hCtotdef, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(L / 4000)) := Real.exp_le_exp.mpr (by linarith only [hthr, hL0])

end P523
end


-- 原模块 RootRAlgebra494
section
namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators

lemma scalar_error {ι : Type*} (s : Finset ι) (f : ι → ℂ) (n m : ι → ℝ)
    (z : ℂ) (c a e mass : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hz : z.im = 0) (hre : z.re = c * ∑ i ∈ s, (f i).re * n i)
    (herr : ∀ i ∈ s, |n i - m i| ≤ a * e)
    (hmass : c * ∑ i ∈ s, ‖f i‖ ≤ mass) :
    ‖z - ((c * ∑ i ∈ s, (f i).re * m i : ℝ) : ℂ)‖ ≤ a * (mass * e) := by
  have hz' : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have hid : z.re - c * ∑ i ∈ s, (f i).re * m i =
      c * ∑ i ∈ s, (f i).re * (n i - m i) := by
    rw [hre, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    ‖z - ((c * ∑ i ∈ s, (f i).re * m i : ℝ) : ℂ)‖
        = |z.re - c * ∑ i ∈ s, (f i).re * m i| := by
          conv_lhs => rw [hz']
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = c * |∑ i ∈ s, (f i).re * (n i - m i)| := by
      rw [hid, abs_mul, abs_of_nonneg hc]
    _ ≤ c * ∑ i ∈ s, |(f i).re * (n i - m i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
    _ ≤ c * ∑ i ∈ s, ‖f i‖ * (a * e) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (Complex.abs_re_le_norm _) (herr i hi) (abs_nonneg _) (norm_nonneg _)
    _ = (c * ∑ i ∈ s, ‖f i‖) * (a * e) := by rw [← Finset.sum_mul]; ring
    _ ≤ mass * (a * e) := mul_le_mul_of_nonneg_right hmass (mul_nonneg ha he)
    _ = a * (mass * e) := by ring

lemma slabErr_nonneg (C0 A B S T : ℝ) (M NB : ℕ) (ν : ℤ)
    (hC : 0 ≤ C0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    0 ≤ slabErr C0 A B S T M NB ν := by
  unfold slabErr
  positivity

end RootR494
end


-- 原模块 RootRBridge494
section
namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators
open MeasureTheory

open Classical in
lemma compare (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ) (R : ℕ)
    (Xf : ℝ → ℝ → ℝ → Data) (mass err : ℝ)
    (hAr : momentA X k L A0 ν A B R =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ closedPaths X ν T R, pathW X k R p * ((Ncount X k ν A B R p : ℕ) : ℂ))
    (hZero : ∀ p : PathV X R, ¬ Coherent X R p → Ncount X k ν A B R p = 0)
    (hIm : (momentA X k L A0 ν A B R).im = 0)
    (hModel : (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) =
      C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
        (pathW X k R p).re * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
          (volume (Vset X k ν A B R p)).toReal)
    (herr : ∀ p ∈ closedPaths X ν T R, Coherent X R p →
      |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤ A * B * err)
    (hmass : C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤ mass)
    (hAB : 0 ≤ A * B) (he : 0 ≤ err) :
    ‖momentA X k L A0 ν A B R -
      ((A * B / (Real.pi ^ 2 / 6) *
        ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R : ℝ) : ℂ)‖ ≤ A * B * (mass * err) := by
  classical
  let s := (closedPaths X ν T R).filter (Coherent X R)
  have hRe : (momentA X k L A0 ν A B R).re =
      C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R,
        (pathW X k R p).re * (Ncount X k ν A B R p : ℝ) := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, mul_zero, zero_mul, sub_zero, Complex.re_sum] using congrArg Complex.re hAr
  have hFilter : (∑ p ∈ s, (pathW X k R p).re * (Ncount X k ν A B R p : ℝ)) =
      ∑ p ∈ closedPaths X ν T R, (pathW X k R p).re * (Ncount X k ν A B R p : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hps
    have hnc : ¬ Coherent X R p := by
      intro hc
      exact hps (Finset.mem_filter.mpr ⟨hp, hc⟩)
    simp [hZero p hnc]
  have hMain : A * B / (Real.pi ^ 2 / 6) *
      (∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R) =
        C (setup X) ^ 2 * ∑ p ∈ s, (pathW X k R p).re * mainN X k ν A B R p := by
    rw [hModel]
    calc
      _ = C (setup X) ^ 2 *
          (A * B / (Real.pi ^ 2 / 6) *
            ∑ p ∈ s, (pathW X k R p).re *
              (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
              (volume (Vset X k ν A B R p)).toReal) := by dsimp [s]; ring
      _ = _ := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        unfold mainN
        ring
  rw [hMain]
  apply scalar_error s (pathW X k R) (fun p => (Ncount X k ν A B R p : ℝ))
    (mainN X k ν A B R) _ (C (setup X) ^ 2) (A * B) err mass
    (sq_nonneg _) hAB he hIm
  · rw [hFilter]
    exact hRe
  · intro p hp
    exact herr p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · apply le_trans _ hmass
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp hps
    exact norm_nonneg _

end RootR494
end


-- 原模块 RootRProof494
section
namespace RootR494
open Reg Count Dirty Engine EngineRoot RootDecomp479
open scoped BigOperators
open MeasureTheory

/-- The R target from exactly the ten frozen decomposition statements. -/
theorem target
    (hPath : PathBound) (hArith : ArithPath) (hClass : PathClassMap)
    (hModel : ModelIntegral) (hSlab : SlabEstimate) (hMass : PathMass)
    (hIm : ImZero) (hFacts : HypFacts) (hParam : Param) (hEmpty : EmptyWindow461) :
    EngineRoot.R := by
  classical
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψm T0 ψ
    hν hc hκ hθ hexp hA0 hCf hcY hcθ hψ hψsupp
  obtain ⟨v0, Lh, hv0, hfacts⟩ :=
    hFacts ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hν hc hκ hθ hCf hcθ
  obtain ⟨C0, hC0, hslab⟩ := hSlab
  refine ⟨32 + 1024 * (|(ν : ℝ)| + 1) * max T0 0, ?_⟩
  intro Cpos hpos
  have hCpos : 0 ≤ Cpos := le_trans (by positivity) hpos
  obtain ⟨Lp, hpar⟩ := hParam ν K0 κ θ cθ (max ηm 0) (max ψm 0) Cpos C0 v0
    hK0 hκ hθ hexp hcθ (le_max_right _ _) (le_max_right _ _) hCpos hC0 hv0
  let Lcut : ℝ := max Lh (max Lp (6 * Real.log 2))
  refine ⟨Real.exp Lcut, ?_⟩
  intro x hx X hX k A B R Xf hHyp hR hRupper hA hB hXf
  let L := Real.log x
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hcut : Lcut ≤ L := by
    dsimp [L]
    rw [← Real.log_exp Lcut]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hLh : Lh ≤ L := le_trans (le_max_left _ _) hcut
  have hLp : Lp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcut
  have hLsix : 6 * Real.log 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcut
  have hLzero : 0 ≤ L := le_trans (by positivity) hLsix
  have hpower : x ^ (1 / 6 : ℝ) = Real.exp (L / 6) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1
    dsimp [L]
    ring
  have hAe : Real.exp (L / 6) ≤ A := by simpa only [hpower] using hA
  have hBe : Real.exp (L / 6) ≤ B := by simpa only [hpower] using hB
  have htwo : 2 ≤ Real.exp (L / 6) := by
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L / 6) := Real.exp_le_exp.mpr (by linarith)
  have hA2 : 2 ≤ A := le_trans htwo hAe
  have hB2 : 2 ≤ B := le_trans htwo hBe
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hAB : 0 ≤ A * B := le_of_lt (mul_pos hApos hBpos)
  by_cases hw : NoOmissionWindow461 X k
  · obtain ⟨hz, _, hzModel⟩ := hEmpty X k ν A B L A0 R hw hR
    obtain ⟨hint, hzInt⟩ := hzModel (Cpos * R * k.d0 * k.Y) Xf hXf
    refine ⟨hint, ?_⟩
    change ‖momentA X k L A0 ν A B R - _‖ ≤ _
    rw [hz, hzInt]
    simp only [mul_zero, Complex.ofReal_zero, sub_self, norm_zero]
    positivity
  obtain ⟨hprimes, hdisj, hV, hY, hYup, hJ, hd⟩ := hfacts L hLh X hX k hHyp
  have hwin : ∃ G : Finset (Site X), IsG (setup X) G ∧
      ∃ Dd : ℕ, IsOmission X G Dd ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 := by
    simpa only [NoOmissionWindow461, not_forall, not_imp, not_not, exists_prop] using hw
  obtain ⟨hdpos, hdup⟩ := hd hwin
  have hd0 : 0 ≤ k.d0 := by linarith
  have hY0 : 0 ≤ k.Y := by linarith
  let T : ℝ := Cpos * R * k.d0 * k.Y
  let Pmax : ℝ := Real.exp (L ^ θ)
  let M : ℕ := ⌈Real.exp (L / 3600)⌉₊
  let err : ℝ := slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
    (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν
  let mass : ℝ := massExpl X.K X.J R v0 Pmax T (max ηm 0) (max ψm 0)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPmax : 1 ≤ Pmax := by
    have hh := Real.exp_le_exp.mpr (Real.rpow_nonneg hLzero θ)
    simpa only [Real.exp_zero] using hh
  have hM : 1 ≤ M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hKpsi : k.ψ1 = ψ := hHyp.2.2.2.2.2.2
  have hcmp : k.cmp = cmpM1 L A0 k.Y := hHyp.2.2.2.1
  have hKsupp : ∀ y, T0 < |y| → k.ψ1 y = 0 := by
    intro y hy
    rw [hKpsi]
    exact hψsupp y hy
  have hBound : PathBoundAt ν k A B T R :=
    hPath ν T0 Cpos k A B R hKsupp hpos hY hApos hR
  have hcoprime : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν := by
    intro i q hq
    exact (hprimes i q (Finset.mem_filter.mp hq).1).2.2
  have har := hArith X k L A0 ν A B T R hν hApos hBpos hR hcoprime hcmp hBound
  obtain ⟨hint, hmodel⟩ := hModel X k ν A B T R Xf hR hXf
  have hm : C (setup X) ^ 2 * ∑ p ∈ closedPaths X ν T R, ‖pathW X k R p‖ ≤ mass := by
    apply hMass X k ν T L A0 (max ηm 0) (max ψm 0) v0 Pmax R hcmp
    · intro y
      exact le_trans (hHyp.2.2.2.2.1 y) (le_max_left _ _)
    · intro y
      rw [hKpsi]
      exact le_trans (hψ y) (le_max_left _ _)
    · exact hv0
    · exact hV
    · exact hPmax
    · intro i q hq
      exact (hprimes i q hq).2.1
    · exact hT
  have he : 0 ≤ err := slabErr_nonneg C0 A B _ T M _ ν hC0 hApos.le hBpos.le hT
  have herrors : ∀ p ∈ closedPaths X ν T R, Coherent X R p →
      |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤ A * B * err := by
    intro p hp hcoh
    exact hslab X k ν A B T Pmax R M p hA2 hB2 hν hY hM hPmax hR
      hprimes hdisj hp hcoh
  have hparam : mass * err ≤ Real.exp (-(L / 4000)) := by
    dsimp [mass, err, T, Pmax, M]
    rw [hX]
    exact hpar L hLp X.J R k.Y k.d0 A B hJ hR hRupper hY hYup hdpos hdup hAe hBe
  refine ⟨hint, ?_⟩
  have hcerror := compare X k L A0 ν A B T R Xf mass err har
    (hClass.2 X k ν A B R) (hIm X k L A0 ν A B R) hmodel herrors hm hAB he
  calc
    _ ≤ A * B * (mass * err) := hcerror
    _ ≤ A * B * Real.exp (-(L / 4000)) := mul_le_mul_of_nonneg_left hparam hAB
    _ = A * B * x ^ (-(1 / 4000 : ℝ)) := by
      rw [Real.rpow_def_of_pos hxpos]
      congr 2
      dsimp [L]
      ring

end RootR494
end


-- 原模块 RootDecompDefsProof500
section
/-! Proof of the frozen closed pins `RootDecomp479.DefsPins` (node n49, RootDecompDefs479.lean,
sha256 1e5ce95a...). Proof only: every definition is imported from the frozen chain and none is
restated. Each conjunct is proved by its own lemma below, in the order of the frozen statement. -/

namespace RootDecompDefsProof500
open Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma boxT_one_card : (boxT 1).card = 9 := by
  simp [boxT]

lemma boxT_half : boxT (1/2) = {(0,0)} := by
  have h : ⌊(1/2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [boxT, h]; decide

lemma boxT_neg : boxT (-1) = ∅ := by
  have h : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  simp [boxT, h]

lemma wc_e1 : wc e1 = (0, 1) := by
  norm_num [wc, e1, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma wc_m35 : wc (-3, 5) = (1, -2) := by
  change wc (Int.negSucc 2, 5) = (1, -2)
  norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma det_wc23 : det (2, 3) (wc (2, 3)) = 1 := by
  norm_num [Count.det, wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma rho_e1 (ν : ℤ) (r : ℝ) : rhoR ν r e1 = -((ν : ℝ) * r) := by
  rw [rhoR, wc_e1]; simp [tau, e1]

lemma rho_11 : rhoR 1 1 (1, 1) = 0 := by
  have hw : wc (1, 1) = (0, 1) := by
    norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]; simp [tau]

lemma cof32 : cOf (3, 2) = 1 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
lemma cof53 : cOf (5, 3) = 3 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
lemma cof17 : cOf (1, 7) = 0 := by
  simp [cOf]
lemma cof00 : cOf (0, 0) = -1 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma cof_spec : ∀ Q : Vec, 1 ≤ Q.1 → Primitive Q →
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ ∃ d : ℤ, Q.1 * d - cOf Q * Q.2 = 1 := by
  rintro ⟨u, v⟩ hu hp
  simp only at hu ⊢
  have hu0 : u ≠ 0 := by omega
  have hb : (1 : ℤ) = u * Int.gcdA u v + v * Int.gcdB u v := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [show Int.gcd u v = 1 from hp] at h
    exact_mod_cast h
  refine ⟨Int.emod_nonneg _ hu0, Int.emod_lt_of_pos _ (by omega), ?_⟩
  refine ⟨Int.gcdA u v - v * ((-(Int.gcdB u v)) / u), ?_⟩
  have he := Int.emod_def (-(Int.gcdB u v)) u
  simp only [cOf]
  rw [he]
  linear_combination -hb


/-! Filter lemmas with the decidability instance as an ordinary implicit argument, so that
rewriting unifies it with the (classical) instance inside the frozen definitions. -/
theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_true_of_mem' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α}
    (h : ∀ x ∈ s, p x) : @Finset.filter α p inst s = s := Finset.filter_true_of_mem h

theorem filter_eq_empty_iff' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} :
    @Finset.filter α p inst s = ∅ ↔ ∀ ⦃x⦄, x ∈ s → ¬ p x := Finset.filter_eq_empty_iff

lemma nodeSet_zero (X : Data) (ν : ℤ) : nodeSet X ν 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨a, b⟩, G⟩ h
  obtain ⟨h1, -⟩ := Finset.mem_product.mp h
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp h1
  simp only [boxT, Int.floor_zero, neg_zero, Finset.mem_product, Finset.mem_Icc] at hb
  have ha : a = 0 := by omega
  have hb' : b = 0 := by omega
  subst ha hb'
  simp [Cnu, Primitive] at hc

lemma pathV_zero (X : Data) : PathV X 0 = (Fin 1 → Vec × Finset (Site X)) := rfl

lemma closedPaths_zero (X : Data) (ν : ℤ) (R : ℕ) : closedPaths X ν 0 R = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hp1 := (Finset.mem_filter.mp hp).1
  have h0 := Fintype.mem_piFinset.mp hp1 0
  rw [nodeSet_zero] at h0
  exact Finset.notMem_empty _ h0

lemma closed_const (X : Data) (ν : ℤ) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (fun _ => (e1, G) : PathV X 0) ∈ closedPaths X ν 1 0 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · simp [boxT, e1]
      · simp [Cnu, Primitive, e1]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
  · intro j; exact j.elim0

lemma stepW_zero (X : Data) (k : Kern) : stepW X {k with d0 := 0} e1 e1 ∅ ∅ = 0 := by
  simp [stepW, Psi, env]

lemma pathW_zero (X : Data) (k : Kern) (p : PathV X 0) : pathW X k 0 p = 1 := by
  rw [pathW]; exact Fin.prod_univ_zero _

lemma pathW_one (X : Data) (k : Kern) (p : PathV X 1) :
    pathW X k 1 p = stepW X k (p 0).1 (p 1).1 (p 0).2 (p 1).2 *
      star (stepW X k (p 2).1 (p 1).1 (p 2).2 (p 1).2) := by
  rw [pathW]
  show (∏ j : Fin 2, _) = _
  rw [Fin.prod_univ_two]
  rfl

lemma sitesOf_empty (X : Data) : sitesOf X 0 (fun _ => (e1, ∅)) = ∅ := by
  ext q; simp [sitesOf]

lemma coherent_empty (X : Data) : Coherent X 0 (fun _ => (e1, ∅)) := by
  intro j j' q hq
  exact absurd hq (Finset.notMem_empty _)

lemma inw1 : InW 1 1 (1, 1) := by norm_num [InW]
lemma inw2 : InW 1 1 (16, 2) := by norm_num [InW]
lemma inw3 : ¬ InW 1 1 (17, 2) := by norm_num [InW]
lemma inw4 : InW 0 0 (0, 0) := by norm_num [InW]

lemma test1_d0 (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) :
    Test1r X {k with d0 := 0} G r := by
  intro Dd _ _ hlt
  have h0 : (0 : ℝ) ≤ Dd := Nat.cast_nonneg Dd
  have hk : ({k with d0 := 0} : Kern).d0 = 0 := rfl
  rw [hk] at hlt
  linarith

lemma test2_empty (X : Data) (r : ℝ) : Test2r X ∅ r := by
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
  · intro x _ _ Dd Dd' hD _
    obtain ⟨o, ho, _⟩ := hD
    obtain ⟨i, _⟩ := hI
    exact absurd (ho i).1 (Finset.notMem_empty _)

lemma gEr_e1 (A B s t0 r : ℝ) : gEr 1 A B s t0 r e1 = (A * s, B * t0) := by
  simp [gEr, tau, e1]

lemma vcond_box (X : Data) (k : Kern) (q : ℝ × ℝ × ℝ)
    (h1 : 1 ≤ q.1) (h2 : q.1 ≤ 16) (h3 : 1 ≤ q.2.1) (h4 : q.2.1 ≤ 2) :
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) q := by
  intro j
  refine ⟨?_, test1_d0 X k _ _, test2_empty X _⟩
  show InW 1 1 (gEr 1 1 1 q.1 q.2.1 q.2.2 e1)
  rw [gEr_e1]
  simp only [InW, one_mul, mul_one]
  exact ⟨h1, h2, h3, h4⟩

lemma vcond_single (X : Data) (k : Kern) :
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) (1, 1, 0) :=
  vcond_box X k _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vset_single (X : Data) (k : Kern) :
    Vset X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = rootBox := by
  ext ⟨s, t0, r⟩
  simp only [Vset, Set.mem_ofPred_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at h
  exact vcond_box X k _ h.1.1 h.1.2 h.2.1.1 h.2.1.2

lemma linecond_empty (X : Data) (ν : ℤ) (Q : Vec) : LineCond X ν 0 (fun _ => (e1, ∅)) Q := by
  intro j q hq
  exact absurd hq (Finset.notMem_empty _)

lemma boxPts11_card : (boxPts 1 1).card = 24 := by
  have e : boxPts 1 1 = (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter
      (fun z => Int.gcd z.1 z.2 = 1) := by
    ext z
    rw [boxPts, mem_filter', Finset.mem_filter]
    unfold Primitive
    norm_num
  rw [e]
  decide

lemma ncount_single (X : Data) (k : Kern) :
    Ncount X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 24 := by
  unfold Ncount
  rw [filter_true_of_mem', boxPts11_card]
  intro Q hQ
  obtain ⟨hprod, -⟩ := mem_filter'.mp hQ
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
  have ha1' : (1:ℝ) ≤ (Q.1:ℝ) := Int.ceil_le.mp ha1
  have ha2' : (Q.1:ℝ) ≤ 16 * 1 := Int.le_floor.mp ha2
  have hb1' : (1:ℝ) ≤ (Q.2:ℝ) := Int.ceil_le.mp hb1
  have hb2' : (Q.2:ℝ) ≤ 2 * 1 := Int.le_floor.mp hb2
  refine ⟨vcond_box X k _ ?_ ?_ ?_ ?_, linecond_empty X 1 Q⟩ <;> simp only [div_one] <;> linarith

lemma vol_rootBox : MeasureTheory.volume rootBox = 15 := by
  change (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma mainN_single (X : Data) (k : Kern) :
    mainN X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 90 / Real.pi ^ 2 := by
  rw [mainN, vset_single, vol_rootBox, sitesOf_empty]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp
  field_simp
  norm_num

lemma pathBound_zero (ν : ℤ) (k : Kern) (A B T : ℝ) : PathBoundAt ν k A B T 0 := by
  intro s t0 r n z Dd a b _ _ _ _ hn1 hn2
  exfalso; omega

lemma nb1 : nbBound 0 0 0 0 = 6 := by decide
lemma nb2 : nbBound 1 1 1 1 = 9256 := by decide

lemma slab1 : slabErr 0 1 1 1 0 1 0 0 = 0 := by norm_num [slabErr]
lemma slab2 : slabErr 0 1 1 1 0 1 1 1 = 15 := by norm_num [slabErr]
lemma slab3 : slabErr 0 1 1 1 1 0 0 1 = 960 := by norm_num [slabErr]

lemma mass1 : massExpl 0 0 0 1 1 0 1 1 = 1 := by norm_num [massExpl]
lemma mass2 : massExpl 1 0 1 1 1 1 1 1 = 2916 := by norm_num [massExpl]

lemma primesOf_empty (X : Data) : primesOf X 0 (fun _ => (e1, ∅)) = ∅ := by
  rw [primesOf, sitesOf_empty]; rfl

lemma lambda_empty (X : Data) (q : ℕ) : lambdaOf X 0 (fun _ => (e1, ∅)) q = none := by
  unfold lambdaOf
  rw [dite_eq_right]
  rintro ⟨j, t, ht, _⟩
  exact absurd ht (Finset.notMem_empty _)

lemma mod1 : modulus ∅ = 1 := rfl
lemma mod2 : modulus {2, 3} = 6 := by decide
lemma mod3 : modulus {2, 3, 5} = 30 := by decide

lemma classes_empty (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)) : classes ∅ ν lam = Set.univ := by
  ext g; simp [classes]

lemma classes2 : Nat.card (classes {2} 1 (fun _ => none)) = 2 := by
  have e : classes {2} 1 (fun _ => none) = {g0 | ellP 2 1 (g0 0 0).val (g0 0 1).val = none} := by
    ext g0
    simp [classes]
  rw [e]
  change Nat.card {g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) //
    ellP 2 1 (g0 0 0).val (g0 0 1).val = none} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma lineCount1 :
    lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = 1 := by
  classical
  have hmem : ((2 : ℤ), (3 : ℤ)) ∈ boxPts 2 2 := by
    have h1 : ⌈(2:ℝ)⌉ = 2 := by norm_num
    have h2 : ⌊16 * (2:ℝ)⌋ = 32 := by norm_num
    have h3 : ⌊2 * (2:ℝ)⌋ = 4 := by norm_num
    unfold boxPts
    rw [h1, h2, h3, mem_filter']
    refine ⟨by decide, ?_⟩
    unfold Primitive; decide
  have hc : cOf (2, 3) = 1 := by norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  unfold lineCount
  rw [Finset.card_eq_one]
  refine ⟨(2, 3), ?_⟩
  ext ⟨u, v⟩
  rw [mem_filter', Finset.mem_singleton]
  constructor
  · rintro ⟨_, h1, h2, _, _⟩
    simp only [Set.mem_Icc] at h1 h2
    have hu : (u : ℝ) = 2 := by linarith [h1.1, h1.2]
    have hv : (v : ℝ) = 3 := by linarith [h2.1, h2.2]
    have hu' : u = 2 := by exact_mod_cast hu
    have hv' : v = 3 := by exact_mod_cast hv
    rw [hu', hv']
  · intro h
    rw [h]
    refine ⟨hmem, ?_, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · rw [hc]; norm_num
    · intro p hp; exact absurd hp (Finset.notMem_empty _)

lemma lineCount0 :
    lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) ∅ = 0 := by
  classical
  unfold lineCount
  rw [Finset.card_eq_zero, filter_eq_empty_iff']
  rintro Q - ⟨-, -, h, -⟩
  exact h

lemma tot1 : (7 : ℤ) / 0 = 0 := by norm_num
lemma tot2 : (-7 : ℤ) / 2 = -4 := by norm_num
lemma tot3 : (3 : ℝ) / 0 = 0 := by norm_num
lemma tot4 : (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
lemma tot5 : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 0
lemma tot6 : (⌊(-1 : ℝ)⌋ : ℤ) = -1 := by rw [Int.floor_eq_iff]; norm_num
lemma tot7 : (⌊(-1 : ℝ)⌋₊ : ℕ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
lemma tot8 : (⌈(-1 : ℝ)⌉₊ : ℕ) = 0 := Nat.ceil_eq_zero.mpr (by norm_num)
lemma tot9 : (⌈(3/2 : ℝ)⌉₊ : ℕ) = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num


theorem pins : RootDecomp479.DefsPins := by
  unfold RootDecomp479.DefsPins
  exact ⟨boxT_one_card, boxT_half, boxT_neg, wc_e1, wc_m35, det_wc23, rho_e1, rho_11,
    nodeSet_zero, pathV_zero, closedPaths_zero, closed_const, stepW_zero, pathW_zero, pathW_one,
    sitesOf_empty, coherent_empty, inw1, inw2, inw3, inw4, vcond_single, vset_single,
    cof32, cof53, cof17, cof00, cof_spec, linecond_empty, ncount_single, mainN_single,
    pathBound_zero, nb1, nb2, slab1, slab2, slab3, mass1, mass2, primesOf_empty, lambda_empty,
    mod1, mod2, mod3, classes_empty, classes2, lineCount1, lineCount0,
    tot1, tot2, tot3, tot4, tot5, tot6, tot7, tot8, tot9⟩


end RootDecompDefsProof500
end


-- 原模块 BZeroProof
section
/-! Zero pins and control, adapted from the graph-recorded audit proof. -/
open Engine Dirty Reg Count

namespace BZeroProof

/-- (a) Every pin of BZeroPins is true, so the conjunct of `B` is not a hidden falsity. -/
theorem pins : Engine.BZeroPins := by
  refine ⟨inv_zero, Real.zero_rpow (by norm_num), ?_, Real.rpow_one 0, ?_, ?_,
    ENNReal.ofReal_eq_zero.2 (by norm_num), ?_, ?_⟩
  · rw [Real.exp_zero, Real.one_rpow]
  · rw [Real.exp_zero]; simp
  · rw [Real.rpow_one]; simp
  · intro C; rw [Real.zero_rpow (by norm_num), mul_zero, ENNReal.ofReal_zero]
  · intro K0 hK0 X hX
    refine ⟨Real.exp_pos _, fun h => ?_⟩
    simp only [Engine.BFirst, h, Real.exp_zero, Real.one_rpow]

/-- (b) The zero control BZeroControl is true as stated. -/
theorem control : Engine.BZeroControl := by
  rintro X k G hY ⟨Dd, hom, h1, h2⟩ hT
  have hY02 : (1 : ℝ) ≤ k.Y ^ (0.2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have h := hT Dd hom h1 h2 1 le_rfl (by exact_mod_cast hY02)
  have hpos : 0 < k.Y ^ (-0.7 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h0 : Dirty.dZ (((1 : ℕ) : ℝ) * (Dd : ℝ) * 0) = 0 := by simp [Dirty.dZ]
  rw [h0] at h
  linarith

end BZeroProof
end


-- 原模块 EngineBParts
section
/-!
Helper statements for target B. Definitions and closed Props only.
All recorded definitions are imported unchanged. Proofs require a separate audit.
-/

namespace EngineBParts

open scoped BigOperators
open MeasureTheory Count Dirty Engine

/-- Actual omission choices, mapped to their natural products. -/
noncomputable def omissions (X : Data) (G : Finset (Site X)) : Finset ℕ := by
  classical
  exact (Fintype.piFinset (fun i : Fin X.K => G.filter (fun q => q.1 = i))).image
    (fun o => ∏ q ∈ G \ Finset.univ.image o, val (X := X) q)

/-- Distinct natural products DZ, without assuming that their representations are unique. -/
noncomputable def products (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) : Finset ℕ := by
  classical
  exact ((omissions X G).product (ZTuples X I m)).image
    (fun dy => dy.1 * ∏ i, dy.2 i)

/-- Saturated closed-sublevel bound; negative radii are included via ofReal. -/
def OneFrequency : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ δ : ℝ,
    (volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} ≤
      ENNReal.ofReal (min 1 (2 * δ))) ∧
    (1 / 2 ≤ δ → volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} = 1)

/-- Exact omission interface, positivity, counting, and the empty-list pin. -/
def OmissionCount : Prop :=
  (∀ (X : Data) (G : Finset (Site X)),
    (∀ d : ℕ, d ∈ omissions X G ↔ IsOmission X G d) ∧
    (∀ d ∈ omissions X G, 0 < d) ∧
    (Reg.IsG (setup X) G → (omissions X G).card ≤ (X.J + 1) ^ X.K)) ∧
  (∀ X : Data, omissions X ∅ = if X.K = 0 then {1} else ∅)

/-- Normalization, with zero-band factors left at zero rather than inverted away. -/
def TupleWeights : Prop :=
  (∀ (X : Data) (i : Fin X.K),
    0 ≤ Vb X i ∧
    (∑ p ∈ P X i, ((p : ℝ) * Vb X i)⁻¹) = if Vb X i = 0 then 0 else 1) ∧
  (∀ (X : Data) (I : Finset (Fin X.K)),
    (∀ x ∈ TfTuples X I, 0 < ∏ i, x i) ∧
    (∀ x ∈ TfTuples X I,
      0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) ∧
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
        (if Vb X i = 0 then (0 : ℝ) else 1) ∧
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) ≤ 1)

/-- The first-test union bound needs IsG and Y>=1, but no band formula. -/
def Test1Bound : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)),
    Reg.IsG (setup X) G → 1 ≤ k.Y →
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ≤
      ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ)))

/-- DZ pins and a deliberately loose 1/5 count exponent (1/6 is sufficient). -/
def ProductCount : Prop :=
  (∀ (X : Data) (G : Finset (Site X)) (m : Fin X.K),
    products X G ∅ m = omissions X G) ∧
  (∀ (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (m : Fin X.K) (a : ℕ),
    a ∈ products X G I m ↔
      ∃ d : ℕ, IsOmission X G d ∧
        ∃ y ∈ ZTuples X I m, a = d * ∏ i, y i) ∧
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    Real.exp (30 * (K0 : ℝ)) ≤ L →
    ∀ (X : Data) (hX : X.K = K0) (k : Kern) (G : Finset (Site X)),
      Reg.IsG (setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
      0 ≤ Real.log (BFirst K0 hK0 X hX) ∧
      (∀ i : Fin X.K, Real.log (BFirst K0 hK0 X hX) ≤ X.w i) ∧
      ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
        ((products X G I (I.max' hI)).card : ℝ) ≤ Real.exp (X.w (I.max' hI) / 5)

/-- Markov plus the finite union over I. M uniformly bounds each local envelope. -/
def Test2Markov : Prop :=
  ∀ (X : Data) (G : Finset (Site X)) (M : ℝ), 0 ≤ M →
    (∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
      200 * ((products X G I (I.max' hI)).card : ℝ) ^ 2 *
        Real.exp (-3 * X.w (I.max' hI) / 4) ≤ M) →
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ≤
      ENNReal.ofReal ((2 : ℝ) ^ X.K * M)

/-- Pure scalar arithmetic, with constants fixed before every varying parameter. -/
def Arithmetic : Prop :=
  (∀ w0 w N : ℝ, 0 ≤ N → w0 ≤ w → N ≤ Real.exp (w / 5) →
    200 * N ^ 2 * Real.exp (-3 * w / 4) ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0)) ∧
  ∀ (K0 : ℕ), 1 ≤ K0 → ∀ κ Cflat cY : ℝ,
    0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, 0 ≤ Cbad ∧ Real.exp (30 * (K0 : ℝ)) ≤ L0 ∧
      ∀ L : ℝ, L0 ≤ L → ∀ (J : ℕ) (w0 Y : ℝ),
        Cflat * Real.log L ≤ w0 → (J : ℝ) ≤ L ^ κ →
        1 ≤ Y → Real.exp w0 ≤ cY * Y →
        2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
          Cbad * (Real.exp w0) ^ (-(1 / 3 : ℝ))

end EngineBParts
end


-- 原模块 Frequency412
section
namespace EngineBProof412
open MeasureTheory Set Dirty

/-- Exact equality, strengthening the frozen upper bound at every real radius. -/
theorem frequency_measure (n : ℤ) (hn : n ≠ 0) (δ : ℝ) :
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} =
      ENNReal.ofReal (min 1 (2 * δ)) := by
  let f : ℝ → UnitAddCircle := fun r => n • (r : UnitAddCircle)
  have hmp : MeasurePreserving f (volume.restrict (Ico 0 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    exact (Measure.measurePreserving_zsmul volume hn).comp
      (by simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0))
  have hevent : f ⁻¹' Metric.closedBall (0 : UnitAddCircle) δ ∩ Ico 0 1 =
      {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      f, ← AddCircle.coe_zsmul, zsmul_eq_mul, UnitAddCircle.norm_eq,
      mem_Ico, mem_ofPred_eq, dZ]
    tauto
  have hm := hmp.measure_preimage (s := Metric.closedBall (0 : UnitAddCircle) δ)
    measurableSet_closedBall.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ico, hevent] at hm
  exact hm.trans (AddCircle.volume_closedBall (1 : ℝ) δ)

theorem oneFrequency : EngineBParts.OneFrequency := by
  intro n hn δ
  refine ⟨(frequency_measure n hn δ).le, ?_⟩
  intro hδ
  rw [frequency_measure n hn δ, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * δ)]
  exact ENNReal.ofReal_one

end EngineBProof412
end


-- 原模块 Omission412
section
namespace EngineBProof412
open scoped BigOperators
open Dirty EngineBParts

theorem omission_mem (X : Data) (G : Finset (Site X)) (d : ℕ) :
    d ∈ omissions X G ↔ IsOmission X G d := by
  classical
  simp only [omissions, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_filter,
    IsOmission]
  constructor
  · rintro ⟨o, ho, hd⟩
    exact ⟨o, ho, hd.symm⟩
  · rintro ⟨o, ho, hd⟩
    exact ⟨o, ho, hd.symm⟩

theorem omission_pos (X : Data) (G : Finset (Site X)) (d : ℕ)
    (hd : d ∈ omissions X G) : 0 < d := by
  classical
  obtain ⟨o, _, rfl⟩ := (omission_mem X G d).mp hd
  apply Finset.prod_pos
  intro q _
  exact (Finset.mem_filter.mp q.2.property).2.pos

theorem omission_card (X : Data) (G : Finset (Site X))
    (hG : Reg.IsG (setup X) G) : (omissions X G).card ≤ (X.J + 1) ^ X.K := by
  classical
  calc
    (omissions X G).card ≤
        (Fintype.piFinset (fun i : Fin X.K => G.filter (fun q => q.1 = i))).card :=
      Finset.card_image_le
    _ = ∏ i : Fin X.K, (G.filter (fun q => q.1 = i)).card := Fintype.card_piFinset _
    _ = ∏ _i : Fin X.K, (X.J + 1) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hG i
    _ = (X.J + 1) ^ X.K := by simp

theorem omission_empty (X : Data) : omissions X ∅ = if X.K = 0 then {1} else ∅ := by
  classical
  split_ifs with hK
  · haveI : IsEmpty (Fin X.K) := by rw [hK]; infer_instance
    ext d
    rw [omission_mem]
    simp only [IsOmission, Finset.empty_sdiff, Finset.prod_empty, Finset.mem_singleton]
    constructor
    · rintro ⟨o, _, hd⟩
      exact hd
    · intro hd
      exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, hd⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨o, ho, _⟩ := (omission_mem X ∅ d).mp hd
    exact Finset.notMem_empty _ (ho ⟨0, Nat.pos_of_ne_zero hK⟩).1

theorem omissionCount : EngineBParts.OmissionCount := by
  constructor
  · intro X G
    exact ⟨omission_mem X G, omission_pos X G, omission_card X G⟩
  · exact omission_empty

end EngineBProof412
end


-- 原模块 Test1Proof414
section
/-!
Proof of the frozen helper `EngineBParts.Test1Bound` (node n61) from the frozen helpers
`EngineBParts.OneFrequency` (n55) and `EngineBParts.OmissionCount` (n57), taken as hypotheses
in that order. Union bound of the paper line 949: the bad set lies in the union, over the
omission values `Dd ∈ omissions X G` and the naturals `ℓ ∈ [1, ⌊Y^0.2⌋₊]`, of the sublevel sets
`{r ∈ [0,1) : dZ ((ℓ Dd) r) ≤ Y^(-0.7)}`; each has measure at most `2 Y^(-0.7)` by OneFrequency
(frequency `ℓ Dd ≥ 1` by positivity of omissions); there are at most `(J+1)^K ⌊Y^0.2⌋₊` of them
(OmissionCount under IsG), and `⌊Y^0.2⌋₊ Y^(-0.7) ≤ Y^0.2 Y^(-0.7) = Y^(-1/2)` since `Y ≥ 1 > 0`.
The window `d0 ≤ Dd < 2 d0` is dropped (it only shrinks the set), so `d0 ≤ 0` needs no case.
-/

namespace EngineBProof414

open scoped BigOperators
open MeasureTheory Dirty Engine EngineBParts

/-- The sublevel set of one frequency `ℓ * Dd`, indexed by the pair `(Dd, ℓ)`. -/
def piece (Y : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((((p.2 * p.1 : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)}

/-- The bad set of the first test lies in the union of the pieces over omission values and `ℓ`. -/
theorem bad_subset (hOC : OmissionCount) (X : Data) (k : Kern) (G : Finset (Site X)) :
    {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ⊆
      ⋃ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), piece k.Y p := by
  intro r hr
  obtain ⟨h0, h1, hnot⟩ := hr
  unfold Test1r at hnot
  push Not at hnot
  obtain ⟨Dd, hDd, _, _, ℓ, hℓ1, hℓY, hdz⟩ := hnot
  refine Set.mem_iUnion₂.2 ⟨(Dd, ℓ), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_Icc]
    exact ⟨((hOC.1 X G).1 Dd).2 hDd, hℓ1, Nat.le_floor hℓY⟩
  · have hcast : ((((ℓ * Dd : ℕ) : ℤ) : ℝ) * r) = (ℓ : ℝ) * Dd * r := by
      push_cast; ring
    show 0 ≤ r ∧ r < 1 ∧ dZ ((((ℓ * Dd : ℕ) : ℤ) : ℝ) * r) ≤ k.Y ^ (-0.7 : ℝ)
    rw [hcast]
    exact ⟨h0, h1, hdz⟩

/-- Each piece with `Dd` an omission value and `1 ≤ ℓ` has measure at most `2 Y^(-0.7)`. -/
theorem piece_le (hOF : OneFrequency) (hOC : OmissionCount) (X : Data) (k : Kern)
    (G : Finset (Site X)) (p : ℕ × ℕ)
    (hp : p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)) :
    volume (piece k.Y p) ≤ ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) := by
  rw [Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨hp1, hp2, _⟩ := hp
  have hd : 0 < p.1 := (hOC.1 X G).2.1 p.1 hp1
  have hn : (((p.2 * p.1 : ℕ) : ℤ)) ≠ 0 := by
    have : 0 < p.2 * p.1 := Nat.mul_pos (by omega) hd
    exact_mod_cast this.ne'
  calc volume (piece k.Y p)
      ≤ ENNReal.ofReal (min 1 (2 * k.Y ^ (-0.7 : ℝ))) := (hOF _ hn _).1
    _ ≤ ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- `⌊Y^0.2⌋₊`-many `ℓ` times at most `(J+1)^K` omission values. -/
theorem card_le (hOC : OmissionCount) (X : Data) (k : Kern) (G : Finset (Site X))
    (hG : Reg.IsG (setup X) G) (hY0 : 0 < k.Y) :
    (((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) ≤
      ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (0.2 : ℝ) := by
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  have h1 : ((omissions X G).card : ℝ) ≤ ((X.J + 1 : ℕ) : ℝ) ^ X.K := by
    exact_mod_cast (hOC.1 X G).2.2 hG
  have h2 : ((⌊k.Y ^ (0.2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ k.Y ^ (0.2 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hY0.le _)
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

/-- `Y^0.2 Y^(-0.7) = Y^(-1/2)` for `Y > 0`. -/
theorem rpow_combine (Y : ℝ) (hY0 : 0 < Y) :
    Y ^ (0.2 : ℝ) * Y ^ (-0.7 : ℝ) = Y ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_add hY0]
  congr 1
  norm_num

/-- n61: `Test1Bound` from n55 `OneFrequency` and n57 `OmissionCount`. -/
theorem test1Bound (hOF : OneFrequency) (hOC : OmissionCount) : Test1Bound := by
  intro X k G hG hY
  classical
  have hY0 : 0 < k.Y := lt_of_lt_of_le one_pos hY
  have hδ0 : 0 ≤ k.Y ^ (-0.7 : ℝ) := Real.rpow_nonneg hY0.le _
  calc volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r}
      ≤ volume (⋃ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), piece k.Y p) :=
        measure_mono (bad_subset hOC X k G)
    _ ≤ ∑ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), volume (piece k.Y p) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊),
          ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) :=
        Finset.sum_le_sum (fun p hp => piece_le hOF hOC X k G p hp)
    _ = ENNReal.ofReal
          ((((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) *
            (2 * k.Y ^ (-0.7 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        calc (((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) *
              (2 * k.Y ^ (-0.7 : ℝ))
            ≤ (((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (0.2 : ℝ)) * (2 * k.Y ^ (-0.7 : ℝ)) :=
              mul_le_mul_of_nonneg_right (card_le hOC X k G hG hY0) (by positivity)
          _ = 2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * (k.Y ^ (0.2 : ℝ) * k.Y ^ (-0.7 : ℝ)) := by ring
          _ = 2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ)) := by
              rw [rpow_combine k.Y hY0]

end EngineBProof414
end


-- 原模块 ProductCount416
section
/-!
Proof of the frozen helper `EngineBParts.ProductCount` (node n63), stated in
`EngineBParts.lean` (sha256 f5bc97fe...f696a2). The only hypothesis is the frozen statement
`EngineBParts.OmissionCount` (node n57, closed), passed to the gate with `--uses n57`.
Nothing here restates a frozen definition.

Conjunct 3, the count. With m = max I, w_i ≥ Cflat log L ≥ 0 for every band, and U5:
 card (products X G I m) ≤ card (omissions X G) * card (ZTuples X I m)
 ≤ (J+1)^K0 * ∏_{i ∈ I \ {m}} ⌊e^{c w_i}⌋₊
 ≤ e^{w_m/30} * e^{c ∑_{i ∈ I \ {m}} w_i}
 ≤ e^{w_m/30} * e^{w_m/7} ≤ e^{w_m/5}.
* 7 c ∑_{i ∈ s} w_i ≤ w_m for every s whose elements are all < m: induction on s from its
 maximum a, using 7 c w_a + w_a ≤ 8 c w_a ≤ w_{a+1} ≤ w_m (U5, c ≥ 2, w ≥ 0, monotonicity).
* (J+1)^K0 ≤ (e L^κ)^K0 = e^{K0 + K0 κ log L} ≤ e^{w_m/30}, from (30 κ K0 + 1) log L ≤ w_m and
 log L ≥ 30 K0.
* band i ⊆ [1, ⌊e^{c w_i}⌋₊] because its elements are primes below ⌊e^{c w_i}⌋₊ + 1.
-/

namespace EngineBProof416

open scoped BigOperators
open Dirty Engine EngineBParts

/-- The tuples of the empty list: only the constant tuple 1. -/
theorem ztuples_empty (X : Data) (m : Fin X.K) : ZTuples X ∅ m = {fun _ => 1} := by
  ext y
  simp only [ZTuples, Fintype.mem_piFinset, Finset.notMem_empty, false_and, ite_false,
    Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

/-- Conjunct 1: at the empty list the products are the omission products. -/
theorem products_empty (X : Data) (G : Finset (Site X)) (m : Fin X.K) :
    products X G ∅ m = omissions X G := by
  classical
  ext a
  simp only [products, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product,
    ztuples_empty, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨d, y, ⟨hd, rfl⟩, rfl⟩
    simpa using hd
  · intro ha
    exact ⟨a, fun _ => 1, ⟨ha, rfl⟩, by simp⟩

/-- Conjunct 2: membership in the products. -/
theorem products_mem (hO : OmissionCount) (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) (a : ℕ) :
    a ∈ products X G I m ↔
      ∃ d : ℕ, IsOmission X G d ∧ ∃ y ∈ ZTuples X I m, a = d * ∏ i, y i := by
  classical
  simp only [products, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨d, y, ⟨hd, hy⟩, rfl⟩
    exact ⟨d, ((hO.1 X G).1 d).1 hd, y, hy, rfl⟩
  · rintro ⟨d, hd, y, hy, rfl⟩
    exact ⟨d, y, ⟨((hO.1 X G).1 d).2 hd, hy⟩, rfl⟩

/-- Conjunct 3: the start is nonnegative and least, and the count. -/
theorem count (hO : OmissionCount) : ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    Real.exp (30 * (K0 : ℝ)) ≤ L →
    ∀ (X : Data) (hX : X.K = K0) (k : Kern) (G : Finset (Site X)),
      Reg.IsG (setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
      0 ≤ Real.log (BFirst K0 hK0 X hX) ∧
      (∀ i : Fin X.K, Real.log (BFirst K0 hK0 X hX) ≤ X.w i) ∧
      ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
        ((products X G I (I.max' hI)).card : ℝ) ≤ Real.exp (X.w (I.max' hI) / 5) := by
  intro K0 hK0 c κ Cflat cY L hc hκ hC _hcY hL X hX k G hG hB
  obtain ⟨hband, hU5, hstart, hJ, -, -⟩ := hB
  -- scalar facts
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlogL : 30 * (K0 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hCpos : 0 ≤ Cflat := by nlinarith
  have hw0 : ∀ i, 0 ≤ X.w i := fun i => le_trans (mul_nonneg hCpos hlogL0) (hstart i)
  -- w is monotone along Fin X.K
  have hstep : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → X.w i ≤ X.w j := by
    intro i j hij
    have h1 := hU5 i j hij
    have h2 := hw0 i
    nlinarith
  have hmono : ∀ i j : Fin X.K, i ≤ j → X.w i ≤ X.w j := by
    have key : ∀ (n : ℕ) (i j : Fin X.K), (j : ℕ) = (i : ℕ) + n → X.w i ≤ X.w j := by
      intro n
      induction n with
      | zero =>
        intro i j h
        have hij : i = j := Fin.ext (by omega)
        rw [hij]
      | succ n ih =>
        intro i j h
        have hj := j.isLt
        have hlt : (i : ℕ) + n < X.K := by omega
        exact le_trans (ih i ⟨(i : ℕ) + n, hlt⟩ rfl)
          (hstep _ j (by show (i : ℕ) + n + 1 = (j : ℕ); omega))
    intro i j hij
    have hv : (i : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp hij
    exact key ((j : ℕ) - (i : ℕ)) i j (by omega)
  -- the first band's start
  have hBF : Real.log (BFirst K0 hK0 X hX) = X.w ⟨0, by omega⟩ := by
    rw [show BFirst K0 hK0 X hX = Real.exp (X.w ⟨0, by omega⟩) from rfl, Real.log_exp]
  refine ⟨?_, ?_, ?_⟩
  · rw [hBF]; exact hw0 _
  · intro i
    rw [hBF]
    exact hmono _ _ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  · intro I hI
    -- 7 c ∑_{i ∈ s} w_i ≤ w_m whenever every element of s is below m
    have hgeo : ∀ s : Finset (Fin X.K), ∀ m : Fin X.K, (∀ i ∈ s, i < m) →
        7 * c * ∑ i ∈ s, X.w i ≤ X.w m := by
      intro s
      induction s using Finset.induction_on_max with
      | empty =>
        intro m _
        simp only [Finset.sum_empty, mul_zero]
        exact hw0 m
      | insert a s ha ih =>
        intro m hm
        have ham : a < m := hm a (Finset.mem_insert_self a s)
        have has : a ∉ s := fun h => lt_irrefl a (ha a h)
        rw [Finset.sum_insert has]
        have h1 := ih a ha
        have hamv : (a : ℕ) < (m : ℕ) := Fin.lt_def.mp ham
        have hmK := m.isLt
        have hsucc : (a : ℕ) + 1 < X.K := by omega
        have h2 := hU5 a ⟨(a : ℕ) + 1, hsucc⟩ rfl
        have h3 := hmono ⟨(a : ℕ) + 1, hsucc⟩ m
          (Fin.le_iff_val_le_val.mpr (by show (a : ℕ) + 1 ≤ (m : ℕ); omega))
        have h4 := hw0 a
        have h5 : 0 ≤ (c - 2) * X.w a := mul_nonneg (by linarith) h4
        nlinarith
    have hm_lt : ∀ i ∈ I.erase (I.max' hI), i < I.max' hI := fun i hi =>
      lt_of_le_of_ne (I.le_max' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    have hSc : c * ∑ i ∈ I.erase (I.max' hI), X.w i ≤ X.w (I.max' hI) / 7 := by
      have h := hgeo (I.erase (I.max' hI)) (I.max' hI) hm_lt
      linarith
    -- each band has at most ⌊e^{c w_i}⌋₊ ≤ e^{c w_i} primes
    have hPcard : ∀ i : Fin X.K, ((P X i).card : ℝ) ≤ Real.exp (c * X.w i) := by
      intro i
      have hsub : P X i ⊆ Finset.Icc 1 ⌊Real.exp (c * X.w i)⌋₊ := by
        intro p hp
        simp only [P, Finset.mem_filter] at hp
        have hp2 := hp.1
        rw [hband i] at hp2
        simp only [Finset.mem_filter, Finset.mem_range] at hp2
        rw [Finset.mem_Icc]
        exact ⟨hp.2.one_lt.le, Nat.lt_add_one_iff.mp hp2.1⟩
      have h1 : (P X i).card ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
        have h := Finset.card_le_card hsub
        simpa using h
      calc ((P X i).card : ℝ) ≤ ((⌊Real.exp (c * X.w i)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ Real.exp (c * X.w i) := Nat.floor_le (Real.exp_pos _).le
    -- the tuples of I \ {m}
    have hZ : ((ZTuples X I (I.max' hI)).card : ℝ) ≤
        Real.exp (c * ∑ i ∈ I.erase (I.max' hI), X.w i) := by
      have hfilter : (Finset.univ.filter (fun i : Fin X.K => i ∈ I ∧ i ≠ I.max' hI)) =
          I.erase (I.max' hI) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact and_comm
      have hsum : c * ∑ i ∈ I.erase (I.max' hI), X.w i =
          ∑ i : Fin X.K, (if i ∈ I ∧ i ≠ I.max' hI then c * X.w i else 0) := by
        rw [Finset.mul_sum, ← hfilter, Finset.sum_filter]
      rw [hsum, Real.exp_sum]
      unfold ZTuples
      rw [Fintype.card_piFinset, Nat.cast_prod]
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        split_ifs with h
        · exact hPcard i
        · simp
    -- (J+1)^K0 ≤ e^{w_m/30}
    have hJK : ((X.J : ℝ) + 1) ^ K0 ≤ Real.exp (X.w (I.max' hI) / 30) := by
      have hw := hstart (I.max' hI)
      have h1 : (30 * κ * (K0 : ℝ) + 1) * Real.log L ≤ Cflat * Real.log L :=
        mul_le_mul_of_nonneg_right hC hlogL0
      have hexp : (K0 : ℝ) * 1 + (K0 : ℝ) * (Real.log L * κ) ≤ X.w (I.max' hI) / 30 := by
        nlinarith
      have hLk : L ^ κ = Real.exp (Real.log L * κ) := Real.rpow_def_of_pos hLpos κ
      have hLk1 : 1 ≤ L ^ κ := by
        rw [hLk]; exact Real.one_le_exp (mul_nonneg hlogL0 hκ.le)
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hJ1 : (X.J : ℝ) + 1 ≤ Real.exp 1 * Real.exp (Real.log L * κ) := by
        rw [← hLk]
        nlinarith [mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ L ^ κ)]
      calc ((X.J : ℝ) + 1) ^ K0 ≤ (Real.exp 1 * Real.exp (Real.log L * κ)) ^ K0 :=
            pow_le_pow_left₀ (by positivity) hJ1 K0
        _ = Real.exp ((K0 : ℝ) * 1 + (K0 : ℝ) * (Real.log L * κ)) := by
            rw [mul_pow, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
        _ ≤ Real.exp (X.w (I.max' hI) / 30) := Real.exp_le_exp.mpr hexp
    -- the omission products
    have hom : ((omissions X G).card : ℝ) ≤ ((X.J : ℝ) + 1) ^ K0 := by
      have h := (hO.1 X G).2.2 hG
      rw [hX] at h
      exact_mod_cast h
    have hprod : (products X G I (I.max' hI)).card ≤
        (omissions X G).card * (ZTuples X I (I.max' hI)).card := by
      classical
      unfold products
      exact Finset.card_image_le.trans (Finset.card_product _ _).le
    have hwm := hw0 (I.max' hI)
    calc ((products X G I (I.max' hI)).card : ℝ)
        ≤ ((omissions X G).card : ℝ) * ((ZTuples X I (I.max' hI)).card : ℝ) := by
          exact_mod_cast hprod
      _ ≤ ((X.J : ℝ) + 1) ^ K0 * Real.exp (c * ∑ i ∈ I.erase (I.max' hI), X.w i) :=
          mul_le_mul hom hZ (by positivity) (by positivity)
      _ ≤ Real.exp (X.w (I.max' hI) / 30) * Real.exp (X.w (I.max' hI) / 7) :=
          mul_le_mul hJK (Real.exp_le_exp.mpr hSc) (by positivity) (by positivity)
      _ = Real.exp (X.w (I.max' hI) / 30 + X.w (I.max' hI) / 7) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (X.w (I.max' hI) / 5) := Real.exp_le_exp.mpr (by linarith)

/-- The frozen helper, exactly as stated, from `OmissionCount` (node n57). -/
theorem productCount (hO : OmissionCount) : ProductCount :=
  ⟨products_empty, products_mem hO, count hO⟩

end EngineBProof416
end


-- 原模块 EngineBTuple413
section
open scoped BigOperators
open Dirty

namespace EngineBTuple413

theorem band_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  exact Finset.sum_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))

theorem band_mass (X : Data) (i : Fin X.K) :
    (∑ p ∈ P X i, ((p : ℝ) * Vb X i)⁻¹) = if Vb X i = 0 then 0 else 1 := by
  classical
  by_cases h : Vb X i = 0
  · simp [h]
  · simp only [ite_eq_right h, mul_inv_rev]
    rw [← Finset.mul_sum]
    have he : (∑ p ∈ P X i, (p : ℝ)⁻¹) = Vb X i := by simp [Vb, one_div]
    rw [he, inv_mul_cancel₀ h]

theorem tuple_pos (X : Data) (I : Finset (Fin X.K))
    (x : Fin X.K → ℕ) (hx : x ∈ TfTuples X I) : 0 < ∏ i, x i := by
  classical
  apply Finset.prod_pos
  intro i _
  have hi := Fintype.mem_piFinset.mp hx i
  by_cases h : i ∈ I
  · have : x i = 1 := Finset.mem_singleton.mp (by simpa [h] using hi)
    simp [this]
  · have hip : x i ∈ P X i := by simpa [h] using hi
    exact (Finset.mem_filter.mp hip).2.pos

theorem weight_nonneg (X : Data) (I : Finset (Fin X.K)) (x : Fin X.K → ℕ) :
    0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹ := by
  apply Finset.prod_nonneg
  intro i _
  exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (band_nonneg X i))

theorem tuple_mass (X : Data) (I : Finset (Fin X.K)) :
    (∑ x ∈ TfTuples X I,
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
        (if Vb X i = 0 then (0 : ℝ) else 1) := by
  classical
  let g : Fin X.K → ℕ → ℝ := fun i p => if i ∈ I then 1 else ((p : ℝ) * Vb X i)⁻¹
  have hp (x : Fin X.K → ℕ) :
      (∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹) =
        ∏ i, g i (x i) := by
    simp [g, Finset.prod_filter, ite_not]
  simp_rw [hp]
  rw [TfTuples, ← Finset.prod_univ_sum]
  have hi (i : Fin X.K) :
      (∑ p ∈ (if i ∈ I then ({1} : Finset ℕ) else P X i), g i p) =
        if i ∈ I then 1 else (if Vb X i = 0 then 0 else 1) := by
    by_cases h : i ∈ I
    · simp [h, g]
    · simpa [h, g] using band_mass X i
  simp_rw [hi]
  simp [Finset.prod_filter, ite_not]

theorem main : EngineBParts.TupleWeights := by
  classical
  refine ⟨fun X i => ⟨band_nonneg X i, band_mass X i⟩, ?_⟩
  intro X I
  refine ⟨fun x hx => tuple_pos X I x hx, fun x _ => weight_nonneg X I x,
    tuple_mass X I, ?_⟩
  rw [tuple_mass X I]
  apply Finset.prod_le_one₀
  · intro i _
    split_ifs <;> norm_num
  · intro i _
    split_ifs <;> norm_num

end EngineBTuple413
end


-- 原模块 EngineBMarkovTools413
section
open scoped BigOperators ENNReal
open MeasureTheory Set Dirty

namespace EngineBMarkov413

attribute [local instance] Classical.propDecidable

theorem measurable_dZ : Measurable dZ := by
  change Measurable (fun x : ℝ => |x - (round x : ℝ)|)
  simp_rw [round_eq]
  fun_prop

theorem weighted_markov {α : Type*} (T : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ T, 0 ≤ w x) (hmass : ∑ x ∈ T, w x ≤ 1)
    (s : α → Set ℝ) (hs : ∀ x ∈ T, MeasurableSet (s x))
    (B τ : ℝ) (hτ : 0 < τ)
    (hb : ∀ x ∈ T, volume (s x) ≤ ENNReal.ofReal B) :
    volume {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ≤
      ENNReal.ofReal (B / τ) := by
  classical
  let f : ℝ → ℝ≥0∞ := fun r => ∑ x ∈ T, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r
  have hf : Measurable f := by
    exact Finset.measurable_sum T fun x hx => measurable_const.indicator (hs x hx)
  have he (r : ℝ) :
      ENNReal.ofReal (∑ x ∈ T.filter (fun x => r ∈ s x), w x) = f r := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x hx => hw x (Finset.mem_filter.mp hx).1)]
    simp only [f, Finset.sum_filter, Set.indicator_apply]
  have hsub : {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ⊆
      {r : ℝ | ENNReal.ofReal τ ≤ f r} := by
    intro r hr
    change ENNReal.ofReal τ ≤ f r
    rw [← he r]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hr)
  have hint : (∫⁻ r, f r) ≤ ENNReal.ofReal B := by
    rw [show (∫⁻ r, f r) = ∑ x ∈ T,
      ∫⁻ r, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r from
        lintegral_finsetSum T (fun x hx => measurable_const.indicator (hs x hx))]
    rw [show (∑ x ∈ T, ∫⁻ r, (s x).indicator (fun _ => ENNReal.ofReal (w x)) r) =
      ∑ x ∈ T, ENNReal.ofReal (w x) * volume (s x) from
      Finset.sum_congr rfl (fun x hx => lintegral_indicator_const (hs x hx) _)]
    calc
      (∑ x ∈ T, ENNReal.ofReal (w x) * volume (s x)) ≤
          ∑ x ∈ T, ENNReal.ofReal (w x) * ENNReal.ofReal B :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_right (hb x hx) _)
      _ = ENNReal.ofReal (∑ x ∈ T, w x) * ENNReal.ofReal B := by
        rw [ENNReal.ofReal_sum_of_nonneg hw, Finset.sum_mul]
      _ ≤ 1 * ENNReal.ofReal B :=
        mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hmass) _
      _ = ENNReal.ofReal B := one_mul _
  calc
    volume {r : ℝ | τ < ∑ x ∈ T.filter (fun x => r ∈ s x), w x} ≤
        volume {r : ℝ | ENNReal.ofReal τ ≤ f r} := measure_mono hsub
    _ ≤ (∫⁻ r, f r) / ENNReal.ofReal τ :=
      meas_ge_le_lintegral_div hf.aemeasurable (by simpa using hτ) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal τ := ENNReal.div_le_div_right hint _
    _ = ENNReal.ofReal (B / τ) := (ENNReal.ofReal_div_of_pos hτ).symm

noncomputable def pairEvent (n : ℤ) (δ : ℝ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((n : ℝ) * r) ≤ δ}

theorem pairEvent_measurable (n : ℤ) (δ : ℝ) : MeasurableSet (pairEvent n δ) := by
  exact measurableSet_Ici.inter (measurableSet_Iio.inter
    (measurableSet_le (measurable_dZ.comp (measurable_const.mul measurable_id)) measurable_const))

noncomputable def tupleEvent (S : Finset ℕ) (t : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ a ∈ S, ⋃ b ∈ S, if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ

theorem tupleEvent_measurable (S : Finset ℕ) (t : ℕ) (δ : ℝ) :
    MeasurableSet (tupleEvent S t δ) := by
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iUnion
  intro _
  split_ifs
  · exact MeasurableSet.empty
  · exact pairEvent_measurable _ _

theorem tupleEvent_bound (hfreq : EngineBParts.OneFrequency)
    (S : Finset ℕ) (t : ℕ) (ht : 0 < t) (δ : ℝ) :
    volume (tupleEvent S t δ) ≤ ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 * δ)) := by
  classical
  have hb (a b : ℕ) :
      volume (if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) ≤
        ENNReal.ofReal (2 * δ) := by
    split_ifs with h
    · simp
    · have hn : ((a : ℤ) - b) * t ≠ 0 := by
        apply mul_ne_zero
        · exact sub_ne_zero.mpr (by exact_mod_cast h)
        · exact_mod_cast ht.ne'
      exact (hfreq _ hn δ).1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  calc
    volume (tupleEvent S t δ) ≤ ∑ a ∈ S,
        volume (⋃ b ∈ S, if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ S,
        volume (if a = b then ∅ else pairEvent (((a : ℤ) - b) * t) δ) :=
      Finset.sum_le_sum (fun a _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ENNReal.ofReal (2 * δ) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hb a b))
    _ = ENNReal.ofReal ((S.card : ℝ) ^ 2 * (2 * δ)) := by
      simp [Finset.sum_const, nsmul_eq_mul, pow_two, ENNReal.ofReal_mul, mul_assoc]

end EngineBMarkov413
end


-- 原模块 EngineBMarkov413
section
open scoped BigOperators ENNReal
open MeasureTheory Set Dirty Engine EngineBParts

namespace EngineBMarkov413

noncomputable def tupleWeight (X : Data) (I : Finset (Fin X.K)) (x : Fin X.K → ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹

noncomputable def exceptional (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) (r : ℝ) : Finset (Fin X.K → ℕ) := by
  classical
  exact (TfTuples X I).filter (fun x =>
    r ∈ tupleEvent (products X G I m) (∏ i, x i) (100 * Real.exp (-X.w m)))

noncomputable def localBad (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) : Set ℝ :=
  {r | Real.exp (-X.w m / 4) < ∑ x ∈ exceptional X G I m r, tupleWeight X I x}

theorem local_bound (hfreq : OneFrequency) (hweights : TupleWeights)
    (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (m : Fin X.K) :
    volume (localBad X G I m) ≤
      ENNReal.ofReal (200 * ((products X G I m).card : ℝ) ^ 2 *
        Real.exp (-3 * X.w m / 4)) := by
  let S := products X G I m
  have h := weighted_markov (TfTuples X I) (tupleWeight X I)
    (hweights.2 X I).2.1 (hweights.2 X I).2.2.2
    (fun x => tupleEvent S (∏ i, x i) (100 * Real.exp (-X.w m)))
    (fun x _ => tupleEvent_measurable _ _ _)
    ((S.card : ℝ) ^ 2 * (2 * (100 * Real.exp (-X.w m))))
    (Real.exp (-X.w m / 4)) (Real.exp_pos _)
    (fun x hx => tupleEvent_bound hfreq S _ ((hweights.2 X I).1 x hx) _)
  have he : ((S.card : ℝ) ^ 2 * (2 * (100 * Real.exp (-X.w m)))) /
      Real.exp (-X.w m / 4) =
      200 * (S.card : ℝ) ^ 2 * Real.exp (-3 * X.w m / 4) := by
    calc
      _ = 200 * (S.card : ℝ) ^ 2 *
          (Real.exp (-X.w m) / Real.exp (-X.w m / 4)) := by ring
      _ = _ := by
        rw [← Real.exp_sub]
        congr 2
        ring
  rw [he] at h
  exact h

theorem good_outside (hom : OmissionCount)
    (X : Data) (G : Finset (Site X)) (I : Finset (Fin X.K)) (hI : I.Nonempty)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : r ∉ localBad X G I (I.max' hI)) :
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-X.w (I.max' hI) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E →
        ∀ Dd Dd' : ℕ, IsOmission X G Dd → IsOmission X G Dd' →
        ∀ y ∈ ZTuples X I (I.max' hI), ∀ y' ∈ ZTuples X I (I.max' hI),
          Dd * ∏ i, y i ≠ Dd' * ∏ i, y' i →
            100 * Real.exp (-X.w (I.max' hI)) ≤
              dZ ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
                (∏ i, x i : ℕ) * r) := by
  classical
  refine ⟨exceptional X G I (I.max' hI) r, Finset.filter_subset _ _, ?_, ?_⟩
  · exact le_of_not_gt hr
  · intro x hx hxe Dd Dd' hD hD' y hy y' hy' hne
    by_contra hlt
    apply hxe
    apply Finset.mem_filter.mpr
    refine ⟨hx, ?_⟩
    have ha : Dd * ∏ i, y i ∈ products X G I (I.max' hI) := by
      exact Finset.mem_image.mpr ⟨(Dd, y),
        Finset.mem_product.mpr ⟨((hom.1 X G).1 Dd).mpr hD, hy⟩, rfl⟩
    have hb : Dd' * ∏ i, y' i ∈ products X G I (I.max' hI) := by
      exact Finset.mem_image.mpr ⟨(Dd', y'),
        Finset.mem_product.mpr ⟨((hom.1 X G).1 Dd').mpr hD', hy'⟩, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨Dd * ∏ i, y i, Set.mem_iUnion.mpr ⟨ha, ?_⟩⟩
    apply Set.mem_iUnion.mpr
    refine ⟨Dd' * ∏ i, y' i, Set.mem_iUnion.mpr ⟨hb, ?_⟩⟩
    simp only [ite_eq_right hne]
    refine ⟨hr0, hr1, ?_⟩
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_assoc] using
      (le_of_lt (lt_of_not_ge hlt))

theorem main (hfreq : OneFrequency) (hom : OmissionCount) (hweights : TupleWeights) :
    Test2Markov := by
  classical
  intro X G M _hM hlocal
  let b : Finset (Fin X.K) → Set ℝ := fun I =>
    if hI : I.Nonempty then localBad X G I (I.max' hI) else ∅
  have hsub : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ⊆ ⋃ I, b I := by
    intro r hr
    by_contra hn
    apply hr.2.2
    intro I hI
    apply good_outside hom X G I hI r hr.1 hr.2.1
    intro hbad
    exact hn (Set.mem_iUnion.mpr ⟨I, by simpa [b, hI] using hbad⟩)
  have hb (I : Finset (Fin X.K)) : volume (b I) ≤ ENNReal.ofReal M := by
    by_cases hI : I.Nonempty
    · simpa [b, hI] using
        (local_bound hfreq hweights X G I (I.max' hI)).trans
          (ENNReal.ofReal_le_ofReal (hlocal I hI))
    · simp [b, hI]
  calc
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} ≤ volume (⋃ I, b I) :=
      measure_mono hsub
    _ ≤ ∑ I, volume (b I) := measure_iUnion_fintype_le volume b
    _ ≤ ∑ I : Finset (Fin X.K), ENNReal.ofReal M := Finset.sum_le_sum (fun I _ => hb I)
    _ = ENNReal.ofReal ((2 : ℝ) ^ X.K * M) := by
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul]

end EngineBMarkov413
end


-- 原模块 EngineBArith411
section
/-!
Proof of the frozen helper `EngineBParts.Arithmetic` (node n66), stated in
`EngineBParts.lean` (sha256 f5bc97fe...f696a2). Nothing here restates a frozen definition.

Witnesses for conjunct 2 (chosen after K0, κ, Cflat, cY, before L, J, w0, Y):
 L0 = exp (30 K0)
 Cbad = 2 * 2^K0 * exp (log cY / 2) + 200 * 2^K0 (exp (log cY / 2) = sqrt cY for cY > 0)
-/

namespace EngineBArith411

/-- Conjunct 1: `N^2 ≤ exp (2w/5)`, `2/5 - 3/4 = -7/20`, and `w0 ≤ w`. -/
theorem conj1 : ∀ w0 w N : ℝ, 0 ≤ N → w0 ≤ w → N ≤ Real.exp (w / 5) →
    200 * N ^ 2 * Real.exp (-3 * w / 4) ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0) := by
  intro w0 w N hN hw hNe
  have h1 : N ^ 2 ≤ Real.exp (w / 5) ^ 2 := pow_le_pow_left₀ hN hNe 2
  have h2 : Real.exp (w / 5) ^ 2 * Real.exp (-3 * w / 4) ≤ Real.exp (-(7 / 20 : ℝ) * w0) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h3 : N ^ 2 * Real.exp (-3 * w / 4) ≤ Real.exp (w / 5) ^ 2 * Real.exp (-3 * w / 4) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  calc 200 * N ^ 2 * Real.exp (-3 * w / 4) = 200 * (N ^ 2 * Real.exp (-3 * w / 4)) := by ring
    _ ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0) :=
      mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num)

/-- Conjunct 2, with the explicit witnesses above. -/
theorem conj2 : ∀ (K0 : ℕ), 1 ≤ K0 → ∀ κ Cflat cY : ℝ,
    0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, 0 ≤ Cbad ∧ Real.exp (30 * (K0 : ℝ)) ≤ L0 ∧
      ∀ L : ℝ, L0 ≤ L → ∀ (J : ℕ) (w0 Y : ℝ),
        Cflat * Real.log L ≤ w0 → (J : ℝ) ≤ L ^ κ →
        1 ≤ Y → Real.exp w0 ≤ cY * Y →
        2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
          Cbad * (Real.exp w0) ^ (-(1 / 3 : ℝ)) := by
  intro K0 hK0 κ Cflat cY hκ hC hcY
  refine ⟨2 * 2 ^ K0 * Real.exp (Real.log cY / 2) + 200 * 2 ^ K0, Real.exp (30 * (K0 : ℝ)),
    by positivity, le_refl _, ?_⟩
  intro L hL J w0 Y hw0 hJ hY hYc
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlogL : 30 * (K0 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hCpos : 0 ≤ Cflat := by nlinarith
  have hw0 : 0 ≤ w0 := le_trans (mul_nonneg hCpos hlogL0) hw0
  -- κ K0 log L ≤ w0 / 30, from (30 κ K0 + 1) log L ≤ Cflat log L ≤ w0 and log L ≥ 0
  have hexp : (K0 : ℝ) * (Real.log L * κ) ≤ w0 / 30 := by
    have h1 : (30 * κ * (K0 : ℝ) + 1) * Real.log L ≤ Cflat * Real.log L :=
      mul_le_mul_of_nonneg_right hC hlogL0
    nlinarith
  -- L ^ κ in exponential form, and J + 1 ≤ 2 L ^ κ
  have hLk : L ^ κ = Real.exp (Real.log L * κ) := Real.rpow_def_of_pos hLpos κ
  have hLk1 : 1 ≤ L ^ κ := by
    rw [hLk]; exact Real.one_le_exp (mul_nonneg hlogL0 hκ.le)
  have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (Real.log L * κ) := by
    rw [← hLk]; push_cast; linarith
  have hJK : ((J + 1 : ℕ) : ℝ) ^ K0 ≤ 2 ^ K0 * Real.exp (w0 / 30) := by
    calc ((J + 1 : ℕ) : ℝ) ^ K0 ≤ (2 * Real.exp (Real.log L * κ)) ^ K0 :=
          pow_le_pow_left₀ (by positivity) hJ1 K0
      _ = 2 ^ K0 * Real.exp ((K0 : ℝ) * (Real.log L * κ)) := by
          rw [mul_pow, Real.exp_nat_mul]
      _ ≤ 2 ^ K0 * Real.exp (w0 / 30) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  -- Y ^ (-1/2) ≤ sqrt cY * exp (-w0/2), in exponential form
  have hYpos : 0 < Y := by linarith
  have hlogY : w0 - Real.log cY ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos w0) hYc
    rw [Real.log_exp, Real.log_mul hcY.ne' hYpos.ne'] at h
    linarith
  have hYr : Y ^ (-(1 / 2 : ℝ)) ≤ Real.exp ((Real.log cY - w0) / 2) := by
    rw [Real.rpow_def_of_pos hYpos]
    apply Real.exp_le_exp.mpr
    linarith
  -- the right side: (exp w0) ^ (-1/3) = exp (-w0/3)
  have hR : (Real.exp w0) ^ (-(1 / 3 : ℝ)) = Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    rw [← Real.exp_mul]
  rw [hR]
  have hT1 : 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) ≤
      2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    calc 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ))
        ≤ 2 * (2 ^ K0 * Real.exp (w0 / 30)) * Real.exp ((Real.log cY - w0) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJK (by norm_num)) hYr
            (Real.rpow_pos_of_pos hYpos _).le (by positivity)
      _ = 2 * 2 ^ K0 * Real.exp (w0 / 30 + (Real.log cY - w0) / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * 2 ^ K0 * Real.exp (Real.log cY / 2 + w0 * (-(1 / 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          linarith
      _ = 2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
          rw [Real.exp_add]; ring
  have hT2 : 200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
      200 * 2 ^ K0 * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith
  calc 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
        200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0)
      ≤ 2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) +
        200 * 2 ^ K0 * Real.exp (w0 * (-(1 / 3 : ℝ))) := add_le_add hT1 hT2
    _ = (2 * 2 ^ K0 * Real.exp (Real.log cY / 2) + 200 * 2 ^ K0) *
        Real.exp (w0 * (-(1 / 3 : ℝ))) := by ring

/-- The frozen helper, exactly as stated. -/
theorem arithmetic : EngineBParts.Arithmetic := ⟨conj1, conj2⟩

end EngineBArith411
end


-- 原模块 EngineBRoot403
section
namespace EngineBParts

open MeasureTheory Engine Dirty

/-- Composition only; the five hypotheses are exactly the recorded input Props. -/
theorem root_of (hPins : BZeroPins) (h1 : Test1Bound) (hCount : ProductCount)
    (h2 : Test2Markov) (hA : Arithmetic) : Engine.B := by
  refine ⟨hPins, ?_⟩
  intro K0 hK0 c κ Cflat cY hc hκ hflat hcY
  obtain ⟨Cbad, L0, _, hL0, hfinal⟩ := hA.2 K0 hK0 κ Cflat cY hκ hflat hcY
  refine ⟨Cbad, L0, ?_⟩
  intro L hL X hX k G hG hHyp
  obtain ⟨hw0, hw, hcard⟩ :=
    hCount.2.2 K0 hK0 c κ Cflat cY L hc hκ hflat hcY
      (hL0.trans hL) X hX k G hG hHyp
  let w0 : ℝ := Real.log (BFirst K0 hK0 X hX)
  have hexp : Real.exp w0 = BFirst K0 hK0 X hX :=
    Real.exp_log (Real.exp_pos _)
  have hfirst : Cflat * Real.log L ≤ w0 := by
    simpa only [w0, BFirst, Real.log_exp] using
      hHyp.2.2.1 (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))
  have hbad1 := h1 X k G hG hHyp.2.2.2.2.1
  have hY : 0 ≤ k.Y := le_trans (by norm_num) hHyp.2.2.2.2.1
  have hbad2 := h2 X G (200 * Real.exp (-(7 / 20 : ℝ) * w0))
    (by positivity) (fun I hI =>
      hA.1 w0 (X.w (I.max' hI))
        ((products X G I (I.max' hI)).card : ℝ)
        (Nat.cast_nonneg _) (hw _) (hcard I hI))
  have hscalar := hfinal L hL X.J w0 k.Y hfirst hHyp.2.2.2.1
    hHyp.2.2.2.2.1 (by simpa only [hexp] using hHyp.2.2.2.2.2)
  have hcover : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} ⊆
      {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ∪
        {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} := by
    intro r hr
    by_cases hgood1 : Test1r X k G r
    · exact Or.inr ⟨hr.1, hr.2.1, fun hgood2 => hr.2.2 ⟨hgood1, hgood2⟩⟩
    · exact Or.inl ⟨hr.1, hr.2.1, hgood1⟩
  calc
    volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)}
        ≤ volume ({r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ∪
            {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r}) := measure_mono hcover
    _ ≤ volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} +
          volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test2r X G r} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ))) +
          ENNReal.ofReal ((2 : ℝ) ^ X.K *
            (200 * Real.exp (-(7 / 20 : ℝ) * w0))) := add_le_add hbad1 hbad2
    _ = ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ K0 * k.Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0)) := by
      rw [hX, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (Cbad * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [hexp] using hscalar

end EngineBParts
end


-- 原模块 EngineBRoot499
section
/-! Unconditional composition of the closed EngineDet proofs.
All imported source files, including the frozen EngineBParts, are byte-identical copies.
No additional hypothesis and no frozen definition is introduced here. -/
namespace EngineBRoot499

theorem target : Engine.B :=
  EngineBParts.root_of
    BZeroProof.pins
    (EngineBProof414.test1Bound
      EngineBProof412.oneFrequency EngineBProof412.omissionCount)
    (EngineBProof416.productCount EngineBProof412.omissionCount)
    (EngineBMarkov413.main
      EngineBProof412.oneFrequency EngineBProof412.omissionCount EngineBTuple413.main)
    EngineBArith411.arithmetic

end EngineBRoot499
end


-- 原模块 RootcountPinsProof
section
namespace Rootcount
 theorem kl_one (h k : ℤ) : Kl 1 h k = 1 := by
  simp [Kl, Subsingleton.elim (h : ZMod 1) 0, Subsingleton.elim (k : ZMod 1) 0]
 theorem kl_zero (m : ℕ) [NeZero m] : Kl m 0 0 = (Nat.totient m : ℂ) := by
  simp [Kl, ZMod.card_units_eq_totient]
 theorem tau_pins : tau3 1 = 1 ∧ tau3 2 = 3 ∧ tau3 12 = 18 := by
  decide
 theorem sl_pins : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
     Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  constructor <;> rw [Matrix.card_SL_field] <;> norm_num [Fin.prod_univ_two, ZMod.card]
 theorem completion_unique (A B : ℝ) (S : ℕ)
  (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ)
  (q r : ℤ × ℤ × ℤ × ℤ)
  (hq : q ∈ RootSet A B S g0 I1 I2 I3) (hr : r ∈ RootSet A B S g0 I1 I2 I3)
  (huv : q.1 = r.1) (hvv : q.2.2.1 = r.2.2.1) : q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2 := by
  rcases q with ⟨u,c,v,d⟩
  rcases r with ⟨u',c',v',d'⟩
  dsimp at huv hvv ⊢
  subst u'
  subst v'
  rcases hq with ⟨hu,hv,hc,hcu,heq,hrest⟩
  rcases hr with ⟨hu',hv',hc',hcu',heq',hrest'⟩
  dsimp at *
  have hdvd : u ∣ c-c' := ⟨c*d'-c'*d, by nlinarith [heq,heq']⟩
  have hc_eq : c = c' := by
    rcases le_total c' c with h | h
    · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h)
        (show c-c' < u by omega) hdvd
      omega
    · have hdvd' : u ∣ c'-c := by simpa using dvd_neg.mpr hdvd
      have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h)
        (show c'-c < u by omega) hdvd'
      omega
  constructor
  · exact hc_eq
  · nlinarith
 theorem root_singleton (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
  (hmem : (2,1,3,2) ∈ RootSet 2 2 S g0 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1)) :
  RootSet 2 2 S g0 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  ext q
  constructor
  · intro hq
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,hres⟩
    have hu2 : u=2 := by
      have hh : (u : ℝ)=2 := by
        rcases huI with ⟨hlo,hhi⟩
        dsimp at hlo hhi
        linarith
      exact_mod_cast hh
    have hv3 : v=3 := by
      have hh : (v : ℝ)=3 := by
        rcases hvI with ⟨hlo,hhi⟩
        dsimp at hlo hhi
        linarith
      exact_mod_cast hh
    subst u
    subst v
    dsimp at hc hcu hdet
    have hc1 : c=1 := by omega
    have hd2 : d=2 := by omega
    simp [hc1,hd2]
  · intro hq
    simpa only [Set.mem_singleton_iff.mp hq] using hmem
 theorem root_one : RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  apply root_singleton
  norm_num [RootSet, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] <;> decide
 theorem root_two : RootSet 2 2 2 sampleG2 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  apply root_singleton
  norm_num [RootSet, sampleG2, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply] <;> decide
 theorem kl_three : Kl 3 1 1 = -1 := by
  have hu : (Finset.univ : Finset (ZMod 3)ˣ) = {1,-1} := by decide
  have hz : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have hs := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
  norm_num [hz] at hs
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hs
  simp only [AddChar.map_zero_eq_one] at hs
  have hk : Kl 3 1 1 = ZMod.stdAddChar (2 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) := by
    rw [Kl,hu,Finset.sum_pair (by decide)]
    congr 1 <;> congr 1 <;> decide
  rw [hk]
  linear_combination hs
 theorem binding_pins : BindingPins := by
  exact ⟨kl_one, kl_zero, kl_three, tau_pins.1, tau_pins.2.1, tau_pins.2.2,
    completion_unique, root_one, root_two, riemannZeta_two, sl_pins.1, sl_pins.2⟩
end Rootcount
end


-- 原模块 RootCountClasses479
section
namespace RootDecomp479
/-- Required intermediate of the paper line 988, including its exact bridges. -/
def CountClasses : Prop := PathClassMap ∧ ClassAlgebra ∧ ClassPartition ∧ ClassEstimate
end RootDecomp479
end


-- 原模块 CountClassesProof504
section
namespace CountClassesProof504
theorem countClasses (h63 : RootDecomp479.PathClassMap)
    (h64 : RootDecomp479.ClassAlgebra) (h65 : RootDecomp479.ClassPartition)
    (h66 : RootDecomp479.ClassEstimate) : RootDecomp479.CountClasses :=
  ⟨h63, h64, h65, h66⟩
end CountClassesProof504
end


-- 原模块 RootEdgeDefs487
section
/- E-specific objects. Imported frozen objects are reused byte for byte.
All binding finite/edge pins are conclusions of DefsPins below, awaiting audit and proof. -/
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

structure Fixed where
  ν : ℤ
  K0 : ℕ
  hK0 : 1 ≤ K0
  c : ℝ
  κ : ℝ
  θ : ℝ
  A0 : ℝ
  Cflat : ℝ
  cY : ℝ
  cθ : ℝ
  ηm : ℝ
  ψm : ℝ
  T0 : ℝ
  ψ : ℝ → ℝ

def Valid (F : Fixed) : Prop :=
  F.ν ≠ 0 ∧ 2 ≤ F.c ∧ 0 < F.κ ∧ 0 < F.θ ∧ 2 * F.θ + 3 * F.κ < 1 ∧
  1 ≤ F.A0 ∧ 30 * F.κ * (F.K0 : ℝ) + 1 ≤ F.Cflat ∧ 0 < F.cY ∧ 0 < F.cθ ∧
  (∀ t, |F.ψ t| ≤ F.ψm) ∧ (∀ t, F.T0 < |t| → F.ψ t = 0)

def At (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ) : Prop :=
  RootHyp F.K0 F.hK0 F.c F.κ F.θ F.A0 F.Cflat F.cY F.cθ F.ηm (Real.log x) F.ψ X hX k ∧
  x ^ (1 / 6 : ℝ) ≤ A ∧ x ^ (1 / 6 : ℝ) ≤ B

def active (X : Data) (k : Kern) : Prop := ¬ NoOmissionWindow461 X k
noncomputable def U (F : Fixed) : ℝ := max F.T0 0
noncomputable def v (F : Fixed) : ℝ := |(F.ν : ℝ)|
noncomputable def cp (F : Fixed) : ℝ := 32 + 16384 * v F * U F
noncomputable def size (F : Fixed) (k : Kern) : ℝ := cp F * k.d0 * k.Y
noncomputable def sumConstant (F : Fixed) : ℝ := 64 * (2 * U F + 1) * F.ηm ^ 2 * max F.ψm 0
noncomputable def f (F : Fixed) (X : Data) (hX : X.K = F.K0) : ℝ := BFirst F.K0 F.hK0 X hX

/-- `comp=false` selects raw. `rev=true` reverses both positions AND entering/leaving primes. -/
noncomputable def modelK (k : Kern) (comp rev : Bool) (z z' : Vec) (D a b : ℕ) : ℂ :=
  if rev then
    if comp then PsiComp k z' z D b a else PsiRaw k z' z D b a
  else if comp then PsiComp k z z' D a b else PsiRaw k z z' D a b

noncomputable def arithK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (comp rev : Bool) (s t : AState X A B) : ℂ :=
  if rev then
    if comp then kNuComp X k L A0 ν A B t s else kNuRaw X k ν A B t s
  else if comp then kNuComp X k L A0 ν A B s t else kNuRaw X k ν A B s t

open Classical in
noncomputable def oneMass (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (comp rev : Bool) : ℝ :=
  C (setup X) ^ 2 * ∑ s : AState X A B, ∑ t : AState X A B,
    ‖arithK X k L A0 ν A B comp rev s t‖ *
      (if GoodA X k ν (posA s) (grpA s) then (0 : ℝ) else 1)

def bad (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) : Prop :=
  ¬ (Test1r X k G r ∧ Test2r X G r)
def badRoot (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (r : ℝ) : Prop :=
  bad X k G (-(ν : ℝ) * r)

abbrev Key (X : Data) := Vec × Finset (Site X) × Finset (Site X)
open Classical in
noncomputable def lists (X : Data) : Finset (Finset (Site X)) := by
  classical
  exact (Finset.univ : Finset (Finset (Site X))).filter (fun G => IsG (setup X) G)
open Classical in
noncomputable def keys (X : Data) (ν : ℤ) (T : ℝ) : Finset (Key X) :=
  (((boxT T).filter (Cnu ν)) ×ˢ (lists X ×ˢ lists X)).filter (fun p =>
    JoinedG X p.2.1 p.2.2 ∧
    ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1)

noncomputable def weight (X : Data) (k : Kern) (comp rev : Bool) (p : Key X) : ℝ :=
  ‖(edgeC X : ℂ) * modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
      (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖
noncomputable def densG (X : Data) (G : Finset (Site X)) : ℝ :=
  ∏ q ∈ G, ((val q : ℝ) + 1)⁻¹
noncomputable def density (X : Data) (p : Key X) : ℝ := densG X (p.2.1 ∪ p.2.2)
noncomputable def primes (X : Data) (p : Key X) : Finset ℕ := (p.2.1 ∪ p.2.2).image val
noncomputable def modulus (X : Data) (p : Key X) : ℕ := RootDecomp479.modulus (primes X p)

def region (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ rootBox ∧ InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1) ∧
    badRoot X k ν p.2.1 q.2.2}
def linesAt (X : Data) (ν : ℤ) (p : Key X) (Q : Vec) : Prop :=
  (∀ q ∈ p.2.1, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) e1) ∧
  (∀ q ∈ p.2.2, ellP (val q) ν Q.1 (cOf Q) = lineP (val q) p.1)
open Classical in
noncomputable def count (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) : ℕ :=
  ((boxPts A B).filter (fun Q =>
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ region X k ν A B p ∧
      linesAt X ν p Q)).card

open Classical in
noncomputable def model (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool)
    (q : ℝ × ℝ × ℝ) : ℝ :=
  C (setup X) ^ 2 * ∑ p ∈ keys X ν T, weight X k comp rev p * density X p *
    (if q ∈ region X k ν A B p then (1 : ℝ) else 0)
noncomputable def modelIntegral (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool) : ℝ :=
  ∫ q in rootBox, model X k ν A B T comp rev q

noncomputable def H (X : Data) (c : ℝ) : ℝ := ∑ i : Fin X.K, c * X.w i
noncomputable def rootBound (X : Data) (k : Kern) (ν : ℤ) (c : ℝ) : ℝ :=
  2 + 2 * ((X.J : ℝ) + 1) ^ X.K * k.Y ^ (1 / 5 : ℝ) *
    (|(ν : ℝ)| * Real.exp ((X.J : ℝ) * H X c) * k.Y ^ (1 / 5 : ℝ) + 1) +
  2 * 2 ^ X.K * ((X.J : ℝ) + 1) ^ (2 * X.K) * Real.exp (2 * H X c) *
    (|(ν : ℝ)| * Real.exp (((X.J : ℝ) + 1) * H X c) + 1)
noncomputable def boundary (X : Data) (k : Kern) (ν : ℤ) (c T : ℝ) : ℝ :=
  10240 * (|(ν : ℝ)| * T + 1) + 30 * rootBound X k ν c

def BadCuts (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (cuts : Finset ℝ) : Prop :=
  ∀ r r' : ℝ, r ∈ Set.Ico 0 1 → r' ∈ Set.Ico 0 1 →
    (∀ b ∈ cuts, b < min r r' ∨ max r r' < b) →
    (badRoot X k ν G r ↔ badRoot X k ν G r')

noncomputable def u (F : Fixed) : ℝ := F.θ + F.κ
noncomputable def alpha : ℝ := 16 / 15
noncomputable def CT (F : Fixed) : ℝ := Real.log (cp F) + alpha + F.cθ
noncomputable def W (F : Fixed) : ℝ := max 1 (F.ηm ^ 2 * max F.ψm 0)
noncomputable def CM (F : Fixed) : ℝ := 3 * alpha + 2 * Real.log 3 + 2 * CT F + Real.log (W F)
noncomputable def D1 (F : Fixed) : ℝ :=
  F.K0 * Real.log 2 + F.K0 * F.κ / (Real.exp 1 * u F) + alpha + 2 * F.cθ / 5
noncomputable def D2 (F : Fixed) : ℝ :=
  3 * F.K0 * Real.log 2 + 2 * F.K0 * F.κ / (Real.exp 1 * u F) + 4 * alpha
noncomputable def CN (F : Fixed) : ℝ := Real.log (4 * v F + 6) + max (D1 F) (D2 F)
noncomputable def CB (F : Fixed) : ℝ :=
  Real.log (10240 * (v F + 1) + 30) + max (CT F) (CN F)

/-- Endpoint-aware cells. Fields are data only; admissibility is a separate conclusion. -/
structure Cell where
  a1 : ℝ
  b1 : ℝ
  a2 : ℝ
  b2 : ℝ
  a3 : ℝ
  b3 : ℝ
  I1 : Set ℝ
  I2 : Set ℝ
  I3 : Set ℝ

def Cell.set (Q : Cell) : Set (ℝ × ℝ × ℝ) := Q.I1 ×ˢ Q.I2 ×ˢ Q.I3
noncomputable def Cell.vol (Q : Cell) : ℝ := (Q.b1-Q.a1) * (Q.b2-Q.a2) * (Q.b3-Q.a3)
def Cell.valid (Q : Cell) : Prop :=
  1 ≤ Q.a1 ∧ Q.a1 ≤ Q.b1 ∧ Q.b1 ≤ 16 ∧
  1 ≤ Q.a2 ∧ Q.a2 ≤ Q.b2 ∧ Q.b2 ≤ 2 ∧
  0 ≤ Q.a3 ∧ Q.a3 ≤ Q.b3 ∧ Q.b3 ≤ 1 ∧
  Set.Ioo Q.a1 Q.b1 ⊆ Q.I1 ∧ Q.I1 ⊆ Set.Icc Q.a1 Q.b1 ∧
  Set.Ioo Q.a2 Q.b2 ⊆ Q.I2 ∧ Q.I2 ⊆ Set.Icc Q.a2 Q.b2 ∧
  Set.Ioo Q.a3 Q.b3 ⊆ Q.I3 ∧ Q.I3 ⊆ Set.Icc Q.a3 Q.b3 ∧ Q.I3 ⊆ Set.Ico 0 1 ∧
  MeasurableSet Q.I1 ∧ MeasurableSet Q.I2 ∧ MeasurableSet Q.I3

def cellUnion (cells : Finset Cell) : Set (ℝ × ℝ × ℝ) := {q | ∃ Q ∈ cells, q ∈ Q.set}


open Classical in
/-- Closed binding values for every new object. No theorem or proof is included.
The arbitrary seed X supplies only inherited position/companion fields; every
arithmetic field used by these pins is overwritten explicitly. -/
def DefsPins : Prop :=
  let F : Fixed := ⟨1, 1, Nat.le_refl 1, 2, 1/100, 2/5, 1, 2, 1, 1, 1, 0, 0, fun _ => 0⟩
  let kz : Kern := ⟨1, 0, fun _ => 0, fun _ => 0, cmpM1 1 1 1⟩
  let kp : Kern := ⟨1, 1, fun _ => 1, fun t => if t = 1 then 1 else 0,
    fun n => ((n + 2 : ℤ) : ℂ)⟩
  let km : Kern := {kp with ψ1 := fun t => if t = -1 then 1 else 0}
  let ku : Kern := ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
  let Q : Cell := ⟨1,16,1,2,0,1,Set.Icc 1 16,Set.Icc 1 2,Set.Ico 0 1⟩
  -- Fixed/Valid and every scalar helper, with the T0<0 and u=0 junk values.
  Valid F ∧ ¬ Valid {F with ν := 0} ∧
  U F = 0 ∧ U {F with T0 := -1} = 0 ∧ v F = 1 ∧ cp F = 32 ∧
  size F kz = 0 ∧ size F ku = 32 ∧ sumConstant F = 0 ∧
  sumConstant {F with ψm := 1} = 64 ∧
  u F = 41/100 ∧ alpha = 16/15 ∧ CT F = Real.log 32 + 31/15 ∧ W F = 1 ∧
  CM F = 22/3 + 2 * Real.log 3 + 2 * Real.log 32 ∧
  D1 F = Real.log 2 + 1 / (41 * Real.exp 1) + 22/15 ∧
  D2 F = 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 ∧
  CN F = Real.log 10 + 3 * Real.log 2 + 2 / (41 * Real.exp 1) + 64/15 ∧
  CB F = Real.log 20510 + Real.log 10 + 3 * Real.log 2 +
    2 / (41 * Real.exp 1) + 64/15 ∧
  D1 {F with κ := 0, θ := 0} = Real.log 2 + 22/15 ∧
  D2 {F with κ := 0, θ := 0} = 3 * Real.log 2 + 64/15 ∧
  -- Both reversal operations are visible: reverse positions AND a,b.
  modelK kp false false e1 (1,1) 1 2 3 = 1 ∧
  modelK kp false true e1 (1,1) 1 2 3 = 0 ∧
  modelK kp true false e1 (1,1) 1 2 3 = 2 ∧
  modelK kp true true e1 (1,1) 1 2 3 = 0 ∧
  modelK km false false e1 (1,1) 1 2 3 = 0 ∧
  modelK km false true e1 (1,1) 1 2 3 = 1 ∧
  modelK km true false e1 (1,1) 1 2 3 = 0 ∧
  modelK km true true e1 (1,1) 1 2 3 = 2 ∧
  (∀ comp rev : Bool, modelK kp comp rev e1 (1,1) 0 2 3 = 0 ∧
    modelK ku comp rev e1 e1 0 1 1 = 0 ∧
    modelK {kp with Y := 0} comp rev e1 (1,1) 1 2 3 = 0 ∧
    modelK {kp with d0 := 0} comp rev e1 (1,1) 1 2 3 = 0) ∧
  modelK {ku with Y := 0} false false e1 (1,1) 1 2 3 = 1 ∧
  -- Endpoint-aware cell objects; singleton cells have volume zero, not empty set.
  Q.set = rootBox ∧ Q.vol = 15 ∧ Q.valid ∧ cellUnion {Q} = rootBox ∧
  cellUnion ∅ = ∅ ∧
  (let Q0 : Cell := ⟨1,1,1,1,0,0,{1},{1},{0}⟩
   Q0.set = {(1,1,0)} ∧ Q0.vol = 0 ∧ Q0.valid) ∧
  ¬ (Cell.valid {Q with I3 := Set.Icc 0 1}) ∧
  -- Pin arithK's four modes to the inherited kernels, including rev=true.
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (s t : AState X A B),
    arithK X k L A0 ν A B false false s t = kNuRaw X k ν A B s t ∧
    arithK X k L A0 ν A B false true s t = kNuRaw X k ν A B t s ∧
    arithK X k L A0 ν A B true false s t = kNuComp X k L A0 ν A B s t ∧
    arithK X k L A0 ν A B true true s t = kNuComp X k L A0 ν A B t s) ∧
  (∀ X : Data,
    let Xe : Data := {X with K := 1, J := 0, band := fun _ => ∅, w := fun _ => 0}
    let X0 : Data := {X with K := 0, J := 0, band := Fin.elim0, w := Fin.elim0}
    let pe : Key Xe := (e1, ∅, ∅)
    let p0 : Key X0 := (e1, ∅, ∅)
    -- Xe is a literal empty-band At-instance, not an asymptotic non-vacuity claim.
    At F (Real.exp 1) Xe rfl kz 2 2 ∧ f F Xe rfl = 1 ∧
    ¬ active Xe ku ∧ active X0 ku ∧
    lists Xe = ∅ ∧ lists X0 = {∅} ∧
    keys Xe 1 1 = ∅ ∧ (keys X0 1 1).card = 8 ∧
    keys X0 1 (1/2) = ∅ ∧ keys X0 1 (-1) = ∅ ∧
    pe.1 = e1 ∧ pe.2.1 = ∅ ∧ pe.2.2 = ∅ ∧
    weight Xe ku false false pe = 0 ∧ weight X0 ku false false p0 = 1 ∧
    densG Xe ∅ = 1 ∧ density Xe pe = 1 ∧ primes Xe pe = ∅ ∧ modulus Xe pe = 1 ∧
    ¬ bad Xe ku ∅ 0 ∧ ¬ badRoot Xe ku 0 ∅ 0 ∧
    bad X0 ku ∅ 0 ∧ badRoot X0 ku 1 ∅ 0 ∧
    region Xe ku 1 1 1 pe = ∅ ∧ region X0 ku 1 1 1 p0 = rootBox ∧
    linesAt Xe 1 pe (0,0) ∧ count Xe ku 1 1 1 pe = 0 ∧
    count X0 ku 1 1 1 p0 = 24 ∧ count X0 ku 1 0 0 p0 = 0 ∧
    region X0 ku 1 0 0 ((1,1), ∅, ∅) = rootBox ∧
    (∀ comp rev : Bool,
      model Xe ku 1 1 1 1 comp rev (1,1,0) = 0 ∧
      modelIntegral Xe ku 1 1 1 1 comp rev = 0 ∧
      oneMass Xe ku 0 1 1 1 1 comp rev = 0 ∧
      oneMass X0 kz 0 1 1 1 1 comp rev = 0 ∧
      (∀ s t : AState X0 1 1, arithK X0 kz 0 1 1 1 1 comp rev s t = 0)) ∧
    Nat.card (AState X0 1 1) = 24 ∧
    model X0 ku 1 1 1 1 false false (1,1,0) = 1 ∧
    modelIntegral X0 ku 1 1 1 1 false false = 15 ∧
    oneMass X0 ku 0 1 1 1 1 false false = 24 ∧
    H Xe 2 = 0 ∧ rootBound Xe ku 1 2 = 14 ∧ boundary Xe ku 1 2 0 = 10660 ∧
    BadCuts Xe ku 1 ∅ ∅ ∧ BadCuts X0 ku 1 ∅ ∅)

end RootEdge487
end


-- 原模块 RootEdgeBadSplit487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadSplit : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp : Bool),
    edgeMass X k ν A B (arithK X k L A0 ν A B comp false) ≤
      oneMass X k L A0 ν A B comp false + oneMass X k L A0 ν A B comp true

end RootEdge487
end


-- 原模块 BadSplitProof509
section
namespace RootEdgeProof509
open Reg Count Dirty Engine EngineRoot RootEdge487

open Classical in
private theorem badSplitAux {α : Type} [Fintype α] (K : α → α → ℂ) (p : α → Prop) (c : ℝ) :
    c ^ 2 * ∑ s, ∑ t, ‖K s t‖ * (if p s ∧ p t then (0 : ℝ) else 1) ≤
      c ^ 2 * (∑ s, ∑ t, ‖K s t‖ * (if p s then (0 : ℝ) else 1)) +
      c ^ 2 * (∑ s, ∑ t, ‖K t s‖ * (if p s then (0 : ℝ) else 1)) := by
  classical
  have transpose : (∑ s, ∑ t, ‖K t s‖ * (if p s then (0 : ℝ) else 1)) =
      ∑ s, ∑ t, ‖K s t‖ * (if p t then (0 : ℝ) else 1) := Finset.sum_comm
  rw [transpose, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases hs : p s <;> by_cases ht : p t <;> simp [hs, ht, norm_nonneg]

theorem badSplit : BadSplit := by
  intro X k L A0 ν A B comp
  exact badSplitAux (arithK X k L A0 ν A B comp false)
    (fun s => GoodA X k ν (posA s) (grpA s)) (C (setup X))

end RootEdgeProof509
end


-- 原模块 RootEdgeEmptyEdges487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EmptyEdges : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ),
    NoOmissionWindow461 X k →
    ∀ comp rev : Bool, oneMass X k L A0 ν A B comp rev = 0

end RootEdge487
end


-- 原模块 EmptyEdgesProof509
section
namespace RootEdgeProof509
open Reg Count Dirty Engine EngineRoot RootEdge487

theorem intersection_omission (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hjoin : JoinedG X G H) :
    IsOmission X G (DprodG X G H) := by
  classical
  have single : ∀ i : Fin X.K,
      ∃ q : Site X, (G \ H).filter (fun q => q.1 = i) = {q} := by
    intro i
    apply Finset.card_eq_one.mp
    have subset : (G ∩ H).filter (fun q => q.1 = i) ⊆
        G.filter (fun q => q.1 = i) := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hq).1).1,
          (Finset.mem_filter.mp hq).2⟩
    have difference : (G \ H).filter (fun q => q.1 = i) =
        G.filter (fun q => q.1 = i) \ (G ∩ H).filter (fun q => q.1 = i) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hcardG : (G.filter (fun q => q.1 = i)).card = X.J + 1 := hG i
    have hcardI : ((G ∩ H).filter (fun q => q.1 = i)).card = X.J := hjoin i
    rw [difference, Finset.card_sdiff_of_subset subset, hcardG, hcardI]
    omega
  choose o ho using single
  have chosen (i : Fin X.K) : o i ∈ G ∧ o i ∉ H ∧ (o i).1 = i := by
    have h : o i ∈ (G \ H).filter (fun q => q.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    simpa only [Finset.mem_filter, Finset.mem_sdiff, and_assoc] using h
  have remove : G \ Finset.univ.image o = G ∩ H := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_inter]
    constructor
    · rintro ⟨hqG, hq⟩
      refine ⟨hqG, ?_⟩
      by_contra hqH
      have member : q ∈ (G \ H).filter (fun p => p.1 = q.1) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqG, hqH⟩, rfl⟩
      rw [ho q.1, Finset.mem_singleton] at member
      exact hq ⟨q.1, member.symm⟩
    · rintro ⟨hqG, hqH⟩
      refine ⟨hqG, ?_⟩
      rintro ⟨i, hi⟩
      exact (chosen i).2.1 (hi.symm ▸ hqH)
  refine ⟨o, ?_, ?_⟩
  · intro i
    exact ⟨(chosen i).1, (chosen i).2.2⟩
  · change DprodG X G H = ∏ q ∈ G \ Finset.univ.image o, val q
    rw [remove]
    rfl

theorem kernels_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hw : NoOmissionWindow461 X k) (s t : AState X A B) :
    kNuRaw X k ν A B s t = 0 ∧ kNuComp X k L A0 ν A B s t = 0 := by
  classical
  by_cases hj : JoinedG X (grpA s) (grpA t)
  · have no_window := hw (grpA s) s.property.1 (DprodG X (grpA s) (grpA t))
      (intersection_omission X (grpA s) (grpA t) s.property.1 hj)
    have he : envNu k ν (posA s) (posA t) (DprodG X (grpA s) (grpA t))
        (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) = 0 := by
      unfold envNu
      simp only [ite_eq_right no_window, mul_zero, zero_mul, ite_self]
    simp only [kNuRaw, kNuComp, ite_eq_left hj, PsiRawNu, PsiCompNu, he,
      Complex.ofReal_zero, zero_mul, mul_zero, and_self]
  · simp only [kNuRaw, kNuComp, ite_eq_right hj, and_self]

theorem arithK_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (hw : NoOmissionWindow461 X k) (comp rev : Bool) (s t : AState X A B) :
    arithK X k L A0 ν A B comp rev s t = 0 := by
  have hst := kernels_zero X k L A0 ν A B hw s t
  have hts := kernels_zero X k L A0 ν A B hw t s
  cases comp <;> cases rev <;> simp_all only [arithK, Bool.false_eq_true,
    ite_false, ite_true]

theorem emptyEdges : EmptyEdges := by
  classical
  intro X k L A0 ν A B hw comp rev
  unfold oneMass
  simp only [arithK_zero X k L A0 ν A B hw, norm_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

end RootEdgeProof509
end


-- 原模块 RootEdgeBadRegularity487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadRegularity : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)),
    MeasurableSet {r : ℝ | bad X k G r} ∧
    ∀ (r : ℝ) (n : ℤ), bad X k G (r + n) ↔ bad X k G r

end RootEdge487
end


-- 原模块 BadRegProof514
section
/-! Proof of the frozen E leaf `RootEdge487.BadRegularity` (node n96,
RootEdgeBadRegularity487.lean, sha256 5f1c4d80...). Proof only: every definition is imported.

`bad X k G r = ¬ (Test1r X k G r ∧ Test2r X G r)`. Every condition on `r` inside `Test1r` and
`Test2r` has the form `c < dZ (a * r)` or `c ≤ dZ (a * r)` with `a` an integer (a product of
naturals, or a difference of naturals times a natural), under countably many quantifiers whose
other premises do not mention `r`.
* Periodicity: `dZ (a * (r + n)) = dZ (a * r + a n) = dZ (a * r)` since `a n ∈ ℤ` and
 `round (x + m) = round x + m`.
* Measurability: `dZ x = |x - round x|` with `round x = ⌊x + 1/2⌋` is measurable, so each
 condition is measurable in `r`; countable `∀`, `∃`, `→`, `∧` and `¬` preserve measurability. -/

namespace BadRegProof514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-! ### Periodicity -/

lemma dZ_add_int (x : ℝ) (m : ℤ) : dZ (x + m) = dZ x := by
  unfold dZ
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

lemma dZ_mul_shift (c : ℤ) (r : ℝ) (n : ℤ) : dZ ((c : ℝ) * (r + n)) = dZ ((c : ℝ) * r) := by
  have h : (c : ℝ) * (r + n) = (c : ℝ) * r + ((c * n : ℤ) : ℝ) := by push_cast; ring
  rw [h, dZ_add_int]

/-- The multiplier of `Test1r`: `ℓ * Dd`, two naturals. -/
lemma dZ_shift_nat (a b : ℕ) (r : ℝ) (n : ℤ) :
    dZ ((a : ℝ) * (b : ℝ) * (r + n)) = dZ ((a : ℝ) * (b : ℝ) * r) := by
  have h := dZ_mul_shift ((a : ℤ) * (b : ℤ)) r n
  push_cast at h
  exact h

/-- The multiplier of `Test2r`: the frozen cast is elaborated at the leaves, `(a - b) * m`. -/
lemma dZ_shift_leaf (a b : ℤ) (m : ℕ) (r : ℝ) (n : ℤ) :
    dZ (((a : ℝ) - (b : ℝ)) * (m : ℝ) * (r + n)) = dZ (((a : ℝ) - (b : ℝ)) * (m : ℝ) * r) := by
  have h := dZ_mul_shift ((a - b) * (m : ℤ)) r n
  push_cast at h
  exact h

lemma test1r_shift (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) (n : ℤ) :
    Test1r X k G (r + n) ↔ Test1r X k G r := by
  unfold Test1r
  simp only [dZ_shift_nat]

lemma test2r_shift (X : Data) (G : Finset (Site X)) (r : ℝ) (n : ℤ) :
    Test2r X G (r + n) ↔ Test2r X G r := by
  unfold Test2r
  simp only [dZ_shift_leaf]

/-! ### Measurability -/

lemma measurable_dZ : Measurable dZ := by
  have h1 : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    have e : (fun x : ℝ => ((round x : ℤ) : ℝ)) = (fun x : ℝ => ((⌊x + 1/2⌋ : ℤ) : ℝ)) := by
      funext x; rw [round_eq]
    rw [e]
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (measurable_id.add_const _).floor
  exact continuous_abs.measurable.comp (measurable_id.sub h1)

lemma meas_lt (c a : ℝ) : Measurable (fun r : ℝ => c < dZ (a * r)) :=
  measurable_const.lt (measurable_dZ.comp (measurable_const.mul measurable_id))

lemma meas_le (c a : ℝ) : Measurable (fun r : ℝ => c ≤ dZ (a * r)) :=
  measurable_const.le' (measurable_dZ.comp (measurable_const.mul measurable_id))

lemma meas_test1 (X : Data) (k : Kern) (G : Finset (Site X)) :
    Measurable (fun r : ℝ => Test1r X k G r) := by
  unfold Test1r
  refine Measurable.forall (fun Dd => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun ℓ => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  exact meas_lt _ _

lemma meas_test2 (X : Data) (G : Finset (Site X)) :
    Measurable (fun r : ℝ => Test2r X G r) := by
  unfold Test2r
  refine Measurable.forall (fun I => ?_)
  refine Measurable.forall (fun hI => ?_)
  refine Measurable.exists (fun E => ?_)
  refine Measurable.and measurable_const ?_
  refine Measurable.and measurable_const ?_
  refine Measurable.forall (fun x => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun Dd => ?_)
  refine Measurable.forall (fun Dd' => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun y => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.forall (fun y' => ?_)
  refine Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  exact meas_le _ _

/-! ### The frozen statement -/

theorem badRegularity : RootEdge487.BadRegularity := by
  intro X k G
  refine ⟨?_, fun r n => ?_⟩
  · have h : Measurable (fun r => bad X k G r) := ((meas_test1 X k G).and (meas_test2 X G)).not
    exact measurableSet_setOfPred.mpr h
  · unfold bad
    rw [test1r_shift, test2r_shift]


end BadRegProof514
end


-- 原模块 RootEdgeBadPullback487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadPullback : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)) (ν : ℤ), ν ≠ 0 →
    volume {r : ℝ | r ∈ Set.Ico 0 1 ∧ badRoot X k ν G r} =
      volume {r : ℝ | r ∈ Set.Ico 0 1 ∧ bad X k G r}

end RootEdge487
end


-- 原模块 Pullback528
section
namespace Pullback528
open MeasureTheory Set Dirty Engine RootEdge487

theorem circle_event (h96 : BadRegularity) (X : Data) (k : Kern) (G : Finset (Site X)) :
    ∃ S : Set UnitAddCircle, MeasurableSet S ∧
      ∀ r : ℝ, ((r : UnitAddCircle) ∈ S ↔ bad X k G r) := by
  obtain ⟨hmeas, hper⟩ := h96 X k G
  have hlift : ∀ r : ℝ, (r : UnitAddCircle) ∈ (fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}
      ↔ bad X k G r := by
    intro r
    constructor
    · rintro ⟨b, hb, hbr⟩
      have h := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1 hbr
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have : r = b + (m : ℝ) := by
        have : (m : ℝ) = -b + r := by simpa using hm
        linarith
      rw [this, hper]
      exact hb
    · intro hr
      exact ⟨r, hr, rfl⟩
  refine ⟨(fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}, ?_, hlift⟩
  have hpre : (fun b : ℝ => (b : UnitAddCircle)) ⁻¹'
      ((fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}) = {b | bad X k G b} := by
    ext r
    exact hlift r
  change MeasurableSet ((fun b : ℝ => (b : UnitAddCircle)) ⁻¹'
      ((fun b : ℝ => (b : UnitAddCircle)) '' {b | bad X k G b}))
  rw [hpre]
  exact hmeas

theorem badPullback (h96 : BadRegularity) : BadPullback := by
  intro X k G ν hν
  obtain ⟨S, hS, hlift⟩ := circle_event h96 X k G
  have hq : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have hf : MeasurePreserving (fun r : ℝ => (-ν) • (r : UnitAddCircle))
      (volume.restrict (Ico (0 : ℝ) 1)) volume :=
    (Measure.measurePreserving_zsmul volume (neg_ne_zero.mpr hν)).comp hq
  have hm := hf.measure_preimage hS.nullMeasurableSet
  have hb := hq.measure_preimage hS.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ico] at hm hb
  have e1 : (fun r : ℝ => (-ν) • (r : UnitAddCircle)) ⁻¹' S ∩ Ico 0 1 =
      {r | r ∈ Ico (0 : ℝ) 1 ∧ badRoot X k ν G r} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, badRoot]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, hlift]
    push_cast
    tauto
  have e2 : (fun r : ℝ => (r : UnitAddCircle)) ⁻¹' S ∩ Ico 0 1 =
      {r | r ∈ Ico (0 : ℝ) 1 ∧ bad X k G r} := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hlift]
    tauto
  rw [e1] at hm
  rw [e2] at hb
  exact hm.trans hb.symm


end Pullback528
end


-- 原模块 RootEdgeModelIntegralFormula487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelIntegralFormula : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool),
    (∀ p : Key X, MeasurableSet (region X k ν A B p)) ∧
    IntegrableOn (model X k ν A B T comp rev) rootBox ∧
    modelIntegral X k ν A B T comp rev =
      C (setup X) ^ 2 * ∑ p ∈ keys X ν T,
        weight X k comp rev p * density X p * (volume (region X k ν A B p)).toReal

end RootEdge487
end


-- 原模块 Integral528
section
namespace Integral528
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-- Lemma 1.1 (measurability). -/
lemma rootBox_meas : MeasurableSet rootBox :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

/-- Lemma 1.1 (volume). -/
lemma rootBox_vol : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

/-- Lemma 1.2: measurable real position map, totalized division, no side condition. -/
lemma gEr_meas (ν : ℤ) (A B : ℝ) (z : Vec) :
    Measurable (fun q : ℝ × ℝ × ℝ => gEr ν A B q.1 q.2.1 q.2.2 z) := by
  unfold gEr tau
  fun_prop

/-- Lemma 1.3: every region (every Key, not only keys) is measurable, given n96. -/
lemma region_meas (h96 : BadRegularity) (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    MeasurableSet (region X k ν A B p) := by
  have hbad : MeasurableSet {r : ℝ | bad X k p.2.1 r} := (h96 X k p.2.1).1
  have hg := gEr_meas ν A B p.1
  have h1 : Measurable (fun q : ℝ × ℝ × ℝ => (gEr ν A B q.1 q.2.1 q.2.2 p.1).1) := hg.fst
  have h2 : Measurable (fun q : ℝ × ℝ × ℝ => (gEr ν A B q.1 q.2.1 q.2.2 p.1).2) := hg.snd
  have hW : MeasurableSet {q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} := by
    have e : {q : ℝ × ℝ × ℝ | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} =
        {q | A ≤ (gEr ν A B q.1 q.2.1 q.2.2 p.1).1} ∩
        {q | (gEr ν A B q.1 q.2.1 q.2.2 p.1).1 ≤ 16 * A} ∩
        {q | B ≤ (gEr ν A B q.1 q.2.1 q.2.2 p.1).2} ∩
        {q | (gEr ν A B q.1 q.2.1 q.2.2 p.1).2 ≤ 2 * B} := by
      ext q; simp only [InW, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
    rw [e]
    exact (((measurableSet_le measurable_const h1).inter
      (measurableSet_le h1 measurable_const)).inter
      (measurableSet_le measurable_const h2)).inter (measurableSet_le h2 measurable_const)
  have hR : MeasurableSet {q : ℝ × ℝ × ℝ | badRoot X k ν p.2.1 q.2.2} := by
    have hm : Measurable (fun q : ℝ × ℝ × ℝ => -(ν : ℝ) * q.2.2) := by fun_prop
    exact hm hbad
  have e2 : region X k ν A B p = rootBox ∩ {q | InW A B (gEr ν A B q.1 q.2.1 q.2.2 p.1)} ∩
      {q | badRoot X k ν p.2.1 q.2.2} := by
    ext q; simp only [region, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [e2]
  exact (rootBox_meas.inter hW).inter hR

lemma region_sub (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    region X k ν A B p ⊆ rootBox := fun _ hq => hq.1

open Classical in
/-- Lemma 1.4: finite measurable indicator calculus on rootBox. -/
lemma fin_ind {ι : Type*} (S : Finset ι) (E : ι → Set (ℝ × ℝ × ℝ)) (a : ι → ℝ) (c : ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hsub : ∀ i, E i ⊆ rootBox) :
    IntegrableOn (fun q => c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0)) rootBox ∧
    ∫ q in rootBox, c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0) =
      c * ∑ i ∈ S, a i * (volume (E i)).toReal := by
  have hfin : volume rootBox ≠ ⊤ := by rw [rootBox_vol]; exact ENNReal.ofNat_ne_top
  have hfun : (fun q => c * ∑ i ∈ S, a i * (if q ∈ E i then (1:ℝ) else 0)) =
      fun q => c * ∑ i ∈ S, (E i).indicator (fun _ => a i) q := by
    funext q; congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : q ∈ E i
    · rw [ite_eq_left h, Set.indicator_of_mem h, mul_one]
    · rw [ite_eq_right h, Set.indicator_of_notMem h, mul_zero]
  have hint : ∀ i ∈ S, Integrable (fun q => (E i).indicator (fun _ => a i) q)
      (volume.restrict rootBox) := by
    intro i _
    have : IntegrableOn (fun _ : ℝ × ℝ × ℝ => a i) rootBox := integrableOn_const hfin
    exact this.integrable.indicator (hE i)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (integrable_finsetSum S hint).const_mul c
  · rw [integral_const_mul, integral_finsetSum S hint]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_indicator_const _ (hE i), Measure.real, Measure.restrict_apply (hE i),
      Set.inter_eq_left.mpr (hsub i), smul_eq_mul, mul_comm]

/-- Lemma 1.7: n96 → n106. -/
theorem n106_of_n96 (h96 : BadRegularity) : ModelIntegralFormula := by
  intro X k ν A B T comp rev
  have hE : ∀ p : Key X, MeasurableSet (region X k ν A B p) := region_meas h96 X k ν A B
  obtain ⟨hI, hEq⟩ := fin_ind (keys X ν T) (region X k ν A B)
    (fun p => weight X k comp rev p * density X p) (C (setup X) ^ 2) hE (region_sub X k ν A B)
  exact ⟨hE, hI, hEq⟩

end Integral528
end


-- 原模块 RootEdgeKernelSums487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def KernelSums : Prop :=
  ∀ (k : Kern) (L A0 ηm ψm T0 : ℝ) (ρ : ℝ) (Z : PositionSet ρ) (D a b : ℕ),
    1 ≤ L → 0 < A0 → 1 ≤ k.Y → 1 ≤ D →
    (∀ t, |k.η t| ≤ ηm) → (∀ t, |k.ψ1 t| ≤ ψm) →
    (∀ t, T0 < |t| → k.ψ1 t = 0) → k.cmp = cmpM1 L A0 k.Y →
    ∀ rev : Bool,
      (∑ z ∈ Z.points, ‖modelK k false rev e1 z D a b‖) ≤ 16 * ηm ^ 2 * max ψm 0 ∧
      (∑ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖) ≤
        64 * (2 * max T0 0 + 1) * ηm ^ 2 * max ψm 0 * L ^ (3 * A0)

end RootEdge487
end


-- 原模块 KernelMeasure532
section
namespace KernelMeasure532
open MeasureTheory Set Metric
open scoped BigOperators

lemma dZ_mul_bound (θ : ℝ) (h : ℤ) (k : ℕ) (hk : k ≠ 0) :
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ ≤ (k : ℝ) * Dirty.dZ (θ - h / k) := by
  have hh : (((h : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h, by simp⟩
  have he : k • ((θ - h / k : ℝ) : UnitAddCircle) = k • (θ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he' : (k : ℝ) * (θ - h / k) = (k : ℝ) * θ - h := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he', AddCircle.coe_sub, hh, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  calc
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ = ‖k • ((θ - h / k : ℝ) : UnitAddCircle)‖ := by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _ ≤ (k : ℝ) * ‖((θ - h / k : ℝ) : UnitAddCircle)‖ := norm_nsmul_le
    _ = (k : ℝ) * Dirty.dZ (θ - h / k) := by rw [UnitAddCircle.norm_eq]; rfl

noncomputable def arcPreimage (k : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((k : ℝ) * r)

lemma arcPreimage_subset (k : ℕ) (r : ℝ) : arcPreimage k r ⊆ Ico 0 1 := inter_subset_left

lemma measure_arcPreimage (k : ℕ) (hk : k ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (arcPreimage k r) ≤ 2 * k * r := by
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (by exact_mod_cast hk : (k : ℤ) ≠ 0)).comp (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((k : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((k : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((k : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (arcPreimage k r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1_bound (L A0 Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Dirty.M1 L A0 Y) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (k : ℕ) (hk : k ∈ s) : k ≠ 0 ∧ (k : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hkN.trans (Nat.floor_le hQ)⟩
  have hsub : Dirty.M1 L A0 Y ⊆ ⋃ k ∈ s, arcPreimage k r := by
    rintro θ ⟨hθ0, hθ1, k, h, hk, hkQ, _hgcd, hd⟩
    have hk0 : k ≠ 0 := by omega
    have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff' hk0).mpr hkQ⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hks, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((k : ℤ) • (θ : UnitAddCircle)) 0 ≤ (k : ℝ) * r
    rw [dist_zero_right]
    exact (dZ_mul_bound θ h k hk0).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k))
  have hunion : (⋃ k ∈ s, arcPreimage k r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨k, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ k ∈ s, arcPreimage k r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Dirty.M1 L A0 Y) ≤ volume.real (⋃ k ∈ s, arcPreimage k r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ k ∈ s, volume.real (arcPreimage k r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro k hk
      exact (measure_arcPreimage k (hs k hk).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs k hk).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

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

end KernelMeasure532
end


-- 原模块 KernelFibres532
section
namespace KernelFibres532
open Count Dirty RootEdge487
open scoped BigOperators

lemma tau_bounds {ρ : ℝ} (Z : PositionSet ρ) {z : Vec} (hz : z ∈ Z.points) :
    (1 : ℝ) / 16 ≤ tau ρ z ∧ tau ρ z ≤ 16 := by
  simpa [tau, e1] using Z.ratio_bounds e1 Z.root_mem z hz

lemma fibre_card {ρ : ℝ} (Z : PositionSet ρ) (j : ℤ) :
    (Z.points.filter (fun z => z.2 = j)).card ≤ 16 := by
  classical
  let s := Z.points.filter (fun z => z.2 = j)
  let m : ℤ := ⌈ρ * (j : ℝ) + 1 / 16⌉
  have hm : ρ * (j : ℝ) + 1 / 16 ≤ (m : ℝ) := Int.le_ceil _
  have hi : s.image Prod.fst ⊆ Finset.Icc m (m + 15) := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hz' := Finset.mem_filter.mp hz
    have h := tau_bounds Z hz'.1
    simp only [tau, hz'.2] at h
    have hlo : m ≤ z.1 := Int.ceil_le.mpr (by linarith [h.1])
    have hdiff : (z.1 : ℝ) < ((m + 16 : ℤ) : ℝ) := by
      push_cast
      linarith [h.2]
    have hhi : z.1 ≤ m + 15 := by
      have : z.1 < m + 16 := by exact_mod_cast hdiff
      omega
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hinj : Set.InjOn Prod.fst (↑s : Set Vec) := by
    intro z hz w hw he
    exact Prod.ext he ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
  calc
    s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc m (m + 15)).card := Finset.card_le_card hi
    _ = 16 := by
      rw [Int.card_Icc, show m + 15 + 1 - m = 16 by omega]
      norm_num

end KernelFibres532
end


-- 原模块 KernelScalars532
section
namespace KernelScalars532
open Count Dirty RootEdge487

lemma env_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm) (z w : Vec) :
    |env k z w D a b| ≤ ηm ^ 2 * max ψm 0 := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ max ψm 0 := le_max_right _ _
  have hDr : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  unfold env
  split_ifs with hd hw
  · have hd0 : 0 ≤ k.d0 / D := by apply div_nonneg <;> linarith [hw.2]
    have hd1 : k.d0 / D ≤ 1 := (div_le_one hDr).mpr hw.1
    simp only [mul_one, abs_mul, abs_of_nonneg hd0]
    calc
      k.d0 / D * |k.η (a / k.Y)| * |k.η (b / k.Y)| *
          |k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y)| ≤
        1 * ηm * ηm * max ψm 0 := by
          exact mul_le_mul (mul_le_mul (mul_le_mul hd1 (hη _) (abs_nonneg _) (by norm_num))
            (hη _) (abs_nonneg _) (by positivity))
            ((hψ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      _ = ηm ^ 2 * max ψm 0 := by ring
  · simp
    positivity
  · simp
    positivity

lemma env_nonzero (k : Kern) (D a b : ℕ) (z w : Vec)
    (h : env k z w D a b ≠ 0) :
    (D : ℤ) ∣ det z w ∧ k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
  have hd : (D : ℤ) ∣ det z w := by
    by_contra hn
    simp [env, hn] at h
  refine ⟨hd, ?_⟩
  intro hp
  apply h
  simp only [env, ite_eq_left hd, hp, mul_zero]

lemma raw_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm) (z w : Vec) :
    ‖PsiRaw k z w D a b‖ ≤ ηm ^ 2 * max ψm 0 := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm D a b hD hη hψ z w
  · simp
    positivity

lemma raw_nonzero (k : Kern) (D a b : ℕ) (z w : Vec)
    (h : PsiRaw k z w D a b ≠ 0) : det z w = (D : ℤ) * ((b : ℤ) - a) := by
  have he : env k z w D a b ≠ 0 := by
    intro hz
    simp [PsiRaw, hz] at h
  have hd := (env_nonzero k D a b z w he).1
  have hq : det z w / D = (b : ℤ) - a := by
    by_contra hh
    simp [PsiRaw, hh] at h
  rw [← hq]
  exact (Int.mul_ediv_cancel' hd).symm

lemma comp_bound (k : Kern) (ηm ψm C : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hC : 0 ≤ C) (hc : ∀ n, ‖k.cmp n‖ ≤ C) (z w : Vec) :
    ‖PsiComp k z w D a b‖ ≤ (ηm ^ 2 * max ψm 0) * C := by
  rw [PsiComp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (env_bound k ηm ψm D a b hD hη hψ z w) (hc _) (norm_nonneg _) (by positivity)

lemma comp_support (k : Kern) (T0 : ℝ) (D a b : ℕ) (hY : 1 ≤ k.Y)
    (hψ : ∀ t, T0 < |t| → k.ψ1 t = 0) (z w : Vec)
    (h : PsiComp k z w D a b ≠ 0) :
    (D : ℤ) ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
  have he : env k z w D a b ≠ 0 := by
    intro hz
    simp [PsiComp, hz] at h
  obtain ⟨hd, hp⟩ := env_nonzero k D a b z w he
  refine ⟨hd, ?_⟩
  have hb : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ max T0 0 := by
    have : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ T0 := le_of_not_gt (fun ht => hp (hψ _ ht))
    exact this.trans (le_max_left _ _)
  rw [abs_div, abs_of_pos (by linarith : 0 < k.Y)] at hb
  exact (div_le_iff₀ (by linarith : 0 < k.Y)).mp hb

end KernelScalars532
end


-- 原模块 KernelRows532
section
namespace KernelRows532
open Count Dirty RootEdge487 KernelFibres532 KernelScalars532
open scoped BigOperators

lemma sum_one_fibre {ρ : ℝ} (Z : PositionSet ρ) (f : Vec → ℝ) (M : ℝ) (j : ℤ)
    (hM : 0 ≤ M) (hf : ∀ z ∈ Z.points, f z ≤ M)
    (hs : ∀ z ∈ Z.points, f z ≠ 0 → z.2 = j) :
    (∑ z ∈ Z.points, f z) ≤ 16 * M := by
  classical
  have he : (∑ z ∈ Z.points, f z) =
      ∑ z ∈ Z.points.filter (fun z => z.2 = j), f z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    split_ifs with h
    · rfl
    · exact not_not.mp (fun hn => h (hs z hz hn))
  rw [he]
  calc
    (∑ z ∈ Z.points.filter (fun z => z.2 = j), f z) ≤
        ∑ z ∈ Z.points.filter (fun z => z.2 = j), M := by
      apply Finset.sum_le_sum
      intro z hz
      exact hf z (Finset.mem_filter.mp hz).1
    _ = ((Z.points.filter (fun z => z.2 = j)).card : ℝ) * M := by simp
    _ ≤ 16 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card Z j) hM

lemma sum_many_fibres {ρ : ℝ} (Z : PositionSet ρ) (f : Vec → ℝ) (M : ℝ)
    (I : Finset ℤ) (D : ℤ) (hM : 0 ≤ M)
    (hpos : ∀ z, 0 ≤ f z) (hf : ∀ z ∈ Z.points, f z ≤ M)
    (hs : ∀ z ∈ Z.points, f z ≠ 0 → ∃ u ∈ I, z.2 = D * u) :
    (∑ z ∈ Z.points, f z) ≤ (I.card : ℝ) * (16 * M) := by
  classical
  calc
    (∑ z ∈ Z.points, f z) ≤
        ∑ z ∈ Z.points, ∑ u ∈ I, if z.2 = D * u then f z else 0 := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hh : f z = 0
      · rw [hh]
        positivity
      · obtain ⟨u, hu, hz'⟩ := hs z hz hh
        calc
          f z = (if z.2 = D * u then f z else 0) := by rw [ite_eq_left hz']
          _ ≤ ∑ u ∈ I, if z.2 = D * u then f z else 0 :=
            Finset.single_le_sum (f := fun v : ℤ => if z.2 = D * v then f z else 0)
              (fun v _ => by split_ifs <;> simp_all [hpos]) hu
    _ = ∑ u ∈ I, ∑ z ∈ Z.points.filter (fun z => z.2 = D * u), f z := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ u ∈ I, 16 * M := by
      apply Finset.sum_le_sum
      intro u hu
      calc
        (∑ z ∈ Z.points.filter (fun z => z.2 = D * u), f z) ≤
            ∑ z ∈ Z.points.filter (fun z => z.2 = D * u), M := by
          apply Finset.sum_le_sum
          intro z hz
          exact hf z (Finset.mem_filter.mp hz).1
        _ = ((Z.points.filter (fun z => z.2 = D * u)).card : ℝ) * M := by simp
        _ ≤ 16 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card Z (D*u)) hM
    _ = (I.card : ℝ) * (16 * M) := by simp

lemma model_raw_bound (k : Kern) (ηm ψm : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (rev : Bool) (z : Vec) :
    ‖modelK k false rev e1 z D a b‖ ≤ ηm ^ 2 * max ψm 0 := by
  cases rev
  · exact raw_bound k ηm ψm D a b hD hη hψ e1 z
  · exact raw_bound k ηm ψm D b a hD hη hψ z e1

lemma model_raw_support (k : Kern) (D a b : ℕ) (rev : Bool) (z : Vec)
    (h : ‖modelK k false rev e1 z D a b‖ ≠ 0) :
    z.2 = (D : ℤ) * ((b : ℤ) - a) := by
  have hh : modelK k false rev e1 z D a b ≠ 0 := by simpa using h
  cases rev
  · have he := raw_nonzero k D a b e1 z hh
    simpa [det, e1] using he
  · have he := raw_nonzero k D b a z e1 hh
    simp only [det, e1, Prod.fst, Prod.snd, mul_zero, mul_one, zero_sub] at he
    linear_combination -he

lemma model_comp_bound (k : Kern) (ηm ψm C : ℝ) (D a b : ℕ) (hD : 1 ≤ D)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hC : 0 ≤ C) (hc : ∀ n, ‖k.cmp n‖ ≤ C) (rev : Bool) (z : Vec) :
    ‖modelK k true rev e1 z D a b‖ ≤ (ηm ^ 2 * max ψm 0) * C := by
  cases rev
  · exact comp_bound k ηm ψm C D a b hD hη hψ hC hc e1 z
  · exact comp_bound k ηm ψm C D b a hD hη hψ hC hc z e1

lemma model_comp_support (k : Kern) (T0 : ℝ) (D a b : ℕ) (hY : 1 ≤ k.Y)
    (hψ : ∀ t, T0 < |t| → k.ψ1 t = 0) (rev : Bool) (z : Vec)
    (h : ‖modelK k true rev e1 z D a b‖ ≠ 0) :
    ∃ u : ℤ, z.2 = (D : ℤ) * u ∧ |(u : ℝ)| ≤ max T0 0 * k.Y := by
  have hh : modelK k true rev e1 z D a b ≠ 0 := by simpa using h
  cases rev
  · obtain ⟨hd, hb⟩ := comp_support k T0 D a b hY hψ e1 z hh
    refine ⟨det e1 z / D, ?_, hb⟩
    simpa [det, e1] using (Int.mul_ediv_cancel' hd).symm
  · obtain ⟨hd, hb⟩ := comp_support k T0 D b a hY hψ z e1 hh
    refine ⟨-(det z e1 / D), ?_, ?_⟩
    · have he := (Int.mul_ediv_cancel' hd).symm
      simp only [det, e1, Prod.fst, Prod.snd, mul_zero, mul_one, zero_sub] at he ⊢
      linear_combination -he
    · simpa using hb

end KernelRows532
end
