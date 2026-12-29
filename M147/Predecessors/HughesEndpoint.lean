module

public import Predecessors.HughesDefs

@[expose] public section

set_option backward.privateInPublic true

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 EndTargets
section
/-! Target shapes for Endpoint. Statements only; no proofs. -/

namespace EngineEnd

open Reg Count Dirty Engine EngineRoot EnginePair

/-- Bij (lines 934-947 and 1031): the bijection between pairs of joined states and the data
`(D-list, a, b, m, k, r, s)`, summed over the dyadic scales. An exact identity. -/
def Bij : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
    opSum X k L A0 ν M N σ α β n = pairSum X k L A0 ν M N σ α β

/-- W (line 1035): `0 ≤ w ≤ 1` and the union bound for `1 - w(a,b)`, exact form. -/
def W : Prop :=
  ∀ (X : Data) (a b : Tup X),
    0 ≤ wAB X a b ∧ wAB X a b ≤ 1 ∧
    1 - wAB X a b ≤ ∑ i : Fin X.K,
      ((X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2)

/-- OBody: the operator side of the headline (lines 1024-1035). The coprime sum with the weights `w(a,b)`
is bounded by the number of dyadic scales times the operator bound. -/
def OBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        0 < M → x ^ (1 / 6 : ℝ) ≤ k.Y * M → x ^ (1 / 6 : ℝ) ≤ N → 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch * (n : ℝ) * (k.Y * M * N) * (Sa * Sb) ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- O: `OBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def O : Prop := Inputs → OBody

end EngineEnd
end


-- 原模块 O566
section
/-!
# O from Bij (the paper lines 1024-1035), plan test

`theorem EngineEndO566.o_of_bij (hBij : EngineEnd.Bij) : EngineEnd.O`.
Intended gate call: `pg lean <O node> --uses <Bij node> --file O566.lean --module O566 --decl EngineEndO566.o_of_bij`.
Fresh namespace; imports only the frozen `EndTargets` (which imports `EndDefs`).
-/

namespace EngineEndO566

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `RootHyp` reads only `k.Y`, `k.cmp`, `k.η`, `k.ψ1` (through `BHyp`: `1 ≤ k.Y`, `BFirst ≤ cY k.Y`), never
`k.d0`; so it holds at `kAt k j`. Definitional. -/
theorem rootHyp_kAt {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ} {ψ : ℝ → ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern} (j : ℕ)
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) :
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX (kAt k j) := h

/-- `|σ(n)| = 1` when every `|σ_p| = 1` (line 902). -/
theorem norm_sig {σ : ℕ → ℂ} (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (n : ℕ) : ‖sig σ n‖ = 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)

/-- `|f_σ| ≤ Sa Sb` on every arithmetic state. -/
theorem fSig_norm_le {X : Data} {A B : ℝ} {σ : ℕ → ℂ} {α β : ℤ → ℂ} {Sa Sb : ℝ}
    (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (hα : ∀ m : ℤ, ‖α m‖ ≤ Sa) (hβ : ∀ s : ℤ, ‖β s‖ ≤ Sb)
    (y : AState X A B) : ‖fSig X A B σ α β y‖ ≤ Sa * Sb := by
  unfold fSig
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sig hσ, one_mul]
  exact mul_le_mul (hα _) (hβ _) (norm_nonneg _) ((norm_nonneg _).trans (hα 0))

/-- The sum over the scales: `∑_{j<n} 2^{-j} · Ck (2^j Y M) N S^2 F = n Ck Y M N S^2 F`, as an
inequality from per-scale bounds. -/
theorem sum_scales {n : ℕ} {Y M N Ck S F : ℝ} (z : ℕ → ℂ)
    (hz : ∀ j < n, ‖z j‖ ≤ Ck * (2 ^ j * Y * M * N) * S ^ 2 * F) :
    ‖∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * z j‖ ≤ Ck * (n : ℝ) * (Y * M * N) * S ^ 2 * F := by
  calc ‖∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * z j‖
      ≤ ∑ j ∈ Finset.range n, ‖((2 : ℂ) ^ j)⁻¹ * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, Ck * (Y * M * N) * S ^ 2 * F := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j < n := Finset.mem_range.1 hj
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
        have h2 : (0 : ℝ) < 2 ^ j := by positivity
        calc ((2 : ℝ) ^ j)⁻¹ * ‖z j‖ ≤ ((2 : ℝ) ^ j)⁻¹ * (Ck * (2 ^ j * Y * M * N) * S ^ 2 * F) :=
              mul_le_mul_of_nonneg_left (hz j hjn) (inv_nonneg.2 h2.le)
          _ = Ck * (Y * M * N) * S ^ 2 * F := by field_simp
    _ = Ck * (n : ℝ) * (Y * M * N) * S ^ 2 * F := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- O from Bij: `Bij → Inputs → OBody`. Uses `KBound` at each scale `j < n` with `A = 2^j Y M`
and `EnginePairPlan.RH` (a). -/
theorem o_of_bij (hBij : Bij) : O := by
  rintro ⟨hK, hRH⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hEK hCf hcY hcθ
  obtain ⟨Ck, x0, hCk⟩ := hK ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hν hc hκ hθ
    hθκ hE0 hA0 hEK hCf hcY hcθ
  refine ⟨Ck, max x0 3, ?_⟩
  intro x hx X hX k M N Sa Sb σ α β n hRoot hJ hM hYM hN hcap hσ hαs hαb hβs hβb hom
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have h6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hNpos : 0 < N := lt_of_lt_of_le h6 hN
  have hR := hRoot
  unfold RootHyp BHyp at hR
  obtain ⟨⟨_, _, _, _, hY1, _⟩, _, _, _, _, hηs, hψeq⟩ := hR
  have hYpos : 0 < k.Y := by linarith
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hCfpos : 0 < Cflat := by
    have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
    linarith
  have hsite := (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k hRoot).1 hc hCfpos hlog
  have hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4 := by
    intro u hu
    by_contra hcon
    refine hu (hηs u ?_)
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr (not_le.1 h)
  have hψ1 : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1 := by
    intro u hu
    rw [hψeq]
    exact hψ4 u hu
  rw [← hBij X k (Real.log x) A0 ν M N σ α β n hν hYpos hM hNpos hsite hη hψ1 hσ hαs hβs hom]
  unfold opSum
  apply sum_scales
  intro j hjn
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2jn : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hjn.le
  have hYMpos : 0 < k.Y * M := mul_pos hYpos hM
  have hA6 : x ^ (1 / 6 : ℝ) ≤ 2 ^ j * k.Y * M := by
    rw [mul_assoc]
    nlinarith
  have hA2 : 2 ^ j * k.Y * M ≤ x ^ (2 : ℝ) := by
    calc (2 : ℝ) ^ j * k.Y * M = 2 ^ j * (k.Y * M) := by ring
      _ ≤ 2 ^ n * (k.Y * M) := mul_le_mul_of_nonneg_right h2jn hYMpos.le
      _ = 2 ^ n * k.Y * M := by ring
      _ ≤ x ^ (2 : ℝ) := hcap
  exact hCk x hx0 X hX (kAt k j) (2 ^ j * k.Y * M) N (Sa * Sb) (fSig X (2 ^ j * k.Y * M) N σ α β)
    (rootHyp_kAt j hRoot) hJ hA6 hN hA2 (fSig_norm_le hσ hαb hβb)

end EngineEndO566
end


-- 原模块 EndCmpReal
section
/-!
# Reality of the comparison integral (the paper lines 889, 930, 1031)

Imports the module's frozen `EndDefs` by name. Statement only; no proof.

`Engine.cmpNu L A0 Y ν n = ∫_{M_ν} e(θ n) dθ` (line 889, frozen in `EngineDefs`). `pairStar` conjugates the
kernel entry `𝒦((P,G),(Q,G'))` (line 930), while `Hnu` in `Dterm` carries `cmpNu` unconjugated (line 891), so
the identity of line 1031 needs `conj (cmpNu …) = cmpNu …`. It holds for every real `L, A0, Y` and every
integer `ν, n`, with no hypothesis: `M_ν ∩ (0,1)` is invariant under `θ ↦ 1 - θ` (since `M_1 ∩ (0,1)` is,
with the witness `(kk, -h)`), and `θ ↦ 1 - θ` preserves Lebesgue measure.
-/

namespace EngineEnd

/-- `conj (cmpNu L A0 Y ν n) = cmpNu L A0 Y ν n` for all real `L, A0, Y` and all integers `ν, n`. -/
def CmpNuReal : Prop :=
  ∀ (L A0 Y : ℝ) (ν n : ℤ), (starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n) = Engine.cmpNu L A0 Y ν n

end EngineEnd
end


-- 原模块 CmpRealReview
section
/-!
Review check of n32: a Lean proof, against the frozen `EngineDefs` (n12) and `DirtyDefs` (n11),
that `Engine.cmpNu L A0 Y ν n` is real for all real `L A0 Y` and integers `ν n`, following the argument of
the n32 report: `dZ` is even and 1-periodic (via `round_le`, `round_add_intCast`), the existential body `B`
of `Dirty.M1` is even and 1-periodic on the whole line, `Int.fract x ∈ M1 ↔ B x`, hence `M1nu` is invariant
under `θ ↦ 1 - θ` off `{0, 1}`, and `θ ↦ 1 - θ` preserves Lebesgue measure.
-/

open MeasureTheory

namespace CmpRealReview

lemma dZ_neg (x : ℝ) : Dirty.dZ (-x) = Dirty.dZ x := by
  unfold Dirty.dZ
  apply le_antisymm
  · calc |-x - (round (-x) : ℝ)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le (-x) (-round x)
      _ = |x - (round x : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
  · calc |x - (round x : ℝ)| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le x (-round (-x))
      _ = |-x - (round (-x) : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring

lemma dZ_add_int (x : ℝ) (m : ℤ) : Dirty.dZ (x + m) = Dirty.dZ x := by
  unfold Dirty.dZ
  rw [round_add_intCast]
  congr 1; push_cast; ring

/-- The existential body of `Dirty.M1`, on the whole real line. -/
def B (L A0 Y : ℝ) (x : ℝ) : Prop :=
  ∃ kk : ℕ, ∃ h : ℤ, 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1 ∧
    Dirty.dZ (x - h / kk) ≤ 2 * L ^ A0 / Y

lemma B_add_int (L A0 Y x : ℝ) (m : ℤ) : B L A0 Y (x + m) ↔ B L A0 Y x := by
  unfold B
  constructor
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, h, h1, h2, h3, ?_⟩
    have e : x + (m : ℝ) - (h : ℝ) / (kk : ℝ) = (x - (h : ℝ) / (kk : ℝ)) + (m : ℝ) := by ring
    rw [e, dZ_add_int] at h4
    exact h4
  · rintro ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, h, h1, h2, h3, ?_⟩
    have e : x + (m : ℝ) - (h : ℝ) / (kk : ℝ) = (x - (h : ℝ) / (kk : ℝ)) + (m : ℝ) := by ring
    rw [e, dZ_add_int]
    exact h4

lemma gcd_neg_left' (h : ℤ) (k : ℤ) : Int.gcd (-h) k = Int.gcd h k := by
  simp [Int.gcd, Int.natAbs_neg]

lemma B_neg (L A0 Y x : ℝ) : B L A0 Y (-x) ↔ B L A0 Y x := by
  have key : ∀ y, B L A0 Y y → B L A0 Y (-y) := by
    rintro y ⟨kk, h, h1, h2, h3, h4⟩
    refine ⟨kk, -h, h1, h2, ?_, ?_⟩
    · rw [gcd_neg_left']; exact h3
    · have e : -y - ((-h : ℤ) : ℝ) / (kk : ℝ) = -(y - (h : ℝ) / (kk : ℝ)) := by push_cast; ring
      rw [e, dZ_neg]; exact h4
  constructor
  · intro hx
    have := key (-x) hx
    rwa [neg_neg] at this
  · exact key x

lemma fract_mem_M1 (L A0 Y x : ℝ) : Int.fract x ∈ Dirty.M1 L A0 Y ↔ B L A0 Y x := by
  have hx : B L A0 Y (Int.fract x) ↔ B L A0 Y x := by
    rw [← B_add_int L A0 Y (Int.fract x) (⌊x⌋), Int.fract_add_floor]
  show (0 ≤ Int.fract x ∧ Int.fract x < 1 ∧ B L A0 Y (Int.fract x)) ↔ _
  rw [hx]
  exact ⟨fun h => h.2.2, fun h => ⟨Int.fract_nonneg x, Int.fract_lt_one x, h⟩⟩

lemma mem_M1nu_iff (L A0 Y : ℝ) (ν : ℤ) (θ : ℝ) :
    θ ∈ Engine.M1nu L A0 Y ν ↔ (0 ≤ θ ∧ θ < 1) ∧ B L A0 Y (-(ν : ℝ) * θ) := by
  show (0 ≤ θ ∧ θ < 1 ∧ Int.fract (-(ν : ℝ) * θ) ∈ Dirty.M1 L A0 Y) ↔ _
  rw [fract_mem_M1]
  exact and_assoc.symm

lemma refl_mem (L A0 Y : ℝ) (ν : ℤ) (θ : ℝ) (h0 : θ ≠ 0) (h1 : θ ≠ 1) :
    (1 - θ) ∈ Engine.M1nu L A0 Y ν ↔ θ ∈ Engine.M1nu L A0 Y ν := by
  rw [mem_M1nu_iff, mem_M1nu_iff]
  have hB : B L A0 Y (-(ν : ℝ) * (1 - θ)) ↔ B L A0 Y (-(ν : ℝ) * θ) := by
    have e : -(ν : ℝ) * (1 - θ) = -(-(ν : ℝ) * θ) + ((-ν : ℤ) : ℝ) := by push_cast; ring
    rw [e, B_add_int, B_neg]
  rw [hB]
  have hI : (0 ≤ 1 - θ ∧ 1 - θ < 1) ↔ (0 ≤ θ ∧ θ < 1) := by
    constructor
    · rintro ⟨a, b⟩
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le (show θ ≤ 1 by linarith) with h | h
      · exact h
      · exact absurd h h1
    · rintro ⟨a, b⟩
      refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le a with h | h
      · linarith
      · exact absurd h.symm h0
  rw [hI]

lemma ae_refl (L A0 Y : ℝ) (ν : ℤ) :
    ((fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν) =ᵐ[volume] Engine.M1nu L A0 Y ν := by
  have h01 : (volume : Measure ℝ) ({0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hae : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ 0 ∧ θ ≠ 1 := by
    rw [ae_iff]
    apply measure_mono_null _ h01
    intro θ hθ
    simp only [Set.mem_ofPred_eq, ne_eq, not_and_or, not_not] at hθ
    rcases hθ with h | h <;> simp [h]
  filter_upwards [hae] with θ hθ
  exact refl_mem L A0 Y ν θ hθ.1 hθ.2

lemma conj_char (θ : ℝ) (n : ℤ) :
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 - θ : ℝ) : ℂ) * (n : ℂ)) := by
  rw [← Complex.exp_conj]
  have h1 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
      -(2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    ring
  have h2 : 2 * Real.pi * Complex.I * ((1 - θ : ℝ) : ℂ) * (n : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) + -(2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem cmpNu_real (L A0 Y : ℝ) (ν n : ℤ) :
    (starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n) = Engine.cmpNu L A0 Y ν n := by
  unfold Engine.cmpNu
  have hR : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have hE : MeasurableEmbedding (fun t : ℝ => 1 - t) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  let f : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))
  have step1 : (starRingEnd ℂ) (∫ θ in Engine.M1nu L A0 Y ν, f θ) =
      ∫ θ in Engine.M1nu L A0 Y ν, (starRingEnd ℂ) (f θ) := integral_conj.symm
  have step2 : (∫ θ in Engine.M1nu L A0 Y ν, (starRingEnd ℂ) (f θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν, f (1 - θ) := by
    congr 1
    ext θ
    exact conj_char θ n
  have step3 : (∫ θ in Engine.M1nu L A0 Y ν, f (1 - θ)) =
      ∫ θ in (fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν, f (1 - θ) :=
    (setIntegral_congr_set (ae_refl L A0 Y ν)).symm
  have step4 : (∫ θ in (fun t : ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν, f (1 - θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν, f θ :=
    hR.setIntegral_preimage_emb hE f (Engine.M1nu L A0 Y ν)
  exact step1.trans (step2.trans (step3.trans step4))

/-- Exact (not only a.e.) symmetry in `ν`: `M_{-ν} = M_ν` for all real `L A0 Y` (generalizes pin (3)). -/
lemma M1nu_neg (L A0 Y : ℝ) (ν : ℤ) : Engine.M1nu L A0 Y (-ν) = Engine.M1nu L A0 Y ν := by
  ext θ
  rw [mem_M1nu_iff, mem_M1nu_iff]
  have e : -(((-ν : ℤ)) : ℝ) * θ = -(-(ν : ℝ) * θ) := by push_cast; ring
  rw [e, B_neg]

theorem cmpNu_neg_nu (L A0 Y : ℝ) (ν n : ℤ) :
    Engine.cmpNu L A0 Y (-ν) n = Engine.cmpNu L A0 Y ν n := by
  unfold Engine.cmpNu
  rw [M1nu_neg]

/-- Evenness in the frequency, from reality: `cmpNu (-n) = conj (cmpNu n) = cmpNu n`. -/
theorem cmpNu_neg_n (L A0 Y : ℝ) (ν n : ℤ) :
    Engine.cmpNu L A0 Y ν (-n) = Engine.cmpNu L A0 Y ν n := by
  have h := cmpNu_real L A0 Y ν n
  rw [← h]
  unfold Engine.cmpNu
  rw [← integral_conj]
  congr 1
  ext θ
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

end CmpRealReview
end


-- 原模块 CmpRealGate
section
/-! Gate proof of n30: `EngineEnd.CmpNuReal`, from the review lemma `CmpRealReview.cmpNu_real`
(file CmpRealReview.lean, which imports only the frozen `EngineDefs`). -/

namespace CmpRealGate

theorem cmpNuReal : EngineEnd.CmpNuReal := CmpRealReview.cmpNu_real

end CmpRealGate
end


-- 原模块 EndPins567
section
/-!
Statements only, for audit before proof. Paper: lines 889-902, 934-947, 1029-1035.
The fixtures are conclusions of existential statements, not assumed validity.
No closed-stage proof is imported and no operator-bound axiom is introduced.
-/

namespace EngineEndPins567

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- All fields of the small Data fixtures, including the unused position data. -/
def Fixture (X : Data) (J : ℕ) (band : Finset ℕ) : Prop :=
  X.K = 1 ∧ X.J = J ∧ (∀ i, X.band i = band) ∧ (∀ i, X.w i = 0) ∧
  X.ρ = 0 ∧ X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0, 1))

noncomputable def eta (u : ℝ) : ℝ := if 1 ≤ u ∧ u ≤ 4 then 1 else 0
noncomputable def kernel : Kern := ⟨2, 1, eta, fun _ => 1, fun _ => 0⟩
noncomputable def sigma (p : ℕ) : ℂ := if p = 3 then Complex.I else 1
noncomputable def alpha (m : ℤ) : ℂ := if m = 1 then 1 + Complex.I else 0
noncomputable def beta (s : ℤ) : ℂ :=
  if s = 2 then 1 else if s = 4 then Complex.I else 0

/-- Every premise of the top-level audit's Bij, specialized to this fixture, as conclusions. -/
def RawValid (X : Data) : Prop :=
  (1 : ℤ) ≠ 0 ∧ 0 < kernel.Y ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
  (∀ q q' : Site X, val q = val q' → q = q') ∧
  (∀ u : ℝ, kernel.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) ∧
  (∀ u : ℝ, |u| ≤ 4 → kernel.ψ1 u = 1) ∧
  (∀ p : ℕ, ‖sigma p‖ = 1) ∧
  (∀ m : ℤ, alpha m ≠ 0 → (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * 1) ∧
  (∀ s : ℤ, beta s ≠ 0 → (2 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * 2 ∧
    ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
  (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ,
    IsOmission X G Dd → Dd < 2 ^ (1 : ℕ))

def At (X : Data) (x : AState X 2 2) (P : Vec) (primes : Finset ℕ) : Prop :=
  posA x = P ∧ (grpA x).image (fun q => val q) = primes

/-- Four nonzero endpoint values; two directed raw entries contribute to the sum. -/
def RawPin : Prop :=
  ∃ X : Data, Fixture X 0 {3, 5} ∧ RawValid X ∧
    M1 ((1 : ℝ) / 2) 1 2 = ∅ ∧
    (∀ i : Fin X.K, Vb X i = (8 : ℝ) / 15) ∧
    (∃ x32 x34 x52 x54 : AState X 2 2,
      At X x32 (3, 2) {3} ∧ At X x34 (3, 4) {3} ∧
      At X x52 (5, 2) {5} ∧ At X x54 (5, 4) {5} ∧
      fSig X 2 2 sigma alpha beta x32 = 1 - Complex.I ∧
      fSig X 2 2 sigma alpha beta x34 = -1 - Complex.I ∧
      fSig X 2 2 sigma alpha beta x52 = 1 + Complex.I ∧
      fSig X 2 2 sigma alpha beta x54 = 1 - Complex.I) ∧
    (∃ a b : Tup X, (∀ i, (a i).1 = 3) ∧ (∀ i, (b i).1 = 5) ∧
      wAB X a b = 1) ∧
    opSum X kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta 1 = (225 : ℂ) / 16 ∧
    pairSum X kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta = (225 : ℂ) / 16

/-- J=1, one band {3,5,7}: both distinct omissions and repeated omissions. -/
def WeightPin : Prop :=
  ∃ X : Data, Fixture X 1 {3, 5, 7} ∧
    (∀ i : Fin X.K, Vb X i = (71 : ℝ) / 105) ∧
    ∃ a b : Tup X, (∀ i, (a i).1 = 3) ∧ (∀ i, (b i).1 = 5) ∧
      wAB X a b = (15 : ℝ) / 71 ∧ wAB X a a = (36 : ℝ) / 71

/-- Displayed operator-bound type, copied verbatim from EndDefs (top-level audit comparison is external). -/
def KBoundDisplayed : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- Intended eventual proof is rfl. This asserts a definitional display, not KBound. -/
def KBoundPin : Prop := EngineEnd.KBound = KBoundDisplayed

def Pins : Prop := RawPin ∧ WeightPin ∧ KBoundPin

end EngineEndPins567
end


-- 原模块 EndPinsProof575
section
/-!
Proof of the frozen endpoint pins `EngineEndPins567.Pins` (n29; the paper lines 889-902,
934-947, 1029-1035). Imports the frozen `EndPins567` by name; restates none of its definitions.
RawPin: one band {3,5}, J=0, the j=0 box at A=B=2; M_1 is empty at L=1/2, A0=1, so every
comparison integral is 0; fSig is supported on four states; exactly two raw kernel entries
(15/8 each) meet that support; opSum = pairSum = 225/16. WeightPin: one band {3,5,7}, J=1.
KBoundPin: rfl.
-/

namespace EngineEndPins575

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPins567

def Zz0 : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    unfold Primitive e1
    decide
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    simp only [tau, e1]
    norm_num

def W0 : CompanionChoice Zz0 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = e1 := Finset.mem_singleton.1 hz
    subst hz'
    change det e1 (0, 1) = 1
    decide

def X3 : Data := ⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, Zz0, W0⟩

theorem fin3_eq (i j : Fin X3.K) : i = j := by
  have hi : i.val < 1 := i.2
  have hj : j.val < 1 := j.2
  exact Fin.ext (by omega)

theorem prodK3 {β : Type} [CommMonoid β] (f : Fin X3.K → β) : ∏ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fintype.prod_eq_single _ (fun i hi => absurd (fin3_eq i _) hi)

theorem P3 (i : Fin X3.K) : P X3 i = {3, 5} := by
  unfold P
  show Finset.filter Nat.Prime ({3, 5} : Finset ℕ) = {3, 5}
  rw [Finset.filter_true_of_mem]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num

theorem Vb3 (i : Fin X3.K) : Vb X3 i = (8 : ℝ) / 15 := by
  unfold Vb
  rw [P3, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

def q3 : Site X3 := ⟨⟨0, Nat.one_pos⟩, ⟨3, by rw [P3]; simp⟩⟩
def q5 : Site X3 := ⟨⟨0, Nat.one_pos⟩, ⟨5, by rw [P3]; simp⟩⟩

theorem site_cases (q : Site X3) : q = q3 ∨ q = q5 := by
  obtain ⟨i, p, hp⟩ := q
  have hi : i = ⟨0, Nat.one_pos⟩ := fin3_eq _ _
  subst hi
  have hp' := hp
  rw [P3] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl
  · left; rfl
  · right; rfl

theorem val_q3 : val q3 = 3 := rfl
theorem val_q5 : val q5 = 5 := rfl
theorem q3_ne_q5 : q3 ≠ q5 := by
  intro h
  have := congrArg val h
  rw [val_q3, val_q5] at this
  omega

theorem fin_eq (i j : Fin (setup X3).K) : i = j := by
  have hi : i.val < 1 := i.2
  have hj : j.val < 1 := j.2
  exact Fin.ext (by omega)

theorem isG_single (p : Site X3) : IsG (setup X3) {p} := by
  intro i
  show _ = 1
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  apply Finset.ext
  intro q
  constructor
  · intro h; exact (Finset.mem_filter.1 h).1
  · intro h; exact Finset.mem_filter.2 ⟨h, fin_eq _ _⟩

theorem isG_card (G : Finset (Site X3)) (h : IsG (setup X3) G) : ∃ q, G = {q} := by
  have h0 := h ⟨0, Nat.one_pos⟩
  have hf : G.filter (fun p => (setup X3).band p = ⟨0, Nat.one_pos⟩) = G :=
    Finset.filter_true_of_mem (fun p _ => fin_eq _ _)
  rw [hf] at h0
  exact Finset.card_eq_one.1 h0

theorem ceil2 : ⌈(2 : ℝ)⌉ = 2 := by norm_num
theorem floor32 : ⌊(16 : ℝ) * 2⌋ = 32 := by norm_num
theorem floor4 : ⌊(2 : ℝ) * 2⌋ = 4 := by norm_num

theorem box_mem (a b : ℤ) (ha1 : 2 ≤ a) (ha2 : a ≤ 32) (hb1 : 2 ≤ b) (hb2 : b ≤ 4)
    (hp : Int.gcd a b = 1) : ((a, b) : Vec) ∈ boxPts 2 2 := by
  classical
  unfold boxPts
  refine Finset.mem_filter.2 ⟨?_, hp⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ceil2, floor32, floor4]
  exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩

/-- The state `((a, s), {p})`. -/
def st (p : Site X3) (a s : ℤ) (h : (a, s) ∈ boxPts 2 2) (hd : ((val p : ℕ) : ℤ) ∣ a) :
    AState X3 2 2 :=
  ⟨⟨⟨(a, s), h⟩, {p}⟩, ⟨isG_single p, by
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact hd⟩⟩

def x32 : AState X3 2 2 :=
  st q3 3 2 (box_mem 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (3 : ℤ))
def x34 : AState X3 2 2 :=
  st q3 3 4 (box_mem 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (3 : ℤ))
def x52 : AState X3 2 2 :=
  st q5 5 2 (box_mem 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (5 : ℤ))
def x54 : AState X3 2 2 :=
  st q5 5 4 (box_mem 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (5 : ℤ))

theorem pos32 : posA x32 = (3, 2) := rfl
theorem pos34 : posA x34 = (3, 4) := rfl
theorem pos52 : posA x52 = (5, 2) := rfl
theorem pos54 : posA x54 = (5, 4) := rfl
theorem grp32 : grpA x32 = {q3} := rfl
theorem grp34 : grpA x34 = {q3} := rfl
theorem grp52 : grpA x52 = {q5} := rfl
theorem grp54 : grpA x54 = {q5} := rfl

theorem sig3 : sig sigma 3 = Complex.I := by
  unfold sig
  rw [Nat.Prime.primeFactors Nat.prime_three, Finset.prod_singleton]
  simp [sigma]

theorem sig5 : sig sigma 5 = 1 := by
  unfold sig
  rw [Nat.Prime.primeFactors Nat.prime_five, Finset.prod_singleton]
  simp [sigma]

theorem prodG_single (p : Site X3) : prodG X3 {p} = val p := by
  unfold prodG; rw [Finset.prod_singleton]

theorem f_gen (x : AState X3 2 2) (p : Site X3) (hg : grpA x = {p}) :
    fSig X3 2 2 sigma alpha beta x =
      (starRingEnd ℂ) (sig sigma (val p)) * alpha ((posA x).1 / ((val p : ℕ) : ℤ)) *
        (starRingEnd ℂ) (beta (posA x).2) := by
  unfold fSig
  rw [hg, prodG_single]

theorem f32 : fSig X3 2 2 sigma alpha beta x32 = 1 - Complex.I := by
  rw [f_gen x32 q3 grp32, pos32, val_q3, sig3]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

theorem f34 : fSig X3 2 2 sigma alpha beta x34 = -1 - Complex.I := by
  rw [f_gen x34 q3 grp34, pos34, val_q3, sig3]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

theorem f52 : fSig X3 2 2 sigma alpha beta x52 = 1 + Complex.I := by
  rw [f_gen x52 q5 grp52, pos52, val_q5, sig5]
  simp [alpha, beta]

theorem f54 : fSig X3 2 2 sigma alpha beta x54 = 1 - Complex.I := by
  rw [f_gen x54 q5 grp54, pos54, val_q5, sig5]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

/-! ### The comparison integral vanishes: `M_1` is empty at `L = 1/2`, `A0 = 1`. -/

theorem M1_empty (Y : ℝ) : M1 ((1 : ℝ) / 2) 1 Y = ∅ := by
  ext θ
  simp only [M1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, kk, h, hkk1, hkk2, _⟩
  rw [Real.rpow_one] at hkk2
  have : (1 : ℝ) ≤ kk := by exact_mod_cast hkk1
  linarith

theorem M1nu_empty (Y : ℝ) (ν : ℤ) : M1nu ((1 : ℝ) / 2) 1 Y ν = ∅ := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, M1_empty]
  rintro ⟨_, _, h⟩
  exact h

theorem cmp0 (Y : ℝ) (ν n : ℤ) : cmpNu ((1 : ℝ) / 2) 1 Y ν n = 0 := by
  unfold cmpNu
  rw [M1nu_empty]
  exact MeasureTheory.setIntegral_empty

/-! ### Support of `fSig`. -/

theorem f_support (y : AState X3 2 2) (hy : fSig X3 2 2 sigma alpha beta y ≠ 0) :
    y = x32 ∨ y = x34 ∨ y = x52 ∨ y = x54 := by
  obtain ⟨⟨⟨P, hP⟩, G⟩, hG, hdiv⟩ := y
  obtain ⟨q, rfl⟩ := isG_card G hG
  have hd : ((val q : ℕ) : ℤ) ∣ P.1 := hdiv q (Finset.mem_singleton_self q)
  rw [f_gen _ q rfl] at hy
  simp only [posA] at hy
  have hα : P.1 / ((val q : ℕ) : ℤ) = 1 := by
    by_contra h
    apply hy
    simp [alpha, h]
  have hβ : P.2 = 2 ∨ P.2 = 4 := by
    by_contra h
    push Not at h
    apply hy
    simp [beta, h.1, h.2]
  have hP1 : P.1 = ((val q : ℕ) : ℤ) := by
    have := Int.ediv_mul_cancel hd
    rw [hα, one_mul] at this
    exact this.symm
  obtain ⟨P1, P2⟩ := P
  simp only at hP1 hβ
  subst hP1
  rcases site_cases q with rfl | rfl <;> rcases hβ with rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

theorem ne_of_pos {x y : AState X3 2 2} (h : posA x ≠ posA y) : x ≠ y := fun e => h (e ▸ rfl)

theorem sum_reduce (F : AState X3 2 2 → ℂ)
    (hF : ∀ y, fSig X3 2 2 sigma alpha beta y = 0 → F y = 0) :
    ∑ y, F y = F x32 + F x34 + F x52 + F x54 := by
  classical
  have hsub : ({x32, x34, x52, x54} : Finset (AState X3 2 2)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · rw [Finset.mem_singleton]
      exact ne_of_pos (by rw [pos52, pos54]; decide)
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_pos (by rw [pos34, pos52]; decide), ne_of_pos (by rw [pos34, pos54]; decide)⟩
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨ne_of_pos (by rw [pos32, pos34]; decide), ne_of_pos (by rw [pos32, pos52]; decide),
        ne_of_pos (by rw [pos32, pos54]; decide)⟩
  · intro y _ hy
    apply hF
    by_contra hne
    rcases f_support y hne with rfl | rfl | rfl | rfl <;> simp at hy


/-! ### Kernel entries on the four supported states. -/

theorem KK_raw (x y : AState X3 2 2) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y = kNuRaw X3 (kAt kernel 0) 1 2 2 x y := by
  unfold KK kNuComp PsiCompNu
  rw [cmp0]
  simp

theorem inter35 : ({q3} : Finset (Site X3)) ∩ {q5} = ∅ :=
  Finset.singleton_inter_of_notMem (by rw [Finset.mem_singleton]; exact q3_ne_q5)
theorem inter53 : ({q5} : Finset (Site X3)) ∩ {q3} = ∅ :=
  Finset.singleton_inter_of_notMem (by rw [Finset.mem_singleton]; exact q3_ne_q5.symm)

theorem joined35 : JoinedG X3 {q3} {q5} := by
  intro i; rw [inter35]; rfl
theorem joined53 : JoinedG X3 {q5} {q3} := by
  intro i; rw [inter53]; rfl
theorem not_joined (p : Site X3) : ¬ JoinedG X3 {p} {p} := by
  intro h
  have h0 := h p.1
  rw [Finset.inter_self, Finset.filter_singleton, ite_eq_left rfl, Finset.card_singleton] at h0
  exact absurd h0 (by decide)

theorem D35 : DprodG X3 {q3} {q5} = 1 := by unfold DprodG; rw [inter35]; rfl
theorem D53 : DprodG X3 {q5} {q3} = 1 := by unfold DprodG; rw [inter53]; rfl
theorem a35 : aprodG X3 {q3} {q5} = 5 := by
  unfold aprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5.symm),
    Finset.prod_singleton]; rfl
theorem b35 : bprodG X3 {q3} {q5} = 3 := by
  unfold bprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5),
    Finset.prod_singleton]; rfl
theorem a53 : aprodG X3 {q5} {q3} = 3 := by
  unfold aprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5),
    Finset.prod_singleton]; rfl
theorem b53 : bprodG X3 {q5} {q3} = 5 := by
  unfold bprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5.symm),
    Finset.prod_singleton]; rfl

theorem edgeC3 : edgeC X3 = 15 / 8 := by
  unfold edgeC
  rw [prodK3, Vb3]
  show (8 / 15 * (((0 : ℕ) : ℝ) + 1))⁻¹ = 15 / 8
  norm_num

theorem envNu1 (z z' : Vec) (a b : ℕ) (ha : a = 3 ∨ a = 5) (hb : b = 3 ∨ b = 5) :
    envNu (kAt kernel 0) 1 z z' 1 a b = 1 := by
  unfold envNu
  rw [ite_eq_left (by simp)]
  simp only [kAt, kernel, eta]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem KK_same (x y : AState X3 2 2) (p : Site X3) (hx : grpA x = {p}) (hy : grpA y = {p}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y = 0 := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, ite_eq_right (not_joined p)]

theorem KK35 (x y : AState X3 2 2) (hx : grpA x = {q3}) (hy : grpA y = {q5}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y =
      ((15 / 8 : ℝ) : ℂ) * (if det (posA x) (posA y) = 2 then 1 else 0) := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, ite_eq_left joined35, D35, a35, b35, edgeC3]
  unfold PsiRawNu
  rw [envNu1 _ _ 5 3 (Or.inr rfl) (Or.inl rfl)]
  simp

theorem KK53 (x y : AState X3 2 2) (hx : grpA x = {q5}) (hy : grpA y = {q3}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y =
      ((15 / 8 : ℝ) : ℂ) * (if det (posA x) (posA y) = -2 then 1 else 0) := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, ite_eq_left joined53, D53, a53, b53, edgeC3]
  unfold PsiRawNu
  rw [envNu1 _ _ 3 5 (Or.inl rfl) (Or.inr rfl)]
  simp

theorem C3 : C (setup X3) ^ 2 = 15 / 8 := by
  unfold C
  rw [Fintype.prod_eq_single ⟨0, Nat.one_pos⟩ (fun i hi => absurd (fin_eq i _) hi)]
  show Real.sqrt ((Vb X3 ⟨0, Nat.one_pos⟩ ^ (0 + 1))⁻¹ * ((0 + 1).factorial : ℝ)) ^ 2 = 15 / 8
  rw [Vb3, Real.sq_sqrt (by norm_num)]
  norm_num

theorem pairStar_val :
    pairStar X3 (KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2) (fSig X3 2 2 sigma alpha beta) =
      225 / 16 := by
  unfold pairStar
  have hin : ∀ x : AState X3 2 2,
      ∑ y, KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y * fSig X3 2 2 sigma alpha beta y =
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x32 * fSig X3 2 2 sigma alpha beta x32 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x34 * fSig X3 2 2 sigma alpha beta x34 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x52 * fSig X3 2 2 sigma alpha beta x52 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x54 * fSig X3 2 2 sigma alpha beta x54 :=
    fun x => sum_reduce _ (fun y hy => by rw [hy, mul_zero])
  simp only [hin]
  rw [sum_reduce _ (fun y hy => by rw [hy, zero_mul])]
  rw [KK_same x32 x32 q3 grp32 grp32, KK_same x32 x34 q3 grp32 grp34,
    KK35 x32 x52 grp32 grp52, KK35 x32 x54 grp32 grp54,
    KK_same x34 x32 q3 grp34 grp32, KK_same x34 x34 q3 grp34 grp34,
    KK35 x34 x52 grp34 grp52, KK35 x34 x54 grp34 grp54,
    KK53 x52 x32 grp52 grp32, KK53 x52 x34 grp52 grp34,
    KK_same x52 x52 q5 grp52 grp52, KK_same x52 x54 q5 grp52 grp54,
    KK53 x54 x32 grp54 grp32, KK53 x54 x34 grp54 grp34,
    KK_same x54 x52 q5 grp54 grp52, KK_same x54 x54 q5 grp54 grp54]
  rw [pos32, pos34, pos52, pos54, f32, f34, f52, f54, C3]
  have d1 : det (3, 2) (5, 2) = -4 := by decide
  have d2 : det (3, 2) (5, 4) = 2 := by decide
  have d3 : det (3, 4) (5, 2) = -14 := by decide
  have d4 : det (3, 4) (5, 4) = -8 := by decide
  have d5 : det (5, 2) (3, 2) = 4 := by decide
  have d6 : det (5, 2) (3, 4) = 14 := by decide
  have d7 : det (5, 4) (3, 2) = -2 := by decide
  have d8 : det (5, 4) (3, 4) = 8 := by decide
  rw [d1, d2, d3, d4, d5, d6, d7, d8]
  simp only [map_add, map_mul, map_one, map_zero, map_sub, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  norm_num
  simp only [Complex.ext_iff]
  norm_num

theorem opSum_val : opSum X3 kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta 1 = 225 / 16 := by
  unfold opSum
  rw [Finset.sum_range_one]
  have hA : (2 : ℝ) ^ 0 * kernel.Y * 1 = 2 := by simp [kernel]
  rw [hA, pow_zero, inv_one, one_mul]
  exact pairStar_val

/-! ### The pair side. -/

def a3 : Tup X3 := fun _ => ⟨3, by rw [P3]; simp⟩
def a5 : Tup X3 := fun _ => ⟨5, by rw [P3]; simp⟩

theorem tup_cases (a : Tup X3) : a = a3 ∨ a = a5 := by
  have h : (a ⟨0, Nat.one_pos⟩).1 ∈ ({3, 5} : Finset ℕ) := by
    rw [← P3 ⟨0, Nat.one_pos⟩]; exact (a _).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · left; funext i
    have hi := fin3_eq i ⟨0, Nat.one_pos⟩
    subst hi
    exact Subtype.ext h
  · right; funext i
    have hi := fin3_eq i ⟨0, Nat.one_pos⟩
    subst hi
    exact Subtype.ext h

theorem a3_ne_a5 : a3 ≠ a5 := by
  intro h
  have := congrArg (fun a : Tup X3 => (a ⟨0, Nat.one_pos⟩).1) h
  simp [a3, a5] at this

theorem tup_sum (F : Tup X3 → ℂ) : ∑ a, F a = F a3 + F a5 :=
  Fintype.sum_eq_add a3 a5 a3_ne_a5 (fun a ⟨h3, h5⟩ => by
    rcases tup_cases a with rfl | rfl
    · exact absurd rfl h3
    · exact absurd rfl h5)

theorem aval3 : aval a3 = 3 := by unfold aval; rw [prodK3]; rfl
theorem aval5 : aval a5 = 5 := by unfold aval; rw [prodK3]; rfl

theorem wAB_one (a b : Tup X3) : wAB X3 a b = 1 := by
  unfold wAB
  rw [prodK3]
  show (Vb X3 ⟨0, Nat.one_pos⟩ ^ 0)⁻¹ * ((Nat.factorial 0 : ℕ) : ℝ) *
    ∑ S ∈ (((P X3 ⟨0, Nat.one_pos⟩).erase (a ⟨0, Nat.one_pos⟩).1).erase
      (b ⟨0, Nat.one_pos⟩).1).powersetCard 0, ∏ p ∈ S, (1 : ℝ) / p = 1
  rw [Finset.powersetCard_zero]
  simp

theorem floor2 : ⌊(2 : ℝ) * 1⌋ = 2 := by norm_num
theorem Icc12 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
theorem Icc14 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide

theorem Dterm_eq (a b : ℕ) (m kk r s : ℤ) :
    Dterm kernel ((1 : ℝ) / 2) 1 1 alpha beta a b m kk r s =
      alpha m * (starRingEnd ℂ) (alpha r) * beta kk * (starRingEnd ℂ) (beta s) *
        (if (b : ℤ) * m * kk - a * r * s = 1 * ((a : ℤ) - b) then 1 else 0) := by
  unfold Dterm Hnu
  rw [cmp0]
  simp

theorem eta32 : kernel.η ((3 : ℕ) / kernel.Y) = 1 := by
  simp only [kernel, eta]; norm_num
theorem eta52 : kernel.η ((5 : ℕ) / kernel.Y) = 1 := by
  simp only [kernel, eta]; norm_num

theorem Dprim35 : Dprim kernel ((1 : ℝ) / 2) 1 1 alpha beta 1 2 3 5 = -2 * Complex.I := by
  unfold Dprim
  rw [floor2, floor4, Icc12, Icc14, eta32, eta52]
  simp only [Dterm_eq]
  simp [Finset.sum_insert, alpha, beta]
  simp only [Complex.ext_iff]
  norm_num

theorem Dprim53 : Dprim kernel ((1 : ℝ) / 2) 1 1 alpha beta 1 2 5 3 = 2 * Complex.I := by
  unfold Dprim
  rw [floor2, floor4, Icc12, Icc14, eta32, eta52]
  simp only [Dterm_eq]
  simp [Finset.sum_insert, alpha, beta]
  simp only [Complex.ext_iff]
  norm_num

theorem pairSum_val : pairSum X3 kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta = 225 / 16 := by
  unfold pairSum
  rw [prodK3, Vb3]
  simp only [tup_sum, aval3, aval5, wAB_one]
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  rw [Dprim35, Dprim53, sig3, sig5]
  simp only [Complex.ext_iff]
  norm_num

/-! ### Validity of the fixture and the assembled pins. -/

theorem rawValid : RawValid X3 := by
  refine ⟨by decide, by norm_num [kernel], by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q q' h
    rcases site_cases q with rfl | rfl <;> rcases site_cases q' with rfl | rfl
    · rfl
    · rw [val_q3, val_q5] at h; omega
    · rw [val_q3, val_q5] at h; omega
    · rfl
  · intro u hu
    simp only [kernel, eta] at hu
    by_contra hc
    exact hu (ite_eq_right hc)
  · intro u _; rfl
  · intro p
    unfold sigma
    split_ifs <;> simp
  · intro m hm
    unfold alpha at hm
    split_ifs at hm with h
    · subst h; norm_num
    · exact absurd rfl hm
  · intro s hs
    unfold beta at hs
    split_ifs at hs with h2 h4
    · subst h2
      refine ⟨by norm_num, by norm_num, ?_⟩
      intro q
      rcases site_cases q with rfl | rfl
      · rw [val_q3]; decide
      · rw [val_q5]; decide
    · subst h4
      refine ⟨by norm_num, by norm_num, ?_⟩
      intro q
      rcases site_cases q with rfl | rfl
      · rw [val_q3]; decide
      · rw [val_q5]; decide
    · exact absurd rfl hs
  · intro G hG Dd hD
    obtain ⟨q, rfl⟩ := isG_card G hG
    obtain ⟨o, ho, rfl⟩ := hD
    have h0 : o ⟨0, Nat.one_pos⟩ = q := Finset.mem_singleton.1 (ho _).1
    have himg : Finset.univ.image o = {q} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      constructor
      · exact Finset.mem_image.2 ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _, h0⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        rw [fin3_eq i ⟨0, Nat.one_pos⟩]
        exact h0
    rw [himg, Finset.sdiff_self, Finset.prod_empty]
    norm_num

theorem rawPin : RawPin := by
  refine ⟨X3, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩, rawValid,
    M1_empty 2, Vb3, ⟨x32, x34, x52, x54, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
    f32, f34, f52, f54⟩, ⟨a3, a5, fun _ => rfl, fun _ => rfl, wAB_one a3 a5⟩,
    opSum_val, pairSum_val⟩
  · rw [grp32, Finset.image_singleton]; rfl
  · rw [grp34, Finset.image_singleton]; rfl
  · rw [grp52, Finset.image_singleton]; rfl
  · rw [grp54, Finset.image_singleton]; rfl

/-! ### WeightPin and KBoundPin. -/

abbrev X1 : Data := ⟨1, 1, fun _ => {3, 5, 7}, fun _ => 0, 0, Zz0, W0⟩

theorem P1 (i : Fin X1.K) : P X1 i = {3, 5, 7} := by
  unfold P
  show Finset.filter Nat.Prime ({3, 5, 7} : Finset ℕ) = {3, 5, 7}
  rw [Finset.filter_true_of_mem]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem Vb1 (i : Fin X1.K) : Vb X1 i = (71 : ℝ) / 105 := by
  unfold Vb
  rw [P1]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem weightPin : WeightPin := by
  refine ⟨X1, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩, Vb1, ?_⟩
  refine ⟨fun i => ⟨3, by rw [P1]; simp⟩, fun i => ⟨5, by rw [P1]; simp⟩,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · unfold wAB
    rw [Fin.prod_univ_one]
    simp only [Vb1, P1]
    have h : ((({3, 5, 7} : Finset ℕ).erase 3).erase 5) = {7} := by decide
    rw [h, Finset.powersetCard_one]
    simp
    norm_num
  · unfold wAB
    rw [Fin.prod_univ_one]
    simp only [Vb1, P1]
    have h : ((({3, 5, 7} : Finset ℕ).erase 3).erase 3) = {5, 7} := by decide
    rw [h, Finset.powersetCard_one]
    simp
    norm_num

theorem kboundPin : KBoundPin := rfl

theorem pins : Pins := ⟨rawPin, weightPin, kboundPin⟩

end EngineEndPins575
end


-- 原模块 W578Gen
section
/-!
# W578Gen: generic finite bounds behind `EngineEnd.W` (the paper line 1035)

For a finset `A` of naturals and weights `q : ℕ → ℝ`, put
`esum q J A = ∑_{S ⊆ A, |S| = J} ∏_{p ∈ S} q p` and `wJ q J A = J! * esum q J A`.

* `succ_mul_esum` : `(J+1) e_{J+1}(A) = ∑_{p ∈ A} q p * e_J(A \ {p})` (double counting of the pairs
 `(T, p)` with `p ∈ T`, through `S = T \ {p}`).
* `wJ_succ` : hence `w_{J+1}(A) = ∑_{p ∈ A} q p * w_J(A \ {p})`, and `wJ_zero` : `w_0(A) = 1`.
* `wJ_range` : for `q ≥ 0`, `0 ≤ w_J(A) ≤ (∑_A q)^J`.
* `wJ_deficit` : for `q ≥ 0` and `∑_A q ≤ 1`,
 `1 - w_J(A) ≤ J (1 - ∑_A q) + J (J-1)/2 · ∑_A q^2`.
* `one_sub_prod_le_sum` : `1 - ∏ f ≤ ∑ (1 - f)` when `0 ≤ f ≤ 1`.
* `local_bound` : the band factor of `wAB` with `q p = 1/(p V)`, `V = ∑_{p ∈ P} 1/p`.

No hypotheses beyond those displayed.
-/

namespace W578

open Finset

/-- `e_J(A) = ∑_{S ⊆ A, |S| = J} ∏_{p ∈ S} q p`. -/
noncomputable def esum (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ S ∈ A.powersetCard J, ∏ p ∈ S, q p

/-- `w_J(A) = J! · e_J(A)`. -/
noncomputable def wJ (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) : ℝ :=
  (J.factorial : ℝ) * esum q J A

/-- For `p ∈ A`, multiplying the `J`-subsets of `A \ {p}` by `q p` gives the `(J+1)`-subsets of `A`
that contain `p`. -/
theorem mul_esum_erase (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) (p : ℕ) (hp : p ∈ A) :
    q p * esum q J (A.erase p) =
      ∑ T ∈ (A.powersetCard (J + 1)).filter (fun T => p ∈ T), ∏ x ∈ T, q x := by
  unfold esum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => insert p S) (fun T => T.erase p) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hp (hS.1.trans (Finset.erase_subset p A)), ?_⟩,
      Finset.mem_insert_self p S⟩
    rw [Finset.card_insert_of_notMem hpS, hS.2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    simp only [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase p hT.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hT.2, hT.1.2]
    rfl
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    exact Finset.erase_insert hpS
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.insert_erase hT.2
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    rw [Finset.prod_insert hpS]

/-- Double counting: `(J+1) e_{J+1}(A) = ∑_{p ∈ A} q p · e_J(A \ {p})`. -/
theorem succ_mul_esum (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) :
    ((J : ℝ) + 1) * esum q (J + 1) A = ∑ p ∈ A, q p * esum q J (A.erase p) := by
  rw [Finset.sum_congr rfl (fun p hp => mul_esum_erase q J A p hp)]
  rw [Finset.sum_comm' (t' := A.powersetCard (J + 1)) (s' := fun T => T)
    (f := fun _ T => ∏ x ∈ T, q x)]
  · unfold esum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const, hT.2, nsmul_eq_mul]
    push_cast
    ring
  · intro p T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, ⟨hTA, hc⟩, hpT⟩
      exact ⟨hpT, hTA, hc⟩
    · rintro ⟨hpT, hTA, hc⟩
      exact ⟨hTA hpT, ⟨hTA, hc⟩, hpT⟩

theorem wJ_zero (q : ℕ → ℝ) (A : Finset ℕ) : wJ q 0 A = 1 := by
  simp [wJ, esum]

/-- The first-draw recursion `w_{J+1}(A) = ∑_{p ∈ A} q p · w_J(A \ {p})`. -/
theorem wJ_succ (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) :
    wJ q (J + 1) A = ∑ p ∈ A, q p * wJ q J (A.erase p) := by
  unfold wJ
  calc (((J + 1).factorial : ℕ) : ℝ) * esum q (J + 1) A
      = (J.factorial : ℝ) * (((J : ℝ) + 1) * esum q (J + 1) A) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
    _ = (J.factorial : ℝ) * ∑ p ∈ A, q p * esum q J (A.erase p) := by
        rw [succ_mul_esum]
    _ = ∑ p ∈ A, q p * ((J.factorial : ℝ) * esum q J (A.erase p)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

/-- `0 ≤ w_J(A) ≤ (∑_A q)^J` for `q ≥ 0`. -/
theorem wJ_range (q : ℕ → ℝ) (hq : ∀ p, 0 ≤ q p) (J : ℕ) :
    ∀ A : Finset ℕ, 0 ≤ wJ q J A ∧ wJ q J A ≤ (∑ p ∈ A, q p) ^ J := by
  induction J with
  | zero =>
    intro A
    simp [wJ_zero]
  | succ J ih =>
    intro A
    rw [wJ_succ]
    constructor
    · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hq p) (ih _).1)
    · calc ∑ p ∈ A, q p * wJ q J (A.erase p)
          ≤ ∑ p ∈ A, q p * (∑ x ∈ A, q x) ^ J := by
            refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hq p))
            refine (ih _).2.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hq x)) ?_ J)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
              (fun x _ _ => hq x)
        _ = (∑ p ∈ A, q p) ^ (J + 1) := by
            rw [← Finset.sum_mul]
            ring

theorem half_coef_nonneg (J : ℕ) : 0 ≤ (J : ℝ) * ((J : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos J with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ J := by exact_mod_cast h
    have h2 : 0 ≤ (J : ℝ) - 1 := by linarith
    have h3 : 0 ≤ (J : ℝ) := by linarith
    have := mul_nonneg h3 h2
    linarith

/-- The deficit bound: for `q ≥ 0` and `∑_A q ≤ 1`,
`1 - w_J(A) ≤ J (1 - ∑_A q) + J (J-1)/2 · ∑_A q^2`. -/
theorem wJ_deficit (q : ℕ → ℝ) (hq : ∀ p, 0 ≤ q p) (J : ℕ) :
    ∀ A : Finset ℕ, (∑ p ∈ A, q p) ≤ 1 →
      1 - wJ q J A ≤ (J : ℝ) * (1 - ∑ p ∈ A, q p) +
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ p ∈ A, q p ^ 2 := by
  induction J with
  | zero =>
    intro A _
    simp [wJ_zero]
  | succ J ih =>
    intro A hA
    rw [wJ_succ]
    have hs0 : 0 ≤ ∑ p ∈ A, q p := Finset.sum_nonneg (fun p _ => hq p)
    have hT0 : 0 ≤ ∑ p ∈ A, q p ^ 2 := Finset.sum_nonneg (fun p _ => sq_nonneg (q p))
    have hc0 := half_coef_nonneg J
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 - (J : ℝ) * (1 - ∑ x ∈ A, q x) -
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ x ∈ A, q x ^ 2 := ⟨_, rfl⟩
    have hstep : ∀ p ∈ A, q p * C - (J : ℝ) * q p ^ 2 ≤ q p * wJ q J (A.erase p) := by
      intro p hpA
      have hsub : ∑ x ∈ A.erase p, q x = (∑ x ∈ A, q x) - q p := by
        rw [← Finset.sum_erase_add A q hpA]
        ring
      have hle : ∑ x ∈ A.erase p, q x ≤ 1 := by
        rw [hsub]
        linarith [hq p]
      have hT' : ∑ x ∈ A.erase p, q x ^ 2 ≤ ∑ x ∈ A, q x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
          (fun x _ _ => sq_nonneg (q x))
      have hih := ih (A.erase p) hle
      rw [hsub] at hih
      have hCp : C - (J : ℝ) * q p ≤ wJ q J (A.erase p) := by
        rw [hC]
        nlinarith [mul_le_mul_of_nonneg_left hT' hc0]
      nlinarith [mul_le_mul_of_nonneg_left hCp (hq p)]
    have hsum := Finset.sum_le_sum hstep
    have hrw : ∑ p ∈ A, (q p * C - (J : ℝ) * q p ^ 2) =
        (∑ p ∈ A, q p) * C - (J : ℝ) * ∑ p ∈ A, q p ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [hrw, hC] at hsum
    push_cast
    have h1s : 0 ≤ 1 - ∑ p ∈ A, q p := sub_nonneg.2 hA
    nlinarith [mul_nonneg (mul_nonneg hJ0 h1s) h1s, mul_nonneg (mul_nonneg hc0 hT0) h1s]

/-- `1 - ∏ f ≤ ∑ (1 - f)` for `0 ≤ f ≤ 1`. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have h0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀ h0' h1'
    have hih := ih h0' h1'
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hP1)]

/-- `∑_B q ≤ q b + ∑_{B \ {b}} q` for `q b ≥ 0`. -/
theorem sum_le_add_sum_erase (q : ℕ → ℝ) (B : Finset ℕ) (b : ℕ) (hb : 0 ≤ q b) :
    ∑ p ∈ B, q p ≤ q b + ∑ p ∈ B.erase b, q p := by
  by_cases h : b ∈ B
  · rw [Finset.add_sum_erase B q h]
  · rw [Finset.erase_eq_of_notMem h]
    linarith

/-- The band factor of `wAB`: for a finset `P` of positive naturals, `a ∈ P`, any `b`, `V = ∑_{p ∈ P} 1/p`
and `w = (V^J)⁻¹ J! ∑_{S ⊆ P \ {a,b}, |S| = J} ∏_{p ∈ S} 1/p`:
`0 ≤ w`, `w ≤ 1` and `1 - w ≤ J (1/(a V) + 1/(b V)) + J (J-1)/2 ∑_{p ∈ P} (1/(p V))^2`. -/
theorem local_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (a b : ℕ) (ha : a ∈ P)
    (J : ℕ) (V : ℝ) (hV : V = ∑ p ∈ P, (1 : ℝ) / p) (w : ℝ)
    (hw : w = (V ^ J)⁻¹ * (J.factorial : ℝ) *
      ∑ S ∈ ((P.erase a).erase b).powersetCard J, ∏ p ∈ S, (1 : ℝ) / p) :
    0 ≤ w ∧ w ≤ 1 ∧
      1 - w ≤ (J : ℝ) * (1 / ((a : ℝ) * V) + 1 / ((b : ℝ) * V)) +
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ p ∈ P, (1 / ((p : ℝ) * V)) ^ 2 := by
  -- positivity of `V`
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have hVpos : 0 < V := by
    have ha0 : (0 : ℝ) < 1 / (a : ℝ) := by
      have : (0 : ℝ) < a := by exact_mod_cast hP a ha
      positivity
    have hle : (1 : ℝ) / (a : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p :=
      Finset.single_le_sum (f := fun p : ℕ => (1 : ℝ) / p) (fun p _ => by positivity) ha
    rw [hV]
    linarith
  -- the normalized weights
  set q : ℕ → ℝ := fun p => 1 / ((p : ℝ) * V) with hqdef
  have hq : ∀ p, 0 ≤ q p := fun p => by
    simp only [hqdef]
    positivity
  have hqsplit : ∀ p : ℕ, q p = (1 : ℝ) / p * V⁻¹ := fun p => by
    simp only [hqdef]
    rw [one_div, one_div, mul_inv]
  have hsumP : ∑ p ∈ P, q p = 1 := by
    rw [Finset.sum_congr rfl (fun p _ => hqsplit p), ← Finset.sum_mul, ← hV]
    exact mul_inv_cancel₀ hVpos.ne'
  -- the band factor is `w_J` of `A = P \ {a, b}`
  set A := (P.erase a).erase b with hAdef
  have hwJ : w = wJ q J A := by
    rw [hw]
    unfold wJ esum
    rw [mul_comm ((V ^ J)⁻¹), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.prod_congr rfl (fun p _ => hqsplit p), Finset.prod_mul_distrib, Finset.prod_const,
      hS.2, inv_pow]
    ring
  have hAsub : A ⊆ P := (Finset.erase_subset b _).trans (Finset.erase_subset a P)
  have hsA1 : ∑ p ∈ A, q p ≤ 1 := by
    rw [← hsumP]
    exact Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => hq x)
  have hsA0 : 0 ≤ ∑ p ∈ A, q p := Finset.sum_nonneg (fun p _ => hq p)
  have hdef : 1 - ∑ p ∈ A, q p ≤ q a + q b := by
    have h1 : ∑ p ∈ P, q p = q a + ∑ p ∈ P.erase a, q p := (Finset.add_sum_erase P q ha).symm
    have h2 := sum_le_add_sum_erase q (P.erase a) b (hq b)
    rw [hAdef]
    linarith
  have hTA : ∑ p ∈ A, q p ^ 2 ≤ ∑ p ∈ P, q p ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => sq_nonneg (q x))
  obtain ⟨hr0, hr1⟩ := wJ_range q hq J A
  have hdeficit := wJ_deficit q hq J A hsA1
  have hc0 := half_coef_nonneg J
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨?_, ?_, ?_⟩
  · rw [hwJ]
    exact hr0
  · rw [hwJ]
    exact hr1.trans (pow_le_one₀ hsA0 hsA1)
  · rw [hwJ]
    have e1 : (1 / ((a : ℝ) * V) + 1 / ((b : ℝ) * V)) = q a + q b := rfl
    have e2 : ∑ p ∈ P, (1 / ((p : ℝ) * V)) ^ 2 = ∑ p ∈ P, q p ^ 2 := rfl
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hdef hJ0, mul_le_mul_of_nonneg_left hTA hc0]

end W578
end


-- 原模块 W578Main
section
/-!
# W578Main: proof of `EngineEnd.W` (the paper line 1035, exact union bound)

Each band factor of `EngineEnd.wAB` is `W578.local_bound` with `P = Dirty.P X i` (primes, so positive),
`a = (a i).1 ∈ P`, `V = Dirty.Vb X i`; the bands are combined by `W578.one_sub_prod_le_sum`.
-/

namespace W578

open Dirty EngineEnd

theorem W_holds : EngineEnd.W := by
  intro X a b
  have hloc := fun i : Fin X.K =>
    local_bound (P X i) (fun p hp => (Finset.mem_filter.1 hp).2.pos) (a i).1 (b i).1 (a i).2
      X.J (Vb X i) rfl _ rfl
  unfold wAB
  refine ⟨Finset.prod_nonneg (fun i _ => (hloc i).1),
    Finset.prod_le_one₀ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1), ?_⟩
  exact (one_sub_prod_le_sum _ _ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1)).trans
    (Finset.sum_le_sum (fun i _ => (hloc i).2.2))

end W578
end


-- 原模块 EndBijShared577
section
/-! Shared definitions for Bij, paper lines 934-947 and 1031. No proofs. -/
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

open Classical in
noncomputable def listSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
    ∑ G' ∈ Finset.univ.filter (fun G' : Finset (Site X) => IsG (setup X) G' ∧ JoinedG X G G'),
      ((C (setup X) ^ 2 * edgeC X / (DprodG X G G' : ℝ) : ℝ) : ℂ) *
        sig σ (aprodG X G G') * (starRingEnd ℂ) (sig σ (bprodG X G G')) *
          Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')

open Classical in
noncomputable def scaleSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ) : ℂ :=
      ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ G' ∈ Finset.univ.filter (fun G' : Finset (Site X) =>
            IsG (setup X) G' ∧ JoinedG X G G' ∧
              (2 : ℝ) ^ j ≤ DprodG X G G' ∧ (DprodG X G G' : ℝ) < 2 * 2 ^ j),
          ((C (setup X) ^ 2 * edgeC X * ((2 : ℝ) ^ j / (DprodG X G G' : ℝ)) : ℝ) : ℂ) *
            sig σ (aprodG X G G') * (starRingEnd ℂ) (sig σ (bprodG X G G')) *
              Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')

end EngineEndPlan
end


-- 原模块 EndKKConj577
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def KKConj : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    (starRingEnd ℂ) (KK X k L A0 ν A B x y) = KK X k L A0 ν A B x y

end EngineEndPlan
end


-- 原模块 ComposeKK577
section
namespace ComposeKK577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem kk (hr : CmpNuReal) : KKConj := by
  unfold CmpNuReal at hr
  intro X k L A0 ν A B x y
  unfold KK kNuRaw kNuComp PsiRawNu PsiCompNu
  split_ifs <;> simp [map_sub, map_mul, hr]

end ComposeKK577
end


-- 原模块 EndScaleId577
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def ScaleId : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    pairStar X (KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N) (fSig X (2 ^ j * k.Y * M) N σ α β) =
      scaleSum X k L A0 ν M N σ α β j

end EngineEndPlan
end


-- 原模块 EndBijRemaining577
section
/-! Bij helper statements, paper lines 655, 889-947 and 1031.
Each Prop has its own graph node; this module groups statement declarations only.
No definition is duplicated in the registered frozen closure. -/
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

open Classical in
def Collapse : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
    ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ * scaleSum X k L A0 ν M N σ α β j =
      listSum X k L A0 ν M N σ α β

open Classical in
def ListPair : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
    (∀ q q' : Site X, val q = val q' → q = q') →
    listSum X k L A0 ν M N σ α β = pairSum X k L A0 ν M N σ α β

open Classical in
def JoinedOmission : Prop :=
  ∀ (X : Data) (G G' : Finset (Site X)), IsG (setup X) G → IsG (setup X) G' → JoinedG X G G' →
    IsOmission X G (DprodG X G G')

open Classical in
def PsiOnRaw : Prop :=
  ∀ (k : Kern) (ν : ℤ) (a b : ℕ), ν ≠ 0 → 0 < k.Y →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0 →
    k.ψ1 (-((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ))) = 1

open Classical in
def Prim : Prop :=
  ∀ (d : ℕ) (m s : ℤ), Int.gcd (d : ℤ) s = 1 → (Int.gcd ((d : ℤ) * m) s = 1 ↔ Int.gcd m s = 1)

open Classical in
def FiberStates : Prop :=
  ∀ (X : Data) (A M N : ℝ) (G : Finset (Site X)) (F : ℤ → ℤ → ℂ),
    IsG (setup X) G → (∀ q q' : Site X, val q = val q' → q = q') → 0 < M → 0 < N →
    (∀ m s : ℤ, F m s ≠ 0 →
      M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
      (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
      A ≤ ((prodG X G : ℤ) * m : ℤ) ∧ ((((prodG X G : ℤ) * m : ℤ)) : ℝ) ≤ 16 * A) →
    ∑ x ∈ Finset.univ.filter (fun x : AState X A N => grpA x = G),
        F ((posA x).1 / (prodG X G : ℤ)) (posA x).2 =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if Int.gcd m s = 1 then F m s else 0

open Classical in
def FiberKernel : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ) (G H : Finset (Site X)),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    IsG (setup X) G → IsG (setup X) H →
    ((C (setup X) ^ 2 : ℝ) : ℂ) *
      (∑ x ∈ Finset.univ.filter
          (fun x : AState X (2 ^ j * k.Y * M) N => grpA x = G),
        ∑ y ∈ Finset.univ.filter
          (fun y : AState X (2 ^ j * k.Y * M) N => grpA y = H),
          fSig X (2 ^ j * k.Y * M) N σ α β x *
            KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
              (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y)) =
    if JoinedG X G H ∧ (2 : ℝ) ^ j ≤ DprodG X G H ∧
        (DprodG X G H : ℝ) < 2 * 2 ^ j then
      ((C (setup X) ^ 2 * edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) : ℝ) : ℂ) *
        sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
    else 0

open Classical in
def JoinedTupleMass : Prop :=
  ∀ (X : Data) (F : ℕ → ℕ → ℂ),
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H ∧ JoinedG X G H),
        (1 / (DprodG X G H : ℂ)) * F (aprodG X G H) (bprodG X G H)) =
    ∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
      ((∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * F (aval a) (aval b)
    else 0

end EngineEndPlan
end


-- 原模块 ComposeBij577
section
namespace ComposeBij577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem bij (hs : ScaleId) (hc : Collapse) (hl : ListPair) : Bij := by
  intro X k L A0 ν M N σ α β n hν hY hM hN hi hη hψ hσ hα hβ hD
  unfold opSum
  calc
    _ = ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
        scaleSum X k L A0 ν M N σ α β j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hs X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ]
    _ = listSum X k L A0 ν M N σ α β := hc X k L A0 ν M N σ α β n hD
    _ = pairSum X k L A0 ν M N σ α β := hl X k L A0 ν M N σ α β hi

end ComposeBij577
end


-- 原模块 EndWeights577
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def Weights : Prop :=
  ∀ X : Data, C (setup X) ^ 2 * edgeC X = ∏ i : Fin X.K, (Vb X i ^ (X.J + 2))⁻¹ * (X.J.factorial : ℝ)

end EngineEndPlan
end


-- 原模块 Weights588
section
/-! Proof of `EngineEndPlan.Weights` (paper line 1031): `C_*^2 * edgeC = ∏_i (V_i^(J+2))⁻¹ J!`.
No hypothesis on `V_i`: at `V_i = 0` both sides of the per-band identity are `0` (`inv_zero`). -/

namespace EngineEndWeights588
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `V_i = ∑_{p ∈ P_i} 1/p ≥ 0`. -/
theorem vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- `C(setup X)^2 = ∏_i (V_i^(J+1))⁻¹ (J+1)!`, using `0 ≤ V_i` for `sqrt`. -/
theorem c_sq (X : Data) :
    C (setup X) ^ 2 = ∏ i : Fin X.K, ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) := by
  show (∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ))) ^ 2 = _
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (pow_nonneg (vb_nonneg X i) _)) (by positivity))

/-- The per-band identity `(V^(J+1))⁻¹ (J+1)! (V (J+1))⁻¹ = (V^(J+2))⁻¹ J!`, for every real `V`. -/
theorem band_id (V : ℝ) (J : ℕ) :
    (V ^ (J + 1))⁻¹ * ((J + 1).factorial : ℝ) * (V * ((J : ℝ) + 1))⁻¹
      = (V ^ (J + 2))⁻¹ * (J.factorial : ℝ) := by
  have hJ : ((J : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ((J : ℝ) + 1) * ((J : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hJ
  have h2 : (V ^ (J + 2))⁻¹ = (V ^ (J + 1))⁻¹ * V⁻¹ := by
    rw [show J + 2 = (J + 1) + 1 from rfl, pow_succ, mul_inv]
  rw [h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  calc (V ^ (J + 1))⁻¹ * (((J : ℝ) + 1) * (J.factorial : ℝ)) * (V⁻¹ * ((J : ℝ) + 1)⁻¹)
      = (V ^ (J + 1))⁻¹ * V⁻¹ * (J.factorial : ℝ) * (((J : ℝ) + 1) * ((J : ℝ) + 1)⁻¹) := by ring
    _ = (V ^ (J + 1))⁻¹ * V⁻¹ * (J.factorial : ℝ) := by rw [h1, mul_one]

theorem weights : EngineEndPlan.Weights := by
  intro X
  rw [c_sq X]
  unfold edgeC
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => band_id (Vb X i) X.J)

end EngineEndWeights588
end


-- 原模块 EndWindow577
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def Window : Prop :=
  ∀ (n D : ℕ), 1 ≤ D → D < 2 ^ n →
    ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ *
      ((2 : ℝ) ^ j / D * (if (2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j then 1 else 0)) = 1 / D

end EngineEndPlan
end


-- 原模块 Window588
section
/-! Proof of `EngineEndPlan.Window` (paper line 1031): for `1 ≤ D < 2^n`, exactly one `j < n`
(namely `j = Nat.log 2 D`) has `2^j ≤ D < 2·2^j`, and its term is `2^-j · 2^j / D = 1/D`. -/

namespace EngineEndWindow588

/-- The real window `2^j ≤ D < 2·2^j` is the natural-number window `2^j ≤ D < 2^(j+1)`. -/
theorem window_iff (j D : ℕ) :
    ((2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j) ↔ (2 ^ j ≤ D ∧ D < 2 ^ (j + 1)) := by
  have e1 : ((2 : ℝ) ^ j ≤ D) ↔ 2 ^ j ≤ D := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have e2 : ((D : ℝ) < 2 * 2 ^ j) ↔ D < 2 ^ (j + 1) := by
    rw [pow_succ, mul_comm (2 ^ j) 2]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [e1, e2]

theorem window : EngineEndPlan.Window := by
  intro n D hD hDn
  have hD0 : D ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 D ≤ D := Nat.pow_log_le_self 2 hD0
  have hhi : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hjn : Nat.log 2 D < n := Nat.log_lt_of_lt_pow hD0 hDn
  rw [Finset.sum_eq_single_of_mem (Nat.log 2 D) (Finset.mem_range.2 hjn)]
  · rw [ite_eq_left ((window_iff _ _).2 ⟨hlo, hhi⟩)]
    have h2 : (2 : ℝ) ^ Nat.log 2 D ≠ 0 := by positivity
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
    field_simp
  · intro j _ hne
    have hc : ¬((2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j) := by
      intro hc
      obtain ⟨h1, h2⟩ := (window_iff _ _).1 hc
      exact hne (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
    rw [ite_eq_right hc, mul_zero, mul_zero]

end EngineEndWindow588
end


-- 原模块 JoinedOmission593
section
namespace Joined593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan

theorem diff_card (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hJ : JoinedG X G H) (i : Fin X.K) :
    ((G \ H).filter (fun q => q.1 = i)).card = 1 := by
  classical
  have hg : (G.filter (fun q => q.1 = i)).card = X.J + 1 := hG i
  have hj := hJ i
  have he : G.filter (fun q => q.1 = i) =
      ((G ∩ H).filter (fun q => q.1 = i)) ∪
      ((G \ H).filter (fun q => q.1 = i)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((G ∩ H).filter (fun q => q.1 = i))
      ((G \ H).filter (fun q => q.1 = i)) := by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at hq hr
    exact hr.1.2 hq.1.2
  have hc := Finset.card_union_of_disjoint hd
  rw [← he, hg, hj] at hc
  omega

theorem omission_strong (X : Data) (G H : Finset (Site X))
    (hG : IsG (setup X) G) (hJ : JoinedG X G H) :
    IsOmission X G (DprodG X G H) := by
  classical
  have hs : ∀ i : Fin X.K, ∃ q : Site X,
      (G \ H).filter (fun q => q.1 = i) = {q} := by
    intro i
    exact Finset.card_eq_one.mp (diff_card X G H hG hJ i)
  choose o ho using hs
  have hom : ∀ i, o i ∈ G \ H ∧ (o i).1 = i := by
    intro i
    have hm : o i ∈ (G \ H).filter (fun q => q.1 = i) := by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have hi : Finset.univ.image o = G \ H := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (hom i).1
    · intro hq
      have hm : q ∈ (G \ H).filter (fun p => p.1 = q.1) :=
        Finset.mem_filter.mpr ⟨hq, rfl⟩
      rw [ho q.1] at hm
      exact Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, (Finset.mem_singleton.mp hm).symm⟩
  refine ⟨o, ?_, ?_⟩
  · intro i
    exact ⟨(Finset.mem_sdiff.mp (hom i).1).1, (hom i).2⟩
  · have he : G \ Finset.univ.image o = G ∩ H := by
      rw [hi]
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [he]
    rfl

theorem joinedOmission : JoinedOmission := by
  intro X G H hG _hH hJ
  exact omission_strong X G H hG hJ

end Joined593
end


-- 原模块 FK591
section
/-! FiberKernel (paper lines 934-947), proved from FiberStates.

The fiber of a list `G` is the set of states `x` with `grpA x = G`. For `x` in the `G`-fiber and `y` in the
`H`-fiber put `m = x₁ / ∏G`, `s = x₂`, `r = y₁ / ∏H`, `kk = y₂`. Then (FK1) `∏G = D b`, `∏H = D a`;
(FK2) `∏G ∣ x₁`, so `x₁ = ∏G · m`; (FK6, FK7) `conj σ(∏G) σ(∏H) = σ(a) conj σ(b)`; (FK8)
`det(x,y) = D (b m kk - a r s)`; (FK10) `ψ₁ = 1` on the raw indicator when `η(a/Y) η(b/Y) ≠ 0`;
(FK11) the summand is `cK · Dterm(a,b,m,kk,r,s)`; (FK12) its support gives the box bounds;
(FK13) FiberStates reindexes the `H`-fiber and then the `G`-fiber. -/

namespace EngineEndFK591

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

section Basic

variable {X : Data}

theorem val_prime (q : Site X) : Nat.Prime (val q) := (Finset.mem_filter.1 q.2.2).2

theorem prod_val_pos (S : Finset (Site X)) : 0 < ∏ q ∈ S, val q :=
  Finset.prod_pos (fun q _ => (val_prime q).pos)

/-- FK1: `∏G = D b`. -/
theorem prodG_eq_Db (G H : Finset (Site X)) : prodG X G = DprodG X G H * bprodG X G H := by
  unfold prodG DprodG bprodG
  exact (Finset.prod_inter_mul_prod_sdiff G H _).symm

/-- FK1: `∏H = D a`. -/
theorem prodG_eq_Da (G H : Finset (Site X)) : prodG X H = DprodG X G H * aprodG X G H := by
  unfold prodG DprodG aprodG
  rw [Finset.inter_comm]
  exact (Finset.prod_inter_mul_prod_sdiff H G _).symm

/-- FK2: the list product of a state divides its first coordinate. -/
theorem prodG_dvd (hinj : ∀ q q' : Site X, val q = val q' → q = q') {A B : ℝ} (x : AState X A B) :
    (prodG X (grpA x) : ℤ) ∣ (posA x).1 := by
  unfold prodG
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro q _ q' _ hne
    show IsCoprime ((val q : ℕ) : ℤ) ((val q' : ℕ) : ℤ)
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_primes (val_prime q) (val_prime q')).2 (fun h => hne (hinj q q' h))
  · intro q hq
    exact x.2.2 q hq

/-- FK6: `σ(∏_{q ∈ S} q) = ∏_{q ∈ S} σ_q` for distinct site primes. -/
theorem sig_prod (hinj : ∀ q q' : Site X, val q = val q' → q = q') (σ : ℕ → ℂ) (S : Finset (Site X)) :
    sig σ (∏ q ∈ S, val q) = ∏ q ∈ S, σ (val q) := by
  have hinj' : Set.InjOn (fun q : Site X => val q) (S : Set (Site X)) :=
    fun q _ q' _ h => hinj q q' h
  have h1 : ∏ q ∈ S, val q = ∏ p ∈ S.image (fun q => val q), p :=
    (Finset.prod_image (f := fun p : ℕ => p) hinj').symm
  unfold sig
  rw [h1, Nat.primeFactors_prod]
  · exact Finset.prod_image hinj'
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp
    exact val_prime q

/-- FK7: the common phase cancels. -/
theorem phase (hinj : ∀ q q' : Site X, val q = val q' → q = q') (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ = 1)
    (G H : Finset (Site X)) :
    (starRingEnd ℂ) (sig σ (prodG X G)) * sig σ (prodG X H) =
      sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H)) := by
  unfold prodG aprodG bprodG
  rw [sig_prod hinj, sig_prod hinj, sig_prod hinj, sig_prod hinj]
  rw [← Finset.prod_inter_mul_prod_sdiff G H (fun q => σ (val q)),
    ← Finset.prod_inter_mul_prod_sdiff H G (fun q => σ (val q)), Finset.inter_comm H G]
  have hP : (starRingEnd ℂ) (∏ q ∈ G ∩ H, σ (val q)) * (∏ q ∈ G ∩ H, σ (val q)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod,
      Finset.prod_eq_one (fun q _ => hσ (val q))]
    norm_num
  rw [map_mul]
  linear_combination (∏ q ∈ H \ G, σ (val q)) * (starRingEnd ℂ) (∏ q ∈ G \ H, σ (val q)) * hP

end Basic

/-- FK10, the hypothesis-level form (the body of PsiOnRaw). -/
theorem psi_raw (k : Kern) (ν : ℤ) (a b : ℕ) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hne : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0) :
    k.ψ1 (-((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ))) = 1 := by
  have ha := hη _ (left_ne_zero_of_mul hne)
  have hb := hη _ (right_ne_zero_of_mul hne)
  have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have hY' : k.Y ≠ 0 := hY.ne'
  apply hψ
  have heq : -((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ)) =
      (b : ℝ) / k.Y - (a : ℝ) / k.Y := by
    push_cast
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- FK10 in the complex form used on the raw indicator. -/
theorem raw_cut (k : Kern) (ν : ℤ) (a b : ℕ) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) (t : ℤ) :
    ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        ((k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℝ) : ℂ) *
          (if t = ν * ((a : ℤ) - b) then (1 : ℂ) else 0) =
      ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        (if t = ν * ((a : ℤ) - b) then (1 : ℂ) else 0) := by
  by_cases ht : t = ν * ((a : ℤ) - b)
  · rw [ite_eq_left ht]
    by_cases h0 : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) = 0
    · have h0' : ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) = 0 := by
        exact_mod_cast h0
      rw [h0']
      ring
    · subst ht
      rw [psi_raw k ν a b hν hY hη hψ h0]
      simp
  · rw [ite_eq_right ht]
    ring

/-- FK11, kernel part: on the fibers of joined `G, H` inside the window, `KK` is
`edgeC (2^j/D) η(a/Y) η(b/Y) (1_{t = ν(a-b)} - Hnu t)`. -/
theorem kk_fiber (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (j : ℕ) (G H : Finset (Site X))
    (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hJ : JoinedG X G H) (hw1 : (2 : ℝ) ^ j ≤ DprodG X G H) (hw2 : (DprodG X G H : ℝ) < 2 * 2 ^ j)
    (x y : AState X (2 ^ j * k.Y * M) N) (hx : grpA x = G) (hy : grpA y = H) (t : ℤ)
    (hdet : det (posA x) (posA y) = (DprodG X G H : ℤ) * t) :
    KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y =
      ((edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) *
          (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) : ℝ) : ℂ) *
        ((if t = ν * ((aprodG X G H : ℤ) - bprodG X G H) then (1 : ℂ) else 0) -
          Hnu k L A0 ν t (aprodG X G H) (bprodG X G H)) := by
  have hD0 : (DprodG X G H : ℤ) ≠ 0 := by
    have := prod_val_pos (G ∩ H)
    unfold DprodG
    exact_mod_cast this.ne'
  have hq : det (posA x) (posA y) / (DprodG X G H : ℤ) = t := by
    rw [hdet, Int.mul_ediv_cancel_left _ hD0]
  have hdvd : (DprodG X G H : ℤ) ∣ det (posA x) (posA y) := by
    rw [hdet]
    exact dvd_mul_right _ _
  have henv : envNu (kAt k j) ν (posA x) (posA y) (DprodG X G H) (aprodG X G H) (bprodG X G H) =
      (2 : ℝ) ^ j / (DprodG X G H : ℝ) *
        (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) *
          k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) := by
    have hw' : (kAt k j).d0 ≤ (DprodG X G H : ℝ) ∧ (DprodG X G H : ℝ) < 2 * (kAt k j).d0 :=
      ⟨hw1, hw2⟩
    unfold envNu
    rw [ite_eq_left hdvd, hq, ite_eq_left hw']
    simp only [kAt]
    ring
  show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y = _
  unfold kNuRaw kNuComp
  rw [hx, hy, ite_eq_left hJ, ite_eq_left hJ]
  unfold PsiRawNu PsiCompNu
  rw [henv, hq]
  simp only [kAt, Hnu]
  push_cast
  linear_combination ((edgeC X : ℂ) * ((2 : ℂ) ^ j / (DprodG X G H : ℂ))) *
    raw_cut k ν (aprodG X G H) (bprodG X G H) hν hY hη hψ t

/-- The block constant `edgeC (2^j/D) η(a/Y) η(b/Y) σ(a) conj σ(b)`. -/
noncomputable def cK (X : Data) (k : Kern) (σ : ℕ → ℂ) (j : ℕ) (G H : Finset (Site X)) : ℂ :=
  ((edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) *
      (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) : ℝ) : ℂ) *
    sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H))

/-- The summand as a function of `m = x₁/∏G`, `s = x₂`, `r = y₁/∏H`, `kk = y₂`. -/
noncomputable def TT (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (m s r kk : ℤ) : ℂ :=
  cK X k σ j G H * Dterm k L A0 ν α β (aprodG X G H) (bprodG X G H) m kk r s

/-- The `H`-fiber sum after reindexing, as a function of `(m, s)`. -/
noncomputable def UU (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ)
    (j : ℕ) (G H : Finset (Site X)) (m s : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    if Int.gcd r kk = 1 then TT X k L A0 ν σ α β j G H m s r kk else 0

theorem alg4 (cg sh sa csb am cbs E Bk car bk : ℂ) (h : cg * sh = sa * csb) :
    cg * am * cbs * (E * Bk) * (sh * car * bk) = E * sa * csb * (am * car * bk * cbs * Bk) := by
  linear_combination (am * cbs * E * Bk * car * bk) * h

/-- FK11: the summand on the two fibers. -/
theorem point (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hinj : ∀ q q' : Site X, val q = val q' → q = q')
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hσ : ∀ p : ℕ, ‖σ p‖ = 1)
    (hJ : JoinedG X G H) (hw1 : (2 : ℝ) ^ j ≤ DprodG X G H) (hw2 : (DprodG X G H : ℝ) < 2 * 2 ^ j)
    (x y : AState X (2 ^ j * k.Y * M) N) (hx : grpA x = G) (hy : grpA y = H) :
    fSig X (2 ^ j * k.Y * M) N σ α β x * KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
        (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y) =
      TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2
        ((posA y).1 / (prodG X H : ℤ)) (posA y).2 := by
  obtain ⟨m, hm⟩ : (prodG X G : ℤ) ∣ (posA x).1 := by
    rw [← hx]
    exact prodG_dvd hinj x
  obtain ⟨r, hr⟩ : (prodG X H : ℤ) ∣ (posA y).1 := by
    rw [← hy]
    exact prodG_dvd hinj y
  have hg0 : (prodG X G : ℤ) ≠ 0 := by exact_mod_cast (prod_val_pos G).ne'
  have hh0 : (prodG X H : ℤ) ≠ 0 := by exact_mod_cast (prod_val_pos H).ne'
  have hmq : (posA x).1 / (prodG X G : ℤ) = m := by rw [hm, Int.mul_ediv_cancel_left _ hg0]
  have hrq : (posA y).1 / (prodG X H : ℤ) = r := by rw [hr, Int.mul_ediv_cancel_left _ hh0]
  have hdet : det (posA x) (posA y) = (DprodG X G H : ℤ) *
      ((bprodG X G H : ℤ) * m * (posA y).2 - (aprodG X G H : ℤ) * r * (posA x).2) := by
    unfold det
    rw [hm, hr, prodG_eq_Db G H, prodG_eq_Da G H]
    push_cast
    ring
  rw [kk_fiber X k L A0 ν M N j G H hν hY hη hψ hJ hw1 hw2 x y hx hy _ hdet]
  unfold fSig TT cK Dterm
  rw [hx, hy, hmq, hrq]
  simp only [map_mul, Complex.conj_conj]
  exact alg4 _ _ _ _ _ _ _ _ _ _ (phase hinj σ hσ G H)

/-- FK12: support of the summand. -/
theorem T_support (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (m s r kk : ℤ) (hT : TT X k L A0 ν σ α β j G H m s r kk ≠ 0) :
    k.η ((aprodG X G H : ℝ) / k.Y) ≠ 0 ∧ k.η ((bprodG X G H : ℝ) / k.Y) ≠ 0 ∧
      α m ≠ 0 ∧ α r ≠ 0 ∧ β kk ≠ 0 ∧ β s ≠ 0 := by
  unfold TT cK Dterm at hT
  have h1 := left_ne_zero_of_mul hT
  have h2 := right_ne_zero_of_mul hT
  have hE := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hE' := Complex.ofReal_ne_zero.1 hE
  have hηη := right_ne_zero_of_mul hE'
  have h3 := left_ne_zero_of_mul h2
  have hcbs := right_ne_zero_of_mul h3
  have h4 := left_ne_zero_of_mul h3
  have hbk := right_ne_zero_of_mul h4
  have h5 := left_ne_zero_of_mul h4
  have ham := left_ne_zero_of_mul h5
  have hcar := right_ne_zero_of_mul h5
  refine ⟨left_ne_zero_of_mul hηη, right_ne_zero_of_mul hηη, ham, ?_, hbk, ?_⟩
  · intro h
    apply hcar
    rw [h, map_zero]
  · intro h
    apply hcbs
    rw [h, map_zero]

theorem box_bounds {d Y M D a r : ℝ} (hd : 0 ≤ d) (hY : 0 ≤ Y) (hM : 0 ≤ M) (h1 : d ≤ D)
    (h2 : D ≤ 2 * d) (ha1 : Y ≤ a) (ha2 : a ≤ 4 * Y) (hr1 : M ≤ r) (hr2 : r ≤ 2 * M) :
    d * Y * M ≤ D * a * r ∧ D * a * r ≤ 16 * (d * Y * M) := by
  have hD : 0 ≤ D := hd.trans h1
  have ha : 0 ≤ a := hY.trans ha1
  have hr : 0 ≤ r := hM.trans hr1
  constructor
  · exact mul_le_mul (mul_le_mul h1 ha1 hY hD) hr1 hM (mul_nonneg hD ha)
  · calc D * a * r ≤ (2 * d) * (4 * Y) * (2 * M) :=
          mul_le_mul (mul_le_mul h2 ha2 ha (by linarith)) hr2 hr (by positivity)
      _ = 16 * (d * Y * M) := by ring

theorem eta_bounds (k : Kern) (hY : 0 < k.Y) (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (a : ℕ)
    (ha : k.η ((a : ℝ) / k.Y) ≠ 0) : k.Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * k.Y := by
  obtain ⟨h1, h2⟩ := hη _ ha
  rw [le_div_iff₀ hY] at h1
  rw [div_le_iff₀ hY] at h2
  constructor <;> linarith

/-- Triple-sum reordering `s, r, kk → kk, r, s`. -/
theorem reorder (f : ℤ → ℤ → ℤ → ℂ) (S1 S2 S3 : Finset ℤ) :
    ∑ s ∈ S1, ∑ r ∈ S2, ∑ kk ∈ S3, f s r kk = ∑ kk ∈ S3, ∑ r ∈ S2, ∑ s ∈ S1, f s r kk := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

theorem merge (I J : Finset ℤ) (c : ℂ) (f : ℤ → ℤ → ℤ → ℤ → ℂ) :
    ∑ m ∈ I, ∑ s ∈ J, (if Int.gcd m s = 1 then
        ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd r kk = 1 then c * f m kk r s else 0) else 0) =
      c * ∑ m ∈ I, ∑ kk ∈ J, ∑ r ∈ I, ∑ s ∈ J,
        (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then f m kk r s else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h1 : ∀ s, (if Int.gcd m s = 1 then
        ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd r kk = 1 then c * f m kk r s else 0) else 0) =
      ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then c * f m kk r s else 0) := by
    intro s
    by_cases hp : Int.gcd m s = 1
    · simp [hp]
    · simp [hp]
  rw [Finset.sum_congr rfl (fun s _ => h1 s)]
  rw [reorder (fun s r kk => if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then c * f m kk r s else 0) J I J]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun kk _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs <;> simp

/-- FiberKernel from FiberStates. -/
theorem fiberKernel (hFS : FiberStates) : FiberKernel := by
  intro X k L A0 ν M N σ α β j G H hν hY hM hN hinj hη hψ hσ hα hβ hG hH
  by_cases hc : JoinedG X G H ∧ (2 : ℝ) ^ j ≤ DprodG X G H ∧ (DprodG X G H : ℝ) < 2 * 2 ^ j
  · obtain ⟨hJ, hw1, hw2⟩ := hc
    rw [ite_eq_left ⟨hJ, hw1, hw2⟩]
    have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
    -- support for the H-fiber, with (m, s) fixed
    have suppH : ∀ m0 s0 r kk : ℤ, TT X k L A0 ν σ α β j G H m0 s0 r kk ≠ 0 →
        M ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * M ∧ N ≤ (kk : ℝ) ∧ (kk : ℝ) ≤ 2 * N ∧
        (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ kk) ∧
        2 ^ j * k.Y * M ≤ ((prodG X H : ℤ) * r : ℤ) ∧
          ((((prodG X H : ℤ) * r : ℤ)) : ℝ) ≤ 16 * (2 ^ j * k.Y * M) := by
      intro m0 s0 r kk hT
      obtain ⟨hηa, _, _, har, hbk, _⟩ := T_support X k L A0 ν σ α β j G H m0 s0 r kk hT
      obtain ⟨ha1, ha2⟩ := eta_bounds k hY hη _ hηa
      obtain ⟨hr1, hr2⟩ := hα r har
      obtain ⟨hk1, hk2, hkr⟩ := hβ kk hbk
      have hcast : ((((prodG X H : ℤ) * r : ℤ)) : ℝ) =
          (DprodG X G H : ℝ) * (aprodG X G H : ℝ) * (r : ℝ) := by
        rw [prodG_eq_Da G H]
        push_cast
        ring
      have hbb := box_bounds h2j hY.le hM.le hw1 hw2.le ha1 ha2 hr1 hr2
      refine ⟨hr1, hr2, hk1, hk2, hkr, ?_, ?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    -- support for the G-fiber
    have suppG : ∀ m s : ℤ, UU X k L A0 ν M N σ α β j G H m s ≠ 0 →
        M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
        (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
        2 ^ j * k.Y * M ≤ ((prodG X G : ℤ) * m : ℤ) ∧
          ((((prodG X G : ℤ) * m : ℤ)) : ℝ) ≤ 16 * (2 ^ j * k.Y * M) := by
      intro m s hU
      unfold UU at hU
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
      obtain ⟨kk, _, hkk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      have hT : TT X k L A0 ν σ α β j G H m s r kk ≠ 0 := by
        intro h
        apply hkk
        simp [h]
      obtain ⟨_, hηb, ham, _, _, hbs⟩ := T_support X k L A0 ν σ α β j G H m s r kk hT
      obtain ⟨hb1, hb2⟩ := eta_bounds k hY hη _ hηb
      obtain ⟨hm1, hm2⟩ := hα m ham
      obtain ⟨hs1, hs2, hsr⟩ := hβ s hbs
      have hcast : ((((prodG X G : ℤ) * m : ℤ)) : ℝ) =
          (DprodG X G H : ℝ) * (bprodG X G H : ℝ) * (m : ℝ) := by
        rw [prodG_eq_Db G H]
        push_cast
        ring
      have hbb := box_bounds h2j hY.le hM.le hw1 hw2.le hb1 hb2 hm1 hm2
      refine ⟨hm1, hm2, hs1, hs2, hsr, ?_, ?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    -- reindex the H-fiber for each x
    have hU : ∀ x ∈ Finset.univ.filter (fun x : AState X (2 ^ j * k.Y * M) N => grpA x = G),
        ∑ y ∈ Finset.univ.filter (fun y : AState X (2 ^ j * k.Y * M) N => grpA y = H),
          fSig X (2 ^ j * k.Y * M) N σ α β x * KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
            (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y) =
        UU X k L A0 ν M N σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2 := by
      intro x hx
      have hxG := (Finset.mem_filter.1 hx).2
      rw [Finset.sum_congr rfl (fun y hy => point X k L A0 ν M N σ α β j G H hν hY hinj hη hψ hσ
        hJ hw1 hw2 x y hxG (Finset.mem_filter.1 hy).2)]
      exact hFS X (2 ^ j * k.Y * M) M N H
        (TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2) hH hinj hM hN
        (suppH ((posA x).1 / (prodG X G : ℤ)) (posA x).2)
    rw [Finset.sum_congr rfl hU]
    rw [hFS X (2 ^ j * k.Y * M) M N G (UU X k L A0 ν M N σ α β j G H) hG hinj hM hN suppG]
    unfold UU TT
    rw [merge]
    unfold Dprim cK
    push_cast
    ring
  · rw [ite_eq_right hc]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hxG := (Finset.mem_filter.1 hx).2
    have hyH := (Finset.mem_filter.1 hy).2
    have hK : KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y = 0 := by
      show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y = 0
      unfold kNuRaw kNuComp
      rw [hxG, hyH]
      by_cases hJ : JoinedG X G H
      · have hnw : ¬ ((kAt k j).d0 ≤ (DprodG X G H : ℝ) ∧
            (DprodG X G H : ℝ) < 2 * (kAt k j).d0) := by
          simp only [kAt]
          exact fun h => hc ⟨hJ, h⟩
        rw [ite_eq_left hJ, ite_eq_left hJ]
        unfold PsiRawNu PsiCompNu envNu
        rw [ite_eq_right hnw]
        simp
      · rw [ite_eq_right hJ, ite_eq_right hJ]
        simp
    rw [hK, mul_zero, zero_mul]

end EngineEndFK591
end


-- 原模块 ComposeCollapse577
section
namespace ComposeCollapse577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

private theorem dpos (X : Data) (G H : Finset (Site X)) : 0 < DprodG X G H := by
  unfold DprodG
  apply Finset.prod_pos
  intro q hq
  exact (Finset.mem_filter.mp q.2.2).2.pos

private theorem windowC (hw : Window) (n D : ℕ) (hD : 1 ≤ D) (hn : D < 2 ^ n) :
    ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
      (((2 : ℂ) ^ j / D) *
        (if (2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j then 1 else 0)) = 1 / D := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (hw n D hD hn)
  push_cast at h
  simpa only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using h

theorem collapse (hw : Window) (ho : JoinedOmission) : Collapse := by
  classical
  intro X k L A0 ν M N σ α β n hb
  simp only [scaleSum, listSum, Finset.sum_filter]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G hGmem
  by_cases hG : IsG (setup X) G
  · simp only [hG, ite_true]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro H hHmem
    by_cases hH : IsG (setup X) H ∧ JoinedG X G H
    · simp only [hH.1, hH.2, true_and, ite_true]
      have hD : 1 ≤ DprodG X G H := dpos X G H
      have hn := hb G hG (DprodG X G H) (ho X G H hG hH.1 hH.2)
      have ht := windowC hw n (DprodG X G H) hD hn
      let c : ℂ := (C (setup X) ^ 2 * edgeC X : ℝ)
      let z : ℂ := sig σ (aprodG X G H) *
        (starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
      calc
        _ = (∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
              (((2 : ℂ) ^ j / (DprodG X G H : ℂ)) *
                (if (2 : ℝ) ^ j ≤ DprodG X G H ∧
                  (DprodG X G H : ℝ) < 2 * 2 ^ j then 1 else 0))) * (c * z) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp [c, z] <;> ring
        _ = _ := by rw [ht]; simp [c, z]; ring
    · have hh : ¬ (IsG (setup X) H ∧ JoinedG X G H) := hH
      simp only [hH, ite_false]
      apply Finset.sum_eq_zero
      intro j hj
      have : ¬ (IsG (setup X) H ∧ JoinedG X G H ∧
          (2 : ℝ) ^ j ≤ DprodG X G H ∧ (DprodG X G H : ℝ) < 2 * 2 ^ j) := by
        intro h
        exact hh ⟨h.1, h.2.1⟩
      simp only [this, ite_false]
  · simp only [hG, ite_false, Finset.sum_const_zero]

end ComposeCollapse577
end


-- 原模块 MassSites593
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators

noncomputable def slices (X : Data) (G : Finset (Site X)) (i : Fin X.K) : Finset ℕ :=
  (G.filter (fun q => q.1 = i)).image val

noncomputable def liftSets (X : Data) (T : Fin X.K → Finset ℕ) : Finset (Site X) :=
  Finset.univ.filter (fun q => val q ∈ T q.1)

theorem slices_sub (X : Data) (G : Finset (Site X)) (i : Fin X.K) :
    slices X G i ⊆ P X i := by
  classical
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, hqi⟩ := Finset.mem_filter.mp hq
  exact hqi ▸ q.2.2

theorem slices_card (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) (i : Fin X.K) :
    (slices X G i).card = (G.filter (fun q => q.1 = i)).card := by
  classical
  exact Finset.card_image_of_injective _ hv

theorem slices_mem (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) (q : Site X) : val q ∈ slices X G q.1 ↔ q ∈ G := by
  classical
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
    have : r = q := hv he
    subst r
    exact (Finset.mem_filter.mp hr).1
  · intro h
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem slices_injective (X : Data) (hv : Function.Injective (val (X := X))) :
    Function.Injective (slices X) := by
  intro G H he
  ext q
  rw [← slices_mem X hv G q, ← slices_mem X hv H q, he]

theorem lift_slices (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) : liftSets X (slices X G) = G := by
  classical
  ext q
  simp [liftSets, slices_mem X hv]

theorem slices_lift (X : Data) (T : Fin X.K → Finset ℕ)
    (hT : ∀ i, T i ⊆ P X i) : slices X (liftSets X T) = T := by
  classical
  funext i
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hi⟩ := Finset.mem_filter.mp hq
    have hm : val q ∈ T q.1 := (Finset.mem_filter.mp hq).2
    exact hi ▸ hm
  · intro hp
    let q : Site X := ⟨i, ⟨p, hT i hp⟩⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩

theorem slices_inter (X : Data) (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (i : Fin X.K) :
    slices X (G ∩ H) i = slices X G i ∩ slices X H i := by
  classical
  ext p
  simp only [slices, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨q, ⟨⟨hG, hH⟩, hi⟩, he⟩
    exact ⟨⟨q, ⟨hG, hi⟩, he⟩, ⟨q, ⟨hH, hi⟩, he⟩⟩
  · rintro ⟨⟨q, ⟨hG, hi⟩, he⟩, ⟨r, ⟨hH, _⟩, hr⟩⟩
    have : r = q := hv (hr.trans he.symm)
    subst r
    exact ⟨q, ⟨⟨hG, hH⟩, hi⟩, he⟩

theorem slices_sdiff (X : Data) (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (i : Fin X.K) :
    slices X (G \ H) i = slices X G i \ slices X H i := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hG, hH⟩ := Finset.mem_sdiff.mp hq
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hG, hi⟩, rfl⟩, ?_⟩
    intro hm
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
    have : r = q := hv he
    subst r
    exact hH (Finset.mem_filter.mp hr).1
  · intro hp
    obtain ⟨hG, hH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨hG, hi⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hG, ?_⟩, hi⟩, rfl⟩
    intro hm
    exact hH (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hm, hi⟩, rfl⟩)

theorem lift_inter (X : Data) (S T : Fin X.K → Finset ℕ) :
    liftSets X S ∩ liftSets X T = liftSets X (fun i => S i ∩ T i) := by
  classical
  ext q
  simp [liftSets]

theorem lift_sdiff (X : Data) (S T : Fin X.K → Finset ℕ) :
    liftSets X S \ liftSets X T = liftSets X (fun i => S i \ T i) := by
  classical
  ext q
  simp [liftSets]

theorem prod_slices (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) :
    (∏ i, ∏ p ∈ slices X G i, p) = ∏ q ∈ G, val q := by
  classical
  calc
    _ = ∏ i, ∏ q ∈ G.filter (fun q => q.1 = i), val q := by
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.prod_image (fun _ _ _ _ h => hv h)
    _ = _ := Finset.prod_fiberwise G (fun q => q.1) val

theorem prod_lift (X : Data) (hv : Function.Injective (val (X := X)))
    (T : Fin X.K → Finset ℕ) (hT : ∀ i, T i ⊆ P X i) :
    (∏ q ∈ liftSets X T, val q) = ∏ i, ∏ p ∈ T i, p := by
  rw [← prod_slices X hv, slices_lift X T hT]

theorem lift_card (X : Data) (hv : Function.Injective (val (X := X)))
    (T : Fin X.K → Finset ℕ) (hT : ∀ i, T i ⊆ P X i) (i : Fin X.K) :
    ((liftSets X T).filter (fun q => q.1 = i)).card = (T i).card := by
  rw [← slices_card X hv, congrFun (slices_lift X T hT) i]

theorem coprime_iff (X : Data) (hv : Function.Injective (val (X := X)))
    (a b : Tup X) :
    Nat.Coprime (aval a) (aval b) ↔ ∀ i, (a i).1 ≠ (b i).1 := by
  classical
  have hp : ∀ (c : Tup X) i, Nat.Prime (c i).1 :=
    fun c i => (Finset.mem_filter.mp (c i).2).2
  simp only [aval, Nat.coprime_prod_left_iff, Nat.coprime_prod_right_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    exact (Nat.coprime_primes (hp a i) (hp b i)).mp (h i i)
  · intro h j i
    apply (Nat.coprime_primes (hp a i) (hp b j)).mpr
    intro he
    have hq : (⟨i, a i⟩ : Site X) = ⟨j, b j⟩ := hv he
    have hij : i = j := congrArg Sigma.fst hq
    subst j
    exact h i he

end Mass593
end


-- 原模块 MassData593
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators

open Classical in
def choices (X : Data) (a b : Tup X) (i : Fin X.K) : Finset (Finset ℕ) :=
  (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J

abbrev Joined (X : Data) := {gh : Finset (Site X) × Finset (Site X) //
  IsG (setup X) gh.1 ∧ IsG (setup X) gh.2 ∧ JoinedG X gh.1 gh.2}

abbrev Target (X : Data) := Σ ab : {ab : Tup X × Tup X //
  ∀ i, (ab.1 i).1 ≠ (ab.2 i).1}, (i : Fin X.K) → ↥(choices X ab.1.1 ab.1.2 i)

def ta {X : Data} (z : Target X) : Tup X := z.1.1.1
def tb {X : Data} (z : Target X) : Tup X := z.1.1.2
def ts {X : Data} (z : Target X) (i : Fin X.K) : Finset ℕ := (z.2 i).1

theorem target_ne {X : Data} (z : Target X) (i : Fin X.K) :
    (ta z i).1 ≠ (tb z i).1 := z.1.2 i

theorem target_s {X : Data} (z : Target X) (i : Fin X.K) :
    ts z i ⊆ P X i ∧ (ts z i).card = X.J ∧
      (ta z i).1 ∉ ts z i ∧ (tb z i).1 ∉ ts z i := by
  classical
  have h := Finset.mem_powersetCard.mp (z.2 i).2
  refine ⟨?_, h.2, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).2
  · intro hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).1 rfl
  · intro hp
    exact (Finset.mem_erase.mp (h.1 hp)).1 rfl

theorem inter_inserts {a b : ℕ} {S : Finset ℕ}
    (hab : a ≠ b) (_ha : a ∉ S) (_hb : b ∉ S) :
    insert b S ∩ insert a S = S := by
  classical
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert]
  grind

theorem diff_inserts {a b : ℕ} {S : Finset ℕ}
    (hab : a ≠ b) (ha : a ∉ S) (_hb : b ∉ S) :
    insert a S \ insert b S = {a} := by
  classical
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  grind

noncomputable def gset {X : Data} (z : Target X) : Finset (Site X) :=
  liftSets X (fun i => insert (tb z i).1 (ts z i))
noncomputable def hset {X : Data} (z : Target X) : Finset (Site X) :=
  liftSets X (fun i => insert (ta z i).1 (ts z i))

theorem gsub {X : Data} (z : Target X) (i : Fin X.K) :
    insert (tb z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (tb z i).2 (target_s z i).1
theorem hsub {X : Data} (z : Target X) (i : Fin X.K) :
    insert (ta z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (ta z i).2 (target_s z i).1

theorem common {X : Data} (z : Target X) :
    gset z ∩ hset z = liftSets X (ts z) := by
  rw [gset, hset, lift_inter]
  congr 1
  funext i
  exact inter_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2

theorem adiff {X : Data} (z : Target X) :
    hset z \ gset z = liftSets X (fun i => {(ta z i).1}) := by
  rw [gset, hset, lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2

theorem bdiff {X : Data} (z : Target X) :
    gset z \ hset z = liftSets X (fun i => {(tb z i).1}) := by
  rw [gset, hset, lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i).symm (target_s z i).2.2.2 (target_s z i).2.2.1

theorem g_admissible {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : IsG (setup X) (gset z) := by
  classical
  change ∀ i : Fin X.K, ((gset z).filter (fun q => q.1 = i)).card = X.J + 1
  intro i
  rw [gset, lift_card X hv _ (gsub z)]
  simp [(target_s z i).2.2.2, (target_s z i).2.1]

theorem h_admissible {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : IsG (setup X) (hset z) := by
  classical
  change ∀ i : Fin X.K, ((hset z).filter (fun q => q.1 = i)).card = X.J + 1
  intro i
  rw [hset, lift_card X hv _ (hsub z)]
  simp [(target_s z i).2.2.1, (target_s z i).2.1]

theorem joined_sets {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : JoinedG X (gset z) (hset z) := by
  classical
  intro i
  rw [common, lift_card X hv _ (fun i => (target_s z i).1)]
  exact (target_s z i).2.1

noncomputable def assemble {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : Joined X :=
  ⟨(gset z, hset z), g_admissible hv z, h_admissible hv z, joined_sets hv z⟩

theorem slice_adiff {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (hset z \ gset z) i = {(ta z i).1} := by
  rw [adiff, congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (ta z j).2)) i]

theorem slice_bdiff {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (gset z \ hset z) i = {(tb z i).1} := by
  rw [bdiff, congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (tb z j).2)) i]

theorem slice_common {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (gset z ∩ hset z) i = ts z i := by
  rw [common, congrFun (slices_lift X _ (fun j => (target_s z j).1)) i]

theorem assemble_injective {X : Data} (hv : Function.Injective (val (X := X))) :
    Function.Injective (assemble hv) := by
  intro z w he
  have hG : gset z = gset w := congrArg (fun u : Joined X => u.1.1) he
  have hH : hset z = hset w := congrArg (fun u : Joined X => u.1.2) he
  have ha : ta z = ta w := by
    funext i
    apply Subtype.ext
    have hx : slices X (hset z \ gset z) i = slices X (hset w \ gset w) i := by rw [hG, hH]
    simpa only [slice_adiff, Finset.singleton_inj] using hx
  have hb : tb z = tb w := by
    funext i
    apply Subtype.ext
    have hx : slices X (gset z \ hset z) i = slices X (gset w \ hset w) i := by rw [hG, hH]
    simpa only [slice_bdiff, Finset.singleton_inj] using hx
  have hs : ∀ i, ts z i = ts w i := by
    intro i
    have hx : slices X (gset z ∩ hset z) i = slices X (gset w ∩ hset w) i := by rw [hG, hH]
    simpa only [slice_common] using hx
  rcases z with ⟨ab, S⟩
  rcases w with ⟨ab', S'⟩
  have hab : ab = ab' := Subtype.ext (Prod.ext ha hb)
  subst ab'
  congr 1
  funext i
  exact Subtype.ext (hs i)

theorem product_common {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    DprodG X (gset z) (hset z) = ∏ i, ∏ p ∈ ts z i, p := by
  rw [DprodG, common, prod_lift X hv _ (fun i => (target_s z i).1)]

theorem product_a {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    aprodG X (gset z) (hset z) = aval (ta z) := by
  rw [aprodG, adiff, prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (ta z i).2)]
  simp [aval]

theorem product_b {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    bprodG X (gset z) (hset z) = aval (tb z) := by
  rw [bprodG, bdiff, prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (tb z i).2)]
  simp [aval]

end Mass593
end


-- 原模块 MassBijection593
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan

theorem diff_singleton_reconstruct {U V : Finset ℕ} {p : ℕ}
    (h : U \ V = {p}) : U = insert p (U ∩ V) := by
  classical
  ext q
  have he : q ∈ U \ V ↔ q = p := by rw [h]; simp
  simp only [Finset.mem_sdiff] at he
  simp only [Finset.mem_insert, Finset.mem_inter]
  tauto

theorem slice_diff_card {X : Data} (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) (i : Fin X.K) :
    (slices X G i \ slices X H i).card = 1 := by
  classical
  have hg : (slices X G i).card = X.J + 1 := (slices_card X hv G i).trans (hG i)
  have hj : (slices X G i ∩ slices X H i).card = X.J := by
    rw [← slices_inter X hv, slices_card X hv]
    exact hJ i
  have hc := Finset.card_sdiff_add_card_inter (slices X G i) (slices X H i)
  omega

theorem assemble_surjective {X : Data} (hv : Function.Injective (val (X := X))) :
    Function.Surjective (assemble hv) := by
  classical
  intro gh
  let G := gh.1.1
  let H := gh.1.2
  have hG : IsG (setup X) G := gh.2.1
  have hH : IsG (setup X) H := gh.2.2.1
  have hj : JoinedG X G H := gh.2.2.2
  have hj' : JoinedG X H G := by simpa only [JoinedG, Finset.inter_comm] using hj
  have ha : ∀ i : Fin X.K, ∃ p : ℕ, slices X H i \ slices X G i = {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv H G hH hj' i)
  have hb : ∀ i : Fin X.K, ∃ p : ℕ, slices X G i \ slices X H i = {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv G H hG hj i)
  choose ar har using ha
  choose br hbr using hb
  have ham : ∀ i, ar i ∈ slices X H i \ slices X G i := by
    intro i
    rw [har i]
    exact Finset.mem_singleton_self _
  have hbm : ∀ i, br i ∈ slices X G i \ slices X H i := by
    intro i
    rw [hbr i]
    exact Finset.mem_singleton_self _
  let a : Tup X := fun i => ⟨ar i, slices_sub X H i (Finset.mem_sdiff.mp (ham i)).1⟩
  let b : Tup X := fun i => ⟨br i, slices_sub X G i (Finset.mem_sdiff.mp (hbm i)).1⟩
  let S : Fin X.K → Finset ℕ := slices X (G ∩ H)
  have hab : ∀ i, (a i).1 ≠ (b i).1 := by
    intro i he
    change ar i = br i at he
    have hn := (Finset.mem_sdiff.mp (ham i)).2
    apply hn
    rw [he]
    exact (Finset.mem_sdiff.mp (hbm i)).1
  have hS : ∀ i, S i ∈ choices X a b i := by
    intro i
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro p hp
      have hmem : p ∈ slices X G i ∩ slices X H i := by
        simpa only [S, slices_inter X hv] using hp
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_erase.mpr ⟨?_, slices_sub X (G ∩ H) i hp⟩⟩
      · intro he
        change p = br i at he
        exact (Finset.mem_sdiff.mp (hbm i)).2 (he ▸ (Finset.mem_inter.mp hmem).2)
      · intro he
        change p = ar i at he
        exact (Finset.mem_sdiff.mp (ham i)).2 (he ▸ (Finset.mem_inter.mp hmem).1)
    · dsimp only [S]
      rw [slices_card X hv]
      exact hj i
  let z : Target X := ⟨⟨(a, b), hab⟩, fun i => ⟨S i, hS i⟩⟩
  have hzG : gset z = G := by
    apply slices_injective X hv
    rw [gset, slices_lift X _ (gsub z)]
    funext i
    change insert (br i) (slices X (G ∩ H) i) = slices X G i
    rw [slices_inter X hv]
    exact (diff_singleton_reconstruct (hbr i)).symm
  have hzH : hset z = H := by
    apply slices_injective X hv
    rw [hset, slices_lift X _ (hsub z)]
    funext i
    change insert (ar i) (slices X (G ∩ H) i) = slices X H i
    rw [slices_inter X hv, Finset.inter_comm]
    exact (diff_singleton_reconstruct (har i)).symm
  exact ⟨z, Subtype.ext (Prod.ext hzG hzH)⟩

noncomputable def dataEquiv {X : Data} (hv : Function.Injective (val (X := X))) :
    Target X ≃ Joined X := Equiv.ofBijective (assemble hv)
      ⟨assemble_injective hv, assemble_surjective hv⟩

end Mass593
end


-- 原模块 MassSum593
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators
open Classical

theorem reciprocal_common {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) :
    1 / (DprodG X (gset z) (hset z) : ℂ) =
      ((∏ i, ∏ p ∈ ts z i, (1 : ℝ) / p : ℝ) : ℂ) := by
  rw [product_common hv]
  push_cast
  simp only [one_div, Finset.prod_inv_distrib]

theorem sum_pair_subtype {A B : Type} [Fintype A] [Fintype B]
    (p : A → B → Prop) [Fintype {ab : A × B // p ab.1 ab.2}] (f : A → B → ℂ) :
    (∑ z : {ab : A × B // p ab.1 ab.2}, f z.1.1 z.1.2) =
      ∑ a, ∑ b, if p a b then f a b else 0 := by
  classical
  rw [← Finset.sum_subtype (p := fun ab : A × B => p ab.1 ab.2)
    (Finset.univ.filter (fun ab => p ab.1 ab.2)) (fun _ => by simp)
    (fun ab => f ab.1 ab.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

noncomputable def sourceTerm (X : Data) (F : ℕ → ℕ → ℂ)
    (G H : Finset (Site X)) : ℂ :=
  (1 / (DprodG X G H : ℂ)) * F (aprodG X G H) (bprodG X G H)

theorem sum_joined (X : Data) (F : ℕ → ℕ → ℂ) :
    (∑ z : Joined X, sourceTerm X F z.1.1 z.1.2) =
    ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) =>
        IsG (setup X) H ∧ JoinedG X G H), sourceTerm X F G H := by
  classical
  rw [sum_pair_subtype (fun G H : Finset (Site X) =>
    IsG (setup X) G ∧ IsG (setup X) H ∧ JoinedG X G H) (sourceTerm X F)]
  erw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hG : IsG (setup X) G
  · simp only [hG, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro H _
    by_cases h : IsG (setup X) H ∧ JoinedG X G H
    · simp [h]
    · simp [h]
  · simp [hG]

noncomputable def targetTerm {X : Data} (F : ℕ → ℕ → ℂ) (z : Target X) : ℂ :=
  ((∏ i, ∏ p ∈ ts z i, (1 : ℝ) / p : ℝ) : ℂ) * F (aval (ta z)) (aval (tb z))

theorem sum_choices (X : Data) (a b : Tup X) (c : ℂ) :
    (∑ S : (i : Fin X.K) → ↥(choices X a b i),
      ((∏ i, ∏ p ∈ (S i).1, (1 : ℝ) / p : ℝ) : ℂ) * c) =
    ((∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * c := by
  classical
  have hs : (∑ S : (i : Fin X.K) → ↥(choices X a b i),
      ∏ i, ∏ p ∈ (S i).1, (1 : ℝ) / p) =
      ∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p := by
    rw [← Fintype.prod_sum (fun (i : Fin X.K) (S : ↥(choices X a b i)) =>
      ∏ p ∈ S.1, (1 : ℝ) / p)]
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.sum_coe_sort (choices X a b i) (fun S => ∏ p ∈ S, (1 : ℝ) / p)
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs]

theorem sum_target (X : Data) (hv : Function.Injective (val (X := X)))
    (F : ℕ → ℕ → ℂ) :
    (∑ z : Target X, targetTerm F z) =
    ∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
      ((∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * F (aval a) (aval b)
    else 0 := by
  classical
  rw [Fintype.sum_sigma]
  simp only [targetTerm, ta, tb, ts]
  simp_rw [sum_choices]
  rw [sum_pair_subtype (fun a b : Tup X => ∀ i, (a i).1 ≠ (b i).1)
    (fun a b => ((∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) *
      F (aval a) (aval b))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [coprime_iff X hv, choices]
  by_cases h : ∀ i, (a i).1 ≠ (b i).1
  · simp [h]
  · simp

theorem joinedTupleMass : JoinedTupleMass := by
  classical
  intro X F hv
  change Function.Injective (val (X := X)) at hv
  calc
    _ = ∑ z : Joined X, sourceTerm X F z.1.1 z.1.2 := (sum_joined X F).symm
    _ = ∑ z : Target X, targetTerm F z := by
      symm
      apply Fintype.sum_equiv (dataEquiv hv)
      intro z
      change targetTerm F z = sourceTerm X F (gset z) (hset z)
      dsimp only [sourceTerm, targetTerm]
      rw [reciprocal_common hv, product_a hv, product_b hv]
    _ = _ := sum_target X hv F

end Mass593
end


-- 原模块 ComposeList577
section
namespace ComposeList577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

private theorem coefficient (hw : Weights) (X : Data) (a b : Tup X) :
    (C (setup X) ^ 2 * edgeC X) *
      (∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p) = (∏ i : Fin X.K, Vb X i ^ 2)⁻¹ * wAB X a b := by
  rw [hw X]
  simp only [wAB, pow_add, mul_inv_rev, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

theorem lists (hw : Weights) (hm : JoinedTupleMass) : ListPair := by
  classical
  intro X k L A0 ν M N σ α β hi
  let z : ℕ → ℕ → ℂ := fun a b =>
    sig σ a * (starRingEnd ℂ) (sig σ b) * Dprim k L A0 ν α β M N a b
  let c : ℂ := (C (setup X) ^ 2 * edgeC X : ℝ)
  calc
    listSum X k L A0 ν M N σ α β = c *
      (∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H ∧ JoinedG X G H),
          (1 / (DprodG X G H : ℂ)) * z (aprodG X G H) (bprodG X G H)) := by
      unfold listSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      apply Finset.sum_congr (by ext; simp)
      intro H hH
      dsimp [c, z]
      push_cast
      ring
    _ = c * (∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
        ((∏ i : Fin X.K,
          ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
            ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * z (aval a) (aval b) else 0) := by
      apply congrArg (fun t : ℂ => c * t)
      convert hm X z hi using 1 <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro u hu <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro v hv <;>
        first | rfl | (split_ifs <;> rfl)
    _ = pairSum X k L A0 ν M N σ α β := by
      unfold pairSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro a ha
      apply Finset.sum_congr (by ext; simp)
      intro b hb
      split_ifs with h
      · have hc := congrArg (fun r : ℝ => (r : ℂ)) (coefficient hw X a b)
        push_cast at hc
        dsimp [c, z]
        push_cast
        linear_combination hc *
          (sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
            Dprim k L A0 ν α β M N (aval a) (aval b))
      · simp only [mul_zero]

end ComposeList577
end


-- 原模块 FiberStates596
section
/-! Proof of `EngineEndPlan.FiberStates` (paper lines 940-947), node n86. proof module, unit.
The states with list `G` are reindexed by `x ↦ (P₁ / prodG, P₂)`; `prodG` divides `P₁` because
the primes of `G` are distinct (injectivity of `val`), and primitivity of `(prodG·m, s)` is
`gcd(m,s) = 1` because no prime of `G` divides `s`. -/

namespace Fable596FS
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem val_prime {X : Data} (q : Site X) : Nat.Prime (val q) :=
  (Finset.mem_filter.mp q.2.2).2

theorem prodG_cast (X : Data) (G : Finset (Site X)) :
    ((prodG X G : ℕ) : ℤ) = ∏ q ∈ G, ((val q : ℕ) : ℤ) := by
  unfold prodG
  exact Nat.cast_prod _ _

theorem prodG_ne_zero (X : Data) (G : Finset (Site X)) : ((prodG X G : ℕ) : ℤ) ≠ 0 := by
  rw [prodG_cast]
  exact Finset.prod_ne_zero_iff.mpr (fun q _ => by exact_mod_cast (val_prime q).ne_zero)

theorem val_dvd_prodG {X : Data} {G : Finset (Site X)} {q : Site X} (hq : q ∈ G) :
    ((val q : ℕ) : ℤ) ∣ ((prodG X G : ℕ) : ℤ) := by
  rw [prodG_cast]
  exact Finset.dvd_prod_of_mem (fun q : Site X => ((val q : ℕ) : ℤ)) hq

theorem prodG_dvd {X : Data} {G : Finset (Site X)}
    (hinj : ∀ q q' : Site X, val q = val q' → q = q')
    {z : ℤ} (h : ∀ q ∈ G, ((val q : ℕ) : ℤ) ∣ z) : ((prodG X G : ℕ) : ℤ) ∣ z := by
  rw [prodG_cast]
  apply Finset.prod_dvd_of_coprime _ h
  intro q _ q' _ hne
  show IsCoprime ((val q : ℕ) : ℤ) ((val q' : ℕ) : ℤ)
  rw [Nat.isCoprime_iff_coprime]
  exact (Nat.coprime_primes (val_prime q) (val_prime q')).mpr (fun hv => hne (hinj q q' hv))

theorem prodG_coprime {X : Data} (G : Finset (Site X)) {s : ℤ}
    (h : ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) : IsCoprime ((prodG X G : ℕ) : ℤ) s := by
  rw [prodG_cast]
  apply IsCoprime.prod_left
  intro q _
  exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp (val_prime q))).mpr (h q)

open Classical in
theorem fiberStates : EngineEndPlan.FiberStates := by
  intro X A M N G F hG hinj hM hN hF
  have hd0 : ((prodG X G : ℕ) : ℤ) ≠ 0 := prodG_ne_zero X G
  rw [← Finset.sum_product' (f := fun m s => if Int.gcd m s = 1 then F m s else 0)]
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => ((posA x).1 / ((prodG X G : ℕ) : ℤ), (posA x).2)) ?_ ?_ ?_ ?_
  · -- the image lies in the box `Icc 1 ⌊2M⌋ × Icc 1 ⌊2N⌋`
    intro x _ hx
    obtain ⟨hm1, hm2, hs1, hs2, -, -, -⟩ := hF _ _ hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hm0 : (0 : ℝ) < (((posA x).1 / ((prodG X G : ℕ) : ℤ) : ℤ) : ℝ) := lt_of_lt_of_le hM hm1
    have hs0 : (0 : ℝ) < (((posA x).2 : ℤ) : ℝ) := lt_of_lt_of_le hN hs1
    have hm0' : 0 < (posA x).1 / ((prodG X G : ℕ) : ℤ) := Int.cast_pos.mp hm0
    have hs0' : 0 < (posA x).2 := Int.cast_pos.mp hs0
    exact ⟨⟨by linarith, Int.le_floor.mpr hm2⟩, ⟨by linarith, Int.le_floor.mpr hs2⟩⟩
  · -- injectivity
    intro x hx _ y hy _ hxy
    have hxG : grpA x = G := (Finset.mem_filter.mp hx).2
    have hyG : grpA y = G := (Finset.mem_filter.mp hy).2
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hdx : ((prodG X G : ℕ) : ℤ) ∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hdy : ((prodG X G : ℕ) : ℤ) ∣ (posA y).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hyG] at hq; exact y.2.2 q hq)
    have e1 : (posA x).1 = (posA y).1 := by
      rw [← Int.mul_ediv_cancel' hdx, ← Int.mul_ediv_cancel' hdy, h1]
    have epos : posA x = posA y := Prod.ext e1 h2
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext epos
    · exact hxG.trans hyG.symm
  · -- surjectivity onto the support of the right side
    rintro ⟨m, s⟩ _ hg
    have hgcd : Int.gcd m s = 1 := by
      by_contra hc
      exact hg (by simp [hc])
    have hFms : F m s ≠ 0 := by
      intro h0
      exact hg (by simp [h0])
    obtain ⟨-, -, hs1, hs2, hrough, hA1, hA2⟩ := hF m s hFms
    have hcop : IsCoprime ((prodG X G : ℕ) : ℤ) s := prodG_coprime G hrough
    have hprim : Int.gcd (((prodG X G : ℕ) : ℤ) * m) s = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (IsCoprime.mul_left hcop (Int.isCoprime_iff_gcd_eq_one.mpr hgcd))
    have hbox : ((((prodG X G : ℕ) : ℤ) * m, s) : Vec) ∈ boxPts A N := by
      unfold boxPts
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨Int.ceil_le.mpr hA1, Int.le_floor.mpr hA2⟩,
        ⟨Int.ceil_le.mpr hs1, Int.le_floor.mpr hs2⟩⟩, hprim⟩
    let x : AState X A N := ⟨(⟨(((prodG X G : ℕ) : ℤ) * m, s), hbox⟩, G), hG,
      fun q hq => Dvd.dvd.mul_right (val_dvd_prodG hq) m⟩
    have hdiv : (((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ) = m :=
      Int.mul_ediv_cancel_left m hd0
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · show F ((((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ)) s ≠ 0
      rw [hdiv]
      exact hFms
    · show ((((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ), s) = (m, s)
      rw [hdiv]
  · -- the summands agree: `P` primitive forces `gcd(P₁ / prodG, P₂) = 1`
    intro x hx _
    have hxG : grpA x = G := (Finset.mem_filter.mp hx).2
    have hdx : ((prodG X G : ℕ) : ℤ) ∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hprimx : Int.gcd (posA x).1 (posA x).2 = 1 := (Finset.mem_filter.mp x.1.1.2).2
    have hcopx : Int.gcd ((posA x).1 / ((prodG X G : ℕ) : ℤ)) (posA x).2 = 1 := by
      have h1 : IsCoprime (((prodG X G : ℕ) : ℤ) * ((posA x).1 / ((prodG X G : ℕ) : ℤ)))
          (posA x).2 := by
        rw [Int.mul_ediv_cancel' hdx]
        exact Int.isCoprime_iff_gcd_eq_one.mpr hprimx
      exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left_iff.mp h1).2
    dsimp only
    simp only [hcopx, ↓reduceIte]

end Fable596FS
end


-- 原模块 Prim596
section
/-! Proof of `EngineEndPlan.Prim` (paper line 947), node n85. proof module, unit.
`gcd(d·m, s) = 1 ↔ gcd(d, s) = 1 ∧ gcd(m, s) = 1`, through `IsCoprime` over `ℤ`. -/

namespace Fable596Prim
open EngineEndPlan

theorem prim : EngineEndPlan.Prim := by
  intro d m s hd
  have hd' : IsCoprime (d : ℤ) s := Int.isCoprime_iff_gcd_eq_one.mpr hd
  constructor
  · intro h
    have h' : IsCoprime ((d : ℤ) * m) s := Int.isCoprime_iff_gcd_eq_one.mpr h
    exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left_iff.mp h').2
  · intro h
    have h' : IsCoprime m s := Int.isCoprime_iff_gcd_eq_one.mpr h
    exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left hd' h')

end Fable596Prim
end


-- 原模块 PsiOnRaw596
section
/-! Proof of `EngineEndPlan.PsiOnRaw` (paper lines 889-894), node n84. proof module, unit.
`η(a/Y) η(b/Y) ≠ 0` puts `a/Y, b/Y` in `[1,4]`, so the argument `-(ν(a-b)/Y)/ν = -(a/Y - b/Y)`
has absolute value at most `3 ≤ 4`, where `ψ₁ = 1`. -/

namespace Fable596Psi
open Dirty EngineEndPlan

theorem psiOnRaw : EngineEndPlan.PsiOnRaw := by
  intro k ν a b hν hY hη hψ hab
  have ha : k.η ((a : ℝ) / k.Y) ≠ 0 := left_ne_zero_of_mul hab
  have hb : k.η ((b : ℝ) / k.Y) ≠ 0 := right_ne_zero_of_mul hab
  obtain ⟨ha1, ha4⟩ := hη _ ha
  obtain ⟨hb1, hb4⟩ := hη _ hb
  apply hψ
  have hν' : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
  have hY' : k.Y ≠ 0 := ne_of_gt hY
  have key : -((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ)) =
      -((a : ℝ) / k.Y - (b : ℝ) / k.Y) := by
    push_cast
    field_simp
  rw [key, abs_neg, abs_le]
  constructor <;> linarith

end Fable596Psi
end


-- 原模块 ComposeScale577
section
namespace ComposeScale577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

open Classical in
private theorem partition (X : Data) (A B : ℝ) (f : AState X A B → ℂ) :
    (∑ x, f x) = ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G), f x := by
  classical
  symm
  calc
    _ = ∑ G : Finset (Site X), ∑ x : AState X A B,
        if IsG (setup X) G ∧ grpA x = G then f x else 0 := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      by_cases hg : IsG (setup X) G <;> simp [hg]
    _ = ∑ x : AState X A B, f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      have hg : IsG (setup X) (grpA x) := x.2.1
      have he : ∀ G, (IsG (setup X) G ∧ grpA x = G) ↔ grpA x = G := by
        intro G
        constructor
        · exact And.right
        · intro h
          exact ⟨h ▸ hg, h⟩
      simp_rw [he]
      simp

open Classical in
private theorem double_partition (X : Data) (A B : ℝ) (f : AState X A B → AState X A B → ℂ) :
    (∑ x, ∑ y, f x y) =
      ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H),
          ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G),
            ∑ y ∈ Finset.univ.filter (fun y : AState X A B => grpA y = H), f x y := by
  classical
  rw [partition X A B (fun x => ∑ y, f x y)]
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H),
          ∑ y ∈ Finset.univ.filter (fun y : AState X A B => grpA y = H), f x y := by
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      exact partition X A B (f x)
    _ = _ := Finset.sum_comm

theorem scale (hk : KKConj) (hf : FiberKernel) : ScaleId := by
  classical
  unfold KKConj at hk
  intro X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ
  unfold pairStar
  simp_rw [map_sum, map_mul, hk, Finset.mul_sum, ← mul_assoc]
  rw [double_partition X (2 ^ j * k.Y * M) N]
  unfold scaleSum
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  have hg : IsG (setup X) G := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
  simp only [Finset.sum_filter]
  apply Finset.sum_congr (by ext; simp)
  intro H hH
  by_cases hh : IsG (setup X) H
  · simp only [hh, true_and, ite_true]
    have hb := hf X k L A0 ν M N σ α β j G H hν hY hM hN hi hη hψ hσ hα hβ hg hh
    simpa only [Finset.mul_sum, ← mul_assoc, Finset.sum_filter, mul_ite, mul_zero] using hb
  · simp only [hh, false_and, ite_false]

end ComposeScale577
end


-- 原模块 AuditEnd
section
/-!
Outside audit of Endpoint. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
n52, n46, n92 are second registrations of the statements of n29, n72, n89 with the same proof declaration.
-/
namespace AuditEnd

theorem n30 : EngineEnd.CmpNuReal := CmpRealGate.cmpNuReal
theorem n29 : EngineEndPins567.Pins := EngineEndPins575.pins
theorem n34 : EngineEnd.W := W578.W_holds

theorem n72 : EngineEndPlan.KKConj := ComposeKK577.kk n30
theorem n75 : EngineEndPlan.Weights := EngineEndWeights588.weights
theorem n76 : EngineEndPlan.Window := EngineEndWindow588.window
theorem n82 : EngineEndPlan.JoinedOmission := Joined593.joinedOmission
theorem n86 : EngineEndPlan.FiberStates := Fable596FS.fiberStates
theorem n85 : EngineEndPlan.Prim := Fable596Prim.prim
theorem n84 : EngineEndPlan.PsiOnRaw := Fable596Psi.psiOnRaw
theorem n89 : EngineEndPlan.FiberKernel := EngineEndFK591.fiberKernel n86
theorem n90 : EngineEndPlan.JoinedTupleMass := Mass593.joinedTupleMass
theorem n77 : EngineEndPlan.Collapse := ComposeCollapse577.collapse n76 n82
theorem n80 : EngineEndPlan.ListPair := ComposeList577.lists n75 n90
theorem n88 : EngineEndPlan.ScaleId := ComposeScale577.scale n72 n89
theorem n28 : EngineEnd.Bij := ComposeBij577.bij n88 n77 n80
theorem n37 : EngineEnd.O := EngineEndO566.o_of_bij n28

end AuditEnd
end

#print axioms AuditEnd.n37
