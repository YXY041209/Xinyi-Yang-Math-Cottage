module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/v1.0.0/src
Copyright 2026 Scott D. Hughes. Apache License 2.0，许可全文见 LICENSE。
大筛部分 GLs* 由上游从 S. Hubbard 的 GoldbachLean 移植，
包含 PrimeNumberTheoremAnd 和 Mathlib 的贡献。原仓库说明见 hughes/README.md。
原始 NOTICE 见 https://github.com/scottdhughes/chowla-shifted-primes-lean/blob/v1.0.0/NOTICE
本地处理采用 Lean 4.36.0。通过 HughesDefs 复用 ThmCofDefs 的定义依赖，
按拓扑序合并 AuditTypeIFinal 的证明，删除不参与三个目标的 TypeICheck、
TypeILive、TypeILiveProof 和 AuditTI.n21。将已弃用的 if_pos、if_neg、
dif_pos、dif_neg 改为 ite_eq_left、ite_eq_right、dite_eq_left、dite_eq_right。
在 TotientLower890 中，push Not 已直接把非奇数化为偶数，故省去重复转换。
同步更新 ZMod 整数转型的引理名和 ite_true，清理多余的化简、类型转换和证明显式参数名。
逐模块修改见 typei.py。
-/

-- TypeIPlan

/-!
Frozen plan statements for TypeI. No proofs occur in this module.
The large-sieve statement is transcribed from the supplied plain-import port of
goldbach-lean a135b51f4fb001c427bab4ff0f49b4abbe781e3d, GLsMultiplicative.lean.
All stage objects below are imported from TypeIDefs, never redefined.

Separation uses the exact finite Fourier expansion of h <= min(H, hi / a)
on ZMod (2*H+1), minus the expansion with (lo-1)/a. It permits arbitrary
bounded separate factors, as required for the arbitrary coefficient sequences.
It uses neither a Perron error term nor a multiplicative property of a twist.
-/

namespace TypeIPlan

open Classical Finset
open TypeI Dirty

noncomputable section

/-- Exact type of the supplied multiplicative_large_sieve. -/
def LargeSieve : Prop :=
  ∀ {Q : ℕ}, 1 ≤ Q → ∀ (a : ℤ → ℂ) (M : ℤ) (N : ℕ),
    ∑ k ∈ range Q, ((k + 1 : ℕ) : ℝ) / (k + 1).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2

/-- Conductor facts, the induced-value formula, and the precise fiber bijection
needed for reindexing y = r*d, including the totient denominator inequality. -/
def Induced : Prop :=
  (∀ (y : ℕ), 1 ≤ y → ∀ χ : DirichletCharacter ℂ y,
    1 ≤ χ.conductor ∧ χ.conductor ∣ y ∧ χ.primitiveCharacter.IsPrimitive ∧
      (∀ n : ℕ, χ (n : ZMod y) =
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          if Nat.Coprime n (y / χ.conductor) then 1 else 0) ∧
      χ.conductor.totient * (y / χ.conductor).totient ≤ y.totient) ∧
  (∀ (r d : ℕ), 1 ≤ r → 1 ≤ d →
    ∃ e : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} ≃
          {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
      ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)

/-- Exact separated indicator, universally bounded factors, one logarithm.
The lo > hi case is an empty interval and is handled before invoking this. -/
def Separation : Prop :=
  ∀ (H lo hi : ℕ), 1 ≤ H → 1 ≤ lo → lo ≤ hi →
    ∃ (m : ℕ) (c : Fin m → ℂ) (u v : Fin m → ℕ → ℂ),
      m = 2 * H + 1 ∧
      (∀ j a, ‖u j a‖ ≤ 1) ∧ (∀ j h, ‖v j h‖ ≤ 1) ∧
      (∑ j, ‖c j‖) ≤ 4 * (1 + Real.log ((H : ℝ) + 1)) ∧
      ∀ (a h : ℕ), 1 ≤ a → 1 ≤ h → h ≤ H →
        (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) =
          ∑ j, c j * u j a * v j h

/-- All conductors, with the support hypothesis actually needed by character
orthogonality. Q=0, nu=0, arbitrary intervals and coefficients are included. -/
def Orthogonality : Prop :=
  ∀ (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
    (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
      TLeft X Q W ν ξ γ lo hi = TMain X Q W ν ξ γ lo hi (Q : ℝ)

/-- One a-block (Y,2Y], one cofactor cutoff H, and one fixed d=y'.
The cutoff of the primitive modulus is exactly floor(2R). -/
def LsDyadic : Prop :=
  ∀ (R : ℝ) (Y H d : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ),
    1 ≤ R → 1 ≤ Y → 1 ≤ d → A ⊆ Ioc Y (2 * Y) →
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
      ∑ j ∈ (range ⌊2 * R⌋₊).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
        (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
              (fun ψ => ψ.IsPrimitive),
            ‖∑ a ∈ A, if Nat.Coprime a d then α a * ψ (a : ZMod (j + 1)) else 0‖ *
            ‖∑ h ∈ Icc 1 H, if Nat.Coprime h d then β h * ψ (h : ZMod (j + 1)) else 0‖ ≤
        R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * Y) *
          Real.sqrt (((H : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * H)

/-- The exact finite Holder inequality with exponents 3 and 3/2 used for
the divisor weights. Zero terms and Q=0 are included. -/
def HolderStep : Prop :=
  ∀ (Q k : ℕ) (b : ℕ → ℝ), (∀ y ∈ Icc 1 Q, 0 ≤ b y) →
    ∑ y ∈ Icc 1 Q, (tau k y : ℝ) * b y ≤
      (∑ y ∈ Icc 1 Q, (tau k y : ℝ) ^ (3 : ℕ) * b y) ^ (1 / 3 : ℝ) *
        (∑ y ∈ Icc 1 Q, b y) ^ (2 / 3 : ℝ)

/-- The exact left side of LsBody, with Q made explicit for reductions. -/
def lsMass (X : Data) (Q : ℕ) (R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℝ :=
  ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
      ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖

/-- The elementary sum over the cofactor modulus costs exactly one logarithm. -/
def TotientLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ,
    ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) ≤
      C * (1 + Real.log ((Q : ℝ) + 1))

/-- The analytic reduction before absorbing x^{o(1)}. LsDyadic supplies
the block estimate; Induced, Separation, and TotientLog supply three logs. -/
def LsReduction : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (f R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
        Bands X x θ f → 1 ≤ R → R ≤ x ^ (9 / 20 : ℝ) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → 1 ≤ lo → (hi : ℝ) ≤ cA * x →
          lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤
            C * Real.log x ^ (3 : ℝ) *
              (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
                x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹)

/-- Deterministic asymptotic absorption; the cap on f is only used when
there is a tuple. If a band is empty, Fb and lsMass are identically zero. -/
def LsAbsorption : Prop :=
  ∀ (K0 : ℕ) (θ : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ f R : ℝ, 1 ≤ f → f ≤ Real.exp (Real.log x ^ θ) →
        1 ≤ R → R ≤ x ^ (9 / 20 : ℝ) →
          R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
            x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹ ≤
              C * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))

/-- A slightly stronger elementary progression estimate. The alternative
coprimality hypothesis is needed for Type I and is absent from ApBody.
The second disjunct gives ApBody verbatim. -/
def ProgressionEstimate : Prop :=
  ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
    0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ)
        (ξ γ : ℕ → ℂ) (y : ℕ),
        Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
        (Nat.Coprime y ν.natAbs ∨ ∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) →
        (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
        1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
          ∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter
            (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖ ≤ C * x / y

/-- A conductor chunk before applying the weight W. The modulus is j+1. -/
def chunk (X : Data) (R : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) : ℂ :=
  (1 / (((j + 1).totient : ℝ) : ℂ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
      (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))

/-- The entire conductor tail, before applying W. -/
def tail (X : Data) (T : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) : ℂ :=
  (1 / (((j + 1).totient : ℝ) : ℂ)) *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun χ => T < (χ.conductor : ℝ)),
      (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))

/-- The exact finite identity that connects Orthogonality with the tail bound. -/
def ErrorIdentity : Prop :=
  ∀ (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi : ℕ) (R0 : ℝ), 0 ≤ R0 →
    (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) →
      TLeft X Q W ν ξ γ lo hi - TMain X Q W ν ξ γ lo hi R0 =
        ∑ j ∈ range Q, W (j + 1) * tail X R0 ν ξ γ lo hi j

/-- Cubic divisor moments of one chunk and of a whole tail. D is chosen
after k and before K0; this is essential for the final C2 order.
The tail estimate uses ProgressionEstimate on moduli coprime to nu. -/
def ConductorMoments : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
      0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧
        ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0) (f : ℝ)
          (ξ γ : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
          1 ≤ lo → (hi : ℝ) ≤ cA * x →
          (∀ R : ℝ, 1 ≤ R →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) ^ (3 : ℕ) * ‖chunk X R ν ξ γ lo hi j‖ ≤
                C * x * R * Real.log x ^ D) ∧
          (∀ T : ℝ, 1 ≤ T →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) ^ (3 : ℕ) * ‖tail X T ν ξ γ lo hi j‖ ≤
                C * x * T * Real.log x ^ D)

/-- LsBody summed over conductor doublings above f^(1/10), keeping
absolute values INSIDE the character sum. This also bounds every higher
complex tail despite possible cancellation at the lower cutoff.
It adds at most one log, and needs no Vb bound. -/
def TailFirstMoment : Prop :=
  ∀ (K0 : ℕ) (θ cA : ℝ), 1 ≤ K0 → 0 < θ → θ < 1 → 0 < cA →
    ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (_ : X.K = K0) (f : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
        Bands X x θ f → (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
        1 ≤ lo → (hi : ℝ) ≤ cA * x →
          ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (1 / ((j + 1).totient : ℝ)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                (fun χ => f ^ (1 / 10 : ℝ) < (χ.conductor : ℝ)),
              ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
                C * x * Real.log x ^ (4 : ℝ) * f ^ (-(1 / 10 : ℝ))

/-- Weighted tail bound before W and its factor (log x)^k. This is the
short analytic input for TypeIBody after ErrorIdentity. -/
def WeightedTail : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K0 : ℕ) (θ cA v1 : ℝ) (ν : ℤ), 1 ≤ K0 → 0 < θ → θ < 1 →
      0 < cA → ν ≠ 0 → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (f R0 : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ),
          Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
          1 ≤ R0 → R0 ≤ f ^ (1 / 10 : ℝ) →
          (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
          1 ≤ lo → (hi : ℝ) ≤ cA * x →
            ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
              (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ ≤
                C * x * Real.log x ^ D * R0 ^ (-(1 / 3 : ℝ))

end
end TypeIPlan

-- Comp885

/-!
Audit of the TypeIPlan compositions . Fresh namespace.
Each theorem assumes exactly the frozen plan statements named in its hypotheses.
* n26 ProgressionEstimate ⟹ n11 TypeI.ApBody
* n24 LsReduction + n25 LsAbsorption ⟹ n12 TypeI.LsBody
* n27 ErrorIdentity + n31 WeightedTail ⟹ n13 TypeI.TypeIBody, with C2 = D + k
-/

namespace Audit885

open Finset TypeI TypeIPlan Dirty

theorem apBody_of_progression (h : TypeIPlan.ProgressionEstimate) : TypeI.ApBody := by
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨C, x0, -, -, hC⟩ := h K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨C, x0, ?_⟩
  intro x hx X hX f ξ γ y hB hV hnu hξ hγ hy1 hy2
  exact hC x hx X hX f ξ γ y hB hV (Or.inr hnu) hξ hγ hy1 hy2

theorem typeIBody_of_errorIdentity_weightedTail
    (hE : TypeIPlan.ErrorIdentity) (hW : TypeIPlan.WeightedTail) : TypeI.TypeIBody := by
  intro k hk
  obtain ⟨D, -, hD⟩ := hW k hk
  refine ⟨D + (k : ℝ), ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨C, x0, -, hx0, hC⟩ := hD K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨C, x0, ?_⟩
  intro x hx X hX f R0 ξ γ W lo hi hB hV hR1 hRf hξ hγ hlo hhi hWs hWb
  have hx2 : (2 : ℝ) ≤ x := le_trans hx0 hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [hE X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi R0 (by linarith) hWs]
  have key := hC x hx X hX f R0 ξ γ lo hi hB hV hR1 hRf hξ hγ hlo hhi
  calc ‖∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, W (j + 1) * tail X R0 ν ξ γ lo hi j‖
      ≤ ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, ‖W (j + 1) * tail X R0 ν ξ γ lo hi j‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, ‖W (j + 1)‖ * ‖tail X R0 ν ξ γ lo hi j‖ := by
        simp only [norm_mul]
    _ ≤ ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
          ((tau k (j + 1) : ℝ) * Real.log x ^ (k : ℝ)) * ‖tail X R0 ν ξ γ lo hi j‖ := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hWb _) (norm_nonneg _)
    _ = Real.log x ^ (k : ℝ) *
          ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
    _ ≤ Real.log x ^ (k : ℝ) * (C * x * Real.log x ^ D * R0 ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hL.le _)
    _ = C * x * Real.log x ^ (D + (k : ℝ)) * R0 ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_add hL]
        ring

theorem lsBody_of_reduction_absorption
    (hR : TypeIPlan.LsReduction) (hA : TypeIPlan.LsAbsorption) : TypeI.LsBody := by
  intro K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨C1, x1, hC1, hx1, h1⟩ := hR K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨C2, x2, hC2, -, h2⟩ := hA K0 θ hK0 hθ0 hθ1
  refine ⟨C1 * C2, max x1 x2, ?_⟩
  intro x hx X hX f R ξ γ lo hi hB hR1 hξ hγ hlo hhi
  have hx1' : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2' : x2 ≤ x := le_trans (le_max_right _ _) hx
  have hxx : (2 : ℝ) ≤ x := le_trans hx1 hx1'
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hf1 : 1 ≤ f := hB.1
  have h3 : 0 ≤ Real.log x ^ (3 : ℝ) := Real.rpow_nonneg hL.le _
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
  have hfp : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hRHS : 0 ≤ C1 * C2 * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1.le hC2.le) (by linarith)) h3)
      (add_nonneg hRi hfp)
  show lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤ _
  by_cases hRx : R ≤ x ^ (9 / 20 : ℝ)
  · by_cases hne : Nonempty ((i : Fin X.K) → {p : ℕ // p ∈ P X i})
    · obtain ⟨a⟩ := hne
      have hK : 0 < X.K := by omega
      have hp := hB.2.2 ⟨0, hK⟩ (a ⟨0, hK⟩).1 (a ⟨0, hK⟩).2
      have hfcap : f ≤ Real.exp (Real.log x ^ θ) := le_trans hp.1.le hp.2
      have e1 := h1 x hx1' X hX f R ξ γ lo hi hB hR1 hRx hξ hγ hlo hhi
      have e2 := h2 x hx2' f R hf1 hfcap hR1 hRx
      calc lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi
          ≤ C1 * Real.log x ^ (3 : ℝ) *
              (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K0 : ℝ) * Real.log x ^ θ)) +
                x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := e1
        _ ≤ C1 * Real.log x ^ (3 : ℝ) * (C2 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hC1.le h3)
        _ = C1 * C2 * x * Real.log x ^ (3 : ℝ) * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) := by ring
    · have hF : ∀ N, Fb X ξ γ N = 0 := by
        intro N
        have : IsEmpty ((i : Fin X.K) → {p : ℕ // p ∈ P X i}) := not_nonempty_iff.mp hne
        unfold Fb
        simp
      have h0 : lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi = 0 := by
        unfold lsMass
        apply sum_eq_zero
        intro j _
        apply mul_eq_zero_of_right
        apply sum_eq_zero
        intro χ _
        simp [hF]
      rw [h0]
      exact hRHS
  · replace hRx := lt_of_not_ge hRx
    have h0 : lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi = 0 := by
      unfold lsMass
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro χ hχ
      rw [mem_filter] at hχ
      exfalso
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ x ^ (9 / 20 : ℝ) := by
        have hj' : j + 1 ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := hj
        calc ((j + 1 : ℕ) : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj'
          _ ≤ x ^ (9 / 20 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      have hc : χ.conductor ≤ j + 1 :=
        Nat.le_of_dvd (Nat.succ_pos j) (DirichletCharacter.conductor_dvd_level χ)
      have hc' : (χ.conductor : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      linarith [hχ.2.1]
    rw [h0]
    exact hRHS

end Audit885

-- ConductorCount907

namespace Conductor907
open Classical Finset TypeI TypeIPlan
noncomputable section

theorem fiber_card_le (y r : ℕ) [NeZero y] (hr : r ∣ y) :
    ((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => χ.conductor = r)).card ≤ r.totient := by
  have hr0 : r ≠ 0 := fun h => (NeZero.ne y) (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  let _ : NeZero r := ⟨hr0⟩
  have hs : (univ.filter (fun χ : DirichletCharacter ℂ y => χ.conductor = r)) ⊆
      univ.image (DirichletCharacter.changeLevel (R := ℂ) hr) := by
    intro χ hχ
    have he := (mem_filter.mp hχ).2
    have hf := χ.factorsThrough_conductor
    rw [he] at hf
    rcases hf with ⟨h, ψ, hψ⟩
    exact mem_image.mpr ⟨ψ, mem_univ _, hψ.symm⟩
  calc
    _ ≤ (univ.image (DirichletCharacter.changeLevel (R := ℂ) hr)).card := card_le_card hs
    _ ≤ Fintype.card (DirichletCharacter ℂ r) := card_image_le
    _ = r.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r

theorem low_card_le (y : ℕ) [NeZero y] (U : ℝ) (hU : 0 ≤ U) :
    (((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => (χ.conductor : ℝ) ≤ U)).card : ℝ) ≤
        U * y.divisors.card := by
  let s := (univ : Finset (DirichletCharacter ℂ y)).filter
    (fun χ => (χ.conductor : ℝ) ≤ U)
  have hmap : (s : Set (DirichletCharacter ℂ y)).MapsTo
      DirichletCharacter.conductor y.divisors := by
    intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne y⟩
  have hc := card_eq_sum_card_fiberwise hmap
  change (s.card : ℝ) ≤ _
  rw [hc, Nat.cast_sum]
  calc
    _ ≤ ∑ r ∈ y.divisors, U := by
      apply sum_le_sum
      intro r hr
      by_cases hru : (r : ℝ) ≤ U
      · have hsub : (s.filter (fun χ => χ.conductor = r)) ⊆
            univ.filter (fun χ : DirichletCharacter ℂ y => χ.conductor = r) := by
          intro χ hχ
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2⟩
        have hcard := (card_le_card hsub).trans
          (fiber_card_le y r (Nat.mem_divisors.mp hr).1)
        exact (Nat.cast_le.mpr (hcard.trans (Nat.totient_le r))).trans hru
      · have he : s.filter (fun χ => χ.conductor = r) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro χ hχ
          rcases mem_filter.mp hχ with ⟨hs, he⟩
          have hh := (mem_filter.mp hs).2
          exact hru (he ▸ hh)
        simpa only [he, card_empty, Nat.cast_zero] using hU
    _ = U * y.divisors.card := by simp [mul_comm]

theorem chunk_card_le (y : ℕ) [NeZero y] (R : ℝ) (hR : 0 ≤ R) :
    (((univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)).card : ℝ) ≤
        2 * R * y.divisors.card := by
  have hs : (univ.filter (fun χ : DirichletCharacter ℂ y =>
      R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)) ⊆
      univ.filter (fun χ => (χ.conductor : ℝ) ≤ 2 * R) := by
    intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2.2⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (low_card_le y (2 * R) (by positivity))

end
end Conductor907

-- CharacterBounds907

namespace Conductor907
open Classical Finset TypeI TypeIPlan
noncomputable section

def piece (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) : ℂ :=
  (1 / (((y.totient : ℝ) : ℂ))) *
    ∑ χ ∈ A, (starRingEnd ℂ) (χ (ν : ZMod y)) *
      ∑ N ∈ s, F N * χ (N : ZMod y)

theorem char_sum_norm (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y)
    (F : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ N ∈ s, F N * χ (N : ZMod y)‖ ≤ ∑ N ∈ s, ‖F N‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun N _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

theorem piece_norm (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) (M : ℝ)
    (hM : ∑ N ∈ s, ‖F N‖ ≤ M) :
    ‖piece y ν F s A‖ ≤ M * A.card / y.totient := by
  have hp : 0 ≤ (y.totient : ℝ) := Nat.cast_nonneg _
  have hterm (χ : DirichletCharacter ℂ y) :
      ‖(starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, F N * χ (N : ZMod y)‖ ≤ M := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      ((char_sum_norm y χ F s).trans hM)
  unfold piece
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    _ ≤ (1 / (y.totient : ℝ)) * ∑ χ ∈ A, M :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => hterm χ))
        (by positivity)
    _ = M * A.card / y.totient := by simp [div_eq_mul_inv]; ring

theorem unit_iff (y : ℕ) (ν : ℤ) :
    IsUnit (ν : ZMod y) ↔ Nat.Coprime y ν.natAbs := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
  simp

theorem conj_char_unit (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y)
    (a : ZMod y) (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  rcases ha with ⟨u, rfl⟩
  change star (χ (u : ZMod y)) = _
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

theorem full_piece (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (hν : Nat.Coprime y ν.natAbs) :
    piece y ν F s univ =
      ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), F N := by
  have hp : (y.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_zero_of_lt (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne y))))
  have hunit := (unit_iff y ν).mpr hν
  have hkernel (N : ℕ) :
      ∑ χ : DirichletCharacter ℂ y,
          (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y) =
        if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then (y.totient : ℂ) else 0 := by
    simp_rw [conj_char_unit y _ _ hunit]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
    have he : (ν : ZMod y) = (N : ZMod y) ↔ (N : ℤ) ≡ ν [ZMOD (y : ℤ)] := by
      rw [eq_comm]
      simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff (N : ℤ) ν y)
    simp only [he]
  unfold piece
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_filter]
  apply sum_congr rfl
  intro N _
  have hr : (∑ χ : DirichletCharacter ℂ y,
      (starRingEnd ℂ) (χ (ν : ZMod y)) * (F N * χ (N : ZMod y))) =
      F N * (∑ χ : DirichletCharacter ℂ y,
        (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ _
    ring
  rw [← mul_sum, hr, hkernel]
  split_ifs <;> simp [hp, mul_comm]

theorem piece_nonunit (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (A : Finset (DirichletCharacter ℂ y)) (hν : ¬Nat.Coprime y ν.natAbs) :
    piece y ν F s A = 0 := by
  have hu : ¬IsUnit (ν : ZMod y) := fun h => hν ((unit_iff y ν).mp h)
  simp [piece, MulChar.map_nonunit _ hu]

theorem piece_tail_split (y : ℕ) [NeZero y] (ν : ℤ) (F : ℕ → ℂ) (s : Finset ℕ)
    (T : ℝ) :
    piece y ν F s (univ.filter (fun χ => T < (χ.conductor : ℝ))) =
      piece y ν F s univ -
        piece y ν F s (univ.filter (fun χ => (χ.conductor : ℝ) ≤ T)) := by
  apply eq_sub_iff_add_eq.mpr
  unfold piece
  rw [← mul_add]
  congr 1
  simpa only [not_lt] using
    sum_filter_add_sum_filter_not (s := (univ : Finset (DirichletCharacter ℂ y)))
      (p := fun χ => T < (χ.conductor : ℝ))
      (f := fun χ => (starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, F N * χ (N : ZMod y))

theorem chunk_pointwise (X : Dirty.Data) (R M : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (hR : 0 ≤ R) (hM0 : 0 ≤ M)
    (hM : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ M) :
    ‖chunk X R ν ξ γ lo hi j‖ ≤
      2 * M * R * (j + 1).divisors.card / (j + 1).totient := by
  have h := piece_norm (j + 1) ν (Fb X ξ γ) (Icc lo hi)
    (univ.filter (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R)) M hM
  change ‖chunk X R ν ξ γ lo hi j‖ ≤ _ at h
  refine h.trans ?_
  have hc := chunk_card_le (j + 1) R hR
  have hm := mul_le_mul_of_nonneg_left hc hM0
  have hd := div_le_div_of_nonneg_right hm (Nat.cast_nonneg (j + 1).totient)
  exact hd.trans_eq (by ring)

theorem tail_pointwise (X : Dirty.Data) (T M P : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hP0 : 0 ≤ P)
    (hM : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ M)
    (hP : Nat.Coprime (j + 1) ν.natAbs →
      ‖∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]),
        Fb X ξ γ N‖ ≤ P) :
    ‖tail X T ν ξ γ lo hi j‖ ≤ P + M * T * (j + 1).divisors.card / (j + 1).totient := by
  by_cases hc : Nat.Coprime (j + 1) ν.natAbs
  · change ‖piece (j + 1) ν (Fb X ξ γ) (Icc lo hi) _‖ ≤ _
    rw [piece_tail_split, full_piece _ _ _ _ hc]
    refine (norm_sub_le _ _).trans (add_le_add (hP hc) ?_)
    refine (piece_norm _ _ _ _ _ M hM).trans ?_
    have hm := mul_le_mul_of_nonneg_left (low_card_le (j + 1) T hT) hM0
    exact (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (by ring)
  · change ‖piece (j + 1) ν (Fb X ξ γ) (Icc lo hi) _‖ ≤ _
    rw [piece_nonunit _ _ _ _ _ hc, norm_zero]
    positivity

end
end Conductor907

-- DivisorCore907

namespace Conductor907
open Classical Finset TypeI
noncomputable section

theorem tau_succ (k n : ℕ) : tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := by
  simp only [tau, pow_succ, ArithmeticFunction.mul_zeta_apply]

theorem tau_two (n : ℕ) : tau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, tau_succ]
  have h : ∀ d ∈ n.divisors, tau 1 d = 1 := by
    intro d hd
    simp [tau, ArithmeticFunction.zeta_apply_ne (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd))]
  simp [sum_congr rfl h]

theorem tau_le_divisor_pow (k n : ℕ) (hn : n ≠ 0) :
    tau k n ≤ n.divisors.card ^ k := by
  induction k generalizing n with
  | zero => simp [tau, ArithmeticFunction.one_apply]; split_ifs <;> simp_all
  | succ k ih =>
    rw [tau_succ]
    calc
      _ ≤ ∑ d ∈ n.divisors, n.divisors.card ^ k := by
        apply sum_le_sum
        intro d hd
        have hd0 := Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)
        have hdk := ih d hd0
        exact hdk.trans (Nat.pow_le_pow_left (card_le_card
          (Nat.divisors_subset_of_dvd hn (Nat.mem_divisors.mp hd).1)) k)
      _ = n.divisors.card ^ (k + 1) := by simp [pow_succ, mul_comm]

theorem tau_prime_pow (k p e : ℕ) (hp : p.Prime) :
    tau (k + 1) (p ^ e) = Nat.multichoose (k + 1) e := by
  induction k generalizing e with
  | zero => simp [tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [tau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    have he : k + 1 + 1 + e - 1 = e + (k + 1) := by omega
    rw [he]
    exact Nat.choose_symm_of_eq_add (by omega)

theorem power_step (e m : ℕ) :
    (e + 2) ^ m * (e + 1) ≤ (e + 2 ^ m) * (e + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hc : (e + 2 ^ m) * (e + 2) ≤ (e + 2 ^ (m + 1)) * (e + 1) := by
      rw [pow_succ]
      nlinarith
    calc
      (e + 2) ^ (m + 1) * (e + 1) = ((e + 2) ^ m * (e + 1)) * (e + 2) := by ring
      _ ≤ ((e + 2 ^ m) * (e + 1) ^ m) * (e + 2) := Nat.mul_le_mul_right _ ih
      _ = ((e + 2 ^ m) * (e + 2)) * (e + 1) ^ m := by ring
      _ ≤ ((e + 2 ^ (m + 1)) * (e + 1)) * (e + 1) ^ m := Nat.mul_le_mul_right _ hc
      _ = (e + 2 ^ (m + 1)) * (e + 1) ^ (m + 1) := by ring

theorem multichoose_step (r e : ℕ) (hr : 1 ≤ r) :
    Nat.multichoose r (e + 1) * (e + 1) =
      (r + e) * Nat.multichoose r e := by
  simp only [Nat.multichoose_eq]
  have h := Nat.add_one_mul_choose_eq (r + e - 1) e
  have ha : r + e - 1 + 1 = r + e := by omega
  have hb : r + (e + 1) - 1 = r + e := by omega
  rw [ha] at h
  rw [hb]
  exact h.symm

theorem divisor_power_prime_bound (m e : ℕ) :
    (e + 1) ^ m ≤ Nat.multichoose (2 ^ m) e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h0 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hs := multichoose_step (2 ^ m) e h0
    have h := (power_step e m).trans (Nat.mul_le_mul_left (e + 2 ^ m) ih)
    rw [Nat.add_comm e (2 ^ m), ← hs] at h
    simpa [Nat.add_assoc] using h

theorem divisor_power_le_tau (m n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ m ≤ tau (2 ^ m) n := by
  have ht (k : ℕ) : tau k n = n.factorization.prod (fun p e => tau k (p ^ e)) := by
    exact ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.zeta ^ k) (ArithmeticFunction.isMultiplicative_zeta.pow) hn
  rw [← tau_two, ht, ht, Finsupp.prod, Finsupp.prod, ← prod_pow]
  apply prod_le_prod
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have h2 : tau 2 (p ^ n.factorization p) = n.factorization p + 1 := by
    simpa using tau_prime_pow 1 p (n.factorization p) hprime
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ m ≠ 0)
  rw [h2, hk, tau_prime_pow]
  change (n.factorization p + 1) ^ m ≤ Nat.multichoose k.succ _
  rw [← hk]
  exact divisor_power_prime_bound m _
  exact hprime

theorem le_totient_mul_divisor_card (n : ℕ) (hn : n ≠ 0) :
    n ≤ n.totient * n.divisors.card := by
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = n.totient * n.divisors.card := by simp [mul_comm]

end
end Conductor907

-- DivisorMoment907

namespace Conductor907
open Classical Finset TypeI
noncomputable section

def massAF (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (tau k n : ℝ) / n, by simp⟩

theorem massAF_nonneg (k n : ℕ) : 0 ≤ massAF k n := by
  change 0 ≤ (tau k n : ℝ) / n
  positivity

theorem massAF_one (n : ℕ) : massAF 1 n = (n : ℝ)⁻¹ := by
  by_cases hn : n = 0
  · simp [hn, massAF]
  · simp [massAF, tau, hn, one_div]

theorem massAF_succ (k : ℕ) : massAF (k + 1) = massAF k * massAF 1 := by
  ext n
  change (tau (k + 1) n : ℝ) / n = _
  rw [tau_succ, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => massAF k a * massAF 1 b)]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  rw [massAF_one]
  change (tau k d : ℝ) / n = (tau k d : ℝ) / d * (↑(n / d))⁻¹
  rw [← one_div, div_mul_div_comm, mul_one, ← Nat.cast_mul,
    Nat.mul_div_cancel' hdn]

theorem massAF_sum_le (k Q : ℕ) :
    ∑ n ∈ Ioc 0 Q, massAF k n ≤ (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) ^ k := by
  induction k with
  | zero =>
    have h : ∑ n ∈ Ioc 0 Q, massAF 0 n ≤ ∑ n ∈ Ioc 0 Q, if n = 1 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      simp only [massAF, tau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs with h
      · subst n; norm_num
      · simp [h]
    exact h.trans (by simp only [sum_ite_eq', mem_Ioc, zero_lt_one, true_and, pow_zero]; split_ifs <;> norm_num)
  | succ k ih =>
    rw [massAF_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ v ∈ Ioc 0 Q ×ˢ Ioc 0 Q, massAF k v.1 * massAF 1 v.2 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro v _ _
        exact mul_nonneg (massAF_nonneg _ _) (massAF_nonneg _ _)
      _ = (∑ n ∈ Ioc 0 Q, massAF k n) * (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) := by
        rw [sum_product, sum_mul_sum]
        simp_rw [massAF_one]
      _ ≤ (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) ^ k * (∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right ih (sum_nonneg fun _ _ => by positivity)
      _ = _ := (pow_succ _ _).symm

theorem harmonic_divisor_bound (k Q : ℕ) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) / (j + 1) ≤
      (1 + Real.log (Q : ℝ)) ^ k := by
  have hr : ∑ j ∈ range Q, (tau k (j + 1) : ℝ) / (j + 1) =
      ∑ n ∈ Ioc 0 Q, massAF k n := by
    exact sum_bij (fun j _ => j + 1) (by intro j hj; simp only [mem_Ioc, mem_range] at *; omega)
      (by intro a ha b hb he; omega)
      (by intro n hn; exact ⟨n - 1, by simp only [mem_range, mem_Ioc] at *; omega, by simp only [mem_Ioc] at hn; omega⟩)
      (by intro j _; simp [massAF])
  rw [hr]
  refine (massAF_sum_le k Q).trans ?_
  have hh : ∑ n ∈ Ioc 0 Q, (n : ℝ)⁻¹ = (harmonic Q : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    congr 1
  rw [hh]
  exact pow_le_pow_left₀ (by rw [← hh]; exact sum_nonneg fun _ _ => by positivity) (harmonic_le_one_add_log Q) k

theorem weighted_pointwise (k n : ℕ) (hn : n ≠ 0) :
    (tau k n : ℝ) ^ 3 * n.divisors.card / n.totient ≤
      (tau (2 ^ (3 * k + 2)) n : ℝ) / n := by
  have hp : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ht : tau k n ^ 3 * n.divisors.card ^ 2 ≤ tau (2 ^ (3 * k + 2)) n := by
    calc
      _ ≤ (n.divisors.card ^ k) ^ 3 * n.divisors.card ^ 2 := by
        gcongr
        exact tau_le_divisor_pow k n hn
      _ = n.divisors.card ^ (3 * k + 2) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ _ := divisor_power_le_tau _ _ hn
  have hphi : (n : ℝ) ≤ n.totient * (n.divisors.card : ℝ) := by
    exact_mod_cast le_totient_mul_divisor_card n hn
  have htr : (tau k n : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ 2 ≤
      (tau (2 ^ (3 * k + 2)) n : ℝ) := by exact_mod_cast ht
  apply (div_le_div_iff₀ hp hnR).mpr
  have hmul := mul_le_mul_of_nonneg_left hphi
    (show 0 ≤ (tau k n : ℝ) ^ 3 * (n.divisors.card : ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right htr hp.le
  nlinarith

theorem weighted_divisor_sum (k Q : ℕ) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 * (j + 1).divisors.card /
      (j + 1).totient ≤ (1 + Real.log (Q : ℝ)) ^ (2 ^ (3 * k + 2)) := by
  have h := (sum_le_sum (s := range Q) fun j _ => weighted_pointwise k (j + 1) (by omega))
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h.trans (harmonic_divisor_bound _ Q)

end
end Conductor907

-- ConductorAssembly907

namespace Conductor907
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

theorem reciprocal_le (y : ℕ) (hy : 1 ≤ y) :
    (1 : ℝ) / y ≤ (y.divisors.card : ℝ) / y.totient := by
  have hp : 0 < (y.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < y)
  have hyR : 0 < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hd : 1 ≤ y.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hdR : (1 : ℝ) ≤ y.divisors.card := by exact_mod_cast hd
  have ht : (y.totient : ℝ) ≤ y := by exact_mod_cast Nat.totient_le y
  apply (div_le_div_iff₀ hyR hp).mpr
  nlinarith

theorem moment_from_pointwise (k Q : ℕ) (B : ℝ) (hB : 0 ≤ B) (b : ℕ → ℝ)
    (hb : ∀ j ∈ range Q, b j ≤ B * (j + 1).divisors.card / (j + 1).totient) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 * b j ≤
      B * (1 + Real.log (Q : ℝ)) ^ (2 ^ (3 * k + 2)) := by
  calc
    _ ≤ ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 *
        (B * (j + 1).divisors.card / (j + 1).totient) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hb j hj) (by positivity)
    _ = B * ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 *
        (j + 1).divisors.card / (j + 1).totient := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_divisor_sum k Q) hB

theorem log_floor_bound (x : ℝ) (hx : 2 ≤ x) (hlog : 1 ≤ Real.log x) :
    0 ≤ 1 + Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ∧
      1 + Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hx1 : 1 ≤ x := by linarith
  have hpow : 1 ≤ x ^ (9 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 1 ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr hpow
  have hQR : (1 : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hQ
  have hQx : (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ x :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hL : Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) hQx
  have hL0 := Real.log_nonneg hQR
  constructor <;> linarith

theorem interval_subset (x cA : ℝ) (lo hi : ℕ) (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ cA * x) : Icc lo hi ⊆ Icc 1 ⌊cA * x⌋₊ := by
  intro N hN
  rcases mem_Icc.mp hN with ⟨hNl, hNh⟩
  refine mem_Icc.mpr ⟨hlo.trans hNl, ?_⟩
  exact Nat.le_floor (le_trans (by exact_mod_cast hNh) hhi)

theorem main (h26 : TypeIPlan.ProgressionEstimate) : TypeIPlan.ConductorMoments := by
  intro k hk
  let d : ℕ := 2 ^ (3 * k + 2)
  refine ⟨(d : ℝ), Nat.cast_nonneg _, ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CP, xP, hCP, hxP2, hP⟩ := h26 K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨2 * CP * (2 : ℝ) ^ d, max xP (Real.exp 1), by positivity,
    hxP2.trans (le_max_left _ _), ?_⟩
  intro x hx X hK f ξ γ lo hi hBands hv hξ hγ hlo hhi
  have hxxP : xP ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hxP2.trans hxxP
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hpow : 1 ≤ x ^ (9 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hs := interval_subset x cA lo hi hlo hhi
  have htotal : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ CP * x := by
    have h := hP x hxxP X hK f ξ γ 1 hBands hv (Or.inl (by simp)) hξ hγ (by omega)
      (by simpa using hpow)
    simp only [Nat.cast_one, Int.modEq_one, filter_true, div_one] at h
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans h
  have hap (j : ℕ) (hj : j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊)
      (hcop : Nat.Coprime (j + 1) ν.natAbs) :
      ‖∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]),
        Fb X ξ γ N‖ ≤ CP * x / (j + 1) := by
    have hjle : (j + 1 : ℕ) ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := Nat.succ_le_of_lt (mem_range.mp hj)
    have hyle : ((j + 1 : ℕ) : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
      (by exact_mod_cast hjle : ((j + 1 : ℕ) : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hp := hP x hxxP X hK f ξ γ (j + 1) hBands hv (Or.inl hcop) hξ hγ
      (by omega) hyle
    have hs' := filter_subset_filter (p := fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]) hs
    exact (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg hs'
      (fun _ _ _ => norm_nonneg _)).trans (by simpa only [Nat.cast_add, Nat.cast_one] using hp))
  have hfinish (R : ℝ) (hR : 1 ≤ R) (b : ℕ → ℝ)
      (hb : ∀ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
        b j ≤ (2 * (CP * x) * R) * (j + 1).divisors.card / (j + 1).totient) :
      ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (tau k (j + 1) : ℝ) ^ 3 * b j ≤
        (2 * CP * (2 : ℝ) ^ d) * x * R * Real.log x ^ (d : ℝ) := by
    have hB : 0 ≤ 2 * (CP * x) * R := by positivity
    have hbnd := moment_from_pointwise k _ _ hB b hb
    have hlogb := log_floor_bound x hx2 hlog
    have hp := pow_le_pow_left₀ hlogb.1 hlogb.2 d
    have hp' := mul_le_mul_of_nonneg_left hp hB
    refine hbnd.trans (hp'.trans_eq ?_)
    rw [mul_pow, Real.rpow_natCast]
    ring
  constructor
  · intro R hR
    apply hfinish R hR (fun j => ‖chunk X R ν ξ γ lo hi j‖)
    intro j _
    exact chunk_pointwise X R (CP * x) ν ξ γ lo hi j (by linarith) (by positivity) htotal
  · intro T hT
    apply hfinish T hT (fun j => ‖tail X T ν ξ γ lo hi j‖)
    intro j hj
    have ht := tail_pointwise X T (CP * x) (CP * x / (j + 1)) ν ξ γ lo hi j
      (by linarith) (by positivity) (by positivity) htotal (hap j hj)
    refine ht.trans ?_
    have hr := reciprocal_le (j + 1) (by omega)
    have hy : (0 : ℝ) ≤ (j + 1).divisors.card / (j + 1).totient := by positivity
    have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ CP * x by positivity)
    have h2 := mul_le_mul_of_nonneg_left hT (mul_nonneg (show 0 ≤ CP * x by positivity) hy)
    simp only [Nat.cast_add, Nat.cast_one] at h1
    have hsmall : CP * x / (j + 1) ≤ CP * x * T * (j + 1).divisors.card / (j + 1).totient := by
      calc
        CP * x / (j + 1) = CP * x * (1 / (j + 1)) := by ring
        _ ≤ CP * x * ((j + 1).divisors.card / (j + 1).totient) := h1
        _ ≤ CP * x * ((j + 1).divisors.card / (j + 1).totient) * T := by simpa using h2
        _ = _ := by ring
    calc
      CP * x / (j + 1) + CP * x * T * (j + 1).divisors.card / (j + 1).totient
          ≤ 2 * (CP * x * T * (j + 1).divisors.card / (j + 1).totient) := by
        linarith [hsmall]
      _ = _ := by ring

end
end Conductor907

-- EI900

namespace ErrorId900

open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

def H (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (y : ℕ)
    (χ : DirichletCharacter ℂ y) : ℂ :=
  (starRingEnd ℂ) (χ (ν : ZMod y)) *
    ∑ N ∈ s, a N * χ (N : ZMod y)

def P (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (r y : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
      (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0

def B (s : Finset ℕ) (a : ℕ → ℂ) (Q : ℕ) (W : ℕ → ℂ)
    (ν : ℤ) (r : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
      (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, a N * ψ (N : ZMod r) * Vr Q W r N

lemma floor_cutoff (T : ℝ) (hT : 0 ≤ T) (j : ℕ) :
    (j ∈ range ⌊T⌋₊ ↔ ((j + 1 : ℕ) : ℝ) ≤ T) ∧
    (j ∉ range ⌊T⌋₊ ↔ T < ((j + 1 : ℕ) : ℝ)) := by
  have h : j ∈ range ⌊T⌋₊ ↔ ((j + 1 : ℕ) : ℝ) ≤ T := by
    rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff hT]
  exact ⟨h, by rw [h, not_le]⟩

lemma vr_zero_of_lt (Q r N : ℕ) (W : ℕ → ℂ) (hQr : Q < r) :
    Vr Q W r N = 0 := by
  unfold Vr
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hy
  exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

lemma B_zero_of_lt (s : Finset ℕ) (a : ℕ → ℂ) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (r : ℕ)
    (hr : Q < r) : B s a Q W ν r = 0 := by
  unfold B
  apply Finset.sum_eq_zero
  intro ψ _
  rw [Finset.sum_eq_zero (fun N _ => by rw [vr_zero_of_lt Q r N W hr, mul_zero]), mul_zero]

lemma main_as_cutoff (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    TMain X Q W ν ξ γ lo hi T =
      ∑ r ∈ Icc 1 Q,
        if (r : ℝ) ≤ T then
          B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  set F : ℕ → ℂ := fun r => B (Icc lo hi) (Fb X ξ γ) Q W ν r with hFdef
  have h0 : TMain X Q W ν ξ γ lo hi T = ∑ j ∈ range ⌊T⌋₊, F (j + 1) := rfl
  have h1 : ∑ j ∈ range ⌊T⌋₊, F (j + 1) = ∑ r ∈ Icc 1 ⌊T⌋₊, F r := by
    have hI : Icc 1 ⌊T⌋₊ = Ico (0 + 1) (⌊T⌋₊ + 1) := by ext x; simp
    rw [hI, ← Finset.sum_Ico_add', Finset.range_eq_Ico]
  have h2 : ∑ r ∈ Icc 1 ⌊T⌋₊, F r = ∑ r ∈ (Icc 1 Q).filter (fun r => r ≤ ⌊T⌋₊), F r := by
    symm
    apply Finset.sum_subset
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      omega
    · intro r hr hr'
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hr hr'
      exact B_zero_of_lt _ _ _ _ _ _ (by
        by_contra hc; push Not at hc; exact absurd (hr' ⟨hr.1, hc⟩) (by omega))
  rw [h0, h1, h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  exact if_congr (Nat.le_floor_iff hT) rfl rfl

lemma main_difference (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    TMain X Q W ν ξ γ lo hi (Q : ℝ) -
      TMain X Q W ν ξ γ lo hi T =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  rw [main_as_cutoff X Q W ν ξ γ lo hi (Q : ℝ) (Nat.cast_nonneg Q),
    main_as_cutoff X Q W ν ξ γ lo hi T hT, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrQ : (r : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hr).2
  rw [ite_eq_left hrQ]
  by_cases h : (r : ℝ) ≤ T
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h), sub_zero]

abbrev Fiber (y r : ℕ) := {χ : DirichletCharacter ℂ y // χ.conductor = r}
abbrev Prim (r : ℕ) := {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}

lemma fiber_value_int (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (e : Fiber (r * d) r ≃ Prim r)
    (he : ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)
    (ν : ℤ) (hν : Nat.Coprime (r * d) ν.natAbs) (χ : Fiber (r * d) r) :
    χ.1 (ν : ZMod (r * d)) = (e χ).1 (ν : ZMod r) := by
  have : NeZero (r * d) := ⟨by positivity⟩
  set t : ℕ := (ν : ZMod (r * d)).val with ht
  have h1 : ((t : ℕ) : ZMod (r * d)) = (ν : ZMod (r * d)) := ZMod.natCast_zmod_val _
  have h2 : ((t : ℕ) : ZMod r) = (ν : ZMod r) := by
    have := congrArg (ZMod.castHom (Nat.dvd_mul_right r d) (ZMod r)) h1
    simpa using this
  have hunit : IsUnit (ν : ZMod (r * d)) := by
    rcases Int.natAbs_eq ν with h | h
    · rw [h, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hν.symm
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime _ _).mpr hν.symm).neg
  have hcop : Nat.Coprime t d := by
    have hu : IsUnit ((t : ℕ) : ZMod (r * d)) := h1 ▸ hunit
    have h3 := (ZMod.isUnit_iff_coprime t (r * d)).mp hu
    exact (Nat.coprime_mul_iff_right.mp h3).2
  rw [← h1, he χ t, ite_eq_left hcop, mul_one, h2]

lemma fiber_value_nat_full (r d : ℕ) (_hr : 1 ≤ r) (_hd : 1 ≤ d)
    (e : Fiber (r * d) r ≃ Prim r)
    (he : ∀ χ, ∀ n : ℕ, χ.1 (n : ZMod (r * d)) =
        (e χ).1 (n : ZMod r) * if Nat.Coprime n d then 1 else 0)
    (χ : Fiber (r * d) r) (N : ℕ) :
    χ.1 (N : ZMod (r * d)) =
      if Nat.Coprime (r * d) N then (e χ).1 (N : ZMod r) else 0 := by
  rw [he χ N]
  by_cases h : Nat.Coprime (r * d) N
  · have hNd : Nat.Coprime N d := (Nat.coprime_mul_iff_left.mp h).2.symm
    rw [ite_eq_left hNd, ite_eq_left h, mul_one]
  · rw [ite_eq_right h]
    by_cases hNd : Nat.Coprime N d
    · rw [ite_eq_left hNd, mul_one]
      have hNr : ¬ Nat.Coprime N r := fun hNr => h (Nat.coprime_mul_iff_left.mpr ⟨hNr.symm, hNd.symm⟩)
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]; exact hNr
    · rw [ite_eq_right hNd, mul_zero]

lemma conductor_fiber_sum (hI : TypeIPlan.Induced)
    (y r : ℕ) (hy : 1 ≤ y) (hr : 1 ≤ r) (hry : r ∣ y)
    (ν : ℤ) (hν : Nat.Coprime y ν.natAbs)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = r), H s a ν y χ) = P s a ν r y := by
  obtain ⟨d, rfl⟩ := hry
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hy
    · exact h
  obtain ⟨e, he⟩ := hI.2 r d hr hd
  unfold P
  refine (Finset.sum_subtype _ (p := fun χ : DirichletCharacter ℂ (r * d) => χ.conductor = r) (F := inferInstance)
    (fun χ => by simp) _).trans ?_
  refine Eq.trans ?_ (Finset.sum_subtype _ (p := fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive) (F := inferInstance)
    (fun ψ => by simp) _).symm
  apply Fintype.sum_equiv e
  intro χ
  unfold H
  rw [fiber_value_int r d hr hd e he ν hν χ]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  rw [fiber_value_nat_full r d hr hd e he χ N]
  split_ifs <;> simp

lemma conductor_partition (hI : TypeIPlan.Induced)
    (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q) (T : ℝ)
    (F : DirichletCharacter ℂ y → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => T < (χ.conductor : ℝ)), F χ) =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
          (fun χ => χ.conductor = r), F χ else 0 := by
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ y)), χ.conductor ∈ Icc 1 Q := by
    intro χ _
    obtain ⟨h1, h2, -⟩ := hI.1 y hy χ
    exact Finset.mem_Icc.mpr ⟨h1, le_trans (Nat.le_of_dvd (by omega) h2) hyQ⟩
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : T < (r : ℝ)
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hc : χ.conductor = r := (Finset.mem_filter.mp hχ).2
    simp [hc, h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro χ hχ
    have hc : χ.conductor = r := (Finset.mem_filter.mp hχ).2
    simp [hc, h]

lemma tail_at_level (hI : TypeIPlan.Induced)
    (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ)
    (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q)
    (hν : Nat.Coprime y ν.natAbs) (T : ℝ) :
    (1 / (y.totient : ℂ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
          (fun χ => T < (χ.conductor : ℝ)), H s a ν y χ) =
    (1 / (y.totient : ℂ)) *
      ∑ r ∈ Icc 1 Q,
        if T < (r : ℝ) ∧ r ∣ y then P s a ν r y else 0 := by
  congr 1
  rw [conductor_partition hI y Q hy hyQ T (H s a ν y)]
  apply Finset.sum_congr rfl
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  by_cases h1 : T < (r : ℝ)
  · by_cases h2 : r ∣ y
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, conductor_fiber_sum hI y r hy hr1 h2 ν hν s a]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
      apply Finset.sum_eq_zero
      intro χ hχ
      exfalso; apply h2
      have := (Finset.mem_filter.mp hχ).2
      rw [← this]; exact (hI.1 y hy χ).2.1
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

lemma global_as_level_sum (s : Finset ℕ) (a : ℕ → ℂ)
    (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ) (r : ℕ) :
    B s a Q W ν r =
      ∑ y ∈ Icc 1 Q,
        if r ∣ y then (W y / (y.totient : ℂ)) * P s a ν r y else 0 := by
  unfold B P Vr
  have hR : ∀ y ∈ Icc 1 Q, (if r ∣ y then (W y / (y.totient : ℂ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        (starRingEnd ℂ) (ψ (ν : ZMod r)) *
          ∑ N ∈ s, (if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0) else 0)
      = ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          ∑ N ∈ s, (starRingEnd ℂ) (ψ (ν : ZMod r)) * (a N * ψ (N : ZMod r) *
            (if r ∣ y ∧ Nat.Coprime y N then W y / ((y.totient : ℝ) : ℂ) else 0)) := by
    intro y _
    by_cases h : r ∣ y
    · rw [ite_eq_left h, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ψ _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro N _
      by_cases hc : Nat.Coprime y N
      · rw [ite_eq_left hc, ite_eq_left ⟨h, hc⟩, Complex.ofReal_natCast]; ring
      · rw [ite_eq_right hc, ite_eq_right (fun h' => hc h'.2)]; ring
    · rw [ite_eq_right h]; symm; apply Finset.sum_eq_zero; intro ψ _; apply Finset.sum_eq_zero; intro N _
      rw [ite_eq_right (fun h' => h h'.1)]; ring
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ψ _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_filter]

lemma weighted_tail (hI : TypeIPlan.Induced)
    (X : Data) (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) (T : ℝ)
    (hW : ∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) :
    (∑ j ∈ range Q, W (j + 1) * tail X T ν ξ γ lo hi j) =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) then
        B (Icc lo hi) (Fb X ξ γ) Q W ν r else 0 := by
  have hlev : ∀ j ∈ range Q, W (j + 1) * tail X T ν ξ γ lo hi j =
      ∑ r ∈ Icc 1 Q, if T < (r : ℝ) ∧ r ∣ (j + 1) then
        (W (j + 1) / ((j + 1).totient : ℂ)) * P (Icc lo hi) (Fb X ξ γ) ν r (j + 1) else 0 := by
    intro j hj
    have hjQ : j + 1 ≤ Q := Finset.mem_range.mp hj
    by_cases hw : W (j + 1) = 0
    · rw [hw, zero_mul]; symm; apply Finset.sum_eq_zero; intro r _; simp
    · have hν := hW (j + 1) hw
      have key := tail_at_level hI (Icc lo hi) (Fb X ξ γ) ν (j + 1) Q (by omega) hjQ hν T
      have ht : tail X T ν ξ γ lo hi j = (1 / ((j + 1).totient : ℂ)) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T < (χ.conductor : ℝ)), H (Icc lo hi) (Fb X ξ γ) ν (j + 1) χ := by
        unfold tail H; rw [Complex.ofReal_natCast]
      rw [ht, key, ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      split_ifs <;> simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl hlev, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  by_cases h : T < (r : ℝ)
  · simp only [h, true_and, ite_true]
    rw [global_as_level_sum]
    have hI' : Icc 1 Q = Ico (0 + 1) (Q + 1) := by ext x; simp
    rw [hI', ← Finset.sum_Ico_add', Finset.range_eq_Ico]
  · simp [h]

theorem errorIdentity_from_inputs (hO : TypeIPlan.Orthogonality)
    (hI : TypeIPlan.Induced) : TypeIPlan.ErrorIdentity := by
  intro X Q W ν ξ γ lo hi R0 hR0 hW
  rw [hO X Q W ν ξ γ lo hi hW]
  exact (main_difference X Q W ν ξ γ lo hi R0 hR0).trans
    (weighted_tail hI X Q W ν ξ γ lo hi R0 hW).symm

end
end ErrorId900

-- Holder890

namespace Price890

open Finset

/-- Weighted Holder, with nonnegativity only on the finite summation set. -/
theorem weightedHolder {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ (3 : ℕ) * b i) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, b i) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i => a i * b i ^ (1 / 3 : ℝ))
    (g := fun i => b i ^ (2 / 3 : ℝ)) hpq
    (fun i hi => mul_nonneg (ha i hi) (Real.rpow_nonneg (hb i hi) _))
    (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have hleft : ∀ i ∈ s,
      (a i * b i ^ (1 / 3 : ℝ)) * b i ^ (2 / 3 : ℝ) = a i * b i := by
    intro i hi
    rw [mul_assoc, ← Real.rpow_add_of_nonneg (hb i hi) (by norm_num) (by norm_num)]
    norm_num
  have hfirst : ∀ i ∈ s,
      (a i * b i ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = a i ^ (3 : ℕ) * b i := by
    intro i hi
    rw [Real.mul_rpow (ha i hi) (Real.rpow_nonneg (hb i hi) _),
      ← Real.rpow_mul (hb i hi)]
    norm_num [Real.rpow_natCast]
  have hsecond : ∀ i ∈ s, (b i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = b i := by
    intro i hi
    rw [← Real.rpow_mul (hb i hi)]
    norm_num
  rw [sum_congr rfl hleft, sum_congr rfl hfirst, sum_congr rfl hsecond] at h
  norm_num at h ⊢
  exact h

theorem holderStep : TypeIPlan.HolderStep := by
  intro Q k b hb
  exact weightedHolder (Icc 1 Q) (fun y => (TypeI.tau k y : ℝ)) b
    (fun _ _ => Nat.cast_nonneg _) hb

end Price890

-- InducedDraft888

namespace TypeIPricing888

open DirichletCharacter

noncomputable section

/-- A value formula for an arbitrary lift, without a coprimality assumption on r,d. -/
theorem lift_value (r d : ℕ) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel (Nat.dvd_mul_right r d) ψ (n : ZMod (r * d)) =
      ψ (n : ZMod r) * if Nat.Coprime n d then 1 else 0 := by
  by_cases hnd : Nat.Coprime n d
  · rw [ite_eq_left hnd, mul_one]
    by_cases hnr : Nat.Coprime n r
    · have hny : Nat.Coprime n (r * d) := hnr.mul_right hnd
      simpa only [Int.cast_natCast] using
        changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_mul_right r d)
          (Nat.isCoprime_iff_coprime.mpr hny)
    · have hny : ¬ Nat.Coprime n (r * d) := by
        simp only [Nat.coprime_mul_iff_right, hnr, false_and, not_false_eq_true]
      rw [MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hny),
        MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hnr)]
  · have hny : ¬ Nat.Coprime n (r * d) := by
      simp only [Nat.coprime_mul_iff_right, hnd, and_false, not_false_eq_true]
    rw [ite_eq_right hnd, mul_zero,
      MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hny)]

theorem lift_value_quotient (r y : ℕ) (hr : r ≠ 0) (hry : r ∣ y)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel hry ψ (n : ZMod y) =
      ψ (n : ZMod r) * if Nat.Coprime n (y / r) then 1 else 0 := by
  rcases hry with ⟨d, rfl⟩
  simpa only [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hr)] using lift_value r d ψ n

theorem primitive_value (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y) (n : ℕ) :
    χ (n : ZMod y) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      if Nat.Coprime n (y / χ.conductor) then 1 else 0 := by
  have h := lift_value_quotient χ.conductor y χ.conductor_ne_zero
    χ.conductor_dvd_level χ.primitiveCharacter n
  simpa only [changeLevel_primitiveCharacter] using h

theorem conductor_facts (y : ℕ) (hy : 1 ≤ y) (χ : DirichletCharacter ℂ y) :
    1 ≤ χ.conductor ∧ χ.conductor ∣ y ∧ χ.primitiveCharacter.IsPrimitive ∧
      (∀ n : ℕ, χ (n : ZMod y) =
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          if Nat.Coprime n (y / χ.conductor) then 1 else 0) ∧
      χ.conductor.totient * (y / χ.conductor).totient ≤ y.totient := by
  let : NeZero y := ⟨by omega⟩
  refine ⟨Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero,
    χ.conductor_dvd_level, χ.primitiveCharacter_isPrimitive, primitive_value y χ, ?_⟩
  simpa only [Nat.mul_div_cancel' χ.conductor_dvd_level] using
    Nat.totient_super_multiplicative χ.conductor (y / χ.conductor)

def liftPrimitive (r d : ℕ) (hrd : r * d ≠ 0)
    (ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) :
    {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} := by
  let : NeZero (r * d) := ⟨hrd⟩
  exact ⟨changeLevel (Nat.dvd_mul_right r d) ψ.1, by
    rw [conductor_changeLevel]; exact ψ.2⟩

theorem liftPrimitive_bijective (r d : ℕ) (hrd : r * d ≠ 0) :
    Function.Bijective (liftPrimitive r d hrd) := by
  let : NeZero (r * d) := ⟨hrd⟩
  constructor
  · intro ψ₁ ψ₂ h
    apply Subtype.ext
    exact changeLevel_injective (Nat.dvd_mul_right r d) (congrArg Subtype.val h)
  · intro χ
    have hf : χ.1.FactorsThrough r := by
      simpa only [χ.2] using χ.1.factorsThrough_conductor
    have hp : hf.χ₀.IsPrimitive := by
      have hc := conductor_changeLevel hf.χ₀ hf.dvd
      rw [← hf.eq_changeLevel, χ.2] at hc
      exact hc.symm
    refine ⟨⟨hf.χ₀, hp⟩, ?_⟩
    apply Subtype.ext
    exact hf.eq_changeLevel.symm

def conductorFiberEquiv (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} ≃
      {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive} :=
  (Equiv.ofBijective (liftPrimitive r d (by positivity))
    (liftPrimitive_bijective r d (by positivity))).symm

theorem fiber_value (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r}) (n : ℕ) :
    χ.1 (n : ZMod (r * d)) =
      (conductorFiberEquiv r d hr hd χ).1 (n : ZMod r) *
        if Nat.Coprime n d then 1 else 0 := by
  have heq := (conductorFiberEquiv r d hr hd).symm_apply_apply χ
  have hv := congrArg (fun z : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} =>
    z.1 (n : ZMod (r * d))) heq
  change changeLevel (Nat.dvd_mul_right r d)
    (conductorFiberEquiv r d hr hd χ).1 (n : ZMod (r * d)) = _ at hv
  rw [lift_value] at hv
  exact hv.symm

theorem induced_local : TypeIPlan.Induced := by
  constructor
  · exact conductor_facts
  · intro r d hr hd
    exact ⟨conductorFiberEquiv r d hr hd, fiber_value r d hr hd⟩


end

end TypeIPricing888

-- GLsBasic

/-!
# The analytic large sieve inequality

Lab proof, unit U-5000. AI wrote this file. Known mathematics, a weak constant form of the
large sieve of Linnik, Renyi, Roth, Bombieri, Davenport and Halberstam. No cited input.

For points `α r`, `r ∈ s`, pairwise at distance at least `δ` modulo one, and any complex
`a n` on `M < n ≤ M + N`,

 `∑ r, ‖∑ n, a n e(n α r)‖² ≤ (N + 2/δ) ∑ n, ‖a n‖²`.

The proof is the dual form with a Fejer type majorant: average the interval sum over `L`
shifts of a longer interval, so the kernel is a product of two geometric sums, each at most
`1/(2‖θ‖)`; then sum `1/‖θ‖²` over the spaced points by an injective floor map. The sharp
constant `N - 1 + 1/δ` is not needed for Bombieri-Vinogradov type uses.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

/-- `e x = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (I * ((2 * π * x : ℝ) : ℂ))

/-- Distance from `x` to the nearest integer. -/
noncomputable def dist0 (x : ℝ) : ℝ := |x - round x|

lemma dist0_nonneg (x : ℝ) : 0 ≤ dist0 x := abs_nonneg _

lemma dist0_le_half (x : ℝ) : dist0 x ≤ 1 / 2 := abs_sub_round x

lemma dist0_le_abs_sub_int (x : ℝ) (z : ℤ) : dist0 x ≤ |x - z| := round_le x z

lemma dist0_neg (x : ℝ) : dist0 (-x) = dist0 x := by
  apply le_antisymm
  · have := dist0_le_abs_sub_int (-x) (-round x)
    rw [show (-x - ((-round x : ℤ) : ℝ)) = -(x - round x) by push_cast; ring, abs_neg] at this
    exact this
  · have := dist0_le_abs_sub_int x (-round (-x))
    rw [show (x - ((-round (-x) : ℤ) : ℝ)) = -(-x - round (-x)) by push_cast; ring,
      abs_neg] at this
    exact this

lemma dist0_sub_comm (x y : ℝ) : dist0 (x - y) = dist0 (y - x) := by
  rw [← dist0_neg, neg_sub]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_int (z : ℤ) : e z = 1 := by
  unfold e
  rw [show I * ((2 * π * (z : ℝ) : ℝ) : ℂ) = (z : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

lemma e_sub_round (x : ℝ) : e (x - round x) = e x := by
  rw [sub_eq_add_neg, e_add, show (-(round x : ℝ)) = ((-round x : ℤ) : ℝ) by push_cast; ring,
    e_int, mul_one]

lemma e_nat_mul (k : ℕ) (x : ℝ) : e (k * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `|sin(πt)| ≥ 2|t|` for `|t| ≤ 1/2`. -/
lemma two_abs_le_abs_sin {t : ℝ} (ht : |t| ≤ 1 / 2) : 2 * |t| ≤ |Real.sin (π * t)| := by
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ Real.sin (π * u) := by
    intro u hu0 hu1
    have h1 := Real.mul_le_sin (x := π * u) (by positivity) (by nlinarith [Real.pi_pos])
    have : 2 / π * (π * u) = 2 * u := by field_simp
    linarith
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact (key t h ht).trans (le_abs_self _)
  · rw [abs_of_neg h] at ht ⊢
    have := key (-t) (by linarith) ht
    rw [show π * -t = -(π * t) by ring, Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

lemma four_dist0_le (θ : ℝ) : 4 * dist0 θ ≤ ‖e θ - 1‖ := by
  rw [← e_sub_round]
  set t := θ - round θ with ht
  have hb : |t| ≤ 1 / 2 := abs_sub_round θ
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two]
  have := two_abs_le_abs_sin hb
  rw [show 2 * π * t / 2 = π * t by ring]
  unfold dist0
  rw [← ht]
  linarith

/-- The geometric sum bound `|∑_{k<m} e(kθ)| ≤ 1/(2‖θ‖)`. -/
lemma norm_geom_le (m : ℕ) {θ : ℝ} (h : 0 < dist0 θ) :
    ‖∑ k ∈ range m, e (k * θ)‖ ≤ 1 / (2 * dist0 θ) := by
  have hpos : 0 < ‖e θ - 1‖ := lt_of_lt_of_le (by linarith) (four_dist0_le θ)
  have hne : e θ ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  simp_rw [e_nat_mul]
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖e θ ^ m - 1‖ ≤ 2 := by
    calc ‖e θ ^ m - 1‖ ≤ ‖e θ ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  calc ‖e θ ^ m - 1‖ / ‖e θ - 1‖ ≤ 2 / ‖e θ - 1‖ :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ 2 / (4 * dist0 θ) := div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (four_dist0_le θ)
    _ = 1 / (2 * dist0 θ) := by field_simp; ring

/-- Sum of `1/t²` over a `δ`-separated set of reals that are at least `δ`. -/
lemma sum_inv_sq_sep {ι : Type*} (T : Finset ι) (t : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ i ∈ T, δ ≤ t i)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ |t i - t j|) :
    ∑ i ∈ T, 1 / t i ^ 2 ≤ 2 / δ ^ 2 := by
  set k : ι → ℕ := fun i => ⌊t i / δ⌋₊ with hk
  have hk1 : ∀ i ∈ T, 1 ≤ k i := by
    intro i hi
    exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]; exact hpos i hi)
  have hkle : ∀ i ∈ T, (k i : ℝ) * δ ≤ t i := by
    intro i hi
    have := Nat.floor_le (div_nonneg (hδ.le.trans (hpos i hi)) hδ.le)
    exact (le_div_iff₀ hδ).1 this
  have hinj : Set.InjOn k T := by
    intro i hi j hj hij
    by_contra hne
    have hs := hsep i hi j hj hne
    have hi0 : 0 ≤ t i / δ := div_nonneg (hδ.le.trans (hpos i hi)) hδ.le
    have hj0 : 0 ≤ t j / δ := div_nonneg (hδ.le.trans (hpos j hj)) hδ.le
    have a1 := Nat.floor_le hi0
    have a2 := Nat.lt_floor_add_one (t i / δ)
    have b1 := Nat.floor_le hj0
    have b2 := Nat.lt_floor_add_one (t j / δ)
    have hij' : (⌊t i / δ⌋₊ : ℝ) = ⌊t j / δ⌋₊ := by exact_mod_cast hij
    have : |t i / δ - t j / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
    linarith
  have step1 : ∑ i ∈ T, 1 / t i ^ 2 ≤ ∑ i ∈ T, (1 / δ ^ 2) * (((k i : ℕ) : ℝ) ^ 2)⁻¹ := by
    apply sum_le_sum
    intro i hi
    have hk0 : (0 : ℝ) < k i := by exact_mod_cast hk1 i hi
    rw [← one_div, one_div_mul_one_div, ← mul_pow, mul_comm δ]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (hkle i hi) 2
  have step2 : ∑ i ∈ T, (((k i : ℕ) : ℝ) ^ 2)⁻¹ = ∑ j ∈ T.image k, ((j : ℝ) ^ 2)⁻¹ :=
    (sum_image (f := fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) hinj).symm
  set K := (T.image k).sup id
  have hsub : T.image k ⊆ Ioo 0 (K + 1) := by
    intro j hj
    rw [mem_Ioo]
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    exact ⟨hk1 i hi, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  have step3 : ∑ j ∈ T.image k, ((j : ℝ) ^ 2)⁻¹ ≤ ∑ j ∈ Ioo 0 (K + 1), ((j : ℝ) ^ 2)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have step4 := sum_Ioo_inv_sq_le (α := ℝ) 0 (K + 1)
  rw [← mul_sum, step2] at step1
  calc ∑ i ∈ T, 1 / t i ^ 2 ≤ 1 / δ ^ 2 * ∑ j ∈ T.image k, ((j : ℝ) ^ 2)⁻¹ := step1
    _ ≤ 1 / δ ^ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (2 : ℝ) / ((0 : ℕ) + 1) = 2 := by norm_num
        linarith
    _ = 2 / δ ^ 2 := by ring

/-- Points pairwise at distance at least `δ` modulo one. -/
def Spaced {ι : Type*} (s : Finset ι) (α : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ dist0 (α r - α r')

/-- For `δ`-spaced points, `∑_{r' ≠ r} 1/‖α r - α r'‖² ≤ 4/δ²`. -/
lemma sum_off_diag {ι : Type*} [DecidableEq ι] {s : Finset ι} {α : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hs : Spaced s α δ) {r : ι} (hr : r ∈ s) :
    ∑ r' ∈ s.erase r, 1 / dist0 (α r - α r') ^ 2 ≤ 4 / δ ^ 2 := by
  set t : ι → ℝ := fun r' => α r' - α r - round (α r' - α r) with ht
  have hdt : ∀ r', dist0 (α r - α r') = |t r'| := by
    intro r'; rw [dist0_sub_comm]; rfl
  have hge : ∀ r' ∈ s.erase r, δ ≤ |t r'| := by
    intro r' hr'
    rw [← hdt]
    exact hs r hr r' (mem_of_mem_erase hr') (ne_of_mem_erase hr').symm
  have hsep : ∀ r1 ∈ s.erase r, ∀ r2 ∈ s.erase r, r1 ≠ r2 → δ ≤ |t r1 - t r2| := by
    intro r1 h1 r2 h2 hne
    have := hs r1 (mem_of_mem_erase h1) r2 (mem_of_mem_erase h2) hne
    refine this.trans ?_
    have h := dist0_le_abs_sub_int (α r1 - α r2)
      (round (α r1 - α r) - round (α r2 - α r))
    convert h using 2
    simp only [ht]
    push_cast
    ring
  rw [← sum_filter_add_sum_filter_not (s.erase r) (fun r' => 0 < t r')]
  have hP : ∑ r' ∈ (s.erase r).filter (fun r' => 0 < t r'), 1 / dist0 (α r - α r') ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((s.erase r).filter (fun r' => 0 < t r')) t hδ
      (by
        intro i hi
        rw [mem_filter] at hi
        have := hge i hi.1
        rwa [abs_of_pos hi.2] at this)
      (by
        intro i hi j hj hne
        exact hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hne)
    refine le_of_eq_of_le (sum_congr rfl ?_) this
    intro i hi
    rw [hdt, sq_abs]
  have hN : ∑ r' ∈ (s.erase r).filter (fun r' => ¬ 0 < t r'), 1 / dist0 (α r - α r') ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((s.erase r).filter (fun r' => ¬ 0 < t r')) (fun r' => -t r') hδ
      (by
        intro i hi
        rw [mem_filter] at hi
        have h1 := hge i hi.1
        have h2 : t i ≤ 0 := not_lt.1 hi.2
        rw [abs_of_nonpos h2] at h1
        exact h1)
      (by
        intro i hi j hj hne
        have := hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hne
        rwa [show -t i - -t j = -(t i - t j) by ring, abs_neg])
    refine le_of_eq_of_le (sum_congr rfl ?_) this
    intro i hi
    rw [hdt, sq_abs, neg_sq]
  calc _ ≤ 2 / δ ^ 2 + 2 / δ ^ 2 := add_le_add hP hN
    _ = 4 / δ ^ 2 := by ring

end LeanLab.PNTPort.LargeSieve

-- GLsDual

/-!
# The large sieve inequality, dual form and main form

Lab proof, unit U-5000. AI wrote this file. Known mathematics, no cited input.

* `dual_large_sieve`: `∑_{M<n≤M+N} ‖∑_r b_r e(n α_r)‖² ≤ (N + 2/δ) ∑_r ‖b_r‖²`.
* `large_sieve`: `∑_r ‖∑_{M<n≤M+N} a_n e(n α_r)‖² ≤ (N + 2/δ) ∑_n ‖a_n‖²`.

Both for points `α_r` that are `δ`-spaced modulo one, `Spaced s α δ`, with `δ > 0`.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

variable {ι : Type*} [DecidableEq ι]

/-- The dual sum `B(n) = ∑_r b_r e(n α_r)`. -/
noncomputable def dualSum (s : Finset ι) (α : ι → ℝ) (b : ι → ℂ) (n : ℤ) : ℂ :=
  ∑ r ∈ s, b r * e (n * α r)

omit [DecidableEq ι] in
lemma normSq_dualSum (s : Finset ι) (α : ι → ℝ) (b : ι → ℂ) (n : ℤ) :
    ((‖dualSum s α b n‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') * e (n * (α r - α r')) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold dualSum
  rw [map_sum, sum_mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro r' _
  rw [map_mul, ← e_neg, show (n : ℝ) * (α r - α r') = n * α r + -(n * α r') by ring, e_add]
  ring

/-- The geometric sum `G m θ = ∑_{k<m} e(kθ)`. -/
noncomputable def G (m : ℕ) (θ : ℝ) : ℂ := ∑ k ∈ range m, e (k * θ)

lemma G_zero (m : ℕ) : G m 0 = m := by simp [G, e_zero]

lemma shifted_kernel (c : ℤ) (L P : ℕ) (θ : ℝ) :
    ∑ u ∈ range L, ∑ v ∈ range P, e (((c + u + v : ℤ) : ℝ) * θ) =
      e (c * θ) * (G L θ * G P θ) := by
  rw [G, G, sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  push_cast
  rw [add_mul, add_mul, e_add, e_add]
  ring

lemma norm_shifted_kernel_le (c : ℤ) (L P : ℕ) {θ : ℝ} (hθ : 0 < dist0 θ) :
    ‖∑ u ∈ range L, ∑ v ∈ range P, e (((c + u + v : ℤ) : ℝ) * θ)‖ ≤
      1 / (4 * dist0 θ ^ 2) := by
  rw [shifted_kernel, norm_mul, norm_e, one_mul, norm_mul]
  calc ‖G L θ‖ * ‖G P θ‖ ≤ (1 / (2 * dist0 θ)) * (1 / (2 * dist0 θ)) :=
        mul_le_mul (norm_geom_le L hθ) (norm_geom_le P hθ) (norm_nonneg _) (by positivity)
    _ = 1 / (4 * dist0 θ ^ 2) := by field_simp; ring

omit [DecidableEq ι] in
/-- `∑∑ x_r x_r' K r r' ≤ ∑ x_r² ∑ K r r'` for a symmetric nonnegative kernel. -/
lemma sum_sum_mul_le (s : Finset ι) (x : ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ r r', 0 ≤ K r r') (hsym : ∀ r r', K r r' = K r' r) :
    ∑ r ∈ s, ∑ r' ∈ s, x r * x r' * K r r' ≤ ∑ r ∈ s, x r ^ 2 * ∑ r' ∈ s, K r r' := by
  have h1 : ∑ r ∈ s, ∑ r' ∈ s, x r * x r' * K r r' ≤
      ∑ r ∈ s, ∑ r' ∈ s, ((1 / 2) * (x r ^ 2 * K r r') + (1 / 2) * (x r' ^ 2 * K r r')) := by
    apply sum_le_sum; intro r _; apply sum_le_sum; intro r' _
    have := hK r r'
    nlinarith [sq_nonneg (x r - x r'), mul_nonneg this (sq_nonneg (x r - x r'))]
  have h2 : ∑ r ∈ s, ∑ r' ∈ s, x r' ^ 2 * K r r' = ∑ r ∈ s, ∑ r' ∈ s, x r ^ 2 * K r r' := by
    rw [sum_comm]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro r' _
    rw [hsym]
  have h3 : ∑ r ∈ s, ∑ r' ∈ s, ((1 / 2) * (x r ^ 2 * K r r') + (1 / 2) * (x r' ^ 2 * K r r'))
      = (1 / 2) * ∑ r ∈ s, ∑ r' ∈ s, x r ^ 2 * K r r' +
        (1 / 2) * ∑ r ∈ s, ∑ r' ∈ s, x r' ^ 2 * K r r' := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro r _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
  rw [h3, h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul]
  apply sum_congr rfl; intro r _
  rw [mul_sum]

/-- The averaged shifted sum, bounded by the kernel computation. -/
lemma shifted_bound {s : Finset ι} {α : ι → ℝ} {δ : ℝ} (hδ : 0 < δ) (hs : Spaced s α δ)
    (b : ι → ℂ) (c : ℤ) (L P : ℕ) :
    ∑ u ∈ range L, ∑ v ∈ range P, ‖dualSum s α b (c + u + v)‖ ^ 2 ≤
      (L * P + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set Kc : ι → ι → ℂ := fun r r' =>
    ∑ u ∈ range L, ∑ v ∈ range P, e (((c + u + v : ℤ) : ℝ) * (α r - α r')) with hKc
  set X := ∑ u ∈ range L, ∑ v ∈ range P, ‖dualSum s α b (c + u + v)‖ ^ 2 with hXdef
  have hX : (X : ℂ) = ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') * Kc r r' := by
    rw [hXdef]
    simp_rw [Complex.ofReal_sum, normSq_dualSum]
    calc _ = ∑ u ∈ range L, ∑ r ∈ s, ∑ v ∈ range P, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e (((c + u + v : ℤ) : ℝ) * (α r - α r')) :=
          sum_congr rfl (fun u _ => sum_comm)
      _ = ∑ u ∈ range L, ∑ r ∈ s, ∑ r' ∈ s, ∑ v ∈ range P,
          b r * (starRingEnd ℂ) (b r') * e (((c + u + v : ℤ) : ℝ) * (α r - α r')) :=
          sum_congr rfl (fun u _ => sum_congr rfl (fun r _ => sum_comm))
      _ = ∑ r ∈ s, ∑ u ∈ range L, ∑ r' ∈ s, ∑ v ∈ range P,
          b r * (starRingEnd ℂ) (b r') * e (((c + u + v : ℤ) : ℝ) * (α r - α r')) := sum_comm
      _ = ∑ r ∈ s, ∑ r' ∈ s, ∑ u ∈ range L, ∑ v ∈ range P,
          b r * (starRingEnd ℂ) (b r') * e (((c + u + v : ℤ) : ℝ) * (α r - α r')) :=
          sum_congr rfl (fun r _ => sum_comm)
      _ = _ := by
          apply sum_congr rfl; intro r _; apply sum_congr rfl; intro r' _
          rw [hKc, mul_sum]
          apply sum_congr rfl; intro u _
          rw [mul_sum]
  set Kb : ι → ι → ℝ := fun r r' =>
    if r = r' then (L * P : ℝ) else 1 / (4 * dist0 (α r - α r') ^ 2) with hKb
  have hKb0 : ∀ r r', 0 ≤ Kb r r' := by
    intro r r'; simp only [hKb]; split_ifs <;> positivity
  have hKbsym : ∀ r r', Kb r r' = Kb r' r := by
    intro r r'
    simp only [hKb]
    by_cases h : r = r'
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), dist0_sub_comm]
  have hKle : ∀ r ∈ s, ∀ r' ∈ s, ‖Kc r r'‖ ≤ Kb r r' := by
    intro r hr r' hr'
    by_cases h : r = r'
    · subst h
      simp only [hKc, hKb, ite_eq_left rfl, sub_self, mul_zero, e_zero, sum_const, card_range,
        nsmul_eq_mul, mul_one]
      rw [norm_mul]
      simp
    · simp only [hKb, ite_eq_right h]
      exact norm_shifted_kernel_le c L P (lt_of_lt_of_le hδ (hs r hr r' hr' h))
  have hX0 : 0 ≤ X := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have step1 : X ≤ ∑ r ∈ s, ∑ r' ∈ s, ‖b r‖ * ‖b r'‖ * Kb r r' := by
    have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
    rw [this, hX]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun r hr => (norm_sum_le _ _).trans
      (sum_le_sum (fun r' hr' => ?_))))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hKle r hr r' hr') (by positivity)
  have step2 := sum_sum_mul_le s (fun r => ‖b r‖) Kb hKb0 hKbsym
  have step3 : ∀ r ∈ s, ∑ r' ∈ s, Kb r r' ≤ L * P + 1 / δ ^ 2 := by
    intro r hr
    rw [← add_sum_erase s _ hr]
    simp only [hKb, ite_eq_left rfl]
    refine add_le_add le_rfl ?_
    have hoff := sum_off_diag hδ hs hr
    calc ∑ x ∈ s.erase r, (if r = x then (L * P : ℝ) else 1 / (4 * dist0 (α r - α x) ^ 2))
        = ∑ x ∈ s.erase r, (1 / 4) * (1 / dist0 (α r - α x) ^ 2) := by
          apply sum_congr rfl; intro x hx
          rw [ite_eq_right (ne_of_mem_erase hx).symm]
          field_simp
      _ = (1 / 4) * ∑ x ∈ s.erase r, 1 / dist0 (α r - α x) ^ 2 := by rw [mul_sum]
      _ ≤ (1 / 4) * (4 / δ ^ 2) := by linarith
      _ = 1 / δ ^ 2 := by ring
  calc X ≤ _ := step1
    _ ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * ∑ r' ∈ s, Kb r r' := step2
    _ ≤ ∑ r ∈ s, ‖b r‖ ^ 2 * (L * P + 1 / δ ^ 2) :=
        sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (step3 r hr) (by positivity))
    _ = (L * P + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by rw [← sum_mul, mul_comm]

/-- **Dual large sieve.** -/
theorem dual_large_sieve {s : Finset ι} {α : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : Spaced s α δ) (b : ι → ℂ) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + N), ‖dualSum s α b n‖ ^ 2 ≤ (N + 2 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set L : ℕ := ⌈1 / δ⌉₊ with hLdef
  have hinv : 0 < 1 / δ := by positivity
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (by
    rw [hLdef]; exact (Nat.ceil_pos.2 hinv).ne')
  have hLge : 1 / δ ≤ L := Nat.le_ceil _
  have hLlt : (L : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one hinv.le
  set P : ℕ := N + L - 1 with hPdef
  set c : ℤ := M + 2 - L with hcdef
  set f : ℤ → ℝ := fun n => ‖dualSum s α b n‖ ^ 2 with hf
  set A := ∑ n ∈ Ioc M (M + N), f n with hA
  have hu : ∀ u ∈ range L, A ≤ ∑ v ∈ range P, f (c + u + v) := by
    intro u hu
    rw [mem_range] at hu
    have hsub : Ioc M (M + N) ⊆ (range P).image (fun v : ℕ => c + u + v) := by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_image]
      refine ⟨(n - c - u).toNat, ?_, ?_⟩
      · rw [mem_range]; omega
      · omega
    have hinj : Set.InjOn (fun v : ℕ => c + u + v) (range P) := by
      intro v _ w _ h
      simp only at h
      omega
    calc A ≤ ∑ n ∈ (range P).image (fun v : ℕ => c + u + v), f n :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ v ∈ range P, f (c + u + v) := sum_image hinj
  have hsum : (L : ℝ) * A ≤ (L * P + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    calc (L : ℝ) * A = ∑ u ∈ range L, A := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ u ∈ range L, ∑ v ∈ range P, f (c + u + v) := sum_le_sum hu
      _ ≤ _ := shifted_bound hδ hs b c L P
  have hB0 : 0 ≤ ∑ r ∈ s, ‖b r‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hPcast : (P : ℝ) = N + L - 1 := by
    rw [hPdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hconst : (L * P + 1 / δ ^ 2) ≤ L * (N + 2 / δ) := by
    rw [hPcast]
    have h1 : 1 / δ ^ 2 ≤ L * (1 / δ) := by
      rw [show 1 / δ ^ 2 = (1 / δ) * (1 / δ) by ring]
      exact mul_le_mul_of_nonneg_right hLge hinv.le
    have h2 : (L : ℝ) * (L - 1) ≤ L * (1 / δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hLpos.le
    calc (L : ℝ) * (N + L - 1) + 1 / δ ^ 2 = L * N + L * (L - 1) + 1 / δ ^ 2 := by ring
      _ ≤ L * N + L * (1 / δ) + L * (1 / δ) := by linarith
      _ = L * (N + 2 / δ) := by ring
  have : (L : ℝ) * A ≤ L * ((N + 2 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2) := by
    calc (L : ℝ) * A ≤ _ := hsum
      _ ≤ L * (N + 2 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2 := mul_le_mul_of_nonneg_right hconst hB0
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hLpos

/-- **The large sieve inequality**, constant `N + 2/δ`. -/
theorem large_sieve {s : Finset ι} {α : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : Spaced s α δ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (n * α r)‖ ^ 2 ≤
      (N + 2 / δ) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  set I := Ioc M (M + N)
  set S : ι → ℂ := fun r => ∑ n ∈ I, a n * e (n * α r) with hS
  set b : ι → ℂ := fun r => (starRingEnd ℂ) (S r) with hb
  set X := ∑ r ∈ s, ‖S r‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := sum_nonneg (fun _ _ => by positivity)
  have hX : (X : ℂ) = ∑ n ∈ I, a n * dualSum s α b n := by
    rw [hXdef, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
    unfold dualSum
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [hS, mul_sum]
    apply sum_congr rfl; intro n _
    rw [hb]
    ring
  have h1 : X ≤ ∑ n ∈ I, ‖a n‖ * ‖dualSum s α b n‖ := by
    have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
    rw [this, hX]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp_rw [norm_mul]
  have h2 := sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖dualSum s α b n‖)
  have h3 := dual_large_sieve hδ hs b M N
  have hbX : ∑ r ∈ s, ‖b r‖ ^ 2 = X := by
    rw [hXdef]; apply sum_congr rfl; intro r _; rw [hb, Complex.norm_conj]
  rw [hbX] at h3
  set Aa := ∑ n ∈ I, ‖a n‖ ^ 2
  have hAa : 0 ≤ Aa := sum_nonneg (fun _ _ => by positivity)
  have hΔ : 0 ≤ (N : ℝ) + 2 / δ := by positivity
  have key : X ^ 2 ≤ Aa * ((N + 2 / δ) * X) := by
    calc X ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖dualSum s α b n‖) ^ 2 := pow_le_pow_left₀ hX0 h1 2
      _ ≤ Aa * ∑ n ∈ I, ‖dualSum s α b n‖ ^ 2 := h2
      _ ≤ Aa * ((N + 2 / δ) * X) := mul_le_mul_of_nonneg_left h3 hAa
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h]; positivity
  · have : X * X ≤ X * ((N + 2 / δ) * Aa) := by nlinarith
    exact le_of_mul_le_mul_left this h

end LeanLab.PNTPort.LargeSieve

-- GLsFarey

/-!
# The large sieve at Farey fractions

Lab proof, unit U-5000. AI wrote this file. Known mathematics, no cited input.

The reduced fractions `a/q` with `1 ≤ q ≤ Q`, `0 ≤ a < q`, `gcd(a, q) = 1` are `1/Q²`-spaced
modulo one, so

 `∑_{q ≤ Q} ∑_{a mod q, (a,q)=1} ‖∑_{M<n≤M+N} a_n e(n a/q)‖² ≤ (N + 2Q²) ∑_n ‖a_n‖²`.

This is the form used for Bombieri-Vinogradov; the sharp constant is `N - 1 + Q²`.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

/-- The pairs `(q, a)` with `1 ≤ q ≤ Q`, `a < q`, `gcd(a, q) = 1`. -/
def farey (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range Q)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

/-- The fraction `a/q` of a pair `(q, a)`. -/
noncomputable def fareyPt (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / p.1

lemma mem_farey {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ farey Q ↔ 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold farey
  rw [mem_filter, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3, h4⟩

/-- Distinct reduced fractions with denominators at most `Q` are `1/Q²` apart mod one. -/
lemma farey_spaced (Q : ℕ) : Spaced (farey Q) fareyPt (1 / (Q : ℝ) ^ 2) := by
  rintro ⟨q, a⟩ hp ⟨q', a'⟩ hp' hne
  rw [mem_farey] at hp hp'
  obtain ⟨hq1, hqQ, haq, hcop⟩ := hp
  obtain ⟨hq1', hqQ', haq', hcop'⟩ := hp'
  simp only at hq1 hqQ haq hcop hq1' hqQ' haq' hcop'
  simp only [fareyPt]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqpos' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  set m : ℤ := round ((a : ℝ) / q - a' / q') with hm
  set j : ℤ := (a : ℤ) * q' - a' * q - m * q * q' with hj
  have hx : (a : ℝ) / q - a' / q' - m = j / (q * q') := by
    rw [hj]; push_cast; field_simp
  have hj0 : j ≠ 0 := by
    intro hj0
    rw [hj0, Int.cast_zero, zero_div, sub_eq_zero] at hx
    -- `a/q - a'/q'` is an integer of absolute value below one, hence zero
    have hlt1 : |(a : ℝ) / q - a' / q'| < 1 := by
      have h1 : (a : ℝ) / q < 1 := by
        rw [div_lt_one hqpos]; exact_mod_cast haq
      have h2 : (a' : ℝ) / q' < 1 := by
        rw [div_lt_one hqpos']; exact_mod_cast haq'
      have h3 : 0 ≤ (a : ℝ) / q := by positivity
      have h4 : 0 ≤ (a' : ℝ) / q' := by positivity
      rw [abs_lt]; constructor <;> linarith
    rw [hx] at hlt1
    have hm0 : m = 0 := by
      have : |(m : ℝ)| < 1 := hlt1
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at this
      have := abs_lt.1 this; omega
    rw [hm0, Int.cast_zero, sub_eq_zero, div_eq_div_iff hqpos.ne' hqpos'.ne'] at hx
    have hnat : a * q' = a' * q := by exact_mod_cast hx
    have hd1 : q ∣ q' := by
      have : q ∣ a * q' := ⟨a', by rw [hnat, mul_comm]⟩
      exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left this
    have hd2 : q' ∣ q := by
      have : q' ∣ a' * q := ⟨a, by rw [← hnat, mul_comm]⟩
      exact (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left this
    have hqq : q = q' := Nat.dvd_antisymm hd1 hd2
    subst hqq
    have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) hnat
    exact hne (by rw [haa])
  have hdist : dist0 ((a : ℝ) / q - a' / q') = |(j : ℝ)| / (q * q') := by
    unfold dist0
    rw [← hm, hx, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  rw [hdist]
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hj0
  have hQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / (q * q') := one_div_le_one_div_of_le (by positivity) hQ
    _ ≤ |(j : ℝ)| / (q * q') := div_le_div_of_nonneg_right hj1 (by positivity)

/-- **The large sieve at Farey fractions**, constant `N + 2Q²`. -/
theorem farey_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ p ∈ farey Q, ‖∑ n ∈ Ioc M (M + N), a n * e (n * fareyPt p)‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have := large_sieve hδ (farey_spaced Q) a M N
  rwa [show (2 : ℝ) / (1 / (Q : ℝ) ^ 2) = 2 * (Q : ℝ) ^ 2 by field_simp] at this

end LeanLab.PNTPort.LargeSieve

-- GLsParseval

/-!
# Parseval modulo q and the large sieve over primes

Lab proof, unit U-5000. AI wrote this file. Known mathematics, no cited input.

* `sum_e_mul_div`: `∑_{c<q} e(kc/q)` is `q` if `q ∣ k` and `0` otherwise.
* `parseval_mod`: `∑_{c<q} ‖S(c/q)‖² = q ∑_{b<q} ‖Z(q,b)‖²`, where `Z(q,b)` sums `a_n` over
 `n ≡ b mod q`.
* `prime_large_sieve`: `∑_{p≤Q prime} (p ∑_b ‖Z(p,b)‖² - ‖Z‖²) ≤ (N + 2Q²) ∑ ‖a_n‖²`, the
 prime modulus form of the arithmetic large sieve, Renyi and Gallagher.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

lemma dist0_eq_zero_iff {x : ℝ} : dist0 x = 0 ↔ x = round x := by
  unfold dist0; rw [abs_eq_zero, sub_eq_zero]

lemma int_dvd_of_e_eq_one {k : ℤ} {q : ℕ} (hq : 0 < q) (h : e (k / q) = 1) :
    (q : ℤ) ∣ k := by
  have h4 := four_dist0_le ((k : ℝ) / q)
  rw [h, sub_self, norm_zero] at h4
  have h0 : dist0 ((k : ℝ) / q) = 0 := le_antisymm (by linarith) (dist0_nonneg _)
  rw [dist0_eq_zero_iff] at h0
  refine ⟨round ((k : ℝ) / q), ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have : (k : ℝ) = q * round ((k : ℝ) / q) := by
    rw [← h0]; field_simp
  exact_mod_cast this

/-- Orthogonality of additive characters modulo `q`. -/
lemma sum_e_mul_div (k : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ range q, e (k * c / q) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have : ∀ c ∈ range q, e (((q : ℤ) * t : ℤ) * c / q) = 1 := by
      intro c _
      rw [show (((q : ℤ) * t : ℤ) : ℝ) * c / q = ((t * c : ℤ) : ℝ) by
        push_cast; field_simp]
      exact e_int _
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : e (k / q) ≠ 1 := fun h => hdvd (int_dvd_of_e_eq_one hq h)
    have hpow : ∀ c ∈ range q, e (k * c / q) = e (k / q) ^ c := by
      intro c _
      rw [← e_nat_mul]; congr 1; ring
    rw [sum_congr rfl hpow, geom_sum_eq hne, ← e_nat_mul,
      show (q : ℝ) * (k / q) = ((k : ℤ) : ℝ) by field_simp, e_int, sub_self, zero_div]

/-- `‖∑ n, f n‖²` expanded as a double sum. -/
lemma ofReal_normSq_sum {α : Type*} (I : Finset α) (f : α → ℂ) :
    ((‖∑ n ∈ I, f n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, ∑ m ∈ I, f n * (starRingEnd ℂ) (f m) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]

/-- Residue sum `Z(q, b) = ∑_{n ∈ I, n ≡ b mod q} a n`. -/
noncomputable def resSum (I : Finset ℤ) (a : ℤ → ℂ) (q : ℕ) (b : ℕ) : ℂ :=
  ∑ n ∈ I.filter (fun n => n % (q : ℤ) = b), a n

lemma sum_res_indicator {q : ℕ} (hq : 0 < q) (n m : ℤ) (F : ℂ) :
    ∑ b ∈ range q, (if n % (q : ℤ) = b ∧ m % (q : ℤ) = b then F else 0) =
      if n % (q : ℤ) = m % (q : ℤ) then F else 0 := by
  have hn0 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
  have hnq : n % (q : ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
  have : ∀ b ∈ range q, (if n % (q : ℤ) = b ∧ m % (q : ℤ) = b then F else 0) =
      if b = (n % (q : ℤ)).toNat then (if n % (q : ℤ) = m % (q : ℤ) then F else 0) else 0 := by
    intro b _
    by_cases hb : b = (n % (q : ℤ)).toNat
    · have hb' : n % (q : ℤ) = b := by rw [hb]; omega
      rw [ite_eq_left hb]
      by_cases hm : n % (q : ℤ) = m % (q : ℤ)
      · rw [ite_eq_left ⟨hb', hm ▸ hb'⟩, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right]; rintro ⟨h1, h2⟩; exact hm (h1.trans h2.symm)
    · rw [ite_eq_right hb, ite_eq_right]
      rintro ⟨h1, _⟩; apply hb; omega
  rw [sum_congr rfl this, sum_ite_eq']
  rw [ite_eq_left (by rw [mem_range]; omega)]

/-- **Parseval modulo `q`.** -/
theorem parseval_mod (I : Finset ℤ) (a : ℤ → ℂ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ range q, ‖∑ n ∈ I, a n * e (n * c / q)‖ ^ 2 =
      q * ∑ b ∈ range q, ‖resSum I a q b‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_sum]
  simp_rw [← Complex.ofReal_pow, ofReal_normSq_sum]
  -- left side
  have hL : ∑ c ∈ range q, ∑ n ∈ I, ∑ m ∈ I,
      a n * e (n * c / q) * (starRingEnd ℂ) (a m * e (m * c / q)) =
      ∑ n ∈ I, ∑ m ∈ I, a n * (starRingEnd ℂ) (a m) *
        (if (q : ℤ) ∣ (n - m) then (q : ℂ) else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro n _
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    rw [← sum_e_mul_div (n - m) hq, mul_sum]
    apply sum_congr rfl; intro c _
    rw [map_mul, ← e_neg, show ((n - m : ℤ) : ℝ) * c / q = n * c / q + -(m * c / q) by
      push_cast; ring, e_add]
    ring
  rw [hL]
  -- right side
  unfold resSum
  simp_rw [ofReal_normSq_sum]
  have hR : ∀ b ∈ range q, ∑ n ∈ I.filter (fun n => n % (q : ℤ) = b),
      ∑ m ∈ I.filter (fun n => n % (q : ℤ) = b), a n * (starRingEnd ℂ) (a m) =
      ∑ n ∈ I, ∑ m ∈ I, (if n % (q : ℤ) = b ∧ m % (q : ℤ) = b then
        a n * (starRingEnd ℂ) (a m) else 0) := by
    intro b _
    rw [sum_filter]
    apply sum_congr rfl; intro n _
    rw [sum_filter]
    split_ifs with hn
    · apply sum_congr rfl; intro m _
      by_cases hm : m % (q : ℤ) = b
      · rw [ite_eq_left hm, ite_eq_left ⟨hn, hm⟩]
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.2)]
    · symm; apply sum_eq_zero; intro m _; rw [ite_eq_right (fun h => hn h.1)]
  rw [sum_congr rfl hR, mul_sum]
  symm
  calc ∑ b ∈ range q, (q : ℂ) * ∑ n ∈ I, ∑ m ∈ I,
        (if n % (q : ℤ) = b ∧ m % (q : ℤ) = b then a n * (starRingEnd ℂ) (a m) else 0)
      = ∑ n ∈ I, ∑ m ∈ I, (q : ℂ) * ∑ b ∈ range q,
        (if n % (q : ℤ) = b ∧ m % (q : ℤ) = b then a n * (starRingEnd ℂ) (a m) else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro n _
        rw [sum_comm]
    _ = _ := by
        apply sum_congr rfl; intro n _
        apply sum_congr rfl; intro m _
        rw [sum_res_indicator hq]
        have hiff : (q : ℤ) ∣ (n - m) ↔ n % (q : ℤ) = m % (q : ℤ) := by
          rw [← Int.ModEq, Int.modEq_iff_dvd]
          constructor
          · intro h; rw [show m - n = -(n - m) by ring]; exact (Int.dvd_neg).2 h
          · intro h; rw [show n - m = -(m - n) by ring]; exact (Int.dvd_neg).2 h
        by_cases h : n % (q : ℤ) = m % (q : ℤ)
        · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; ring
        · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]; ring

end LeanLab.PNTPort.LargeSieve

-- GLsPrimeSieve

/-!
# The arithmetic large sieve over prime moduli

Lab proof, unit U-5000. AI wrote this file. Known mathematics, Renyi and Gallagher's prime
modulus form, no cited input.

* `prime_large_sieve`: `∑_{p ≤ Q prime} (p ∑_{b<p} ‖Z(p,b)‖² - ‖Z‖²) ≤ (N + 2Q²) ∑ ‖a_n‖²`.
* `sifted_card_bound`: if a finite set `A ⊆ (M, M+N]` meets at most `p - ω p` residue
 classes modulo each prime `p ≤ Q`, with `ω p < p`, then
 `|A| ∑_{p ≤ Q prime} ω p / (p - ω p) ≤ N + 2Q²`.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

/-- The primes up to `Q`. -/
def primesUpTo (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter Nat.Prime

lemma parseval_sub_zero (I : Finset ℤ) (a : ℤ → ℂ) {q : ℕ} (hq : 0 < q) :
    q * ∑ b ∈ range q, ‖resSum I a q b‖ ^ 2 - ‖∑ n ∈ I, a n‖ ^ 2 =
      ∑ c ∈ Ico 1 q, ‖∑ n ∈ I, a n * e (n * fareyPt (q, c))‖ ^ 2 := by
  rw [← parseval_mod I a hq, range_eq_Ico, sum_eq_sum_Ico_succ_bot hq]
  simp only [Nat.cast_zero, mul_zero, zero_div, e_zero, mul_one, add_sub_cancel_left, fareyPt]
  apply sum_congr rfl; intro c _
  simp_rw [mul_div_assoc]

/-- **The prime modulus large sieve.** -/
theorem prime_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ p ∈ primesUpTo Q, ((p : ℝ) * ∑ b ∈ range p, ‖resSum (Ioc M (M + N)) a p b‖ ^ 2 -
        ‖∑ n ∈ Ioc M (M + N), a n‖ ^ 2) ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  set I := Ioc M (M + N)
  set f : ℕ × ℕ → ℝ := fun x => ‖∑ n ∈ I, a n * e (n * fareyPt x)‖ ^ 2 with hf
  have hprime : ∀ p ∈ primesUpTo Q, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h1 : ∑ p ∈ primesUpTo Q, ((p : ℝ) * ∑ b ∈ range p, ‖resSum I a p b‖ ^ 2 -
      ‖∑ n ∈ I, a n‖ ^ 2) = ∑ p ∈ primesUpTo Q, ∑ c ∈ Ico 1 p, f (p, c) :=
    sum_congr rfl (fun p hp => parseval_sub_zero I a (hprime p hp).pos)
  set T : Finset (ℕ × ℕ) := (primesUpTo Q).biUnion
    (fun p => (Ico 1 p).map ⟨fun c => (p, c), fun c c' h => by simpa using h⟩) with hT
  have h2 : ∑ p ∈ primesUpTo Q, ∑ c ∈ Ico 1 p, f (p, c) = ∑ x ∈ T, f x := by
    rw [hT, sum_biUnion]
    · apply sum_congr rfl; intro p _; rw [sum_map]; rfl
    · intro p _ p' _ hne
      refine disjoint_left.2 ?_
      intro x hx hx'
      rw [mem_map] at hx hx'
      obtain ⟨c, _, rfl⟩ := hx
      obtain ⟨c', _, h⟩ := hx'
      exact hne (congrArg Prod.fst h).symm
  have hsub : T ⊆ farey Q := by
    intro x hx
    rw [hT, mem_biUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    rw [mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [mem_Ico] at hc
    have hpQ := (mem_Icc.1 (mem_filter.1 hp).1)
    rw [mem_farey]
    refine ⟨hpQ.1, hpQ.2, hc.2, ?_⟩
    show Nat.Coprime c p
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hprime p hp)]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have h3 : ∑ x ∈ T, f x ≤ ∑ x ∈ farey Q, f x :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [h1, h2]
  exact h3.trans (farey_large_sieve hQ a M N)

/-- **Sifted set bound from the prime modulus large sieve.** -/
theorem sifted_card_bound {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (A : Finset ℤ)
    (hA : A ⊆ Ioc M (M + N)) (ω : ℕ → ℕ) (hω : ∀ p ∈ primesUpTo Q, ω p < p)
    (hres : ∀ p ∈ primesUpTo Q,
      ((range p).filter (fun b : ℕ => ∃ n ∈ A, n % (p : ℤ) = (b : ℤ))).card ≤ p - ω p) :
    (A.card : ℝ) * ∑ p ∈ primesUpTo Q, ((ω p : ℝ) / (p - ω p)) ≤ N + 2 * (Q : ℝ) ^ 2 := by
  set I := Ioc M (M + N)
  set a : ℤ → ℂ := fun n => if n ∈ A then 1 else 0 with ha
  have hprime : ∀ p ∈ primesUpTo Q, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hnorm : ∀ n, ‖a n‖ ^ 2 = if n ∈ A then 1 else 0 := by
    intro n; simp only [ha]; split_ifs <;> simp
  have hsumsq : ∑ n ∈ I, ‖a n‖ ^ 2 = A.card := by
    simp_rw [hnorm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
      inter_eq_right.2 hA]
  -- residue sums are counts
  have hres_eq : ∀ (p : ℕ) (b : ℕ),
      resSum I a p b = (((A.filter (fun n => n % (p : ℤ) = b)).card : ℕ) : ℂ) := by
    intro p b
    unfold resSum
    simp only [ha]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
    congr 2
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨hA h2, h1, h2⟩
  have htot : ∑ n ∈ I, a n = (A.card : ℂ) := by
    simp only [ha]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
      inter_eq_right.2 hA]
  set Acard : ℝ := (A.card : ℝ)
  -- Cauchy-Schwarz on each prime
  have hcs : ∀ p ∈ primesUpTo Q, Acard ^ 2 * ((ω p : ℝ) / (p - ω p)) ≤
      (p : ℝ) * ∑ b ∈ range p, ‖resSum I a p b‖ ^ 2 - ‖∑ n ∈ I, a n‖ ^ 2 := by
    intro p hp
    have hpp := (hprime p hp).pos
    have hωp := hω p hp
    set R := (range p).filter (fun b : ℕ => ∃ n ∈ A, n % (p : ℤ) = (b : ℤ)) with hR
    set z : ℕ → ℝ := fun b => ((A.filter (fun n => n % (p : ℤ) = b)).card : ℝ) with hz
    have hnormz : ∀ b, ‖resSum I a p b‖ ^ 2 = z b ^ 2 := by
      intro b; rw [hres_eq, Complex.norm_natCast]
    simp_rw [hnormz]
    rw [htot, Complex.norm_natCast]
    -- `|A| = ∑_{b ∈ R} z b`
    have hAsum : Acard = ∑ b ∈ R, z b := by
      have hfib : A.card = ∑ b ∈ range p, (A.filter (fun n => n % (p : ℤ) = b)).card := by
        rw [card_eq_sum_card_fiberwise (f := fun n => (n % (p : ℤ)).toNat)]
        · apply sum_congr rfl; intro b _
          congr 1; ext n; simp only [mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by
              have h0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hpp.ne')
              omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; simp⟩
        · intro n _
          simp only [coe_range, Set.mem_Iio]
          have h0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hpp.ne')
          have h1 : n % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hpp)
          omega
      have hzero : ∀ b ∈ range p, b ∉ R → z b = 0 := by
        intro b hb hbR
        simp only [hz, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro n hn hnb
        exact hbR (mem_filter.2 ⟨hb, n, hn, hnb⟩)
      rw [show Acard = ((A.card : ℕ) : ℝ) from rfl, hfib, Nat.cast_sum]
      rw [← sum_subset (filter_subset _ _) hzero]
    have hRcard : (R.card : ℝ) ≤ p - ω p := by
      have := hres p hp
      have : ((R.card : ℕ) : ℝ) ≤ ((p - ω p : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hωp.le] at this
    have hpω : (0 : ℝ) < p - ω p := by
      have : (ω p : ℝ) < p := by exact_mod_cast hωp
      linarith
    have hcs1 : Acard ^ 2 ≤ (p - ω p) * ∑ b ∈ range p, z b ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := R) (f := z)
      rw [← hAsum] at this
      calc Acard ^ 2 ≤ R.card * ∑ b ∈ R, z b ^ 2 := this
        _ ≤ (p - ω p) * ∑ b ∈ R, z b ^ 2 :=
            mul_le_mul_of_nonneg_right hRcard (sum_nonneg (fun _ _ => by positivity))
        _ ≤ (p - ω p) * ∑ b ∈ range p, z b ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => by positivity)) hpω.le
    have hgoal : Acard ^ 2 * ((ω p : ℝ) / (p - ω p)) =
        Acard ^ 2 * (p / (p - ω p)) - Acard ^ 2 := by
      field_simp; ring
    rw [hgoal]
    have : Acard ^ 2 * (p / (p - ω p)) ≤ p * ∑ b ∈ range p, z b ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hpω]
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith
    linarith
  have hmain := prime_large_sieve hQ a M N
  rw [hsumsq] at hmain
  have hsum : Acard ^ 2 * ∑ p ∈ primesUpTo Q, ((ω p : ℝ) / (p - ω p)) ≤
      (N + 2 * (Q : ℝ) ^ 2) * Acard := by
    rw [mul_sum]
    exact (sum_le_sum hcs).trans hmain
  have hA0 : 0 ≤ Acard := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hA0 with h | h
  · rw [← h, zero_mul]; positivity
  · have : Acard * (Acard * ∑ p ∈ primesUpTo Q, ((ω p : ℝ) / (p - ω p))) ≤
        Acard * (N + 2 * (Q : ℝ) ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this h

end LeanLab.PNTPort.LargeSieve

-- GLsMultiplicative

/-!
# The multiplicative large sieve

Lab proof, unit U-5000. AI wrote this file. Known mathematics, the Bombieri and Davenport
form, no cited input. Uses Mathlib's Gauss sums for primitive Dirichlet characters.

* `normSq_gaussSum_of_isPrimitive`: `‖τ(χ)‖² = q` for a primitive character mod `q`.
* `sum_chars_normSq`: `∑_χ ‖∑_x χ(x) S(x)‖² = φ(q) ∑_{x unit} ‖S(x)‖²`.
* `multiplicative_large_sieve`:
 `∑_{q ≤ Q} q/φ(q) ∑_{χ primitive mod q} ‖∑_{M<n≤M+N} a_n χ(n)‖² ≤ (N + 2Q²) ∑ ‖a_n‖²`.
-/




namespace LeanLab.PNTPort.LargeSieve

open Complex Finset Real

noncomputable instance (q : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive) := Classical.decPred _

section ZModSums

variable {q : ℕ} [NeZero q]

lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ x : ZMod q, f x = ∑ c ∈ range q, f (c : ZMod q) := by
  refine sum_nbij' (fun x => x.val) (fun c => (c : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x _; rw [mem_range]; exact ZMod.val_lt x
  · intro c _; exact mem_coe.2 (mem_univ _)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; rw [mem_range] at hc; exact ZMod.val_natCast_of_lt hc
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma stdAddChar_mul_natCast (n : ℤ) (c : ℕ) :
    ZMod.stdAddChar ((n : ZMod q) * (c : ZMod q)) = e (n * (c / q)) := by
  rw [show (n : ZMod q) * (c : ZMod q) = ((n * c : ℤ) : ZMod q) by push_cast; ring,
    ZMod.stdAddChar_coe]
  unfold e
  congr 1
  push_cast
  ring

lemma norm_stdAddChar (z : ZMod q) : ‖ZMod.stdAddChar z‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_stdAddChar (z : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar z)]

/-- `‖χ x‖² = 1` on units and `0` off them. -/
lemma normSq_char (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ^ 2 = if IsUnit x then 1 else 0 := by
  split_ifs with hx
  · rw [show x = (hx.unit : ZMod q) from hx.unit_spec.symm, DirichletCharacter.unit_norm_eq_one]
    norm_num
  · rw [MulChar.map_nonunit _ hx, norm_zero]; norm_num

lemma sum_isUnit_eq_totient :
    ∑ x : ZMod q, (if IsUnit x then (1 : ℝ) else 0) = q.totient := by
  rw [sum_zmod_eq_sum_range, Nat.totient, ← sum_boole]
  apply sum_congr rfl
  intro c _
  by_cases h : Nat.Coprime c q
  · rw [ite_eq_left ((ZMod.isUnit_iff_coprime c q).2 h), ite_eq_left (Nat.coprime_comm.1 h)]
  · rw [ite_eq_right (fun h' => h ((ZMod.isUnit_iff_coprime c q).1 h')),
      ite_eq_right (fun h' => h (Nat.coprime_comm.1 h'))]

lemma sum_normSq_char (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, ‖χ x‖ ^ 2 = q.totient := by
  simp_rw [normSq_char]
  exact sum_isUnit_eq_totient

omit [NeZero q] in
lemma conj_char_of_isUnit (χ : DirichletCharacter ℂ q) {y : ZMod q} (hy : IsUnit y) :
    (starRingEnd ℂ) (χ y) = χ y⁻¹ := by
  have h1 : ‖χ y‖ = 1 := by
    rw [show y = (hy.unit : ZMod q) from hy.unit_spec.symm, DirichletCharacter.unit_norm_eq_one]
  rw [← Complex.inv_eq_conj h1]
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]

lemma conj_char_eq_inv (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (starRingEnd ℂ) (χ n) = χ⁻¹ n := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hn : IsUnit n
  · have h1 : ‖χ n‖ = 1 := by
      rw [show n = (hn.unit : ZMod q) from hn.unit_spec.symm,
        DirichletCharacter.unit_norm_eq_one]
    exact (Complex.inv_eq_conj h1).symm
  · rw [MulChar.map_nonunit _ hn, inv_zero, map_zero]

end ZModSums

section Gauss

variable {q : ℕ} [NeZero q]

/-- `‖τ(χ)‖² = q` for a primitive Dirichlet character. -/
theorem normSq_gaussSum_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  -- first count
  have h1 : ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = ‖τ‖ ^ 2 * q.totient := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow]
    rw [← sum_mul, sum_normSq_char χ⁻¹, mul_comm]
  -- second count
  have h2 : ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = q * q.totient := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.ofReal_pow]
    unfold gaussSum
    simp_rw [ofReal_normSq_sum, AddChar.mulShift_apply]
    have hc : ∀ z, (starRingEnd ℂ) (ψ z) = ψ (-z) := fun z => conj_stdAddChar z
    have hexp : ∀ a x y : ZMod q, χ x * ψ (a * x) * (starRingEnd ℂ) (χ y * ψ (a * y)) =
        χ x * (starRingEnd ℂ) (χ y) * ψ (a * (x - y)) := by
      intro a x y
      rw [(starRingEnd ℂ).map_mul, hc, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [hexp]
    rw [sum_comm]
    refine (sum_congr rfl (fun x _ => sum_comm)).trans ?_
    have hsum : ∀ x y : ZMod q, ∑ a : ZMod q, χ x * (starRingEnd ℂ) (χ y) * ψ (a * (x - y)) =
        if x = y then (q : ℂ) * (χ x * (starRingEnd ℂ) (χ x)) else 0 := by
      intro x y
      rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      by_cases hxy : x = y
      · rw [ite_eq_left (sub_eq_zero.2 hxy), ite_eq_left hxy, hxy]; ring
      · rw [ite_eq_right (fun h => hxy (sub_eq_zero.1 h)), ite_eq_right hxy, Nat.cast_zero, mul_zero]
    simp_rw [hsum, sum_ite_eq, mem_univ, ite_true]
    rw [← mul_sum]
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, sum_normSq_char]
    norm_cast
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have := h1.symm.trans h2
  exact mul_right_cancel₀ hφ.ne' this

/-- Orthogonality over all characters mod `q`. -/
theorem sum_chars_normSq (S : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * S x‖ ^ 2 =
      q.totient * ∑ x : ZMod q, (if IsUnit x then ‖S x‖ ^ 2 else 0) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, ofReal_normSq_sum]
  have horth : ∀ x y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
      χ x * S x * (starRingEnd ℂ) (χ y * S y) =
      if x = y then (if IsUnit x then (q.totient : ℂ) * (S x * (starRingEnd ℂ) (S x)) else 0)
        else 0 := by
    intro x y
    by_cases hy : IsUnit y
    · have : ∀ χ : DirichletCharacter ℂ q, χ x * S x * (starRingEnd ℂ) (χ y * S y) =
          (χ y⁻¹ * χ x) * (S x * (starRingEnd ℂ) (S y)) := by
        intro χ; rw [map_mul, conj_char_of_isUnit χ hy]; ring
      simp_rw [this]
      rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
      by_cases hxy : y = x
      · subst hxy; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hy]
      · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy h.symm), zero_mul]
    · have : (if x = y then (if IsUnit x then (q.totient : ℂ) * (S x * (starRingEnd ℂ) (S x))
          else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd (h1 ▸ h2) hy
        · rfl
        · rfl
      rw [this]
      apply sum_eq_zero
      intro χ _
      rw [MulChar.map_nonunit _ hy, zero_mul, map_zero, mul_zero]
  rw [sum_comm]
  refine (sum_congr rfl (fun x _ => sum_comm)).trans ?_
  simp_rw [horth]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq]
  simp only [mem_univ, ite_true]
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, ite_eq_left hx, Complex.mul_conj', Complex.ofReal_pow]
  · rw [ite_eq_right hx, ite_eq_right hx, Complex.ofReal_zero, mul_zero]

end Gauss

/-- The large sieve for one modulus, over primitive characters. -/
theorem prim_chars_le {q : ℕ} [NeZero q] (I : Finset ℤ) (a : ℤ → ℂ) :
    (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => χ.IsPrimitive), ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤
      ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
        ‖∑ n ∈ I, (starRingEnd ℂ) (a n) * e (n * (c / q))‖ ^ 2 := by
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  set b : ℤ → ℂ := fun n => (starRingEnd ℂ) (a n)
  set S : ZMod q → ℂ := fun x => ∑ n ∈ I, b n * ψ ((n : ZMod q) * x)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  -- each primitive character
  have hprim : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ I, a n * χ n‖ ^ 2 = ‖∑ x : ZMod q, χ x * S x‖ ^ 2 := by
    intro χ hχ
    have hT : ∑ x : ZMod q, χ x * S x =
        (∑ n ∈ I, b n * χ⁻¹ (n : ZMod q)) * gaussSum χ ψ := by
      rw [sum_mul]
      simp_rw [mul_assoc, ← gaussSum_mulShift_of_isPrimitive ψ hχ]
      unfold gaussSum
      simp_rw [AddChar.mulShift_apply, S, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro n _
      apply sum_congr rfl; intro x _
      ring
    have hb : ‖∑ n ∈ I, b n * χ⁻¹ (n : ZMod q)‖ = ‖∑ n ∈ I, a n * χ n‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1
      apply sum_congr rfl; intro n _
      rw [map_mul, ← conj_char_eq_inv, Complex.conj_conj, Complex.conj_conj]
    rw [hT, norm_mul, mul_pow, normSq_gaussSum_of_isPrimitive hχ, hb, mul_comm]
  have h1 : (q : ℝ) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => χ.IsPrimitive), ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤
      q.totient * ∑ x : ZMod q, (if IsUnit x then ‖S x‖ ^ 2 else 0) := by
    rw [mul_sum, ← sum_chars_normSq S]
    rw [sum_congr rfl (fun χ hχ => hprim χ (mem_filter.1 hχ).2)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have h2 : ∑ x : ZMod q, (if IsUnit x then ‖S x‖ ^ 2 else 0) =
      ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
        ‖∑ n ∈ I, b n * e (n * (c / q))‖ ^ 2 := by
    rw [sum_zmod_eq_sum_range, sum_filter]
    apply sum_congr rfl; intro c _
    by_cases h : c.Coprime q
    · rw [ite_eq_left ((ZMod.isUnit_iff_coprime c q).2 h), ite_eq_left h]
      simp only [S, stdAddChar_mul_natCast, ψ]
    · rw [ite_eq_right (fun h' => h ((ZMod.isUnit_iff_coprime c q).1 h')), ite_eq_right h]
  rw [h2] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ, mul_comm _ (q.totient : ℝ)]
  exact h1

/-- **The multiplicative large sieve**, constant `N + 2Q²`. The modulus `k + 1` runs over
`1, …, Q`. -/
theorem multiplicative_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ k ∈ range Q, ((k + 1 : ℕ) : ℝ) / (k + 1).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  set I := Ioc M (M + N)
  set b : ℤ → ℂ := fun n => (starRingEnd ℂ) (a n)
  set f : ℕ × ℕ → ℝ := fun p => ‖∑ n ∈ I, b n * e (n * fareyPt p)‖ ^ 2
  have h1 := sum_le_sum (fun k (_ : k ∈ range Q) => prim_chars_le (q := k + 1) I a)
  refine h1.trans ?_
  -- regroup the Farey sum by denominator
  have h2 : ∑ k ∈ range Q, ∑ c ∈ (range (k + 1)).filter (fun c => Nat.Coprime c (k + 1)),
      ‖∑ n ∈ I, (starRingEnd ℂ) (a n) * e (n * (c / ((k + 1 : ℕ) : ℝ)))‖ ^ 2 =
      ∑ p ∈ farey Q, f p := by
    set T : Finset (ℕ × ℕ) := (range Q).biUnion (fun k =>
      ((range (k + 1)).filter (fun c => Nat.Coprime c (k + 1))).map
        ⟨fun c => (k + 1, c), fun c c' h => by simpa using h⟩) with hT
    have hTeq : T = farey Q := by
      ext ⟨q, c⟩
      rw [hT, mem_biUnion, mem_farey]
      constructor
      · rintro ⟨k, hk, hx⟩
        rw [mem_map] at hx
        obtain ⟨c', hc', h⟩ := hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h : (k + 1, c') = (q, c))
        rw [mem_filter, mem_range] at hc'
        rw [mem_range] at hk
        exact ⟨by omega, by omega, hc'.1, hc'.2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨q - 1, by rw [mem_range]; omega, ?_⟩
        rw [mem_map]
        refine ⟨c, ?_, ?_⟩
        · rw [mem_filter, mem_range, show q - 1 + 1 = q by omega]; exact ⟨h3, h4⟩
        · show (q - 1 + 1, c) = (q, c)
          rw [show q - 1 + 1 = q by omega]
    rw [← hTeq, hT, sum_biUnion]
    · apply sum_congr rfl; intro k _
      rw [sum_map]
      apply sum_congr rfl; intro c _
      rfl
    · intro k _ k' _ hne
      refine disjoint_left.2 ?_
      intro x hx hx'
      rw [mem_map] at hx hx'
      obtain ⟨c, _, rfl⟩ := hx
      obtain ⟨c', _, h⟩ := hx'
      have : k' + 1 = k + 1 := congrArg Prod.fst h
      exact hne (by omega)
  rw [h2]
  have h3 := farey_large_sieve hQ b M N
  have h4 : ∑ n ∈ I, ‖b n‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := by
    apply sum_congr rfl; intro n _; simp only [b, Complex.norm_conj]
  rw [h4] at h3
  exact h3

end LeanLab.PNTPort.LargeSieve

-- LargeSieve890

namespace Price890

theorem largeSieve : TypeIPlan.LargeSieve := by
  exact @LeanLab.PNTPort.LargeSieve.multiplicative_large_sieve

end Price890

-- TypeIPins

/-!
# Pins for TypeI (the paper sec:typeI, lines 511-549; (eq:bilinear), lines 235-238)

Imports the frozen `TypeIDefs` by name. Fresh namespace `TypeIPins`. Statements only; no proofs.

* `GoalPins` : the pins of step 2 of the stage goal, in its order.
* `ReadPins` : pins added to fix readings of the three targets: the ranges `Icc 1 ⌊t⌋₊` (ApBody, TLeft, Vr)
 and `range ⌊t⌋₊` (LsBody, TMain), including `cA x < 1`; the coercion of `ν : ℤ` into `ZMod r` and the
 conjugate in `TMain`; `Fb` on one band of two primes and on two bands of one prime; conductors at the
 levels 2, 3 and 6 (an imprimitive non-principal character); `τ_k(1)`, `τ_3(4)`; two real powers.
* `Pins := GoalPins ∧ ReadPins`.
-/

namespace TypeIPins

open Dirty TypeI Finset

/-- The pins of step 2 of the stage goal, in its order. -/
def GoalPins : Prop :=
  (∀ n : ℕ, 1 ≤ n → TypeI.tau 1 n = 1) ∧
  (∀ n : ℕ, 1 ≤ n → TypeI.tau 2 n = n.divisors.card) ∧
  (∀ k : ℕ, TypeI.tau k 0 = 0) ∧
  (∀ (j : ℕ) (χ : DirichletCharacter ℂ (j + 1)), χ.IsPrimitive ↔ χ.conductor = j + 1) ∧
  (∀ j : ℕ, (1 : DirichletCharacter ℂ (j + 1)).conductor = 1) ∧
  (∀ ψ : DirichletCharacter ℂ 1, ψ = 1 ∧ ψ.IsPrimitive ∧
      (∀ N : ℕ, ψ (N : ZMod 1) = 1) ∧ (∀ ν : ℤ, ψ (ν : ZMod 1) = 1)) ∧
  (∀ (X : Data) (p : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 1 → p.Prime →
      (∀ i : Fin X.K, X.band i = {p}) →
      TypeI.Fb X ξ γ N = if p ∣ N then ξ p * γ (N / p) else 0) ∧
  (∀ (X : Data) (x θ f : ℝ), TypeI.Bands X x θ f → Function.Injective (TypeI.av (X := X))) ∧
  (∀ Q N : ℕ, 1 ≤ Q → TypeI.Vr Q (fun y => if y = 1 then 1 else 0) 1 N = 1)

/-- Pins added to fix readings of the targets. -/
def ReadPins : Prop :=
  (∀ (t : ℝ) (y : ℕ), y ∈ Icc 1 ⌊t⌋₊ ↔ 1 ≤ y ∧ (y : ℝ) ≤ t) ∧
  (∀ t : ℝ, t < 1 → Icc 1 ⌊t⌋₊ = ∅) ∧
  (∀ (t : ℝ) (j : ℕ), j ∈ range ⌊t⌋₊ ↔ (j : ℝ) + 1 ≤ t) ∧
  (∀ (r : ℕ) (ψ : DirichletCharacter ℂ r) (ν : ℤ) (N : ℕ),
      (N : ℤ) ≡ ν [ZMOD (r : ℤ)] → ψ (ν : ZMod r) = ψ (N : ZMod r)) ∧
  ((-1 : ℤ) : ZMod 4) = 3 ∧
  (∀ (j : ℕ) (ψ : DirichletCharacter ℂ (j + 1)) (ν : ℤ), Int.gcd ν (j + 1) = 1 →
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * ψ (ν : ZMod (j + 1)) = 1) ∧
  (∀ (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 1 → p.Prime → q.Prime → p ≠ q →
      (∀ i : Fin X.K, X.band i = {p, q}) →
      TypeI.Fb X ξ γ N =
        (if p ∣ N then ξ p * γ (N / p) else 0) + (if q ∣ N then ξ q * γ (N / q) else 0)) ∧
  (∀ (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ), X.K = 2 → p.Prime → q.Prime →
      (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {p} else {q}) →
      TypeI.Fb X ξ γ N = if p * q ∣ N then ξ (p * q) * γ (N / (p * q)) else 0) ∧
  (∀ χ : DirichletCharacter ℂ 2, χ.conductor = 1) ∧
  (∃ χ : DirichletCharacter ℂ 3, χ ≠ 1) ∧
  (∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → χ.conductor = 3 ∧
      (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 ∧
      ¬ (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).IsPrimitive) ∧
  (∀ k : ℕ, TypeI.tau k 1 = 1) ∧ TypeI.tau 3 4 = 6 ∧
  (∀ (t : ℝ) (k : ℕ), t ^ (k : ℝ) = t ^ k) ∧
  (∀ f : ℝ, 0 < f → f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹)

/-- The pins: the list of the stage goal and the reading pins. -/
def Pins : Prop := GoalPins ∧ ReadPins

end TypeIPins

-- Ls905Basic

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

def J (R : ℝ) : Finset ℕ :=
  (range ⌊2 * R⌋₊).filter (fun j => R < ((j + 1 : ℕ) : ℝ))

def mean (R : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) : ℝ :=
  ∑ j ∈ J R, (1 / ((j + 1).totient : ℝ)) *
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
      (fun ψ => ψ.IsPrimitive), F (j + 1) ψ

def rect (A : Finset ℕ) (H d r : ℕ) (ψ : DirichletCharacter ℂ r)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℂ :=
  ∑ a ∈ A, ∑ h ∈ Icc 1 H,
    (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) *
      (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
      (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0)

def D (R : ℝ) (Y H : ℕ) : ℝ :=
  R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * Y) *
    Real.sqrt (((H : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * H)

lemma mean_mono {R : ℝ} {F G : (r : ℕ) → DirichletCharacter ℂ r → ℝ}
    (h : ∀ r ψ, F r ψ ≤ G r ψ) : mean R F ≤ mean R G := by
  unfold mean
  gcongr with j hj
  exact h _ _

lemma mean_nonneg {R : ℝ} {F : (r : ℕ) → DirichletCharacter ℂ r → ℝ}
    (h : ∀ r ψ, 0 ≤ F r ψ) : 0 ≤ mean R F := by
  unfold mean
  exact sum_nonneg (fun j hj => mul_nonneg (by positivity)
    (sum_nonneg (fun ψ hψ => h _ ψ)))

lemma mean_sum {ι : Type} (s : Finset ι) (R : ℝ)
    (F : ι → (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    mean R (fun r ψ => ∑ t ∈ s, F t r ψ) = ∑ t ∈ s, mean R (F t) := by
  unfold mean
  simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ (_ + 1))).filter _)
    (t := s), mul_sum]
  exact sum_comm

lemma mean_mul (R b : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    mean R (fun r ψ => b * F r ψ) = b * mean R F := by
  unfold mean
  simp_rw [← mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

lemma D_nonneg {R : ℝ} (hR : 0 ≤ R) (Y H : ℕ) : 0 ≤ D R Y H := by
  unfold D
  positivity

end
end Ls905

-- Ls905Reindex

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1000000

def indSum (b : ℕ → ℂ) (lo hi d r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ N ∈ Icc lo hi, b N * ψ (N : ZMod r) * if Nat.Coprime N d then 1 else 0

lemma shift_sum {M : Type} [AddCommMonoid M] (Q : ℕ) (F : ℕ → M) :
    ∑ j ∈ range Q, F (j + 1) = ∑ y ∈ Icc 1 Q, F y := by
  apply sum_bij (fun j _ => j + 1)
  · intro j hj
    simp only [mem_range] at hj
    exact mem_Icc.mpr (by omega)
  · intro j hj k hk he
    omega
  · intro y hy
    have hy' := mem_Icc.mp hy
    refine ⟨y - 1, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

lemma sub_sum {α M : Type} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (F : α → M) :
    (∑ a : {a // p a}, F a) = ∑ a ∈ univ.filter p, F a := by
  exact (Finset.sum_subtype (univ.filter p) (by simp) F).symm

lemma fiber_sum (hI : Induced) (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    [NeZero r] [NeZero (r * d)] (b : ℕ → ℂ) (lo hi : ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (r * d))).filter
       (fun χ => χ.conductor = r), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖) =
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
       (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d r ψ‖ := by
  obtain ⟨e, he⟩ := hI.2 r d hr hd
  calc
    _ = ∑ χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r},
        ‖∑ N ∈ Icc lo hi, b N * χ.1 (N : ZMod (r * d))‖ :=
      (sub_sum (fun χ : DirichletCharacter ℂ (r * d) => χ.conductor = r)
        (fun χ => ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖)).symm
    _ = ∑ χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r},
        ‖indSum b lo hi d r (e χ).1‖ := by
      apply sum_congr rfl
      intro χ hχ
      congr 1
      unfold indSum
      apply sum_congr rfl
      intro N hN
      rw [he χ N]
      ring
    _ = ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        ‖indSum b lo hi d r ψ.1‖ := Equiv.sum_comp e (fun ψ => ‖indSum b lo hi d r ψ.1‖)
    _ = _ := sub_sum (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive)
      (fun ψ => ‖indSum b lo hi d r ψ‖)

lemma divisor_sum_le (r Q : ℕ) (_hr : 1 ≤ r) (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    ∑ y ∈ Icc 1 Q, (if r ∣ y then F (y / r) else 0) ≤ ∑ d ∈ Icc 1 Q, F d := by
  rw [← sum_filter]
  apply sum_le_sum_of_injOn (fun y => y / r)
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hea : r * (a / r) = a := Nat.mul_div_cancel' ha'
    have heb : r * (b / r) = b := Nat.mul_div_cancel' hb'
    change a / r = b / r at he
    rw [← hea, ← heb, he]
  · intro d hd
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    obtain ⟨hy, hry⟩ := mem_filter.mp hy
    have hp : 1 ≤ y / r := by
      have he := Nat.mul_div_cancel' hry
      have := (mem_Icc.mp hy).1
      nlinarith
    exact mem_Icc.mpr ⟨hp, (Nat.div_le_self _ _).trans (mem_Icc.mp hy).2⟩
  · intro y hy
    rfl
  · intro d hd hn
    exact hF d

lemma fiber_weighted (hI : Induced) (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    [NeZero r] [NeZero (r * d)] (b : ℕ → ℂ) (lo hi : ℕ) :
    (1 / ((r * d).totient : ℝ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (r * d))).filter
        (fun χ => χ.conductor = r), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖) ≤
    (1 / (d.totient : ℝ)) * (1 / (r.totient : ℝ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d r ψ‖ := by
  rw [fiber_sum hI r d hr hd]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun ψ hψ => norm_nonneg _))
  have ht : (0 : ℝ) < (r.totient : ℝ) * (d.totient : ℝ) := by
    have htr : 0 < r.totient := Nat.totient_pos.mpr (by omega)
    have htd : 0 < d.totient := Nat.totient_pos.mpr (by omega)
    positivity
  have hphi : (r.totient : ℝ) * (d.totient : ℝ) ≤ ((r * d).totient : ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative r d
  simpa [one_div, mul_inv_rev] using one_div_le_one_div_of_le ht hphi

lemma char_sort (hI : Induced) (y : ℕ) (hy : 1 ≤ y) [NeZero y]
    (R : ℝ) (hR : 1 ≤ R) (b : ℕ → ℂ) (lo hi : ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
        ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖) =
    ∑ j ∈ J R, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ := by
  have hm (χ : DirichletCharacter ℂ y) :
      χ.conductor - 1 ∈ J R ↔ R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R := by
    have hc := (hI.1 y hy χ).1
    have he : χ.conductor - 1 + 1 = χ.conductor := by omega
    have hf := Nat.le_floor_iff (show (0 : ℝ) ≤ 2 * R by linarith) (n := χ.conductor)
    simp only [J, mem_filter, mem_range, he]
    constructor
    · rintro ⟨hj, hRr⟩
      exact ⟨hRr, hf.mp (by omega)⟩
    · rintro ⟨hRr, hj⟩
      exact ⟨by have := hf.mpr hj; omega, hRr⟩
  calc
    _ = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor - 1 ∈ J R), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ := by
      congr 1
      ext χ
      simp only [mem_filter, mem_univ, true_and, hm]
    _ = ∑ j ∈ J R, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor - 1 = j), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ :=
      (sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      ext χ
      have hc := (hI.1 y hy χ).1
      simp only [mem_filter, mem_univ, true_and]
      omega

lemma fiber_y_bound (hI : Induced) (y : ℕ) (hy : 1 ≤ y) [NeZero y]
    (j : ℕ) (b : ℕ → ℂ) (lo hi : ℕ) :
    (1 / (y.totient : ℝ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖) ≤
    if (j + 1) ∣ y then
      (1 / ((y / (j + 1)).totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi (y / (j + 1)) (j + 1) ψ‖ else 0 := by
  by_cases hdv : (j + 1) ∣ y
  · rw [ite_eq_left hdv]
    obtain ⟨d, rfl⟩ := hdv
    have hd : 1 ≤ d := by nlinarith
    simpa only [Nat.mul_div_cancel_left _ (by omega : 0 < j + 1)] using fiber_weighted hI (j + 1) d (by omega) hd b lo hi
  · rw [ite_eq_right hdv]
    have he : (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = j + 1) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro χ hχ hc
      have := (hI.1 y hy χ).2.1
      exact hdv (hc ▸ this)
    simp [he]

lemma mass_induced (hI : Induced) (X : Data) (Q : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) :
    lsMass X Q R ξ γ lo hi ≤
      ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        mean R (fun r ψ => ‖indSum (Fb X ξ γ) lo hi d r ψ‖) := by
  let b := Fb X ξ γ
  have heq : lsMass X Q R ξ γ lo hi =
      ∑ j ∈ J R, ∑ y ∈ Icc 1 Q,
        if hy : 1 ≤ y then
          (letI : NeZero y := ⟨by omega⟩
          (1 / (y.totient : ℝ)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
              (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖)
        else 0 := by
    unfold lsMass
    have hs (k : ℕ) := char_sort hI (k + 1) (by omega) R hR b lo hi
    simp only [b] at hs
    simp_rw [hs, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← shift_sum]
    apply sum_congr rfl
    intro k hk
    simp only [show 1 ≤ k + 1 by omega, dite_true, b]
  rw [heq]
  calc
    _ ≤ ∑ j ∈ J R, ∑ y ∈ Icc 1 Q,
        if (j + 1) ∣ y then
          (1 / ((y / (j + 1)).totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
              (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi (y / (j + 1)) (j + 1) ψ‖ else 0 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro y hy
      have hyp := (mem_Icc.mp hy).1
      simp only [dite_eq_left hyp]
      let _ : NeZero y := ⟨by omega⟩
      exact fiber_y_bound hI y hyp j b lo hi
    _ ≤ ∑ j ∈ J R, ∑ d ∈ Icc 1 Q,
        (1 / (d.totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d (j + 1) ψ‖ := by
      apply sum_le_sum
      intro j hj
      apply divisor_sum_le (j + 1) Q (by omega)
        (fun d => (1 / (d.totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d (j + 1) ψ‖)
      intro d
      exact mul_nonneg (by positivity) (sum_nonneg (fun ψ hψ => norm_nonneg _))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      unfold mean
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring

end
end Ls905

-- Ls905Support

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1000000

abbrev Tuple (X : Data) := (i : Fin X.K) → {p : ℕ // p ∈ P X i}
def products (X : Data) : Finset ℕ := (univ : Finset (Tuple X)).image (fun a => av a)
def blk (A : Finset ℕ) (Y : ℕ) : Finset ℕ := A.filter (fun a => Y < a ∧ a ≤ 2 * Y)

lemma av_pos {X : Data} (a : Tuple X) : 0 < av a := by
  apply prod_pos
  intro i hi
  exact (mem_filter.mp (a i).property).2.pos

lemma product_bounds (K0 : ℕ) (X : Data) (hK : X.K = K0) (hK0 : 1 ≤ K0)
    (x θ f : ℝ) (hB : Bands X x θ f) :
    ∀ a ∈ products X, 2 ≤ a ∧ f < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
  intro a ha
  obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
  have hpos := av_pos t
  let i : Fin X.K := ⟨0, by omega⟩
  have hi : (t i).val ≤ av t := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun j => (t j).val) (mem_univ i))
  have hprime := (mem_filter.mp (t i).property).2
  refine ⟨hprime.two_le.trans hi, (hB.2.2 i _ (t i).property).1.trans_le (by exact_mod_cast hi), ?_⟩
  calc (av t : ℝ) = ∏ j : Fin X.K, ((t j).val : ℝ) := by simp [av, Nat.cast_prod]
    _ ≤ ∏ _j : Fin X.K, Real.exp (Real.log x ^ θ) := by
      apply prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        exact (hB.2.2 j _ (t j).property).2
    _ = Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by simp [hK, Real.exp_nat_mul]

lemma fb_products (X : Data) (hinj : Function.Injective (av (X := X)))
    (ξ γ : ℕ → ℂ) (N : ℕ) :
    Fb X ξ γ N = ∑ a ∈ products X, if a ∣ N then ξ a * γ (N / a) else 0 := by
  unfold Fb products
  rw [sum_image]
  intro a ha b hb he
  exact hinj he

lemma dyadic_sum (A : Finset ℕ) (m : ℕ) (g : ℕ → ℂ) :
    (∑ k ∈ range m, ∑ a ∈ blk A (2 ^ k), g a) =
    ∑ a ∈ A.filter (fun a => 1 < a ∧ a ≤ 2 ^ m), g a := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero]
    symm
    apply sum_eq_zero
    intro a ha
    have := (mem_filter.mp ha).2
    omega
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp only [blk, sum_filter, ← sum_add_distrib, pow_succ]
    apply sum_congr rfl
    intro a ha
    have hp : 1 ≤ 2 ^ m := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
    split_ifs <;> (first | omega | ring)

lemma dyadic_partition (A : Finset ℕ) (m : ℕ) (g : ℕ → ℂ)
    (hA : ∀ a ∈ A, 1 < a ∧ a ≤ 2 ^ m) :
    (∑ a ∈ A, g a) = ∑ k ∈ range m, ∑ a ∈ blk A (2 ^ k), g a := by
  rw [dyadic_sum, filter_true_of_mem hA]

lemma multiples (a Y lo hi : ℕ) (hY : 1 ≤ Y) (ha : Y < a) (hlo : 1 ≤ lo)
    (g : ℕ → ℂ) :
    (∑ N ∈ Icc lo hi, if a ∣ N then g (N / a) else 0) =
    ∑ h ∈ Icc 1 (hi / Y), if lo ≤ a * h ∧ a * h ≤ hi then g h else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun N hN => N / a)
  · intro N hN
    obtain ⟨hN, haN⟩ := mem_filter.mp hN
    obtain ⟨hl, hh⟩ := mem_Icc.mp hN
    have he : a * (N / a) = N := Nat.mul_div_cancel' haN
    have hp : 1 ≤ N / a := by nlinarith
    have hcut : N / a ≤ hi / Y := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hcut⟩, by rw [he]; exact ⟨hl, hh⟩⟩
  · intro N hN M hM he
    have haN := (mem_filter.mp hN).2
    have haM := (mem_filter.mp hM).2
    rw [← Nat.mul_div_cancel' haN, ← Nat.mul_div_cancel' haM, he]
  · intro h hh
    obtain ⟨hh, hl, hu⟩ := mem_filter.mp hh
    refine ⟨a * h, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu⟩, dvd_mul_right _ _⟩, ?_⟩
    exact Nat.mul_div_cancel_left h (by omega)
  · intro N hN
    rfl

lemma induced_blocks (X : Data) (hinj : Function.Injective (av (X := X)))
    (m r d lo hi : ℕ) (ψ : DirichletCharacter ℂ r) (ξ γ : ℕ → ℂ)
    (hlo : 1 ≤ lo) (hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m) :
    indSum (Fb X ξ γ) lo hi d r ψ =
      ∑ k ∈ range m, rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi := by
  unfold indSum
  simp_rw [fb_products X hinj, sum_mul]
  rw [sum_comm]
  rw [dyadic_partition (products X) m _ hA]
  apply sum_congr rfl
  intro k hk
  unfold rect
  apply sum_congr rfl
  intro a ha
  have hak := (mem_filter.mp ha).2
  have hY : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
  calc
    _ = ∑ N ∈ Icc lo hi, if a ∣ N then
        ξ a * γ (N / a) * ψ ((a * (N / a) : ℕ) : ZMod r) *
          (if Nat.Coprime (a * (N / a)) d then (1 : ℂ) else 0) else 0 := by
      apply sum_congr rfl
      intro N hN
      by_cases haN : a ∣ N
      · simp only [ite_eq_left haN]
        rw [Nat.mul_div_cancel' haN]
      · simp [haN]
    _ = ∑ h ∈ Icc 1 (hi / (2 ^ k)), if lo ≤ a * h ∧ a * h ≤ hi then
        ξ a * γ h * ψ ((a * h : ℕ) : ZMod r) *
          (if Nat.Coprime (a * h) d then (1 : ℂ) else 0) else 0 :=
      multiples a (2 ^ k) lo hi hY hak.1 hlo
        (fun h => ξ a * γ h * ψ ((a * h : ℕ) : ZMod r) *
          (if Nat.Coprime (a * h) d then (1 : ℂ) else 0))
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      rw [Nat.cast_mul, map_mul]
      simp only [Nat.coprime_mul_iff_left]
      split_ifs <;> (first | tauto | ring)

end
end Ls905

-- Ls905Algebra

namespace Ls905

lemma expand_roots (R Y H sy sh : Real) (hR : Not (R = 0)) :
    (1/R) * (Y + 3*R*sy) * (H + 3*R*sh) =
      (1/R) * (Y*H) + 3*Y*sh + 3*H*sy + 9*R*sy*sh := by
  field_simp [hR]
  ring

lemma root_certificate (R Z S : Real) :
    (Z + 3*R*S)^2 - (Z + 8*R^2)*Z =
      6*R*Z*S + R^2*Z + 9*R^2*(S^2-Z) := by
  ring

end Ls905

-- Ls905Arithmetic

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma sqrt_cap (c : ℝ) (hc : 0 ≤ c) : Real.sqrt c ≤ max 1 c := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rcases le_total c 1 with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    nlinarith

lemma root_factor (R Z q : ℝ) (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hq : 0 ≤ q) (hqR : q ≤ 2 * R) :
    Real.sqrt ((Z + 2 * q ^ 2) * Z) ≤ Z + 3 * R * Real.sqrt Z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hq2 : 2 * q ^ 2 ≤ 8 * R ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hq2 hZ
  have he := root_certificate R Z (Real.sqrt Z)
  rw [Real.sq_sqrt hZ, sub_self, mul_zero, add_zero] at he
  have hp : 0 ≤ 6 * R * Z * Real.sqrt Z + R ^ 2 * Z := by positivity
  nlinarith

lemma D_bound (x cA f B R : ℝ) (Y H : ℕ)
    (hx : 0 < x) (hc : 0 < cA) (hf : 1 ≤ f) (hR : 1 ≤ R) (hY : 1 ≤ Y)
    (hYB : (Y : ℝ) ≤ B) (hfY : f < 2 * (Y : ℝ))
    (hYH : (Y : ℝ) * H ≤ cA * x) :
    D R Y H ≤ 9 * max 1 cA *
      (R * Real.sqrt x + Real.sqrt (x * B) + x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := by
  have hRp : 0 < R := by linarith
  have hYp : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hfp : 0 < f := by linarith
  have hB : 0 ≤ B := hYp.le.trans hYB
  have hb : 0 ≤ max 1 cA := by positivity
  have hcb : cA ≤ max 1 cA := le_max_right _ _
  have hsbc := sqrt_cap cA hc.le
  have hfroot : f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹ := by
    rw [Real.rpow_neg hfp.le, ← Real.sqrt_eq_rpow]
  have hsfp : 0 < Real.sqrt f := Real.sqrt_pos.mpr hfp
  have hsYp : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr hYp
  have hq : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
  have hy := root_factor R (Y : ℝ) (⌊2 * R⌋₊ : ℝ) hRp.le hYp.le (by positivity) hq
  have hh := root_factor R (H : ℝ) (⌊2 * R⌋₊ : ℝ) hRp.le hH (by positivity) hq
  have ht1 : R⁻¹ * ((Y : ℝ) * H) ≤ max 1 cA * (x * R⁻¹) := by
    calc
      _ ≤ R⁻¹ * (cA * x) := mul_le_mul_of_nonneg_left hYH (inv_nonneg.mpr hRp.le)
      _ ≤ R⁻¹ * (max 1 cA * x) := by gcongr
      _ = _ := by ring
  have ht2 : (Y : ℝ) * Real.sqrt H ≤ max 1 cA * Real.sqrt (x * B) := by
    calc
      _ = Real.sqrt ((Y : ℝ) * ((Y : ℝ) * H)) := by
        rw [show (Y : ℝ) * ((Y : ℝ) * H) = (Y : ℝ) ^ 2 * H by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hYp.le]
      _ ≤ Real.sqrt (cA * (x * B)) := by
        apply Real.sqrt_le_sqrt
        calc (Y : ℝ) * ((Y : ℝ) * H) ≤ (Y : ℝ) * (cA * x) :=
              mul_le_mul_of_nonneg_left hYH hYp.le
          _ ≤ cA * (x * B) := by nlinarith [mul_nonneg (sub_nonneg.mpr hYB) (mul_nonneg hc.le hx.le)]
      _ = Real.sqrt cA * Real.sqrt (x * B) := Real.sqrt_mul hc.le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsbc (Real.sqrt_nonneg _)
  have hsff : Real.sqrt f ≤ 2 * Real.sqrt (Y : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hYp.le]
    nlinarith
  have ht3 : (H : ℝ) * Real.sqrt Y ≤ 2 * max 1 cA * (x * f ^ (-(1 / 2 : ℝ))) := by
    rw [hfroot, ← div_eq_mul_inv, ← mul_div_assoc]
    apply (le_div_iff₀ hsfp).mpr
    have h1 := mul_le_mul_of_nonneg_left hsff (show 0 ≤ (H : ℝ) * Real.sqrt Y by positivity)
    have hsY := Real.sq_sqrt hYp.le
    have he : (H : ℝ) * Real.sqrt Y * (2 * Real.sqrt Y) = 2 * ((Y : ℝ) * H) := by
      nlinarith [congrArg (fun z : ℝ => (2 * (H : ℝ)) * z) hsY]
    have hcx := mul_le_mul_of_nonneg_right hcb hx.le
    nlinarith
  have ht4 : Real.sqrt (Y : ℝ) * Real.sqrt H ≤ max 1 cA * Real.sqrt x := by
    calc
      _ = Real.sqrt ((Y : ℝ) * H) := (Real.sqrt_mul hYp.le _).symm
      _ ≤ Real.sqrt (cA * x) := Real.sqrt_le_sqrt hYH
      _ = Real.sqrt cA * Real.sqrt x := Real.sqrt_mul hc.le _
      _ ≤ _ := mul_le_mul_of_nonneg_right hsbc (Real.sqrt_nonneg _)
  calc
    D R Y H ≤ R⁻¹ * ((Y : ℝ) + 3 * R * Real.sqrt Y) *
        ((H : ℝ) + 3 * R * Real.sqrt H) := by
      unfold D
      exact mul_le_mul (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hRp.le)) hh
        (Real.sqrt_nonneg _) (by positivity)
    _ = R⁻¹ * ((Y : ℝ) * H) + 3 * (Y : ℝ) * Real.sqrt H +
        3 * (H : ℝ) * Real.sqrt Y + 9 * R * Real.sqrt Y * Real.sqrt H := by
      simpa only [one_div] using expand_roots R Y H (Real.sqrt Y) (Real.sqrt H) hRp.ne'
    _ ≤ max 1 cA * (x * R⁻¹) + 3 * (max 1 cA * Real.sqrt (x * B)) +
        6 * (max 1 cA * (x * f ^ (-(1 / 2 : ℝ)))) +
        9 * (max 1 cA * (R * Real.sqrt x)) := by
      have ht4' := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ 9 * R by positivity)
      nlinarith
    _ ≤ _ := by
      have h1 : 0 ≤ max 1 cA * (x * R⁻¹) := by positivity
      have h2 : 0 ≤ max 1 cA * Real.sqrt (x * B) := by positivity
      have h3 : 0 ≤ max 1 cA * (x * f ^ (-(1 / 2 : ℝ))) := by positivity
      nlinarith

end
end Ls905

-- Ls905Growth

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma x_large (x : ℝ) (hx : Real.exp 2 ≤ x) : 1 ≤ x :=
  (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hx

lemma log_large (x : ℝ) (hx : Real.exp 2 ≤ x) : 2 ≤ Real.log x := by
  calc 2 = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx

lemma log_theta (x θ : ℝ) (hx : Real.exp 2 ≤ x) (hθ : θ < 1) :
    Real.log x ^ θ ≤ Real.log x := by
  have hL := log_large x hx
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x) hθ.le

lemma log_H (x cA : ℝ) (hx : Real.exp 2 ≤ x) (hc : 0 < cA)
    (H : ℕ) (hH : (H : ℝ) ≤ cA * x) :
    1 + Real.log ((H : ℝ) + 1) ≤ (cA + 2) * Real.log x := by
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  have hp : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have harg : (H : ℝ) + 1 ≤ (cA + 1) * x := by nlinarith
  have hlog := Real.log_le_log hp harg
  rw [Real.log_mul (by linarith : cA + 1 ≠ 0) hxp.ne'] at hlog
  have he := Real.log_le_sub_one_of_pos (by linarith : 0 < cA + 1)
  nlinarith

lemma log_Q (x : ℝ) (hx : Real.exp 2 ≤ x) (Q : ℕ)
    (hQ : (Q : ℝ) ≤ x ^ (9 / 20 : ℝ)) :
    1 + Real.log ((Q : ℝ) + 1) ≤ 3 * Real.log x := by
  have hx1 := x_large x hx
  have hL := log_large x hx
  have hpow : x ^ (9 / 20 : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 20 : ℝ) ≤ 1)
  have hlog := Real.log_le_log (by positivity : 0 < (Q : ℝ) + 1)
    (show (Q : ℝ) + 1 ≤ 2 * x by linarith)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : x ≠ 0)] at hlog
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith

lemma dyadic_count (K : ℕ) (x θ : ℝ) (hx : Real.exp 2 ≤ x) (hθ : θ < 1) :
    let m : ℕ := ⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1
    Real.exp ((K : ℝ) * Real.log x ^ θ) < ((2 ^ m : ℕ) : ℝ) ∧
      (m : ℝ) ≤ ((K : ℝ) / Real.log 2 + 1) * Real.log x := by
  dsimp only
  have hL := log_large x hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ (K : ℝ) * Real.log x / Real.log 2 := by positivity
  have hf := Nat.lt_floor_add_one ((K : ℝ) * Real.log x / Real.log 2)
  have hfl := Nat.floor_le ht
  have he : (K : ℝ) * Real.log x <
      ((⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hl2).mp hf
  have hθ' := mul_le_mul_of_nonneg_left (log_theta x θ hx hθ) (Nat.cast_nonneg K)
  constructor
  · calc
      Real.exp ((K : ℝ) * Real.log x ^ θ) ≤ Real.exp ((K : ℝ) * Real.log x) := Real.exp_le_exp.mpr hθ'
      _ < Real.exp (((⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) + 1) * Real.log 2) :=
        Real.exp_lt_exp.mpr he
      _ = _ := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        simpa only [Nat.cast_add, Nat.cast_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
          Real.exp_nat_mul (Real.log 2) (⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1)
  · push_cast
    have heq : (K : ℝ) * Real.log x / Real.log 2 = ((K : ℝ) / Real.log 2) * Real.log x := by ring
    have hfl' : (⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ : ℝ) ≤
        ((K : ℝ) / Real.log 2) * Real.log x := hfl.trans_eq heq
    nlinarith

end
end Ls905

-- Ls905Block

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

lemma rect_separate (A : Finset ℕ) (H d r lo hi m : ℕ)
    (ψ : DirichletCharacter ℂ r) (ξ γ : ℕ → ℂ)
    (c : Fin m → ℂ) (u v : Fin m → ℕ → ℂ)
    (hA : ∀ a ∈ A, 1 ≤ a)
    (hsep : ∀ a h : ℕ, 1 ≤ a → 1 ≤ h → h ≤ H →
      (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) =
        ∑ t, c t * u t a * v t h) :
    rect A H d r ψ ξ γ lo hi =
      ∑ t, c t *
        (∑ a ∈ A, if Nat.Coprime a d then (ξ a * u t a) * ψ (a : ZMod r) else 0) *
        (∑ h ∈ Icc 1 H, if Nat.Coprime h d then (γ h * v t h) * ψ (h : ZMod r) else 0) := by
  unfold rect
  calc
    _ = ∑ a ∈ A, ∑ h ∈ Icc 1 H, ∑ t,
        c t * u t a * v t h *
          (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
          (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0) := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro h hh
      rw [hsep a h (hA a ha) (mem_Icc.mp hh).1 (mem_Icc.mp hh).2]
      simp_rw [sum_mul]
    _ = ∑ t, ∑ a ∈ A, ∑ h ∈ Icc 1 H,
        c t * u t a * v t h *
          (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
          (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0) := by
      simp_rw [sum_comm (s := Icc 1 H) (t := (univ : Finset (Fin m)))]
      rw [sum_comm]
    _ = _ := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro h hh
      split_ifs <;> ring

lemma block_bound (hS : Separation) (hD : LsDyadic)
    (R : ℝ) (Y H d lo hi : ℕ) (A : Finset ℕ) (ξ γ : ℕ → ℂ)
    (hR : 1 ≤ R) (hY : 1 ≤ Y) (hd : 1 ≤ d) (hA : A ⊆ Ioc Y (2 * Y))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) :
    mean R (fun r ψ => ‖rect A H d r ψ ξ γ lo hi‖) ≤
      4 * (1 + Real.log ((H : ℝ) + 1)) * D R Y H := by
  by_cases hH : H = 0
  · subst H
    simp [mean, rect, D]
  obtain ⟨m, c, u, v, hm, hu, hv, hc, he⟩ := hS H lo hi (by omega) hlo hlh
  have hα (t : Fin m) (n : ℕ) : ‖ξ n * u t n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hξ n) (hu t n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hβ (t : Fin m) (n : ℕ) : ‖γ n * v t n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hγ n) (hv t n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  let F : Fin m → (r : ℕ) → DirichletCharacter ℂ r → ℝ := fun t r ψ =>
    ‖∑ a ∈ A, if Nat.Coprime a d then (ξ a * u t a) * ψ (a : ZMod r) else 0‖ *
      ‖∑ h ∈ Icc 1 H, if Nat.Coprime h d then (γ h * v t h) * ψ (h : ZMod r) else 0‖
  have hFD (t : Fin m) : mean R (F t) ≤ D R Y H :=
    hD R Y H d A (fun n => ξ n * u t n) (fun n => γ n * v t n)
      hR hY hd hA (hα t) (hβ t)
  calc
    _ ≤ mean R (fun r ψ => ∑ t, ‖c t‖ * F t r ψ) := by
      apply mean_mono
      intro r ψ
      rw [rect_separate A H d r lo hi m ψ ξ γ c u v
        (fun a ha => by have := (mem_Ioc.mp (hA ha)).1; omega) he]
      exact (norm_sum_le _ _).trans_eq (by simp [F, mul_assoc])
    _ = ∑ t, ‖c t‖ * mean R (F t) := by
      rw [mean_sum]
      apply sum_congr rfl
      intro t ht
      exact mean_mul _ _ _
    _ ≤ ∑ t, ‖c t‖ * D R Y H :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hFD t) (norm_nonneg _))
    _ = (∑ t, ‖c t‖) * D R Y H := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (D_nonneg (by linarith) Y H)

end
end Ls905

-- Ls905Reduction

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1500000

lemma mass_blocks (hI : Induced) (X : Data) (Q : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (ξ γ : ℕ → ℂ) (lo hi m : ℕ) (hlo : 1 ≤ lo)
    (hinj : Function.Injective (av (X := X)))
    (hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m) :
    lsMass X Q R ξ γ lo hi ≤
      ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        ∑ k ∈ range m, mean R (fun r ψ =>
          ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) := by
  apply (mass_induced hI X Q R hR ξ γ lo hi).trans
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ mean R (fun r ψ => ∑ k ∈ range m,
        ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) := by
      apply mean_mono
      intro r ψ
      rw [induced_blocks X hinj m r d lo hi ψ ξ γ hlo hA]
      exact norm_sum_le _ _
    _ = _ := mean_sum _ _ _

lemma uniform_block (hS : Separation) (hD : LsDyadic)
    (K : ℕ) (x θ cA f R : ℝ) (A : Finset ℕ) (ξ γ : ℕ → ℂ)
    (lo hi k d : ℕ) (hx : Real.exp 2 ≤ x) (hc : 0 < cA) (hf : 1 ≤ f)
    (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hA : ∀ a ∈ A, 2 ≤ a ∧ f < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp ((K : ℝ) * Real.log x ^ θ))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ cA * x) :
    mean R (fun r ψ => ‖rect (blk A (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) ≤
      36 * max 1 cA * (cA + 2) * Real.log x *
        (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K : ℝ) * Real.log x ^ θ)) +
          x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹) := by
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  have hY : 1 ≤ 2 ^ k := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
  by_cases he : blk A (2 ^ k) = ∅
  · simp only [he, rect, sum_empty, norm_zero, mean, sum_const_zero, mul_zero]
    positivity
  have hne : (blk A (2 ^ k)).Nonempty := nonempty_iff_ne_empty.mpr he
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haA, hak⟩ := mem_filter.mp ha
  have hprod := hA a haA
  have hYB : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((K : ℝ) * Real.log x ^ θ) := by
    have hh : ((2 ^ k : ℕ) : ℝ) < a := by exact_mod_cast hak.1
    exact hh.le.trans hprod.2.2
  have hfY : f < 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hh : (a : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hak.2
    exact hprod.2.1.trans_le hh
  have hYY : ((2 ^ k : ℕ) : ℝ) * (hi / (2 ^ k) : ℕ) ≤ cA * x := by
    have hh : (2 ^ k) * (hi / (2 ^ k)) ≤ hi := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self hi (2 ^ k)
    exact (by exact_mod_cast hh : ((2 ^ k : ℕ) : ℝ) * (hi / (2 ^ k) : ℕ) ≤ hi).trans hhi
  have hHH : ((hi / (2 ^ k) : ℕ) : ℝ) ≤ cA * x :=
    (by exact_mod_cast Nat.div_le_self hi (2 ^ k) : ((hi / (2 ^ k) : ℕ) : ℝ) ≤ hi).trans hhi
  have hlog := log_H x cA hx hc (hi / (2 ^ k)) hHH
  have hb := D_bound x cA f (Real.exp ((K : ℝ) * Real.log x ^ θ)) R (2 ^ k) (hi / (2 ^ k))
    hxp hc hf hR hY hYB hfY hYY
  calc
    _ ≤ 4 * (1 + Real.log (((hi / (2 ^ k) : ℕ) : ℝ) + 1)) * D R (2 ^ k) (hi / (2 ^ k)) :=
      block_bound hS hD R (2 ^ k) (hi / (2 ^ k)) d lo hi (blk A (2 ^ k)) ξ γ hR hY hd
        (fun a ha => mem_Ioc.mpr (mem_filter.mp ha).2) hξ hγ hlo hlh
    _ ≤ 4 * ((cA + 2) * Real.log x) *
        (9 * max 1 cA * (R * Real.sqrt x + Real.sqrt (x * Real.exp ((K : ℝ) * Real.log x ^ θ)) +
          x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hb
        (D_nonneg (by linarith) _ _) (by positivity)
    _ = _ := by ring

theorem reduction (hI : Induced) (hS : Separation) (hD : LsDyadic)
    (hT : TotientLog) (hP : TypeIPins.Pins) : LsReduction := by
  obtain ⟨Ct, hCtpos, hCt⟩ := hT
  intro K θ cA hK hθ hθ1 hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 108 * max 1 cA * Ct * (cA + 2) * ((K : ℝ) / Real.log 2 + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, Real.exp 2, hC, ?_, ?_⟩
  · have he := Real.add_one_le_exp (2 : ℝ)
    linarith
  intro x hx X hX f R ξ γ lo hi hBands hR hRQ hξ hγ hlo hhi
  have hx1 := x_large x hx
  have hxp : 0 < x := by linarith
  have hL := log_large x hx
  let B : ℝ := Real.exp ((K : ℝ) * Real.log x ^ θ)
  let F : ℝ := R * Real.sqrt x + Real.sqrt (x * B) +
    x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹
  have hRp : 0 < R := by linarith
  have hfp : 0 < f := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hBands.1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  change lsMass X ⌊x ^ (9 / 20 : ℝ)⌋₊ R ξ γ lo hi ≤ C * Real.log x ^ (3 : ℝ) * F
  by_cases hlh : lo ≤ hi
  swap
  · have he : Icc lo hi = ∅ := Icc_eq_empty_of_lt (by omega)
    simp only [lsMass, he, sum_empty, norm_zero, sum_const_zero, mul_zero]
    positivity
  let Q : ℕ := ⌊x ^ (9 / 20 : ℝ)⌋₊
  let m : ℕ := ⌊(K : ℝ) * Real.log x / Real.log 2⌋₊ + 1
  have hm := dyadic_count K x θ hx hθ1
  change B < ((2 ^ m : ℕ) : ℝ) ∧ (m : ℝ) ≤ ((K : ℝ) / Real.log 2 + 1) * Real.log x at hm
  have hprod := product_bounds K X hX hK x θ f hBands
  have hA : ∀ a ∈ products X, 1 < a ∧ a ≤ 2 ^ m := by
    intro a ha
    have hh := hprod a ha
    refine ⟨by omega, ?_⟩
    exact_mod_cast hh.2.2.trans hm.1.le
  have hinj : Function.Injective (av (X := X)) := hP.1.2.2.2.2.2.2.2.1 X x θ f hBands
  let U : ℝ := 36 * max 1 cA * (cA + 2) * Real.log x * F
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hblock (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
      mean R (fun r ψ =>
        ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) ≤ U :=
    uniform_block hS hD K x θ cA f R (products X) ξ γ lo hi k d hx hc hBands.1 hR hd
      hprod hξ hγ hlo hlh hhi
  have htot : (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ))) ≤ 3 * Ct * Real.log x := by
    calc
      _ = ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) := (shift_sum Q _).symm
      _ ≤ Ct * (1 + Real.log ((Q : ℝ) + 1)) := hCt Q
      _ ≤ Ct * (3 * Real.log x) :=
        mul_le_mul_of_nonneg_left (log_Q x hx Q (Nat.floor_le (by positivity))) hCtpos.le
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        ∑ k ∈ range m, mean R (fun r ψ =>
          ‖rect (blk (products X) (2 ^ k)) (hi / (2 ^ k)) d r ψ ξ γ lo hi‖) :=
      mass_blocks hI X Q R hR ξ γ lo hi m hlo hinj hA
    _ ≤ ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * ∑ k ∈ range m, U := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun k hk => hblock d (mem_Icc.mp hd).1 k)
    _ = (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ))) * (m : ℝ) * U := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [← sum_mul]
      ring
    _ ≤ (3 * Ct * Real.log x) * (((K : ℝ) / Real.log 2 + 1) * Real.log x) * U := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul htot hm.2 (Nat.cast_nonneg m) (by positivity)) hU
    _ = C * Real.log x ^ (3 : ℝ) * F := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      dsimp [C, U]
      ring

end
end Ls905

-- LsAbsFable

/-!
Proof of the frozen statement `TypeIPlan.LsAbsorption` (node n25, TypeI).
Fresh namespace `LsAbsFable`. The frozen plan is imported by name and nothing in it is restated.

Witnesses: C = 3 and x0 = max 2 (exp ((K0 + 10) ^ (1 / (1 - θ)))).
For x ≥ x0, with L = log x and s = L ^ θ, one gets (K0 + 10) * s ≤ L, hence 10 * s ≤ L and
(K0 + 1) * s ≤ L. Then R * √x ≤ exp (19 L / 20) ≤ exp (L - s / 2),
√(x * exp (K0 * s)) = exp ((L + K0 * s) / 2) ≤ exp (L - s / 2), and
exp (L - s / 2) ≤ x * f ^ (-1/2) because f ≤ exp s. So the left side is at most
3 * x * f ^ (-1/2) + x * R⁻¹ ≤ 3 * x * (R⁻¹ + f ^ (-1/2)).
-/

namespace LsAbsFable

/-- The real-variable core, with L standing for log x and s for (log x) ^ θ. -/
theorem core (k L s f R x : ℝ) (hxpos : 0 < x) (hxL : Real.log x = L)
    (h10 : 10 * s ≤ L) (hk : (k + 1) * s ≤ L) (hf1 : 1 ≤ f) (hfcap : f ≤ Real.exp s)
    (hR1 : 1 ≤ R) (hRcap : R ≤ x ^ (9 / 20 : ℝ)) :
    R * Real.sqrt x + Real.sqrt (x * Real.exp (k * s)) +
      x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹ ≤
        3 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
  have hfpos : 0 < f := lt_of_lt_of_le one_pos hf1
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hxexp : x = Real.exp L := by rw [← hxL, Real.exp_log hxpos]
  -- the third term dominates exp (L - s / 2)
  have hU : Real.exp (L - s / 2) ≤ x * f ^ (-(1 / 2 : ℝ)) := by
    have h1 : (Real.exp s) ^ (-(1 / 2 : ℝ)) ≤ f ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hfpos hfcap (by norm_num)
    have h2 : (Real.exp s) ^ (-(1 / 2 : ℝ)) = Real.exp (-(s / 2)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h3 : Real.exp (L - s / 2) = x * Real.exp (-(s / 2)) := by
      rw [hxexp, ← Real.exp_add, sub_eq_add_neg]
    rw [h3, ← h2]
    exact mul_le_mul_of_nonneg_left h1 hxpos.le
  -- the first term
  have hsqrt : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos, hxL]; congr 1; ring
  have hT1 : R * Real.sqrt x ≤ Real.exp (L - s / 2) := by
    have h1 : R * Real.sqrt x ≤ x ^ (9 / 20 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hRcap (Real.sqrt_nonneg _)
    have h2 : x ^ (9 / 20 : ℝ) * Real.sqrt x = Real.exp (L * (9 / 20) + L / 2) := by
      rw [hsqrt, Real.rpow_def_of_pos hxpos, hxL, Real.exp_add]
    have h3 : Real.exp (L * (9 / 20) + L / 2) ≤ Real.exp (L - s / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  -- the second term
  have hT2 : Real.sqrt (x * Real.exp (k * s)) ≤ Real.exp (L - s / 2) := by
    have h1 : x * Real.exp (k * s) = Real.exp ((L + k * s) / 2) ^ 2 := by
      rw [hxexp, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    rw [h1, Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  have hV : 0 ≤ x * R⁻¹ := mul_nonneg hxpos.le (inv_nonneg.mpr hRpos.le)
  have hgoal : 3 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) =
      3 * (x * R⁻¹) + 3 * (x * f ^ (-(1 / 2 : ℝ))) := by ring
  rw [hgoal]
  linarith

/-- `TypeIPlan.LsAbsorption`, with C = 3 and x0 = max 2 (exp ((K0 + 10) ^ (1 / (1 - θ)))). -/
theorem lsAbsorption : TypeIPlan.LsAbsorption := by
  intro K0 θ hK0 hθ0 hθ1
  have hA : (0 : ℝ) < (K0 : ℝ) + 10 := by positivity
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨3, max 2 (Real.exp (((K0 : ℝ) + 10) ^ (1 / (1 - θ)))), by norm_num,
    le_max_left _ _, ?_⟩
  intro x hx f R hf1 hfcap hR1 hRcap
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp (((K0 : ℝ) + 10) ^ (1 / (1 - θ))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hL0pos : 0 < ((K0 : ℝ) + 10) ^ (1 / (1 - θ)) := Real.rpow_pos_of_pos hA _
  have hLge : ((K0 : ℝ) + 10) ^ (1 / (1 - θ)) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hL0pos hLge
  have hs0 : 0 ≤ Real.log x ^ θ := Real.rpow_nonneg hLpos.le _
  have hpow : (K0 : ℝ) + 10 ≤ Real.log x ^ (1 - θ) := by
    have h := Real.rpow_le_rpow hL0pos.le hLge h1θ.le
    rwa [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ h1θ.ne', Real.rpow_one] at h
  have hsplit : Real.log x ^ θ * Real.log x ^ (1 - θ) = Real.log x := by
    rw [← Real.rpow_add hLpos]
    have h : θ + (1 - θ) = 1 := by ring
    rw [h, Real.rpow_one]
  have hkey : ((K0 : ℝ) + 10) * Real.log x ^ θ ≤ Real.log x := by
    calc ((K0 : ℝ) + 10) * Real.log x ^ θ
        ≤ Real.log x ^ (1 - θ) * Real.log x ^ θ := mul_le_mul_of_nonneg_right hpow hs0
      _ = Real.log x := by rw [mul_comm]; exact hsplit
  have hK0r : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
  have hKs : 0 ≤ (K0 : ℝ) * Real.log x ^ θ := mul_nonneg hK0r hs0
  have h10 : 10 * Real.log x ^ θ ≤ Real.log x := by nlinarith
  have hk1 : ((K0 : ℝ) + 1) * Real.log x ^ θ ≤ Real.log x := by nlinarith
  exact core (K0 : ℝ) (Real.log x) (Real.log x ^ θ) f R x hxpos rfl h10 hk1 hf1 hfcap
    hR1 hRcap

end LsAbsFable

-- LsIntervals890

namespace Price890

open Classical Finset

noncomputable def primitiveIndices (Q : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) :=
  (range Q).sigma (fun j => (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
    (fun χ => χ.IsPrimitive))

lemma intIoc_sum {E : Type*} [AddCommMonoid E] (M N : ℕ) (f : ℤ → E) :
    ∑ z ∈ Ioc (M : ℤ) ((M : ℤ) + N), f z =
      ∑ n ∈ Ioc M (M + N), f (n : ℤ) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    exact_mod_cast hn
  · intro n hn m hm h
    exact_mod_cast h
  · intro z hz
    simp only [mem_Ioc] at hz
    refine ⟨z.toNat, ?_, ?_⟩
    · simp only [mem_Ioc]
      omega
    · omega
  · intro n hn
    rfl

lemma mlsNat (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (c : ℕ → ℂ) :
    ∑ i ∈ primitiveIndices Q, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
      ‖∑ n ∈ Ioc M (M + N), c n * i.2 (n : ZMod (i.1 + 1))‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖c n‖ ^ 2 := by
  have h := hLS hQ (fun z : ℤ => c z.toNat) (M : ℤ) N
  simp_rw [intIoc_sum] at h
  unfold primitiveIndices
  rw [sum_sigma]
  simp_rw [← mul_sum]
  simpa using h

lemma masked_sum (M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Ioc M (M + N))
    (c : ℕ → ℂ) (q : ℕ) (ψ : DirichletCharacter ℂ q) :
    ∑ n ∈ Ioc M (M + N), (if n ∈ A then c n else 0) * ψ (n : ZMod q) =
      ∑ n ∈ A, c n * ψ (n : ZMod q) := by
  classical
  calc
    _ = ∑ n ∈ A, (if n ∈ A then c n else 0) * ψ (n : ZMod q) := by
      symm
      apply sum_subset hA
      intro n hn hnA
      simp [hnA]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [hn]

lemma mlsSubset (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Ioc M (M + N)) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∑ i ∈ primitiveIndices Q, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
      ‖∑ n ∈ A, c n * i.2 (n : ZMod (i.1 + 1))‖ ^ 2 ≤
      (N + 2 * (Q : ℝ) ^ 2) * N := by
  classical
  have h := mlsNat hLS hQ M N (fun n => if n ∈ A then c n else 0)
  simp_rw [masked_sum M N A hA c] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _n ∈ Ioc M (M + N), (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · nlinarith [hc n, norm_nonneg (c n)]
      · simp
    _ = (N : ℝ) := by simp

end Price890

-- LsDyadic890

namespace Price890

open Classical Finset

lemma primitive_product_bound (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N L H : ℕ)
    (A B : Finset ℕ) (hA : A ⊆ Ioc M (M + N)) (hB : B ⊆ Ioc L (L + H))
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ j ∈ range Q, ((j + 1 : ℕ) : ℝ) / (j + 1).totient *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun ψ => ψ.IsPrimitive),
        ‖∑ n ∈ A, a n * ψ (n : ZMod (j + 1))‖ *
        ‖∑ n ∈ B, b n * ψ (n : ZMod (j + 1))‖ ≤
      Real.sqrt (((N : ℝ) + 2 * (Q : ℝ) ^ 2) * N) *
      Real.sqrt (((H : ℝ) + 2 * (Q : ℝ) ^ 2) * H) := by
  classical
  let w : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient
  let f : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ‖∑ n ∈ A, a n * i.2 (n : ZMod (i.1 + 1))‖
  let g : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ‖∑ n ∈ B, b n * i.2 (n : ZMod (i.1 + 1))‖
  have hw : ∀ i ∈ primitiveIndices Q, 0 ≤ w i := fun i _ => by dsimp [w]; positivity
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (primitiveIndices Q)
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have heq : ∀ i ∈ primitiveIndices Q,
      (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i) = w i * (f i * g i) := by
    intro i hi
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  have hsquare : ∀ (u : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ),
      ∀ i ∈ primitiveIndices Q, (Real.sqrt (w i) * u i) ^ 2 = w i * u i ^ 2 := by
    intro u i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [sum_congr rfl heq, sum_congr rfl (hsquare f), sum_congr rfl (hsquare g)] at hcs
  have hfirst := mlsSubset hLS hQ M N A hA a ha
  have hsecond := mlsSubset hLS hQ L H B hB b hb
  have hsqrt := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hfirst)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa [primitiveIndices, w, f, g, sum_sigma, mul_sum] using hsqrt

lemma window_weight (R : ℝ) (hR : 0 < R) (q : ℕ) (hq : R ≤ (q : ℝ)) :
    1 / (q.totient : ℝ) ≤ R⁻¹ * ((q : ℝ) / q.totient) := by
  have hh : (1 : ℝ) ≤ R⁻¹ * (q : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hR]
    simpa using hq
  calc
    _ ≤ (R⁻¹ * (q : ℝ)) / q.totient :=
      div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    _ = _ := by ring

theorem lsDyadic_of (hLS : TypeIPlan.LargeSieve) : TypeIPlan.LsDyadic := by
  classical
  intro R Y H d A α β hR hY hd hA hα hβ
  let Q : ℕ := ⌊2 * R⌋₊
  let a : ℕ → ℂ := fun n => if Nat.Coprime n d then α n else 0
  let b : ℕ → ℂ := fun n => if Nat.Coprime n d then β n else 0
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    dsimp [a]
    split_ifs
    · exact hα n
    · simp
  have hb : ∀ n, ‖b n‖ ≤ 1 := by
    intro n
    dsimp [b]
    split_ifs
    · exact hβ n
    · simp
  have hQ : 1 ≤ Q := by
    apply (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * R)).mpr
    norm_num
    linarith
  have hAI : A ⊆ Ioc Y (Y + Y) := by simpa [two_mul] using hA
  have hBI : Icc 1 H ⊆ Ioc 0 (0 + H) := by
    intro n hn
    simp only [mem_Icc, mem_Ioc, zero_add] at hn ⊢
    omega
  let v : ℕ → ℝ := fun j =>
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun ψ => ψ.IsPrimitive),
      ‖∑ n ∈ A, a n * ψ (n : ZMod (j + 1))‖ *
      ‖∑ n ∈ Icc 1 H, b n * ψ (n : ZMod (j + 1))‖
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    exact sum_nonneg (fun ψ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprod := primitive_product_bound hLS hQ Y Y 0 H A (Icc 1 H) hAI hBI a b ha hb
  have hmain :
      ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
        (1 / ((j + 1).totient : ℝ)) * v j ≤
      R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (Q : ℝ) ^ 2) * Y) *
        Real.sqrt (((H : ℝ) + 2 * (Q : ℝ) ^ 2) * H) := by
    calc
      _ ≤ ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
          (R⁻¹ * (((j + 1 : ℕ) : ℝ) / (j + 1).totient)) * v j := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right
          (window_weight R (by linarith) (j + 1) (mem_filter.mp hj).2.le) (hv j)
      _ = R⁻¹ * ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
          (((j + 1 : ℕ) : ℝ) / (j + 1).totient) * v j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
      _ ≤ R⁻¹ * ∑ j ∈ range Q,
          (((j + 1 : ℕ) : ℝ) / (j + 1).totient) * v j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j hj hj'
        exact mul_nonneg (by positivity) (hv j)
      _ ≤ _ := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ R⁻¹)
  simpa [Q, v, a, b, ite_mul] using hmain

end Price890

-- OrthogonalityKernel888

namespace TypeIPricing888

open Classical Finset DirichletCharacter

noncomputable section

theorem conjugate_eval_of_unit {y : ℕ} (χ : DirichletCharacter ℂ y)
    {a : ZMod y} (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have hinv : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ ha, map_one]
  have hi : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left hinv
  rw [hi]
  exact (Complex.inv_eq_conj (χ.unit_norm_eq_one ha.unit)).symm

theorem conjugate_kernel (y : ℕ) (hy : 1 ≤ y) (a b : ZMod y)
    (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ y, (starRingEnd ℂ) (χ a) * χ b =
      if a = b then (y.totient : ℂ) else 0 := by
  let : NeZero y := ⟨by omega⟩
  simp_rw [conjugate_eval_of_unit _ ha]
  exact sum_char_inv_mul_char_eq ℂ ha b

theorem normalized_kernel (y : ℕ) (hy : 1 ≤ y) (a b : ZMod y)
    (ha : IsUnit a) :
    (y.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ y, (starRingEnd ℂ) (χ a) * χ b =
        if a = b then 1 else 0 := by
  rw [conjugate_kernel y hy a b ha]
  have ht : (y.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hy).ne'
  split_ifs <;> simp [ht]

theorem progression_characters (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ y,
        (starRingEnd ℂ) (χ (ν : ZMod y)) * ∑ N ∈ s, a N * χ (N : ZMod y) := by
  have hu : IsUnit (ν : ZMod y) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hν
  calc
    _ = ∑ N ∈ s, a N * if (ν : ZMod y) = (N : ZMod y) then 1 else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro N _
      have he : (N : ℤ) ≡ ν [ZMOD (y : ℤ)] ↔ (ν : ZMod y) = (N : ZMod y) := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp only [Int.cast_natCast, eq_comm]
      simp [he]
    _ = ∑ N ∈ s, a N * ((y.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ y,
          (starRingEnd ℂ) (χ (ν : ZMod y)) * χ (N : ZMod y)) := by
      apply Finset.sum_congr rfl
      intro N _
      rw [normalized_kernel y hy _ _ hu]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro N _
      ring


end

end TypeIPricing888

-- CharacterSort888

namespace TypeIPricing888

open Classical Finset DirichletCharacter

noncomputable section

/-- Positive divisor and primitive character, each occurring exactly once. -/
abbrev PrimitivePairs (y : ℕ) :=
  (r : {r : ℕ // r ∈ y.divisors}) × {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive}

def liftPair (y : ℕ) (p : PrimitivePairs y) : DirichletCharacter ℂ y :=
  changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1

theorem liftPair_conductor (y : ℕ) (hy : 1 ≤ y) (p : PrimitivePairs y) :
    (liftPair y p).conductor = p.1.1 := by
  let : NeZero y := ⟨by omega⟩
  rw [liftPair, conductor_changeLevel]
  exact p.2.2

theorem liftPair_bijective (y : ℕ) (hy : 1 ≤ y) : Function.Bijective (liftPair y) := by
  let : NeZero y := ⟨by omega⟩
  constructor
  · rintro ⟨⟨r, hr⟩, ψ⟩ ⟨⟨s, hs⟩, φ⟩ h
    have hc := congrArg DirichletCharacter.conductor h
    rw [liftPair_conductor y hy, liftPair_conductor y hy] at hc
    change r = s at hc
    subst s
    have hp : ψ = φ := by
      apply Subtype.ext
      exact changeLevel_injective (Nat.dvd_of_mem_divisors hr) h
    subst φ
    rfl
  · intro χ
    refine ⟨⟨⟨χ.conductor, ?_⟩, ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩
    · exact χ.changeLevel_primitiveCharacter

def allCharacterEquiv (y : ℕ) (hy : 1 ≤ y) :
    PrimitivePairs y ≃ DirichletCharacter ℂ y :=
  Equiv.ofBijective (liftPair y) (liftPair_bijective y hy)

theorem sum_characters_by_conductor (y : ℕ) (hy : 1 ≤ y)
    (F : DirichletCharacter ℂ y → ℂ) :
    (∑ χ : DirichletCharacter ℂ y, F χ) =
      ∑ r : {r : ℕ // r ∈ y.divisors},
        ∑ ψ : {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive},
          F (changeLevel (Nat.dvd_of_mem_divisors r.2) ψ.1) := by
  simpa only [Fintype.sum_sigma, allCharacterEquiv, Equiv.ofBijective_apply, liftPair] using
    (Equiv.sum_comp (allCharacterEquiv y hy) F).symm

theorem lift_value_full_indicator (r y : ℕ) (hry : r ∣ y)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel hry ψ (n : ZMod y) =
      if Nat.Coprime y n then ψ (n : ZMod r) else 0 := by
  by_cases h : Nat.Coprime y n
  · rw [ite_eq_left h]
    simpa only [Int.cast_natCast] using
      changeLevel_eq_cast_of_dvd' ψ hry (Nat.isCoprime_iff_coprime.mpr h.symm)
  · rw [ite_eq_right h]
    exact MulChar.map_nonunit _ (by
      simpa only [ZMod.isUnit_iff_coprime, Nat.coprime_comm] using h)

theorem progression_primitive (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ r : {r : ℕ // r ∈ y.divisors},
        ∑ ψ : {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive},
          (starRingEnd ℂ) (ψ.1 (ν : ZMod r.1)) *
            ∑ N ∈ s, if Nat.Coprime y N then a N * ψ.1 (N : ZMod r.1) else 0 := by
  rw [progression_characters y hy ν hν s a, sum_characters_by_conductor y hy]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro ψ _
  have hc : IsCoprime ν (y : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hν.symm
  rw [changeLevel_eq_cast_of_dvd' ψ.1 (Nat.dvd_of_mem_divisors r.2) hc]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  rw [lift_value_full_indicator]
  split_ifs <;> simp


end

end TypeIPricing888

-- OrthogonalityDraft888

namespace TypeIPricing888

open Classical Finset DirichletCharacter TypeI

noncomputable section

def primitiveBlock (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (r y : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0

theorem progression_primitive_filtered (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ r ∈ y.divisors, primitiveBlock s a ν r y := by
  rw [progression_primitive y hy ν hν s a]
  congr 1
  rw [Finset.sum_subtype y.divisors (fun _ => Iff.rfl) (fun r => primitiveBlock s a ν r y)]
  apply Finset.sum_congr rfl
  intro r _
  exact (Finset.sum_subtype _ (by intro ψ; simp)
    (fun ψ : DirichletCharacter ℂ r.1 => (starRingEnd ℂ) (ψ (ν : ZMod r.1)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r.1) else 0)).symm

theorem sum_divisors_as_interval (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q)
    (b : ℕ → ℂ) :
    ∑ r ∈ y.divisors, b r = ∑ r ∈ Icc 1 Q, if r ∣ y then b r else 0 := by
  have hs : (Icc 1 Q).filter (fun r => r ∣ y) = y.divisors := by
    ext r
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv⟩
      exact ⟨hdiv, by omega⟩
    · rintro ⟨hdiv, _⟩
      refine ⟨⟨?_, (Nat.le_of_dvd hy hdiv).trans hyQ⟩, hdiv⟩
      exact Nat.one_le_iff_ne_zero.mpr (by intro h; subst r; simp at hdiv; omega)
  rw [← hs, Finset.sum_filter]

theorem interval_as_range (Q : ℕ) (b : ℕ → ℂ) :
    ∑ r ∈ Icc 1 Q, b r = ∑ j ∈ range Q, b (j + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  change (∑ k ∈ range (Q + 1 - 1), b (1 + k)) = _
  simp only [Nat.add_sub_cancel, Nat.add_comm]

theorem vr_as_sum (Q : ℕ) (W : ℕ → ℂ) (r N : ℕ) :
    Vr Q W r N = ∑ y ∈ Icc 1 Q,
      if r ∣ y ∧ Nat.Coprime y N then W y / (y.totient : ℂ) else 0 := by
  simp only [Vr, Finset.sum_filter, Complex.ofReal_natCast]

theorem weighted_progression (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (hW : ∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ y ∈ Icc 1 Q, W y *
      ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N) =
      ∑ r ∈ Icc 1 Q,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod r)) *
            ∑ N ∈ s, a N * ψ (N : ZMod r) * Vr Q W r N := by
  calc
    _ = ∑ y ∈ Icc 1 Q, (W y / (y.totient : ℂ)) *
        ∑ r ∈ Icc 1 Q, if r ∣ y then primitiveBlock s a ν r y else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hw : W y = 0
      · simp [hw]
      · rw [progression_primitive_filtered y (mem_Icc.mp hy).1 ν (hW y hw) s a,
          sum_divisors_as_interval y Q (mem_Icc.mp hy).1 (mem_Icc.mp hy).2]
        simp only [div_eq_mul_inv, mul_assoc]
    _ = ∑ r ∈ Icc 1 Q, ∑ y ∈ Icc 1 Q,
        if r ∣ y then (W y / (y.totient : ℂ)) * primitiveBlock s a ν r y else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [primitiveBlock, vr_as_sum]
      simp_rw [Finset.mul_sum, Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro N _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp_all; ring

theorem orthogonality_local : TypeIPlan.Orthogonality := by
  intro X Q W ν ξ γ lo hi hW
  rw [TLeft, TMain, Nat.floor_natCast]
  calc
    _ = ∑ r ∈ Icc 1 Q,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod r)) *
            ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod r) * Vr Q W r N :=
      weighted_progression Q W ν hW (Icc lo hi) (Fb X ξ γ)
    _ = _ := interval_as_range Q (fun r =>
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        (starRingEnd ℂ) (ψ (ν : ZMod r)) *
          ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod r) * Vr Q W r N)


end

end TypeIPricing888

-- PinsProof893

namespace PinsProof893
open Dirty TypeI Finset

lemma tauOne893 (n : ℕ) (hn : 1 ≤ n) : tau 1 n = 1 := by
  simpa [tau] using ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)

lemma tauTwo893 (n : ℕ) (_hn : 1 ≤ n) : tau 2 n = n.divisors.card := by
  rw [tau, pow_two, ArithmeticFunction.zeta_mul_apply]
  calc ∑ i ∈ n.divisors, ArithmeticFunction.zeta i = ∑ _i ∈ n.divisors, 1 := by
        apply sum_congr rfl
        intro i hi
        exact ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Nat.pos_of_mem_divisors hi))
    _ = n.divisors.card := by simp

lemma singletonFb893 (X : Data) (r : Fin X.K → ℕ)
    (hr : ∀ i, (r i).Prime) (hb : ∀ i, X.band i = {r i})
    (ξ γ : ℕ → ℂ) (N : ℕ) :
    Fb X ξ γ N = if (∏ i, r i) ∣ N then ξ (∏ i, r i) * γ (N / ∏ i, r i) else 0 := by
  classical
  let b : (i : Fin X.K) → {p : ℕ // p ∈ P X i} :=
    fun i => ⟨r i, by simp [P, hb i, hr i]⟩
  have ha (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) (i : Fin X.K) :
      (a i).val = r i := by
    have hm := (mem_filter.mp (a i).property).1
    simpa [hb i] using hm
  have heq (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : a = b := by
    funext i
    apply Subtype.ext
    exact ha a i
  have hu : (univ : Finset ((i : Fin X.K) → {p : ℕ // p ∈ P X i})) = {b} := by
    ext a
    simp [heq a]
  have hav : av b = ∏ i, r i := by rfl
  simp only [Fb, hu, sum_singleton, hav]

lemma oneBand893 (X : Data) (p : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 1) (hp : p.Prime) (hb : ∀ i : Fin X.K, X.band i = {p}) :
    Fb X ξ γ N = if p ∣ N then ξ p * γ (N / p) else 0 := by
  simpa [hK] using singletonFb893 X (fun _ => p) (fun _ => hp) hb ξ γ N

lemma injectiveAv893 (X : Data) (x θ f : ℝ) (hB : Bands X x θ f) :
    Function.Injective (av (X := X)) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hp : ((a i).val).Prime := (mem_filter.mp (a i).property).2
  have hd : (a i).val ∣ ∏ j, (b j).val := by
    change (a i).val ∣ av b
    rw [← hab]
    exact dvd_prod_of_mem (fun j => (a j).val) (mem_univ i)
  obtain ⟨j, _hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hd
  have hq : ((b j).val).Prime := (mem_filter.mp (b j).property).2
  have he : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdj
  have hij : i = j := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hB.2.1 i j hne)) (a i).property (he.symm ▸ (b j).property)
  subst j
  exact he

lemma vrOne893 (Q N : ℕ) (hQ : 1 ≤ Q) :
    Vr Q (fun y => if y = 1 then 1 else 0) 1 N = 1 := by
  classical
  unfold Vr
  rw [sum_eq_single 1]
  · simp
  · intro b _hb hne
    simp [hne]
  · intro hn
    exact (hn (by simp [hQ])).elim

lemma floorRead893 (t : ℝ) (y : ℕ) : y ∈ Icc 1 ⌊t⌋₊ ↔ 1 ≤ y ∧ (y : ℝ) ≤ t := by
  rw [mem_Icc]
  constructor
  · rintro ⟨hy, ht⟩
    exact ⟨hy, (Nat.le_floor_iff' (by omega : y ≠ 0)).mp ht⟩
  · rintro ⟨hy, ht⟩
    exact ⟨hy, (Nat.le_floor_iff' (by omega : y ≠ 0)).mpr ht⟩

lemma floorEmpty893 (t : ℝ) (ht : t < 1) : Icc 1 ⌊t⌋₊ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy1, hyt⟩ := (floorRead893 t y).mp hy
  have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  linarith

lemma rangeRead893 (t : ℝ) (j : ℕ) : j ∈ range ⌊t⌋₊ ↔ (j : ℝ) + 1 ≤ t := by
  rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff' (by omega : j + 1 ≠ 0)]
  simp

lemma signedCast893 (r : ℕ) (ψ : DirichletCharacter ℂ r) (ν : ℤ) (N : ℕ)
    (h : (N : ℤ) ≡ ν [ZMOD (r : ℤ)]) : ψ (ν : ZMod r) = ψ (N : ZMod r) := by
  have hc := (ZMod.intCast_eq_intCast_iff (N : ℤ) ν r).mpr h
  simpa using congrArg ψ hc.symm

lemma conjugate893 (j : ℕ) (ψ : DirichletCharacter ℂ (j + 1)) (ν : ℤ)
    (h : Int.gcd ν (j + 1) = 1) :
    (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * ψ (ν : ZMod (j + 1)) = 1 := by
  have hu : IsUnit (ν : ZMod (j + 1)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact h
  rw [show (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) = ψ⁻¹ (ν : ZMod (j + 1)) from
    MulChar.star_apply' ψ _]
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]

lemma twoPrimeBand893 (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 1) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hb : ∀ i : Fin X.K, X.band i = {p, q}) :
    Fb X ξ γ N = (if p ∣ N then ξ p * γ (N / p) else 0) +
      (if q ∣ N then ξ q * γ (N / q) else 0) := by
  classical
  let i0 : Fin X.K := ⟨0, by omega⟩
  let ap : (i : Fin X.K) → {r : ℕ // r ∈ P X i} :=
    fun i => ⟨p, by simp [P, hb i, hp]⟩
  let aq : (i : Fin X.K) → {r : ℕ // r ∈ P X i} :=
    fun i => ⟨q, by simp [P, hb i, hq]⟩
  have ha (a : (i : Fin X.K) → {r : ℕ // r ∈ P X i}) : a = ap ∨ a = aq := by
    have hm : (a i0).val = p ∨ (a i0).val = q := by
      have hm := (mem_filter.mp (a i0).property).1
      simpa [hb i0] using hm
    rcases hm with hm | hm
    · left
      funext i
      have hi : i = i0 := Fin.ext (by have := i.isLt; simp only [i0]; omega)
      subst i
      exact Subtype.ext hm
    · right
      funext i
      have hi : i = i0 := Fin.ext (by have := i.isLt; simp only [i0]; omega)
      subst i
      exact Subtype.ext hm
  have hne : ap ≠ aq := by
    intro he
    exact hpq (congrArg (fun a => (a i0).val) he)
  have hu : (univ : Finset ((i : Fin X.K) → {r : ℕ // r ∈ P X i})) = {ap, aq} := by
    ext a
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact ha a
  have hap : av ap = p := by simp [av, ap, hK]
  have haq : av aq = q := by simp [av, aq, hK]
  simp [Fb, hu, hne, hap, haq]

lemma twoBands893 (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 2) (hp : p.Prime) (hq : q.Prime)
    (hb : ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {p} else {q}) :
    Fb X ξ γ N = if p * q ∣ N then ξ (p * q) * γ (N / (p * q)) else 0 := by
  classical
  let r : Fin X.K → ℕ := fun i => if (i : ℕ) = 0 then p else q
  have hr : ∀ i, (r i).Prime := by intro i; dsimp [r]; split_ifs <;> assumption
  have hbr : ∀ i, X.band i = {r i} := by
    intro i
    rw [hb i]
    dsimp [r]
    split_ifs <;> rfl
  have he : (∏ i, r i) = p * q := by
    calc (∏ i, r i) = ∏ i : Fin 2, (if (i : ℕ) = 0 then p else q) := by
           exact Fintype.prod_equiv (finCongr hK) r (fun i : Fin 2 => if (i : ℕ) = 0 then p else q) (by intro i; rfl)
         _ = p * q := by simp [Fin.prod_univ_succ]
  simpa [he] using singletonFb893 X r hr hbr ξ γ N

lemma levelTwo893 (χ : DirichletCharacter ℂ 2) : χ.conductor = 1 := by
  have he : χ = 1 := by
    ext a
    have ha : a = 1 := by
      apply Units.ext
      have : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
      exact this a
    subst a
    simp
  rw [he, DirichletCharacter.conductor_one]

lemma nontrivialThree893 : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (by decide : (2 : ZMod 3) ≠ 1)
  refine ⟨χ, ?_⟩
  intro he
  apply hχ
  rw [he]
  apply MulChar.one_apply
  exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)

lemma conductorThreeSix893 (χ : DirichletCharacter ℂ 3) (hχ : χ ≠ 1) :
    χ.conductor = 3 ∧
      (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 ∧
      ¬ (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).IsPrimitive := by
  have hd := DirichletCharacter.conductor_dvd_level χ
  have hn : χ.conductor ≠ 1 := by
    intro he
    exact hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)
  have hc : χ.conductor = 3 := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd |>.resolve_left hn
  have h6 : (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 := by
    rw [DirichletCharacter.conductor_changeLevel, hc]
  refine ⟨hc, h6, ?_⟩
  rw [DirichletCharacter.isPrimitive_def, h6]
  norm_num

lemma tauAtOne893 (k : ℕ) : tau k 1 = 1 := by
  induction k with
  | zero => simp [tau]
  | succ k ih => simpa [tau, pow_succ, ArithmeticFunction.mul_apply_one] using ih

lemma tauThreeFour893 : tau 3 4 = 6 := by
  decide

lemma reciprocalSqrt893 (f : ℝ) (hf : 0 < f) : f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹ := by
  rw [Real.rpow_neg hf.le, Real.sqrt_eq_rpow]

lemma goal893 : TypeIPins.GoalPins := by
  refine ⟨tauOne893, tauTwo893, ?_, ?_, ?_, ?_, oneBand893, injectiveAv893, vrOne893⟩
  · intro k
    exact ArithmeticFunction.map_zero
  · intro j χ
    exact DirichletCharacter.isPrimitive_def χ
  · intro j
    exact DirichletCharacter.conductor_one
  · intro ψ
    have he := DirichletCharacter.level_one ψ
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [he]
      exact DirichletCharacter.isPrimitive_one_level_one
    · intro N
      have hc : (N : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hc, map_one]
    · intro ν
      have hc : (ν : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hc, map_one]

lemma reading893 : TypeIPins.ReadPins := by
  refine ⟨floorRead893, floorEmpty893, rangeRead893, signedCast893, ?_, conjugate893,
    twoPrimeBand893, twoBands893, levelTwo893, nontrivialThree893, conductorThreeSix893,
    tauAtOne893, tauThreeFour893, ?_, reciprocalSqrt893⟩
  · decide
  · intro t k
    exact Real.rpow_natCast t k

theorem pins893 : TypeIPins.Pins := ⟨goal893, reading893⟩

end PinsProof893

-- ProgressionCore893

namespace ProgressionProof893
open Dirty TypeI Finset

abbrev Tuple893 (X : Data) := (i : Fin X.K) → {p : ℕ // p ∈ P X i}

lemma avPositive893 {X : Data} (a : Tuple893 X) : 0 < av a := by
  apply prod_pos
  intro i _
  exact (mem_filter.mp (a i).property).2.pos

lemma reciprocalMass893 (X : Data) :
    (∑ a : Tuple893 X, (1 : ℝ) / av a) = ∏ i, Vb X i := by
  classical
  calc (∑ a : Tuple893 X, (1 : ℝ) / av a)
      = ∑ a : Tuple893 X, ∏ i, (1 : ℝ) / (a i).val := by
        apply sum_congr rfl
        intro a _
        simp [av, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    _ = ∏ i, ∑ p : {p : ℕ // p ∈ P X i}, (1 : ℝ) / p.val :=
        (Fintype.prod_sum (fun (i : Fin X.K) (p : {p : ℕ // p ∈ P X i}) => (1 : ℝ) / p.val)).symm
    _ = ∏ i, Vb X i := by
        apply prod_congr rfl
        intro i _
        exact Finset.sum_coe_sort (P X i) (fun p => (1 : ℝ) / p)

lemma massBound893 (X : Data) (K : ℕ) (hK : X.K = K) (v : ℝ)
    (hV : ∀ i, Vb X i ≤ v) : (∑ a : Tuple893 X, (1 : ℝ) / av a) ≤ max v 0 ^ K := by
  classical
  rw [reciprocalMass893]
  calc (∏ i, Vb X i) ≤ ∏ _i : Fin X.K, max v 0 := by
        apply prod_le_prod₀
        · intro i _
          exact sum_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
        · intro i _
          exact (hV i).trans (le_max_left _ _)
    _ = max v 0 ^ K := by simp [hK]

lemma packingCard893 (S : Finset ℕ) (M D : ℕ)
    (hM : ∀ n ∈ S, n ≤ M)
    (hcong : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD D]) :
    S.card ≤ M / D + 1 := by
  classical
  calc S.card ≤ (range (M / D + 1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => n / D)
        · intro n hn
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hM n hn)))
        · intro a ha b hb he
          have hm : a % D = b % D := hcong a ha b hb
          have ha' := Nat.mod_add_div a D
          have hb' := Nat.mod_add_div b D
          change a / D = b / D at he
          rw [hm, he] at ha'
          exact ha'.symm.trans hb'
    _ = M / D + 1 := card_range _

lemma supportedCoprime893 {X : Data} (a : Tuple893 X) (y N : ℕ) (ν : ℤ)
    (ha : av a ∣ N) (hN : (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) :
    Nat.Coprime (av a) y := by
  classical
  apply Nat.coprime_of_dvd
  intro p hp hpa hpy
  have hpN : p ∣ N := dvd_trans hpa ha
  have hpν : (p : ℤ) ∣ ν := by
    have h1 : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hpN
    have h2 : (p : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hpy
    have h3 : (y : ℤ) ∣ ν - N := Int.modEq_iff_dvd.mp hN
    have := dvd_add (dvd_trans h2 h3) h1
    simpa using this
  rcases hν with hc | hc
  · have hpd : p ∣ ν.natAbs := Int.natCast_dvd.mp hpν
    have hpo : p ∣ 1 := by
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd hpy hpd
    exact hp.not_dvd_one hpo
  · obtain ⟨i, _hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp hpa
    have hq : ((a i).val).Prime := (mem_filter.mp (a i).property).2
    have he : p = (a i).val := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpi
    exact hc i (a i).val (a i).property (he ▸ hpν)

lemma oneTupleCount893 {X : Data} (a : Tuple893 X) (y : ℕ) (ν : ℤ) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) :
    (((Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)])).card : ℝ)
      ≤ Z / ((av a : ℝ) * y) + 1 := by
  classical
  let S := (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
  have hcong : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD av a * y] := by
    intro n hn m hm
    obtain ⟨_, hna, hnν⟩ := mem_filter.mp hn
    obtain ⟨_, hma, hmν⟩ := mem_filter.mp hm
    have hc := supportedCoprime893 a y n ν hna hnν hν
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr hna).trans (Nat.modEq_zero_iff_dvd.mpr hma).symm, ?_⟩
    exact Int.natCast_modEq_iff.mp (hnν.trans hmν.symm)
  have hc : S.card ≤ ⌊Z⌋₊ / (av a * y) + 1 :=
    packingCard893 S ⌊Z⌋₊ (av a * y) (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) hcong
  have hcast : (S.card : ℝ) ≤ ((⌊Z⌋₊ / (av a * y) : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  calc (S.card : ℝ) ≤ ((⌊Z⌋₊ / (av a * y) : ℕ) : ℝ) + 1 := hcast
    _ ≤ (⌊Z⌋₊ : ℝ) / ((av a * y : ℕ) : ℝ) + 1 := add_le_add (Nat.cast_div_le (α := ℝ) (m := ⌊Z⌋₊) (n := av a * y)) (le_refl (1 : ℝ))
    _ ≤ Z / ((av a : ℝ) * y) + 1 := by
      rw [Nat.cast_mul]
      exact add_le_add (div_le_div_of_nonneg_right (Nat.floor_le hZ) (by positivity : (0 : ℝ) ≤ (av a : ℝ) * y)) (le_refl (1 : ℝ))

lemma fbNorm893 (X : Data) (ξ γ : ℕ → ℂ)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) (N : ℕ) :
    ‖Fb X ξ γ N‖ ≤ ∑ a : Tuple893 X, if av a ∣ N then (1 : ℝ) else 0 := by
  classical
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  split_ifs
  · rw [norm_mul]
    exact (mul_le_mul (hξ _) (hγ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · simp

end ProgressionProof893

-- ProgressionGrowth893

namespace ProgressionProof893
open Dirty TypeI Finset Filter

lemma tupleCardBound893 (X : Data) (B : ℝ) (hB : 0 ≤ B)
    (hpB : ∀ i, ∀ p ∈ P X i, (p : ℝ) ≤ B) :
    (Fintype.card (Tuple893 X) : ℝ) ≤ B ^ X.K := by
  classical
  have hi (i : Fin X.K) : (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) ≤ B := by
    rw [Fintype.card_coe]
    have hs : P X i ⊆ Icc 1 ⌊B⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, (Nat.le_floor_iff hB).mpr (hpB i p hp)⟩
    have hc : (P X i).card ≤ ⌊B⌋₊ := by simpa using card_le_card hs
    exact le_trans (by exact_mod_cast hc : ((P X i).card : ℝ) ≤ (⌊B⌋₊ : ℝ)) (Nat.floor_le hB)
  calc (Fintype.card (Tuple893 X) : ℝ)
      = ∏ i : Fin X.K, (Fintype.card {p : ℕ // p ∈ P X i} : ℝ) := by
        rw [Fintype.card_pi, Nat.cast_prod]
    _ ≤ ∏ _i : Fin X.K, B := by
        apply prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          exact hi i
    _ = B ^ X.K := by simp

lemma tupleThreshold893 (K : ℕ) (θ : ℝ) (hθ : θ < 1) :
    ∃ x0 : ℝ, 2 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data), X.K = K →
      ∀ f : ℝ, Bands X x θ f → ∀ y : ℕ, 1 ≤ y → (y : ℝ) ≤ x ^ (9 / 20 : ℝ) →
        (Fintype.card (Tuple893 X) : ℝ) ≤ x / y := by
  classical
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - θ)).comp Real.tendsto_log_atTop
  obtain ⟨a, ha⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (20 * (K : ℝ) / 11)))
  refine ⟨max 2 a, le_max_left _ _, ?_⟩
  intro x hx X hK f hBands y hy hQ
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlarge : 20 * (K : ℝ) / 11 ≤ Real.log x ^ (1 - θ) := ha x (le_trans (le_max_right _ _) hx)
  have hmul := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hL.le θ)
  rw [← Real.rpow_add hL] at hmul
  have hs : θ + (1 - θ) = 1 := by ring
  rw [hs, Real.rpow_one] at hmul
  have hsmall : (K : ℝ) * Real.log x ^ θ ≤ (11 / 20 : ℝ) * Real.log x := by nlinarith
  have hCard := tupleCardBound893 X (Real.exp (Real.log x ^ θ)) (Real.exp_pos _).le
    (fun i p hp => (hBands.2.2 i p hp).2)
  have hprod : Real.exp ((11 / 20 : ℝ) * Real.log x) * x ^ (9 / 20 : ℝ) = x := by
    rw [Real.rpow_def_of_pos hxpos, ← Real.exp_add]
    convert Real.exp_log hxpos using 1
    congr 1
    ring
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  calc (Fintype.card (Tuple893 X) : ℝ) ≤ Real.exp (Real.log x ^ θ) ^ X.K := hCard
    _ = Real.exp ((K : ℝ) * Real.log x ^ θ) := by rw [hK, Real.exp_nat_mul]
    _ ≤ Real.exp ((11 / 20 : ℝ) * Real.log x) := Real.exp_le_exp.mpr hsmall
    _ ≤ x / y := (le_div_iff₀ hypos).mpr <| by
      calc Real.exp ((11 / 20 : ℝ) * Real.log x) * y
          ≤ Real.exp ((11 / 20 : ℝ) * Real.log x) * x ^ (9 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le
        _ = x := hprod

end ProgressionProof893

-- ProgressionEstimate893

namespace ProgressionProof893
open Dirty TypeI Finset

lemma progressionSum893 (X : Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (y : ℕ) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    (∑ N ∈ (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖)
      ≤ (Z / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) := by
  classical
  let S := (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
  calc (∑ N ∈ S, ‖Fb X ξ γ N‖)
      ≤ ∑ N ∈ S, ∑ a : Tuple893 X, if av a ∣ N then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro N _
        exact fbNorm893 X ξ γ hξ hγ N
    _ = ∑ a : Tuple893 X, ((S.filter (fun N => av a ∣ N)).card : ℝ) := by
        rw [sum_comm]
        simp only [sum_boole]
    _ ≤ ∑ a : Tuple893 X, (Z / ((av a : ℝ) * y) + 1) := by
        apply sum_le_sum
        intro a _
        have hs : S.filter (fun N => av a ∣ N) =
            (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)]) := by
          ext N
          simp [S, and_assoc, and_left_comm, and_comm]
        rw [hs]
        exact oneTupleCount893 a y ν Z hZ hν
    _ = ∑ a : Tuple893 X, ((Z / y) * ((1 : ℝ) / av a) + 1) := by
        apply sum_congr rfl
        intro a _
        simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc]
    _ = (Z / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) := by
        rw [sum_add_distrib, ← mul_sum]
        simp

theorem estimate893 : TypeIPlan.ProgressionEstimate := by
  classical
  intro K θ cA v ν _hK _hθ0 hθ hcA _hν
  obtain ⟨x0, hx0, hTuple⟩ := tupleThreshold893 K θ hθ
  refine ⟨cA * max v 0 ^ K + 1, x0, ?_, hx0, ?_⟩
  · have hv : 0 ≤ max v 0 ^ K := pow_nonneg (le_max_right _ _) _
    positivity
  · intro x hx X hX f ξ γ y hB hV hAvoid hξ hγ hy hQ
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hx0.trans hx)
    have hZ : 0 ≤ cA * x := mul_nonneg hcA.le hxpos.le
    have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hm := massBound893 X K hX v hV
    have hn := hTuple x hx X hX f hB y hy hQ
    calc (∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter
          (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖)
        ≤ (cA * x / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) :=
          progressionSum893 X ξ γ ν y (cA * x) hZ hAvoid hξ hγ
      _ ≤ (cA * x / y) * max v 0 ^ K + x / y :=
          add_le_add (mul_le_mul_of_nonneg_left hm (div_nonneg hZ hypos.le)) hn
      _ = (cA * max v 0 ^ K + 1) * x / y := by ring

end ProgressionProof893

-- Sep897Base

open Finset
open scoped BigOperators

namespace Sep897
noncomputable section

abbrev Mod (H : ℕ) := ZMod (2 * H + 1)

def coeff (H : ℕ) (k : Mod H) : ℂ :=
  (2 * (H : ℂ) + 1)⁻¹ * ∑ r ∈ range (H + 1), ZMod.stdAddChar (k * (r : Mod H))

lemma char_norm (H : ℕ) (x : Mod H) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

lemma orthog (H : ℕ) (x : Mod H) :
    ∑ k : Mod H, ZMod.stdAddChar (x * k) =
      if x = 0 then (2 * (H : ℂ) + 1) else 0 := by
  classical
  split_ifs with hx
  · simp [hx, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2*H+1) hx)

lemma threshold (H h t : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) (ht : t ≤ H) :
    (∑ k : Mod H, coeff H k * ZMod.stdAddChar (k * (h : Mod H)) *
      ZMod.stdAddChar (-(k * (t : Mod H)))) = if h ≤ t then (1 : ℂ) else 0 := by
  classical
  have hm : (2 * (H : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  have he (r : ℕ) (hr : r ∈ range (H+1)) :
      ((h : Mod H) + r - t = 0) ↔ h + r = t := by
    rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    have hr' := mem_range.mp hr
    rw [Nat.mod_eq_of_lt (by omega : h+r < 2*H+1),
      Nat.mod_eq_of_lt (by omega : t < 2*H+1)]
  calc
    _ = (2 * (H : ℂ) + 1)⁻¹ *
        ∑ r ∈ range (H+1), ∑ k : Mod H,
          ZMod.stdAddChar (((h : Mod H) + (r : Mod H) - (t : Mod H)) * k) := by
      simp only [coeff, mul_assoc, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro k hk
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = ∑ r ∈ range (H+1), if h+r = t then (1 : ℂ) else 0 := by
      simp_rw [orthog]
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      simp only [he r hr]
      split_ifs <;> simp [hm]
    _ = if h ≤ t then (1 : ℂ) else 0 := by
      by_cases hht : h ≤ t
      · rw [ite_eq_left hht]
        have hrange : t-h ∈ range (H+1) := mem_range.mpr (by omega)
        calc
          _ = ∑ r ∈ range (H+1), if r = t-h then (1 : ℂ) else 0 := by
            apply sum_congr rfl
            intro r hr
            have heq : h+r = t ↔ r = t-h := by omega
            simp only [heq]
          _ = 1 := by simp [hrange]
      · rw [ite_eq_right hht]
        apply sum_eq_zero
        intro r hr
        rw [ite_eq_right (by omega)]

lemma cutoff (H B a h : ℕ) (ha : 1 ≤ a) (hh : h ≤ H) :
    h ≤ min H (B / a) ↔ a*h ≤ B := by
  rw [le_min_iff, and_iff_right hh, Nat.le_div_iff_mul_le (by omega)]
  rw [Nat.mul_comm]

lemma interval (H lo hi a h : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hhH : h ≤ H) :
    (if lo ≤ a*h ∧ a*h ≤ hi then (1 : ℂ) else 0) =
      ∑ k : Mod H, coeff H k *
        (ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H))) -
          ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)) )) *
        ZMod.stdAddChar (k * (h : Mod H)) := by
  classical
  have hu := threshold H h (min H (hi/a)) hh hhH (min_le_left _ _)
  have hl := threshold H h (min H ((lo-1)/a)) hh hhH (min_le_left _ _)
  simp only [cutoff H hi a h ha hhH] at hu
  simp only [cutoff H (lo-1) a h ha hhH] at hl
  calc
    _ = (if a*h ≤ hi then (1 : ℂ) else 0) -
          (if a*h ≤ lo-1 then (1 : ℂ) else 0) := by
      split_ifs <;> norm_num <;> omega
    _ = _ := by
      rw [← hu, ← hl, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      ring

end
end Sep897

-- Sep897Bound

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

lemma char_neg (H : ℕ) (x : Mod H) :
    ZMod.stdAddChar (-x) = (starRingEnd ℂ) (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (char_norm H x)]

lemma coeff_neg_norm (H : ℕ) (k : Mod H) : ‖coeff H (-k)‖ = ‖coeff H k‖ := by
  have hc : coeff H (-k) = (starRingEnd ℂ) (coeff H k) := by
    simp [coeff, neg_mul, char_neg, map_mul, map_sum, map_ofNat]
  rw [hc, Complex.norm_conj]

lemma char_mul_nat (H r : ℕ) (k : Mod H) :
    ZMod.stdAddChar (k * (r : Mod H)) = ZMod.stdAddChar k ^ r := by
  rw [mul_comm k, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

lemma char_nat_exp (H k : ℕ) : ZMod.stdAddChar (k : Mod H) =
    Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / (2*H+1)) : ℝ) : ℂ)) := by
  have he := ZMod.stdAddChar_coe (N := 2*H+1) (k : ℤ)
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
  rw [he]
  congr 1
  push_cast
  ring

lemma denom_lower (H k : ℕ) (hk : k ≤ H) :
    4 * ((k : ℝ) / (2*H+1)) ≤ ‖ZMod.stdAddChar (k : Mod H) - 1‖ := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have h0 : 0 ≤ (k : ℝ) / (2*H+1) := by positivity
  have hhalf : (k : ℝ) / (2*H+1) ≤ 1/2 := by
    rw [div_le_iff₀ hm]
    have hk' : (k : ℝ) ≤ H := by exact_mod_cast hk
    linarith
  have hs := Real.mul_le_sin (x := Real.pi * ((k : ℝ)/(2*H+1)))
    (by positivity) (by nlinarith [Real.pi_pos])
  have hs' : 2 * ((k : ℝ)/(2*H+1)) ≤ Real.sin (Real.pi * ((k : ℝ)/(2*H+1))) := by
    convert hs using 1
    field_simp
  rw [char_nat_exp, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  rw [show 2 * Real.pi * ((k : ℝ)/(2*H+1)) / 2 =
    Real.pi * ((k : ℝ)/(2*H+1)) by ring]
  have hab := le_abs_self (Real.sin (Real.pi * ((k : ℝ)/(2*H+1))))
  linarith

lemma coeff_bound (H k : ℕ) (hk0 : 1 ≤ k) (hk : k ≤ H) :
    ‖coeff H (k : Mod H)‖ ≤ 1 / (2 * (k : ℝ)) := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hd := denom_lower H k hk
  have hdpos : 0 < ‖ZMod.stdAddChar (k : Mod H) - 1‖ :=
    lt_of_lt_of_le (by positivity) hd
  have hne : ZMod.stdAddChar (k : Mod H) ≠ 1 := by
    intro h; simp [h] at hdpos
  have hnum : ‖ZMod.stdAddChar (k : Mod H) ^ (H+1) - 1‖ ≤ 2 := by
    calc
      _ ≤ ‖ZMod.stdAddChar (k : Mod H) ^ (H+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, char_norm, one_pow, norm_one]; norm_num
  have hnorm : ‖(2 * (H : ℂ)+1)‖ = 2*(H : ℝ)+1 := by
    norm_cast
  rw [coeff, norm_mul, norm_inv, hnorm]
  simp_rw [char_mul_nat]
  rw [geom_sum_eq hne, norm_div]
  calc
    _ ≤ (2*(H : ℝ)+1)⁻¹ * (2 / ‖ZMod.stdAddChar (k : Mod H) - 1‖) := by
      gcongr
    _ ≤ (2*(H : ℝ)+1)⁻¹ * (2 / (4 * ((k : ℝ)/(2*H+1)))) := by
      gcongr
    _ = 1 / (2 * (k : ℝ)) := by field_simp; ring

lemma coeff_zero_bound (H : ℕ) : ‖coeff H 0‖ ≤ 1 := by
  have hm : (0 : ℝ) < 2*H+1 := by positivity
  have hnorm : ‖(2 * (H : ℂ)+1)‖ = 2*(H : ℝ)+1 := by norm_cast
  simp only [coeff, zero_mul, AddChar.map_zero_eq_one, sum_const, card_range,
    nsmul_eq_mul, mul_one, norm_mul, norm_inv, hnorm]
  rw [Complex.norm_natCast]
  rw [← div_eq_inv_mul, div_le_iff₀ hm]
  push_cast
  linarith

end
end Sep897

-- Sep897Mass

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

lemma sum_mod (H : ℕ) (f : Mod H → ℝ) :
    (∑ k : Mod H, f k) = ∑ k ∈ range (2*H+1), f (k : Mod H) := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ k : Mod H, f k) = ∑ k : Mod H, f (k.val : Mod H)
  simp only [ZMod.natCast_zmod_val]

lemma positive_mass (H : ℕ) :
    (∑ k ∈ range H, ‖coeff H ((k+1 : ℕ) : Mod H)‖) ≤ (harmonic H : ℝ)/2 := by
  calc
    _ ≤ ∑ k ∈ range H, 1 / (2 * ((k+1 : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro k hk
      exact coeff_bound H (k+1) (by omega) (by have := mem_range.mp hk; omega)
    _ = (harmonic H : ℝ)/2 := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      push_cast
      field_simp

lemma mass_harmonic (H : ℕ) :
    (∑ k : Mod H, ‖coeff H k‖) ≤ 1 + (harmonic H : ℝ) := by
  have href : (∑ k ∈ range H, ‖coeff H ((H+k+1 : ℕ) : Mod H)‖) =
      ∑ k ∈ range H, ‖coeff H ((k+1 : ℕ) : Mod H)‖ := by
    rw [← sum_range_reflect (fun k => ‖coeff H ((H+k+1 : ℕ) : Mod H)‖) H]
    apply sum_congr rfl
    intro k hk
    have hkH := mem_range.mp hk
    have he : ((H+(H-1-k)+1 : ℕ) : Mod H) = -((k+1 : ℕ) : Mod H) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add]
      rw [show H+(H-1-k)+1+(k+1) = 2*H+1 by omega]
      exact ZMod.natCast_self (2*H+1)
    rw [he, coeff_neg_norm]
  have hh := positive_mass H
  have hz := coeff_zero_bound H
  have hsplit := sum_range_add (fun k : ℕ => ‖coeff H ((k+1 : ℕ) : Mod H)‖) H H
  have htwo : H+H = 2*H := by omega
  simp only [htwo] at hsplit
  rw [sum_mod, sum_range_succ', hsplit]
  simp only [Nat.cast_zero]
  rw [href]
  linarith

lemma mass_bound (H : ℕ) (hH : 1 ≤ H) :
    (∑ k : Mod H, ‖2 * coeff H k‖) ≤ 4 * (1 + Real.log ((H : ℝ)+1)) := by
  have hm := mass_harmonic H
  have hh := harmonic_le_one_add_log H
  have hl : Real.log (H : ℝ) ≤ Real.log ((H : ℝ)+1) := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < H by omega)
    · linarith
  have hp : 0 ≤ Real.log ((H : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  simp_rw [norm_mul, htwo]
  rw [← mul_sum]
  linarith

end
end Sep897

-- Separation897

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

def u (H lo hi : ℕ) (k : Mod H) (a : ℕ) : ℂ :=
  (ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H))) -
    ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)))) / 2

def v (H : ℕ) (k : Mod H) (h : ℕ) : ℂ := ZMod.stdAddChar (k * (h : Mod H))

lemma u_bound (H lo hi : ℕ) (k : Mod H) (a : ℕ) : ‖u H lo hi k a‖ ≤ 1 := by
  unfold u
  rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ‖ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H)))‖ +
        ‖ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)))‖ := norm_sub_le _ _
    _ = _ := by rw [char_norm, char_norm]; norm_num

lemma v_bound (H : ℕ) (k : Mod H) (h : ℕ) : ‖v H k h‖ ≤ 1 := by
  exact le_of_eq (char_norm H _)

theorem separation : TypeIPlan.Separation := by
  intro H lo hi hH hlo hlh
  refine ⟨2*H+1, (fun k => 2 * coeff H k), u H lo hi, v H,
    rfl, u_bound H lo hi, v_bound H, mass_bound H hH, ?_⟩
  intro a h ha hh hhH
  rw [interval H lo hi a h hlo hlh ha hh hhH]
  apply sum_congr rfl
  intro k hk
  dsimp [u, v]
  ring

end
end Sep897

-- Tail885

/-!
LsBody ⟹ TailFirstMoment (n12 ⟹ n30), unit. Fresh namespace.
Conductors above T = f^(1/10) are split into the blocks (T 2^i, 2 T 2^i], i < Nat.log 2 Q + 1.
-/

namespace Audit885T

open Finset TypeI TypeIPlan Dirty

lemma pt_split (c T v : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    (if T < c then v else 0) =
      ∑ i ∈ range n, (if T * 2 ^ i < c ∧ c ≤ 2 * (T * 2 ^ i) then v else 0) +
        (if T * 2 ^ n < c then v else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, sum_range_succ, add_assoc]
    congr 1
    have e : T * 2 ^ (n + 1) = 2 * (T * 2 ^ n) := by ring
    have hp : 0 ≤ T * 2 ^ n := mul_nonneg hT (by positivity)
    rw [e]
    by_cases h1 : T * 2 ^ n < c
    · by_cases h2 : c ≤ 2 * (T * 2 ^ n)
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right (by linarith)]
        ring
      · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), ite_eq_left (by linarith)]
        ring
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), ite_eq_right (by linarith)]
      ring

lemma split_sum {q : ℕ} (hq : 1 ≤ q) (g : DirichletCharacter ℂ q → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (n : ℕ) (hn : (q : ℝ) < T * 2 ^ n) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => T < (χ.conductor : ℝ)), g χ =
      ∑ i ∈ range n, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)), g χ := by
  rw [sum_filter]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  have hc : χ.conductor ≤ q := Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  have hc' : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hc
  rw [pt_split (χ.conductor : ℝ) T (g χ) hT n, ite_eq_right (by linarith), add_zero]

theorem tailFirstMoment_of_lsBody (h : TypeI.LsBody) : TypeIPlan.TailFirstMoment := by
  intro K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨CL, xL, hL⟩ := h K0 θ cA hK0 hθ0 hθ1 hcA
  refine ⟨5 * max CL 1, max xL 3, by positivity, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx X hX f ξ γ lo hi hB hξ hγ hlo hhi
  have hxL : xL ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hf1 : (1 : ℝ) ≤ f := hB.1
  have hf0 : (0 : ℝ) < f := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log x with hLdef
  set Q := ⌊x ^ (9 / 20 : ℝ)⌋₊ with hQ
  set T := f ^ (1 / 10 : ℝ) with hTdef
  have hT1 : (1 : ℝ) ≤ T := Real.one_le_rpow hf1 (by norm_num)
  have hT0 : (0 : ℝ) < T := by linarith
  set I := Nat.log 2 Q + 1 with hI
  have hQI : (Q : ℝ) < T * 2 ^ I := by
    have h1 : Q < 2 ^ I := Nat.lt_pow_succ_log_self (by norm_num) Q
    have h2 : (Q : ℝ) < (2 : ℝ) ^ I := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ I ≤ T * 2 ^ I := le_mul_of_one_le_left (by positivity) hT1
    linarith
  -- the block bound from LsBody
  have hblock : ∀ i : ℕ,
      ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ ≤
        max CL 1 * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
    intro i
    have hR : (1 : ℝ) ≤ T * 2 ^ i := le_trans hT1 (le_mul_of_one_le_right hT0.le (one_le_pow₀ (by norm_num)))
    have := hL x hxL X hX f (T * 2 ^ i) ξ γ lo hi hB hR hξ hγ hlo hhi
    refine le_trans this ?_
    have hnn : 0 ≤ x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
      have : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0.le _
      have : 0 ≤ (T * 2 ^ i)⁻¹ := by positivity
      positivity
    have e1 : CL * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) =
        CL * (x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)))) := by ring
    have e2 : max CL 1 * x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) =
        max CL 1 * (x * L ^ (3 : ℝ) * ((T * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  -- split the conductor range
  have hsplit :
      ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T < (χ.conductor : ℝ)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ =
      ∑ i ∈ range I, ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun χ => T * 2 ^ i < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * (T * 2 ^ i)),
          ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have hjQ : ((j + 1 : ℕ) : ℝ) < T * 2 ^ I := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hj
      linarith
    rw [split_sum (q := j + 1) (by omega) _ T hT0.le I hjQ, mul_sum]
  -- numeric bounds
  have hfT : f ^ (-(1 / 2 : ℝ)) ≤ T⁻¹ := by
    rw [hTdef, ← Real.rpow_neg hf0.le]
    exact Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
  have hgeo : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ ≤ 2 * T⁻¹ := by
    have : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ = T⁻¹ * ∑ i ∈ range I, (1 / (2 : ℝ)) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_inv, one_div, inv_pow]
    rw [this]
    have h2 := sum_geometric_two_le I
    have : 0 ≤ T⁻¹ := by positivity
    nlinarith
  have hIL : (I : ℝ) ≤ 3 * L := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hk : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ L := by
      by_cases hQ0 : Q = 0
      · rw [hQ0]; simp; linarith
      · have hpow : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 hQ0
        have hpow' : ((2 : ℝ) ^ Nat.log 2 Q) ≤ (Q : ℝ) := by exact_mod_cast hpow
        have hQx : (Q : ℝ) ≤ x := by
          have a1 : (Q : ℝ) ≤ x ^ (9 / 20 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
          have a2 : x ^ (9 / 20 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_one] at a2
          linarith
        have := Real.log_le_log (by positivity) (le_trans hpow' hQx)
        rw [Real.log_pow] at this
        linarith
    have : (Nat.log 2 Q : ℝ) ≤ 2 * L := by nlinarith
    rw [hI]; push_cast; linarith
  -- assemble
  rw [hsplit]
  have hsum := sum_le_sum (fun i (_ : i ∈ range I) => hblock i)
  refine le_trans hsum ?_
  have hL3 : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hM : 0 ≤ max CL 1 * x * L ^ (3 : ℝ) := by
    have : 0 ≤ max CL 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hTinv : 0 ≤ T⁻¹ := by positivity
  have hbr : ∑ i ∈ range I, (T * 2 ^ i)⁻¹ + (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ 5 * L * T⁻¹ := by
    have : (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ 3 * L * T⁻¹ := by
      have hI0 : (0 : ℝ) ≤ I := by positivity
      calc (I : ℝ) * f ^ (-(1 / 2 : ℝ)) ≤ (I : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_left hfT hI0
        _ ≤ 3 * L * T⁻¹ := mul_le_mul_of_nonneg_right hIL hTinv
    nlinarith
  have hfinal : f ^ (-(1 / 10 : ℝ)) = T⁻¹ := by rw [hTdef, Real.rpow_neg hf0.le]
  have h4 : L ^ (4 : ℝ) = L ^ (3 : ℝ) * L := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  rw [hfinal, h4]
  calc max CL 1 * x * L ^ (3 : ℝ) *
        (∑ i ∈ range I, (T * 2 ^ i)⁻¹ + (I : ℝ) * f ^ (-(1 / 2 : ℝ)))
      ≤ max CL 1 * x * L ^ (3 : ℝ) * (5 * L * T⁻¹) := mul_le_mul_of_nonneg_left hbr hM
    _ = 5 * max CL 1 * x * (L ^ (3 : ℝ) * L) * T⁻¹ := by ring

end Audit885T

-- TotientBridge890

namespace Price890

open Finset

/-- The precise arithmetic kernel intended for TotientLog. This definition
is local pricing material, not a new frozen stage definition. -/
noncomputable def totientKernel (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) ^ (2 : ℕ) /
    ((n : ℝ) * (n.totient : ℝ))

/-- Finite arithmetic identity used by the analytic bridge; proved in TotientIdentity890. -/
def TotientConvolution : Prop :=
  ∀ Q : ℕ, ∑ j ∈ range Q, 1 / ((j + 1).totient : ℝ) =
    ∑ d ∈ Icc 1 Q, totientKernel d * (harmonic (Q / d) : ℝ)

/-- Analytic reduction with its arithmetic hypotheses exposed. TotientIdentity890
instantiates both hypotheses and proves the closed frozen target. -/
theorem totientLog_of_convolution (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a)
    (hconv : ∀ Q : ℕ, ∑ j ∈ range Q, 1 / ((j + 1).totient : ℝ) =
      ∑ d ∈ Icc 1 Q, a d * (harmonic (Q / d) : ℝ)) : TypeIPlan.TotientLog := by
  refine ⟨1 + ∑' n, a n, ?_, ?_⟩
  · have hts : 0 ≤ ∑' n, a n := tsum_nonneg ha
    linarith
  · intro Q
    rw [hconv]
    have hlog : 0 ≤ 1 + Real.log ((Q : ℝ) + 1) := by
      have : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by
        have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
        linarith)
      linarith
    have hh : ∀ d : ℕ, (harmonic (Q / d) : ℝ) ≤ 1 + Real.log ((Q : ℝ) + 1) := by
      intro d
      have hm : harmonic (Q / d) ≤ harmonic (Q + 1) := by
        unfold harmonic
        apply sum_le_sum_of_subset_of_nonneg (range_mono
          ((Nat.div_le_self Q d).trans (Nat.le_succ Q)))
        intro n hn hn'
        positivity
      have hm' : (harmonic (Q / d) : ℝ) ≤ (harmonic (Q + 1) : ℝ) := by exact_mod_cast hm
      exact hm'.trans (by simpa using harmonic_le_one_add_log (Q + 1))
    calc
      _ ≤ ∑ d ∈ Icc 1 Q, a d * (1 + Real.log ((Q : ℝ) + 1)) := by
        exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hh d) (ha d))
      _ = (∑ d ∈ Icc 1 Q, a d) * (1 + Real.log ((Q : ℝ) + 1)) := by rw [sum_mul]
      _ ≤ (1 + ∑' n, a n) * (1 + Real.log ((Q : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hsum : ∑ d ∈ Icc 1 Q, a d ≤ ∑' n, a n :=
          hs.sum_le_tsum (Icc 1 Q) (fun n hn => ha n)
        linarith

lemma totientKernel_nonneg (n : ℕ) : 0 ≤ totientKernel n := by
  unfold totientKernel
  positivity

theorem totientLog_of_summable_convolution (hconv : TotientConvolution)
    (hs : Summable totientKernel) : TypeIPlan.TotientLog :=
  totientLog_of_convolution totientKernel totientKernel_nonneg hs hconv

end Price890

-- TotientLower890

namespace Price890

lemma totient_square_bounds (n : ℕ) :
    (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => norm_num
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ k := one_le_pow₀ hp.one_lt.le
      have hxx : p ^ k ≤ (p ^ k) ^ 2 := by
        calc
          p ^ k = p ^ k * 1 := by simp
          _ ≤ p ^ k * p ^ k := Nat.mul_le_mul_left _ hx
          _ = _ := by rw [pow_two]
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro ho
          have ho2 := (Nat.odd_pow_iff (by omega : k + 1 ≠ 0)).mp ho
          norm_num at ho2
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith [hxx]
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpp : p ≤ (p - 1) ^ 2 := by
          calc
            p ≤ 2 * (p - 1) := by omega
            _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = _ := by rw [pow_two]
        have hb : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          calc
            p ^ (k + 1) = p ^ k * p := by rw [pow_succ]
            _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hpp
            _ ≤ (p ^ k) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hxx
            _ = _ := by rw [mul_pow]
        exact ⟨fun _ => hb, by omega⟩
  | coprime a b ha hb hab hia hib =>
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · intro ho
      exact Nat.mul_le_mul (hia.1 (Nat.odd_mul.mp ho).1) (hib.1 (Nat.odd_mul.mp ho).2)
    · have hoe : Odd a ∨ Odd b := by
        by_contra h
        push Not at h
        have hda : 2 ∣ a := even_iff_two_dvd.mp h.1
        have hdb : 2 ∣ b := even_iff_two_dvd.mp h.2
        have hd : 2 ∣ 1 := by simpa [hab.gcd_eq_one] using Nat.dvd_gcd hda hdb
        norm_num at hd
      rcases hoe with hoa | hob
      · have h := Nat.mul_le_mul (hia.1 hoa) hib.2
        nlinarith
      · have h := Nat.mul_le_mul hia.2 (hib.1 hob)
        nlinarith

lemma totient_square_lower (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2

end Price890

-- TotientSummable890

namespace Price890

lemma totientKernel_le (n : ℕ) :
    totientKernel n ≤ 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  by_cases hn : n = 0
  · simp [hn, totientKernel]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpR : (0 : ℝ) < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsq : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
    exact_mod_cast totient_square_lower n
  have hroot : Real.sqrt (n : ℝ) ≤ 2 * (n.totient : ℝ) := by
    nlinarith [Real.sq_sqrt hnR.le, Real.sqrt_nonneg (n : ℝ)]
  have hmu : (ArithmeticFunction.moebius n : ℝ) ^ (2 : ℕ) ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  have he : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hnR _ _).symm
      _ = _ := by norm_num
  calc
    totientKernel n ≤ 1 / ((n : ℝ) * n.totient) := by
      exact div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hroot hnR.le
    _ = _ := by rw [he]; ring

lemma totientKernel_summable : Summable totientKernel := by
  have hs : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  exact Summable.of_nonneg_of_le totientKernel_nonneg totientKernel_le hs

theorem totientLog_of_identity (hconv : TotientConvolution) : TypeIPlan.TotientLog :=
  totientLog_of_summable_convolution hconv totientKernel_summable

end Price890

-- Certificates890

namespace Price890

theorem weightCertificate (r q t : Real) (hr : Not (r = 0)) (ht : Not (t = 0)) : r^(-1 : Int)*(q/t)-1/t = (q-r)/(r*t) := by simp only [zpow_neg_one]; field_simp [hr, ht]

theorem primeReciprocalCertificate (p x : Real) (hp : Not (p = 0)) (hp1 : Not (p - 1 = 0)) (hx : Not (x = 0)) : 1 / (x * p) + 1 / (p * (p - 1)) * (1 / x) = 1 / (x * (p - 1)) := by field_simp [hp, hp1, hx]; ring

theorem wrongDyadicFactor : (4100 : Real) < 6400 := by norm_num

theorem holderHalfFails : (1/2 : Real) * (1 : Real) ^ (1/3 : Real) * (1 : Real) ^ (2/3 : Real) < 1 := by norm_num

theorem totientSquareNeedsConstant : Nat.totient 2 ^ 2 < 2 := by rw [Nat.totient_prime Nat.prime_two]; norm_num

end Price890

-- TotientIdentity890

namespace Price890

open Finset ArithmeticFunction

noncomputable def kernelAF : ArithmeticFunction ℝ :=
  ⟨totientKernel, by simp [totientKernel]⟩
noncomputable def invNatAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n : ℝ), by simp⟩
noncomputable def invPhiAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n.totient : ℝ), by simp⟩

@[simp] lemma kernelAF_apply (n : ℕ) : kernelAF n = totientKernel n := rfl
@[simp] lemma invNatAF_apply (n : ℕ) : invNatAF n = 1 / (n : ℝ) := rfl
@[simp] lemma invPhiAF_apply (n : ℕ) : invPhiAF n = 1 / (n.totient : ℝ) := rfl

lemma kernelAF_multiplicative : kernelAF.IsMultiplicative := by
  constructor
  · norm_num [totientKernel]
  · intro m n hmn
    simp only [kernelAF_apply, totientKernel,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
      Nat.totient_mul hmn, Nat.cast_mul, Int.cast_mul, mul_pow,
      div_eq_mul_inv, mul_inv_rev]
    ring

lemma invNatAF_multiplicative : invNatAF.IsMultiplicative := by
  constructor
  · norm_num
  · intro m n hmn
    simp [div_eq_mul_inv, mul_comm]

lemma invPhiAF_multiplicative : invPhiAF.IsMultiplicative := by
  constructor
  · norm_num
  · intro m n hmn
    simp [Nat.totient_mul hmn, div_eq_mul_inv, mul_comm]

lemma kernel_prime_high (p j : ℕ) (hp : p.Prime) : kernelAF (p ^ (j + 2)) = 0 := by
  simp only [kernelAF_apply, totientKernel]
  rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp

lemma kernel_convolution : kernelAF * invNatAF = invPhiAF := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (kernelAF_multiplicative.mul invNatAF_multiplicative) _ invPhiAF_multiplicative).mpr
  intro p k hp
  cases k with
  | zero => simp [totientKernel]
  | succ k =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => kernelAF a * invNatAF b),
      Nat.sum_divisors_prime_pow hp]
    rw [sum_range_succ', sum_range_succ']
    have htail : ∑ i ∈ range k,
        kernelAF (p ^ (i + 1 + 1)) * invNatAF (p ^ (k + 1) / p ^ (i + 1 + 1)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [show i + 1 + 1 = i + 2 by omega, kernel_prime_high p i hp, zero_mul]
    rw [htail]
    simp only [Nat.pow_zero, Nat.pow_one, Nat.div_one, zero_add,
      kernelAF_apply, invNatAF_apply, invPhiAF_apply, totientKernel,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_one, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp]
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpR1 : (p : ℝ) - 1 ≠ 0 := by
      have h : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      linarith
    have hx : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hpR
    push_cast
    rw [Nat.cast_sub hp.one_lt.le]
    push_cast
    rw [pow_succ]
    simpa [add_comm, mul_comm, pow_succ] using
      primeReciprocalCertificate (p : ℝ) ((p : ℝ) ^ k) hpR hpR1 hx

lemma rangeSuccSum (Q : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range Q, f (j + 1) = ∑ n ∈ Ioc 0 Q, f n := by
  apply sum_bij (fun (j : ℕ) _ => j + 1)
  · intro j hj
    simp only [mem_range, mem_Ioc] at hj ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro n hn
    simp only [mem_Ioc] at hn
    refine ⟨n - 1, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro j hj
    rfl

lemma harmonic_as_Ioc (Q : ℕ) :
    (harmonic Q : ℝ) = ∑ n ∈ Ioc 0 Q, invNatAF n := by
  simpa [harmonic, invNatAF_apply, one_div] using
    rangeSuccSum Q (fun n => (n : ℝ)⁻¹)

lemma totientConvolution : TotientConvolution := by
  intro Q
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum kernelAF invNatAF Q
  rw [kernel_convolution] at h
  simp only [kernelAF_apply, invPhiAF_apply, ← harmonic_as_Ioc] at h
  have heq : Ioc 0 Q = Icc 1 Q := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [heq] at h
  convert h using 1
  rw [← heq]
  exact rangeSuccSum Q (fun n => 1 / (n.totient : ℝ))

theorem totientLog : TypeIPlan.TotientLog := totientLog_of_identity totientConvolution

end Price890

-- Weighted908

/-!
WeightedTail (n31) from LsBody (n12), HolderStep (n22), ConductorMoments (n28) and
TailFirstMoment (n30). proof module, unit. Fresh namespace `Price908`.

Route (n42, steps P6-P8): with T = f^(1/10) and n the least index with T ≤ R0 * 2^n
(`Nat.find`), S = R0 * 2^n lies in [T, 2T]. The exact split
 tail(R0) = ∑_{i<n} chunk(R0 * 2^i) + tail(S)
gives ‖tail(R0)‖ ≤ ∑_{i<n} ‖chunk(R0 * 2^i)‖ + ‖tail(S)‖. Each chunk has R0 * 2^i < T, so
LsBody's f^(-1/2) is at most 1/(R0 * 2^i); HolderStep with ConductorMoments (a) gives
M x L^((E+6)/3) (R0 * 2^i)^(-1/3), and the sum over i is geometric in 2^(-1/3) ≤ 4/5.
The last tail uses ConductorMoments (b) at S ≤ 2T and TailFirstMoment (characters with
conductor above S are among those above T): M x L^((E+8)/3) T^(-1/3) ≤ ... R0^(-1/3).
D = (E+8)/3 is chosen right after ConductorMoments' E(k), before K0.
-/

namespace Price908

open Finset TypeI TypeIPlan Dirty

/-- Reindex `Icc 1 Q` as `range Q`, `y = j + 1`. -/
lemma sum_Icc_one_eq_range (Q : ℕ) (F : ℕ → ℝ) :
    ∑ y ∈ Icc 1 Q, F y = ∑ j ∈ range Q, F (j + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

/-- HolderStep, read on `range Q` with modulus `j + 1`. -/
lemma holder_range (hH : TypeIPlan.HolderStep) (Q k : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * g j ≤
      (∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ (3 : ℕ) * g j) ^ (1 / 3 : ℝ) *
        (∑ j ∈ range Q, g j) ^ (2 / 3 : ℝ) := by
  have h := hH Q k (fun y => g (y - 1)) (fun y _ => hg _)
  simp only [sum_Icc_one_eq_range, Nat.add_sub_cancel] at h
  exact h

/-- The exponent algebra: a ≤ u R L^α and b ≤ u L^β R⁻¹ give
a^(1/3) b^(2/3) ≤ u L^((α + 2β)/3) R^(-1/3). -/
lemma rpow_combine (u R L α β a b : ℝ) (hu : 0 < u) (hR : 0 < R) (hL : 0 < L)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ u * R * L ^ α) (hb : b ≤ u * L ^ β * R⁻¹) :
    a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ) ≤ u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by
  have hLa : 0 ≤ L ^ α := Real.rpow_nonneg hL.le _
  have hLb : 0 ≤ L ^ β := Real.rpow_nonneg hL.le _
  have h1 : a ^ (1 / 3 : ℝ) ≤ (u * R * L ^ α) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow ha0 ha (by norm_num)
  have h2 : b ^ (2 / 3 : ℝ) ≤ (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hb0 hb (by norm_num)
  have eu : u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = u := by
    rw [← Real.rpow_add hu]; norm_num
  have eL : L ^ (α * (1 / 3)) * L ^ (β * (2 / 3)) = L ^ ((α + 2 * β) / 3) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have eR : R ^ (1 / 3 : ℝ) * (R ^ (2 / 3 : ℝ))⁻¹ = R ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR]; norm_num
  have e : (u * R * L ^ α) ^ (1 / 3 : ℝ) * (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) =
      u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hLa, Real.mul_rpow hu.le hR.le,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hR.le), Real.mul_rpow hu.le hLb,
      ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le, Real.inv_rpow hR.le]
    calc u ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) * L ^ (α * (1 / 3)) *
          (u ^ (2 / 3 : ℝ) * L ^ (β * (2 / 3)) * (R ^ (2 / 3 : ℝ))⁻¹)
        = (u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ)) * (L ^ (α * (1 / 3)) * L ^ (β * (2 / 3))) *
            (R ^ (1 / 3 : ℝ) * (R ^ (2 / 3 : ℝ))⁻¹) := by ring
      _ = u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := by rw [eu, eL, eR]
  calc a ^ (1 / 3 : ℝ) * b ^ (2 / 3 : ℝ)
      ≤ (u * R * L ^ α) ^ (1 / 3 : ℝ) * (u * L ^ β * R⁻¹) ^ (2 / 3 : ℝ) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hb0 _) (Real.rpow_nonneg (by positivity) _)
    _ = u * L ^ ((α + 2 * β) / 3) * R ^ (-(1 / 3 : ℝ)) := e

/-- The exact one-step split of a tail: conductors in (R, 2R] and above 2R. -/
lemma tail_eq_chunk_add (X : Data) (R : ℝ) (hR : 0 ≤ R) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) :
    tail X R ν ξ γ lo hi j = chunk X R ν ξ γ lo hi j + tail X (2 * R) ν ξ γ lo hi j := by
  unfold tail chunk
  rw [← mul_add]
  congr 1
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases h1 : R < (χ.conductor : ℝ)
  · by_cases h2 : (χ.conductor : ℝ) ≤ 2 * R
    · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right (by linarith), add_zero]
    · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), ite_eq_left (by linarith), zero_add]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), ite_eq_right (by linarith), add_zero]

/-- Iterated split, as a norm inequality (no monotonicity of complex tails is used). -/
lemma norm_tail_le_split (X : Data) (R0 : ℝ) (hR0 : 0 ≤ R0) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) (n : ℕ) :
    ‖tail X R0 ν ξ γ lo hi j‖ ≤
      ∑ i ∈ range n, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
        ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 ≤ R0 * 2 ^ n := mul_nonneg hR0 (by positivity)
    have e := tail_eq_chunk_add X (R0 * 2 ^ n) hp ν ξ γ lo hi j
    have e2 : R0 * 2 ^ (n + 1) = 2 * (R0 * 2 ^ n) := by ring
    have h3 : ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ ≤
        ‖chunk X (R0 * 2 ^ n) ν ξ γ lo hi j‖ + ‖tail X (2 * (R0 * 2 ^ n)) ν ξ γ lo hi j‖ := by
      rw [e]; exact norm_add_le _ _
    rw [sum_range_succ, e2]
    linarith

/-- The norm of `1/φ(j+1)` as a complex number. -/
lemma norm_inv_totient (j : ℕ) :
    ‖(1 / (((j + 1).totient : ℝ) : ℂ))‖ = 1 / ((j + 1).totient : ℝ) := by
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- A complex character sum with weights `conj (χ ν)` is bounded by the sum of norms. -/
lemma norm_weighted_le (j : ℕ) (s : Finset (DirichletCharacter ℂ (j + 1))) (ν : ℤ)
    (S : DirichletCharacter ℂ (j + 1) → ℂ) :
    ‖(1 / (((j + 1).totient : ℝ) : ℂ)) *
        ∑ χ ∈ s, (starRingEnd ℂ) (χ (ν : ZMod (j + 1))) * S χ‖ ≤
      (1 / ((j + 1).totient : ℝ)) * ∑ χ ∈ s, ‖S χ‖ := by
  rw [norm_mul, norm_inv_totient]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun χ _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  calc ‖χ (ν : ZMod (j + 1))‖ * ‖S χ‖ ≤ 1 * ‖S χ‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
    _ = ‖S χ‖ := one_mul _

lemma norm_chunk_le (X : Data) (R : ℝ) (ν : ℤ) (ξ γ : ℕ → ℂ) (lo hi j : ℕ) :
    ‖chunk X R ν ξ γ lo hi j‖ ≤ (1 / ((j + 1).totient : ℝ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
        ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
  norm_weighted_le j _ ν _

/-- The last tail above S ≥ T is bounded by the absolute mass above T. -/
lemma norm_tail_le_abs (X : Data) (S T : ℝ) (hTS : T ≤ S) (ν : ℤ) (ξ γ : ℕ → ℂ)
    (lo hi j : ℕ) :
    ‖tail X S ν ξ γ lo hi j‖ ≤ (1 / ((j + 1).totient : ℝ)) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun χ => T < (χ.conductor : ℝ)),
        ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ := by
  refine le_trans (norm_weighted_le j _ ν _) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    rw [mem_filter] at hχ ⊢
    exact ⟨hχ.1, lt_of_le_of_lt hTS hχ.2⟩
  · intro χ _ _
    exact norm_nonneg _

/-- The geometric sum in 2^(-1/3): at most 5. -/
lemma geom_third_le (n : ℕ) :
    ∑ i ∈ range n, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i ≤ 5 := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq3 : q ^ 3 = 1 / 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hq45 : q ≤ 4 / 5 := by
    by_contra hc
    push Not at hc
    have : (4 / 5 : ℝ) ^ 3 < q ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    rw [hq3] at this
    norm_num at this
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq0 hq1
  rw [← range_eq_Ico, pow_zero] at hg
  refine le_trans hg ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- (R0 * 2^i)^(-1/3) = R0^(-1/3) * (2^(-1/3))^i. -/
lemma rpow_dyadic (R0 : ℝ) (hR0 : 0 ≤ R0) (i : ℕ) :
    (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) = R0 ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i := by
  rw [Real.mul_rpow hR0 (by positivity), ← Real.rpow_natCast (2 : ℝ) i,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm (i : ℝ)]

/-- n12 + n22 + n28 + n30 ⟹ n31, with D = (E + 8)/3 where E is ConductorMoments' exponent. -/
theorem weightedTail_of (h12 : TypeI.LsBody) (h22 : TypeIPlan.HolderStep)
    (h28 : TypeIPlan.ConductorMoments) (h30 : TypeIPlan.TailFirstMoment) :
    TypeIPlan.WeightedTail := by
  intro k hk
  obtain ⟨E, hE0, hE⟩ := h28 k hk
  refine ⟨(E + 8) / 3, div_nonneg (by linarith) (by norm_num), ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CM, xM, -, -, hM⟩ := hE K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CL, xL, hL⟩ := h12 K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨CT, xT, -, -, hT⟩ := h30 K0 θ cA hK0 hθ0 hθ1 hcA
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * (|CM| + |CL| + |CT| + 1) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hCM2 : 2 * |CM| ≤ M := by
    have := abs_nonneg CL; have := abs_nonneg CT; rw [hMdef]; linarith
  have hCL2 : 2 * |CL| ≤ M := by
    have := abs_nonneg CM; have := abs_nonneg CT; rw [hMdef]; linarith
  have hCTM : CT ≤ M := by
    have := abs_nonneg CM; have := abs_nonneg CL; have := le_abs_self CT; rw [hMdef]; linarith
  refine ⟨6 * M, max (max xM xL) (max xT 3), by positivity,
    le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro x hx X hX f R0 ξ γ lo hi hB hV hR1 hRf hξ hγ hlo hhi
  have hxM : xM ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxL : xL ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxT : xT ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hf1 : (1 : ℝ) ≤ f := hB.1
  have hf0 : (0 : ℝ) < f := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : (0 : ℝ) < Real.log x := by linarith
  have hMx : 0 < M * x := mul_pos hM0 hx0
  have hR00 : (0 : ℝ) < R0 := by linarith
  obtain ⟨hMa, hMb⟩ := hM x hxM X hX f ξ γ lo hi hB hV hξ hγ hlo hhi
  set L := Real.log x with hLdef
  set Q := ⌊x ^ (9 / 20 : ℝ)⌋₊ with hQdef
  set T := f ^ (1 / 10 : ℝ) with hTdef
  have hT1 : (1 : ℝ) ≤ T := Real.one_le_rpow hf1 (by norm_num)
  have hT0 : (0 : ℝ) < T := by linarith
  -- the stopping index: the least n with T ≤ R0 * 2^n
  have hex : ∃ n : ℕ, T ≤ R0 * 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have : (2 : ℝ) ^ n ≤ R0 * 2 ^ n := le_mul_of_one_le_left (by positivity) hR1
    linarith
  obtain ⟨n, hS, hlt⟩ : ∃ n : ℕ, T ≤ R0 * 2 ^ n ∧ ∀ i < n, R0 * 2 ^ i < T :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => lt_of_not_ge (Nat.find_min hex hi)⟩
  have hS2 : R0 * 2 ^ n ≤ 2 * T := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, mul_one]; linarith
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h1 := hlt m (by omega)
      have e : R0 * 2 ^ (m + 1) = 2 * (R0 * 2 ^ m) := by ring
      rw [hm, e]
      linarith
  have hSge1 : (1 : ℝ) ≤ R0 * 2 ^ n := le_trans hT1 hS
  have hS0 : (0 : ℝ) < R0 * 2 ^ n := by linarith
  -- each complete chunk below T
  have hchunk : ∀ i < n,
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ ≤
        M * x * L ^ ((E + 2 * 3) / 3) * (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) := by
    intro i hin
    have hRi1 : (1 : ℝ) ≤ R0 * 2 ^ i :=
      le_trans hR1 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
    have hRi0 : (0 : ℝ) < R0 * 2 ^ i := by linarith
    have hRiT : R0 * 2 ^ i < T := hlt i hin
    refine le_trans (holder_range h22 Q k (fun j => ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖)
      (fun j => norm_nonneg _)) ?_
    refine rpow_combine (M * x) (R0 * 2 ^ i) L E 3 _ _ hMx hRi0 hlog0 ?_ ?_ ?_ ?_
    · exact sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)
    · exact sum_nonneg fun j _ => norm_nonneg _
    · refine le_trans (hMa (R0 * 2 ^ i) hRi1) ?_
      have hLE : 0 ≤ L ^ E := Real.rpow_nonneg hlog0.le E
      have hnn : 0 ≤ x * (R0 * 2 ^ i) * L ^ E := mul_nonneg (mul_nonneg hx0.le hRi0.le) hLE
      have hCMle : CM ≤ M := by have := le_abs_self CM; have := abs_nonneg CM; linarith
      calc CM * x * (R0 * 2 ^ i) * L ^ E = CM * (x * (R0 * 2 ^ i) * L ^ E) := by ring
        _ ≤ M * (x * (R0 * 2 ^ i) * L ^ E) := mul_le_mul_of_nonneg_right hCMle hnn
        _ = M * x * (R0 * 2 ^ i) * L ^ E := by ring
    · have hLs := hL x hxL X hX f (R0 * 2 ^ i) ξ γ lo hi hB hRi1 hξ hγ hlo hhi
      have hfR : f ^ (-(1 / 2 : ℝ)) ≤ (R0 * 2 ^ i)⁻¹ := by
        rw [Real.rpow_neg hf0.le]
        apply inv_anti₀ hRi0
        have : T ≤ f ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
        linarith
      have hL3 : 0 ≤ L ^ (3 : ℝ) := Real.rpow_nonneg hlog0.le _
      have hfp : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0.le _
      have hRinv : 0 ≤ (R0 * 2 ^ i)⁻¹ := inv_nonneg.mpr hRi0.le
      have hxL3 : 0 ≤ x * L ^ (3 : ℝ) := mul_nonneg hx0.le hL3
      have h1 : (R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ)) ≤ 2 * (R0 * 2 ^ i)⁻¹ := by linarith
      calc ∑ j ∈ range Q, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖
          ≤ ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                  (fun χ => R0 * 2 ^ i < (χ.conductor : ℝ) ∧
                    (χ.conductor : ℝ) ≤ 2 * (R0 * 2 ^ i)),
                ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
            sum_le_sum fun j _ => norm_chunk_le X _ ν ξ γ lo hi j
        _ ≤ CL * x * L ^ (3 : ℝ) * ((R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := hLs
        _ = CL * (x * L ^ (3 : ℝ)) * ((R0 * 2 ^ i)⁻¹ + f ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ |CL| * (x * L ^ (3 : ℝ)) * (2 * (R0 * 2 ^ i)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self CL) hxL3) h1
              (add_nonneg hRinv hfp) (mul_nonneg (abs_nonneg CL) hxL3)
        _ = (2 * |CL|) * (x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹) := by ring
        _ ≤ M * (x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹) :=
            mul_le_mul_of_nonneg_right hCL2 (mul_nonneg hxL3 hRinv)
        _ = M * x * L ^ (3 : ℝ) * (R0 * 2 ^ i)⁻¹ := by ring
  -- the whole tail above S = R0 * 2^n ∈ [T, 2T]
  have htailS :
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ ≤
        M * x * L ^ ((E + 2 * 4) / 3) * T ^ (-(1 / 3 : ℝ)) := by
    refine le_trans (holder_range h22 Q k (fun j => ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖)
      (fun j => norm_nonneg _)) ?_
    refine rpow_combine (M * x) T L E 4 _ _ hMx hT0 hlog0 ?_ ?_ ?_ ?_
    · exact sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)
    · exact sum_nonneg fun j _ => norm_nonneg _
    · refine le_trans (hMb (R0 * 2 ^ n) hSge1) ?_
      have hLE : 0 ≤ L ^ E := Real.rpow_nonneg hlog0.le E
      calc CM * x * (R0 * 2 ^ n) * L ^ E ≤ |CM| * x * (2 * T) * L ^ E := by
            apply mul_le_mul_of_nonneg_right _ hLE
            exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self CM) hx0.le) hS2 hS0.le
              (mul_nonneg (abs_nonneg CM) hx0.le)
        _ = (2 * |CM|) * (x * T * L ^ E) := by ring
        _ ≤ M * (x * T * L ^ E) :=
            mul_le_mul_of_nonneg_right hCM2 (mul_nonneg (mul_nonneg hx0.le hT0.le) hLE)
        _ = M * x * T * L ^ E := by ring
    · have hTF := hT x hxT X hX f ξ γ lo hi hB hξ hγ hlo hhi
      have hfT : f ^ (-(1 / 10 : ℝ)) = T⁻¹ := by rw [hTdef, Real.rpow_neg hf0.le]
      have hL4 : 0 ≤ L ^ (4 : ℝ) := Real.rpow_nonneg hlog0.le _
      have hTinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT0.le
      calc ∑ j ∈ range Q, ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖
          ≤ ∑ j ∈ range Q, (1 / ((j + 1).totient : ℝ)) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                  (fun χ => T < (χ.conductor : ℝ)),
                ‖∑ N ∈ Icc lo hi, Fb X ξ γ N * χ (N : ZMod (j + 1))‖ :=
            sum_le_sum fun j _ => norm_tail_le_abs X _ T hS ν ξ γ lo hi j
        _ ≤ CT * x * L ^ (4 : ℝ) * f ^ (-(1 / 10 : ℝ)) := hTF
        _ = CT * (x * L ^ (4 : ℝ) * T⁻¹) := by rw [hfT]; ring
        _ ≤ M * (x * L ^ (4 : ℝ) * T⁻¹) :=
            mul_le_mul_of_nonneg_right hCTM (mul_nonneg (mul_nonneg hx0.le hL4) hTinv)
        _ = M * x * L ^ (4 : ℝ) * T⁻¹ := by ring
  -- the exact split, summed with the weights tau_k
  have hsplit :
      ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖ ≤
        ∑ i ∈ range n, ∑ j ∈ range Q,
            (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
          ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
    calc ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖
        ≤ ∑ j ∈ range Q, (tau k (j + 1) : ℝ) *
            (∑ i ∈ range n, ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
              ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖) := by
          apply sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (norm_tail_le_split X R0 hR00.le ν ξ γ lo hi j n)
            (by positivity)
      _ = ∑ j ∈ range Q, ∑ i ∈ range n,
              (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
            ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          rw [mul_add, mul_sum]
      _ = ∑ i ∈ range n, ∑ j ∈ range Q,
              (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
            ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := by
          rw [sum_comm]
  -- assemble
  have hLD : 0 ≤ L ^ ((E + 8) / 3) := Real.rpow_nonneg hlog0.le _
  have hR0p : 0 ≤ R0 ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hR00.le _
  have hG : 0 ≤ M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (mul_nonneg hMx.le hLD) hR0p
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X R0 ν ξ γ lo hi j‖
      ≤ ∑ i ∈ range n, ∑ j ∈ range Q,
            (tau k (j + 1) : ℝ) * ‖chunk X (R0 * 2 ^ i) ν ξ γ lo hi j‖ +
          ∑ j ∈ range Q, (tau k (j + 1) : ℝ) * ‖tail X (R0 * 2 ^ n) ν ξ γ lo hi j‖ := hsplit
    _ ≤ ∑ i ∈ range n, M * x * L ^ ((E + 2 * 3) / 3) * (R0 * 2 ^ i) ^ (-(1 / 3 : ℝ)) +
          M * x * L ^ ((E + 2 * 4) / 3) * T ^ (-(1 / 3 : ℝ)) :=
        add_le_add (sum_le_sum fun i hin => hchunk i (mem_range.mp hin)) htailS
    _ ≤ ∑ i ∈ range n, M * x * L ^ ((E + 8) / 3) *
            (R0 ^ (-(1 / 3 : ℝ)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i) +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        apply add_le_add
        · apply sum_le_sum
          intro i _
          rw [rpow_dyadic R0 hR00.le i]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hR0p (pow_nonneg hq0 i))
          apply mul_le_mul_of_nonneg_left _ hMx.le
          exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
        · apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hR00 hRf (by norm_num))
            (Real.rpow_nonneg hT0.le _) (mul_nonneg hMx.le hLD)
          apply mul_le_mul_of_nonneg_left _ hMx.le
          exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    _ = M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) *
            ∑ i ∈ range n, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ i +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
    _ ≤ M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) * 5 +
          M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left (geom_third_le n) hG
        linarith
    _ = 6 * M * x * L ^ ((E + 8) / 3) * R0 ^ (-(1 / 3 : ℝ)) := by ring

end Price908

-- AuditTI

/-!
Outside audit of TypeI. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditTI

theorem n26 : TypeIPlan.ProgressionEstimate := ProgressionProof893.estimate893
theorem n11 : TypeI.ApBody := Audit885.apBody_of_progression n26
theorem n16 : TypeIPlan.Induced := TypeIPricing888.induced_local
theorem n17 : TypeIPlan.Separation := Sep897.separation
theorem n15 : TypeIPlan.LargeSieve := Price890.largeSieve
theorem n20 : TypeIPlan.LsDyadic := Price890.lsDyadic_of n15
theorem n23 : TypeIPlan.TotientLog := Price890.totientLog
theorem n19 : TypeIPins.Pins := PinsProof893.pins893
theorem n24 : TypeIPlan.LsReduction := Ls905.reduction n16 n17 n20 n23 n19
theorem n25 : TypeIPlan.LsAbsorption := LsAbsFable.lsAbsorption
theorem n12 : TypeI.LsBody := Audit885.lsBody_of_reduction_absorption n24 n25
theorem n18 : TypeIPlan.Orthogonality := TypeIPricing888.orthogonality_local
theorem n27 : TypeIPlan.ErrorIdentity := ErrorId900.errorIdentity_from_inputs n18 n16
theorem n22 : TypeIPlan.HolderStep := Price890.holderStep
theorem n28 : TypeIPlan.ConductorMoments := Conductor907.main n26
theorem n30 : TypeIPlan.TailFirstMoment := Audit885T.tailFirstMoment_of_lsBody n12
theorem n31 : TypeIPlan.WeightedTail := Price908.weightedTail_of n12 n22 n28 n30
theorem n13 : TypeI.TypeIBody := Audit885.typeIBody_of_errorIdentity_weightedTail n27 n31

end AuditTI

-- AuditTypeIFinal

namespace AuditTypeIFinal

theorem apBody : TypeI.ApBody := AuditTI.n11
theorem lsBody : TypeI.LsBody := AuditTI.n12
theorem typeIBody : TypeI.TypeIBody := AuditTI.n13

end AuditTypeIFinal

#print axioms AuditTypeIFinal.apBody
#print axioms AuditTypeIFinal.lsBody
#print axioms AuditTypeIFinal.typeIBody
