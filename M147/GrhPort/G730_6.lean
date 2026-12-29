module

public import GrhPort.G723_7
public import GrhPort.G482_10
public import GrhPort.G694_10
public import GrhPort.G675_8
public import GrhPort.G477_5
public import GrhPort.G649_10

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Determinant.AuxiliaryForms.LastPath
section GrhPort0

/-!
# The branching pairing and the periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`New.stdSpace`, and theta lifts become algebraic. Branching from `GL (n + 1)` to `GL n` for
interlacing parameters is an integral pairing with explicit bounds, so a period over the smaller
definite group is a constant times an integral of this pairing over the finite points. This gives
the finite sum `Ξ = New.Data.lastPathPeriod` to which all periods on the last path are proportional.
This is part of the construction of spanning forms on `U(Y_0)` with integral twisted lifts and
bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.Determinant.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `New.Exchange.IsBranchingPairing`: an integer matrix whose pairing is equivariant for block
  matrices, is bounded, and computes the period of two algebraic forms over the smaller definite
  group as a constant times the integral of the pairing of their values at finite points.
* `New.Exchange.exists_isBranchingPairing`: such a matrix exists. It is the branching matrix of
  `New.exists_branching_matrix` followed by the duality of `New.exists_isDualPairing_of_isHCParam`.
* `New.Data.exists_lastPathPeriod_mem_smul_norm_le`: for a path datum, `Ξ` is a sum of a controlled
  number of terms, each with the bound that holds for the pairings of the vectors reached by the
  lifts.
* `New.Data.isProportional_lastPathPeriod`: every period on the last path is a constant times `Ξ`
  divided by the index of the level `J(𝔪₀)` on `Y_m`, which differs from the index of `J(𝔪)` by a
  constant factor.

Notions from other files:
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `New.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `New.highestVector` for the parameter.
* `New.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `New.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

noncomputable section

/-! ## Branching pairing of interlacing weights of GL(n+1) and GL(n) -/

namespace New.Exchange

open Matrix Finset Fintype «GL» Space Seesaw Real
open NumberField (InfinitePlace)

section Interlacing

variable {Φ : Type} [Fintype Φ] {κ κ₀ : Φ → ℕ → ℕ} {e e₀ : Φ → ℤ}

/-- Row `i` of the diagram in rank `N` exceeds row `i + 1` by the number `κ τ (i + 1)` of columns
of height `i + 1`, if `i + 1 < N`. -/
lemma diagramWeight_eq_add_succ {N i : ℕ} (τ : Φ) (hi : i + 1 < N) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) =
      κ τ (i + 1) + diagramWeight (fun _ : Φ ↦ N) κ (τ, i + 1) := by
  have h_Ioo : Ioo i N = insert (i + 1) (Ioo (i + 1) N) := by grind
  rw [diagramWeight_apply, diagramWeight_apply, h_Ioo, sum_insert (by simp)]

/-- With the constant bound `N`, `diagramWeight` vanishes at `(τ, i)` whenever `N ≤ i + 1`. Only
columns of height `h < N` count, and no such `h` has `i < h`. -/
lemma diagramWeight_eq_zero_of_le_succ {N i : ℕ} (τ : Φ) (hi : N ≤ i + 1) :
    diagramWeight (fun _ : Φ ↦ N) κ (τ, i) = 0 := by
  simp [diagramWeight_apply, show Ioo i N = ∅ by grind]

/-- Let `l'` list twice the Harish-Chandra parameter of the weight `(κ, e)` of `GL n'` and `l` that
of the weight `(κ₀, e₀)` of `GL n`, where `#n' = #n + 1`. If `l` and `l'` interlace, then the
highest weights interlace: entry `q` of the highest weight of `(κ₀, e₀)` lies between the entries
`q + 1` and `q` of that of `(κ, e)`. An entry is the exponent of the determinant plus a row length
`diagramWeight`. -/
lemma add_diagramWeight_mem_Icc_of_interlace {n n' : Type} [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {l : Φ → n → ℤ} {l' : Φ → n' → ℤ}
    (hn : card n' = card n + 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ₀ e₀ l)
    (h_interlace : ∀ (w : Φ) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1)
    (w : Φ) {q : ℕ} (hq : q < card n) :
    (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
      Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
        (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q)) := by
  -- Take the index `i` at position `q` of `l w` and `j`, `j'` at positions `q`, `q + 1` of `l' w`.
  obtain ⟨i, hi_pos, hi_val, hi_count⟩ := hl.exists_decreasingPosition_eq w hq
  obtain ⟨j, hj_pos, hj_val, -⟩ := hl'.exists_decreasingPosition_eq w (q := q) (by lia)
  obtain ⟨j', -, hj'_val, hj'_count⟩ := hl'.exists_decreasingPosition_eq w (q := q + 1) (by lia)
  rw [decreasingPosition] at hi_pos hj_pos
  have h_upper : l w i ≤ l' w j := by
    by_contra! h_lt
    -- More than `q` entries of `l w`, but only `q` entries of `l' w`, would exceed `l' w j`.
    have h_many : q < #{k : n | l' w j < l w k} := hi_count _ h_lt
    linarith [(mem_Icc.1 (h_interlace w (l' w j))).1]
  have h_lower : l' w j' ≤ l w i := by
    by_contra! h_lt
    -- More than `q + 1` entries of `l' w`, but only `q` entries of `l w`, would exceed `l w i`.
    have h_many : q + 1 < #{k : n' | l w i < l' w k} := hj'_count _ h_lt
    linarith [(mem_Icc.1 (h_interlace w (l w i))).2]
  simp only [hi_val, hj_val, hj'_val, hcParameter] at h_upper h_lower
  rw [mem_Icc]
  lia

/-- Suppose that at each place `w : Φ` the highest weight of `(κ₀, e₀)` for `GL n` interlaces that
of `(κ, e)` for `GL n'`, where `#n' = #n + 1`. Here `boxes κ N` is the total over all places of the
boxes in the columns of height less than `N`: the sum of `h * κ w h` over `w : Φ` and `h < N`. Then
`κ₀` has, in this total, at most as many boxes in columns of height below `#n` as `κ` has in columns
of height below `#n'`. -/
lemma boxes_le_boxes_of_interlace {n n' : Type} [Fintype n] [Fintype n'] (hn : card n' = card n + 1)
    (h_interlace : ∀ w : Φ, ∀ q < card n,
      (e₀ w + diagramWeight (fun _ : Φ ↦ card n) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ card n') κ (w, q))) :
    boxes κ₀ (card n) ≤ boxes κ (card n') := by
  classical
  -- No height lies strictly between `#n` and `#n + 1`.
  have h_fits : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ := by grind
  rw [← FitsRanks.refl.sum_diagramWeight_eq_boxes, ← h_fits.sum_diagramWeight_eq_boxes]
  -- Each row of `κ₀` is at most the row of `κ` with the same number.
  refine sum_le_sum fun ⟨w, q, hq⟩ _ ↦ ?_
  have h_row : (e₀ w + diagramWeight (fun _ ↦ card n) κ₀ (w, q) : ℤ) ≤
      e w + diagramWeight (fun _ ↦ card n') κ (w, q) := (mem_Icc.1 (h_interlace w q hq)).2
  -- The last rows are empty, so the lower bound at the last entry compares the exponents.
  have h_exp : e w ≤ e₀ w := by
    simpa (disch := lia) [diagramWeight_eq_zero_of_le_succ] using
      (mem_Icc.1 (h_interlace w (card n - 1) (by lia))).1
  lia

/-- If the highest weight of `(κ₀, e₀)` in rank `N > 0` interlaces that of `(κ, e)` in rank `N + 1`,
then `κ₀` arises from `κ` by removing a horizontal strip: of the `κ τ q` columns of height `q`,
`γ τ q` lose a box and `κ₁ τ q` keep theirs, and the columns of height `N` that keep their box are
added to the exponent of the determinant. -/
lemma exists_add_eq_of_interlace {N : ℕ} (hN : 0 < N)
    (h_interlace : ∀ w : Φ, ∀ q < N,
      (e₀ w + diagramWeight (fun _ : Φ ↦ N) κ₀ (w, q) : ℤ) ∈
        Icc (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q + 1) : ℤ)
          (e w + diagramWeight (fun _ : Φ ↦ N + 1) κ (w, q))) :
    ∃ γ κ₁ : Φ → ℕ → ℕ,
      γ + κ₁ = κ ∧
      (∀ τ : Φ, ∀ q ∈ Ioo 0 N, κ₀ τ q = κ₁ τ q + γ τ (q + 1)) ∧
      ∀ τ : Φ, e₀ τ = e τ + κ₁ τ N := by
  -- `d τ q` is entry `q` of the highest weight `(κ₀, e₀)` less entry `q + 1` of `(κ, e)`; that
  -- many of the `κ τ (q + 1)` columns of height `q + 1` keep their box.
  let d (τ : Φ) (q : ℕ) : ℤ :=
    e₀ τ + diagramWeight (fun _ ↦ N) κ₀ (τ, q) - (e τ + diagramWeight (fun _ ↦ N + 1) κ (τ, q + 1))
  have hd (τ : Φ) (q : ℕ) (hq : q < N) : 0 ≤ d τ q ∧ d τ q ≤ κ τ (q + 1) := by
    simpa [d, diagramWeight_eq_add_succ τ (Nat.succ_lt_succ hq), sub_le_iff_le_add,
      add_left_comm] using h_interlace τ q hq
  let γ (τ : Φ) (q : ℕ) : ℕ := κ τ q - (d τ (q - 1)).toNat
  let κ₁ (τ : Φ) (q : ℕ) : ℕ := min (κ τ q) (d τ (q - 1)).toNat
  refine ⟨γ, κ₁, funext₂ fun τ q ↦ Nat.sub_add_min_cancel (κ τ q) _, fun τ q hq ↦ ?_, fun τ ↦ ?_⟩
  · obtain _ | q := q
    · simp at hq
    have hq_lt : q + 1 < N := (mem_Ioo.1 hq).2
    have h_diff : d τ q - d τ (q + 1) = κ₀ τ (q + 1) - κ τ (q + 2) := by
      simp only [d, diagramWeight_eq_add_succ τ hq_lt,
        diagramWeight_eq_add_succ τ (Nat.succ_lt_succ hq_lt)]
      lia
    simp only [γ, κ₁, add_tsub_cancel_right]
    grind [hd τ q, hd τ (q + 1)]
  · have h_diff : d τ (N - 1) = e₀ τ - e τ := by
      simp (disch := lia) [d, diagramWeight_eq_zero_of_le_succ]
    simp only [κ₁]
    grind [hd τ (N - 1)]

end Interlacing

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}

/-- Cauchy–Schwarz for a duality pairing. Let the integer matrix `A` be a duality (`IsDualPairing`)
between the weights `(κ', e')` and `(κ, e)` of `GL n` for the doubled Harish-Chandra parameter `l`:
its pairing `v' ⬝ᵥ A *ᵥ v` of coordinate vectors of the two Weyl modules is invariant under `GL n`,
and pairing with `v` is the Hermitian product with a vector of the same Gram norm as `v`. Then the
pairing is bounded by the product of the Gram norms, the square roots of `weylNormSq`. -/
lemma norm_dotProduct_mulVec_le_of_isDualPairing [DecidableEq n] {l : InfinitePlace E → n → ℤ}
    {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ} (hA : IsDualPairing κ κ' e e' l A)
    (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n κ → ℂ) :
    ‖v' ⬝ᵥ A.map (↑) *ᵥ v‖ ≤ √(weylNormSq v' * weylNormSq v) := by
  obtain ⟨x, hx_norm, hx_pairing⟩ := hA.exists_eq_gramForm v
  rw [hx_pairing, gramForm_apply, ← hx_norm, weylNormSq, weylNormSq]
  exact le_sqrt_of_sq_le (posDef_cauchy_schwarz weylGramOver_posDef x v')

/-- The properties of a branching pairing over the CM field `E`. Here `(κ, e)` is a weight of
`GL n'` (column multiplicities and exponents of the determinant at the infinite places of `E`) with
doubled Harish-Chandra parameter `l'`, and `(κ', e')` is a weight of the smaller group `GL n` with
doubled parameter `-l`. The bijection `σ` adds one index to `n`, compatibly with the signs `s`, `r`
and `t` of the Hermitian forms. The integer matrix `B` pairs coordinate vectors `v'`, `v` of the two
Weyl modules (indexed by `WeylIndex`, with the action `weylRep`) to `v' ⬝ᵥ B *ᵥ v`. The properties
are that this pairing is equivariant for block matrices, is bounded in the Gram norms, and computes
periods: an integral over the rank-`n` adelic group of a product of two algebraic forms, read as
functions, is a constant times an integral over finite points of the pairing of their values. -/
structure IsBranchingPairing [DecidableEq n'] [DecidableEq n]
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (e e' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ) (l' : InfinitePlace E → n' → ℤ)
    (B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ) : Prop where
  /-- The pairing is invariant under a unitary matrix `g` acting on the left and `diag (g, u)` on
  the right, up to `∏ τ, det (f τ u) ^ N τ`, where the exponents `N τ` are bounded. -/
  exists_equivariant : ∃ N : InfinitePlace E → ℤ,
    (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R]
        (f : InfinitePlace E → S →+* R) (g : U (1 : Matrix n n S)) (u : U (1 : Matrix Unit Unit S))
        (v' : WeylIndex n κ' → R) (v : WeylIndex n' κ → R),
      weylRep κ' e' (fun τ : InfinitePlace E ↦ g.val.map (f τ)) *ᵥ v' ⬝ᵥ
          B.map (↑) *ᵥ
            weylRep κ e (fun τ : InfinitePlace E ↦ (U.block σ (g, u)).val.map (f τ)) *ᵥ v =
        (∏ τ : InfinitePlace E, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ B.map (↑) *ᵥ v) ∧
    ∀ τ : InfinitePlace E, (N τ).natAbs ≤ boxes κ (Fintype.card n') + (e τ).natAbs
  /-- If `M` bounds the number of boxes of `κ`, the pairing is at most `(M ^ M) ^ 3` times the
  product of the Gram norms. -/
  norm_le : ∀ M : ℕ, boxes κ (Fintype.card n') ≤ M →
    ∀ (v' : WeylIndex n κ' → ℂ) (v : WeylIndex n' κ → ℂ),
      ‖v' ⬝ᵥ B.map (↑) *ᵥ v‖ ≤ ((M ^ M) ^ 3 : ℕ) * √(New.weylNormSq v') * √(New.weylNormSq v)
  /-- The pairing gives the periods over the group of rank `n`. Read algebraic forms `η`, `φ` as
  functions on the adelic groups by `ofAlgForm`. For each real point `g` there is a constant `c`
  with this property. Let `V` be standard (`IsStd`: all signs are `1` and its point is the
  identity). The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of `V` is `c` over
  the index `stdLevelIndex K = [K₀ : K ∩ K₀]` of the level `K` in the integral points `K₀`, times
  the integral (`classIntegral`) of the pairing of `η(h)` and `φ(diag (h, u))` over the finite
  points `h` modulo the rational points. -/
  exists_integral_eq : ∀ g : GInf E t, ∃ c : ℂ,
    ∀ (V : Space E n s) [V.IsStd] (η : AlgForm n κ' e') (φ : AlgForm n' κ e) (u : Gf E Unit)
      (K : Subgroup (Gf E n)) [IsLevel K],
    ∫ x : G E s, ofAlgForm (-l) s η x *
        ofAlgForm l' t φ (G.reindex σ hσ (G.sum (x, 1, u)) * (g, 1)) ∂V.quotMeasure =
      c / stdLevelIndex K *
        classIntegral stdRatPoints K fun h : Gf E n ↦
          η.val h ⬝ᵥ B.map (↑) *ᵥ φ.val (U.block σ (h, u))

/-- Let `(κ, e)` be a weight of `GL n'`, `#n' = #n + 1` by the bijection `σ`, with doubled
Harish-Chandra parameter `l'`. Let `(κ', e')` be a weight of the smaller group `GL n` with doubled
parameter `-l`, where `l` and `l'` interlace, and let all signs be `1`, so that the unitary groups
are definite. Then there is an integer matrix `B` that is a branching pairing. -/
lemma exists_isBranchingPairing [DecidableEq n'] [DecidableEq n] [Nonempty n]
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {s : n → ℤˣ} {t : n' → ℤˣ} {r : Unit → ℤˣ} {σ : n ⊕ Unit ≃ n'} (hσ : (s ⊕ᵥ r) ∘ σ.symm = t)
    (ht : t = 1) (hl' : IsHCParam κ e l') (hl : IsHCParam κ' e' (-l))
    (h_interlace : ∀ (w : InfinitePlace E) (x : ℤ),
      (#{j : n' | x < l' w j} - #{i : n | x < l w i} : ℤ) ∈ Icc 0 1) :
    ∃ B : Matrix (WeylIndex n κ') (WeylIndex n' κ) ℤ, IsBranchingPairing hσ e e' l l' B := by
  -- Take the weight `(κ₀, e₀)` of parameter `l`. Interlacing makes `κ / κ₀` a horizontal strip
  -- `γ`, so there is a branching matrix `b` from `κ` to `κ₀`; compose it with the duality
  -- pairing `A` between `κ'` and `κ₀`.
  subst ht
  obtain rfl : s = 1 := funext fun i ↦ by simpa using congrFun hσ (σ (.inl i))
  obtain rfl : r = 1 := funext fun i ↦ by simpa using congrFun hσ (σ (.inr i))
  have hn : card n' = card n + 1 := by simpa using card_congr σ.symm
  obtain ⟨κ₀, e₀, hl₀⟩ : ∃ κ₀ e₀, IsHCParam κ₀ e₀ l :=
    exists_isHCParam_of_hasGap fun w ↦ by simpa using (hl.hasGap w 0).neg
  have h_weights (w : InfinitePlace E) (q : ℕ) (hq : q < card n) :=
    add_diagramWeight_mem_Icc_of_interlace hn hl' hl₀ h_interlace w hq
  have h_boxes : boxes κ₀ (card n) ≤ boxes κ (card n') := boxes_le_boxes_of_interlace hn h_weights
  obtain ⟨γ, κ₁, h_split, h_strip, h_last⟩ := exists_add_eq_of_interlace (e := e) (e₀ := e₀)
    (κ := κ) (κ₀ := κ₀) card_pos (by simpa only [hn] using h_weights)
  obtain ⟨A, hA⟩ := exists_isDualPairing_of_isHCParam hl₀ hl
  -- `b` is equivariant for `diag (g, u)` up to a power of `u` (`hb_inv`), has bounded norm
  -- (`hb_norm`) and satisfies multiplicity one (`hb_uniq`).
  obtain ⟨b, hb_inv, hb_norm, hb_uniq⟩ :=
    exists_branching_matrix (fun _ ↦ σ) κ₀ 0 e e₀ h_split h_strip nofun h_last
  let N (τ : InfinitePlace E) : ℤ := diagramWeight (rankAt fun _ ↦ n') γ (τ, 0) + e τ
  refine ⟨A * b, ⟨N, ?_, fun τ ↦ ?_⟩, fun M hM v' v ↦ ?_, fun g ↦ ?_⟩
  · -- `b` turns `diag (g, u)` into `g` and a power of `u`; then `A` is invariant under `g`.
    intro S R _ _ _ _ f g u v' v
    have h_block : b.map (↑) *ᵥ weylRep κ e (fun τ ↦ (U.block σ (g, u)).val.map (f τ)) *ᵥ v =
        (∏ τ, (u.val.map (f τ)).det ^ N τ : Rˣ) •
          weylRep κ₀ e₀ (fun τ ↦ g.val.map (f τ)) *ᵥ b.map (↑) *ᵥ v := by
      rw [mulVec_mulVec v, hb_inv R (fun τ ↦ g.val.map (f τ)) (fun τ ↦ (u.val.map (f τ)).det) _
        (by simp [← ext_iff, GL.blockScalar, reindex_equiv σ]), smul_mulVec, ← mulVec_mulVec]
    rw [map_intCast_mul_mulVec, map_intCast_mul_mulVec, h_block, mulVec_smul, dotProduct_smul,
      hA.invariant, Units.smul_def, smul_eq_mul]
  · -- The first row of `γ` is at most the first row of `κ`, which is one term of `boxes`.
    have h_row : diagramWeight (rankAt fun _ ↦ n') γ (τ, 0) ≤
        diagramWeight (rankAt fun _ ↦ n') κ (τ, 0) := by
      simp only [diagramWeight_apply, ← h_split]
      exact sum_le_sum fun q _ ↦ Nat.le_add_right (γ τ q) (κ₁ τ q)
    have h_term : diagramWeight (rankAt fun _ ↦ n') κ (τ, 0) ≤ boxes κ (card n') := by
      grw [← FitsRanks.refl.sum_diagramWeight_eq_boxes,
        ← single_le_sum (by simp) (mem_univ (τ, ⟨0, by omega⟩))]
    grw [Int.natAbs_add_le, Int.natAbs_natCast, h_row, h_term]
  · calc ‖v' ⬝ᵥ (A * b).map (↑) *ᵥ v‖
        ≤ √(weylNormSq v' * weylNormSq (b.map (↑) *ᵥ v)) := by
          rw [map_intCast_mul_mulVec]
          exact norm_dotProduct_mulVec_le_of_isDualPairing hA v' _
      _ ≤ √(weylNormSq v' * (((M ^ M) ^ 3) ^ 2 * weylNormSq v)) := by
          grw [hb_norm M (by simpa using h_boxes.trans hM) v]
          simp
      _ = _ := by simp [field, sqrt_sq_eq_abs]
  · -- Right translation by `(g, 1)` only changes the linear form that is integrated. By
    -- multiplicity one, the integral over the real points is a multiple of the pairing.
    obtain ⟨c, hc⟩ := integral_algFormCoeff_blockEmb (stdSpace E n) (by simp) hb_uniq
      (gramForm (highestVector κ l') ∘ₗ conjWeylRep κ e g⁻¹) (highestVector κ₀ l)
    refine ⟨c, fun V _ η φ u K _ ↦ ?_⟩
    obtain rfl : V = stdSpace E n := IsStd.eq_stdSpace V
    -- By definition `G.blockEmb` is `G.sum` followed by `G.reindex`; its finite part is `U.block`.
    simpa [algFormCoeff, map_intCast_mul_mulVec] using!
      hc φ (ofAlgForm (-l) 1 η) u _ K (isAutomorphic_algFormCoeff η) (hA.ofAlgForm_eq_bilin 1 η)

omit [CMType E] in
/-- Let the doubled parameters `l` and `l'` of definite groups (all signs `1`) of ranks `#n < #n'`
correspond under a theta lift with exponents `γ`, `γ'` (`ParamsCorrespond`). This includes that at
each place `w` the shifted entries `l' w j - 2 γ w + #n` are the shifted entries
`l w i - 2 γ' w + #n'` together with a block of `#n' - #n` numbers centred at `0`, and that the
sign of a common entry is determined by the signs of the spaces. Then
`γ' w ≤ l w i / 2 + #n / 2` for every entry of `l`, in integer division, since every shifted entry
of `l` exceeds `#n' - #n`. -/
lemma le_div_two_add_of_paramsCorrespond {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
    {l' : InfinitePlace E → n' → ℤ}
    (h_corr : ParamsCorrespond (n := n) (n' := n') γ γ' l l' 1 1)
    (h_lt : card n < card n') (w : InfinitePlace E) (i : n) :
    γ' w ≤ l w i / 2 + card n / 2 := by
  obtain ⟨r, h_eq, h_outside⟩ :=
    (isBlockRule_iff_isMatch.1 (h_corr w)).exists_row_of_le h_lt.le i
  have h_large : |(card n' : ℤ) - card n| < l w i - 2 * γ' w + card n' := by
    rw [h_eq] at h_outside
    simpa [shiftedEntry, toHCParam] using h_outside
  rw [abs_lt] at h_large
  omega

end New.Exchange

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open Fintype Subgroup Exchange Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The index type of the space at the node `(z, j, m)` of the last path, which is `Y^j_m` if
`z = false` and `Ỹ^m_j` if `z = true`. Here `D` is a choice of admissible data for the parameters
`P`, `m = D.m` is the number of lifts, and `GridIndex` indexes the coordinates at a node. -/
abbrev LastPathIndex : Type := D.GridIndex z j D.m

/-- Let `D` be admissible data, with `m = D.m` lifts and with `D.Φ` the infinite places of the CM
field `D.E`. Fix a half `z` of the last path, through the nodes `(z, i, m)`: the Hermitian spaces
`Y^i_m` for `z = false` and `Ỹ^m_i` for `z = true`. For the edge from `i` to `i + 1`, let
`gridWeight z i n` be the weight of its character at the end with index type `n`. Along this half
every new block of the parameter lies below all old entries. So there are column multiplicities
`κ` and exponents `e i` of the determinant with three properties.
* `IsLiftWeight`: the rank grows from `i` to `i + 1`, no column has height strictly between the two
  ranks, and `e i` is the weight at the upper end plus the number of columns whose height is the
  rank at `i`.
* The weight at the lower end is `e (i + 1)`.
* For `i ≤ m` the weight `(κ, e i)` has the doubled Harish-Chandra parameter `-gridParam z 0 i m`
  of the forms moved along this half (the offset `0` selects the grids): conjugate forms on `Y^i_m`
  and forms on `Ỹ^m_i`. -/
theorem exists_isLiftWeight_isHCParam :
    ∃ (κ : D.Φ → ℕ → ℕ) (e : ℕ → D.Φ → ℤ),
      (∀ i : ℕ, IsLiftWeight (D.LastPathIndex z i) (D.LastPathIndex z (i + 1)) κ
        (D.gridWeight z i (D.LastPathIndex z (i + 1))) (e i)) ∧
      (∀ i : ℕ, D.gridWeight z i (D.LastPathIndex z i) = e (i + 1)) ∧
      ∀ i ≤ D.m, IsHCParam κ (e i) (-D.gridParam z 0 i D.m) := by
  -- Choose `κ` to fit the parameter at `j = 0`, with `D.gap - D.t - z` columns of each height
  -- `card (ι j)`, `j ≥ 1`, and no other columns higher than `card (ι 0)`. The parameters at larger
  -- `j` follow by induction: across an edge where the weight lifts, parameters correspond exactly
  -- when the second is that of the new weight.
  let ι : ℕ → Type := D.LastPathIndex z
  have h_edge (j : ℕ) (hj : j + 1 ≤ D.m) :
      ParamsCorrespond (D.gridWeight z j (ι j)) (D.gridWeight z j (ι (j + 1)))
        (-D.gridParam z 0 j D.m) (-D.gridParam z 0 (j + 1) D.m) 1 1 := by
    simpa [gridSigns_eq_one] using D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl
  have h_mono : StrictMono fun j ↦ card (ι j) :=
    strictMono_nat_of_lt_succ (by simp [ι, card_gridIndex, D.t_odd.pos])
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let κ₁ : ℕ → ℕ := (Set.range fun j ↦ card (ι j)).indicator fun _ ↦ D.gap - D.t - z.toNat
  obtain ⟨κ, h_param, h_above⟩ :
      ∃ κ : D.Φ → ℕ → ℕ,
        IsHCParam κ (fun w ↦ D.gridWeight z 0 (ι 1) w + κ w (card (ι 0)))
          (-D.gridParam z 0 0 D.m) ∧
        ∀ w : D.Φ, ∀ k > card (ι 0), κ w k = κ₁ k :=
    exists_isHCParam_of_le (fun _ ↦ κ₁) (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
      (le_div_two_add_of_paramsCorrespond (h_edge 0 hm) (h_mono one_pos))
  let e (j : ℕ) (τ : D.Φ) : ℤ := D.gridWeight z j (ι (j + 1)) τ + κ τ (card (ι j))
  have h_up (j : ℕ) :
      IsLiftWeight (ι j) (ι (j + 1)) κ (D.gridWeight z j (ι (j + 1))) (e j) := by
    refine ⟨fun τ ↦ ⟨(h_mono j.lt_add_one).le, fun k hk ↦ ?_⟩, h_mono j.lt_add_one, rfl⟩
    obtain ⟨h_lower, h_upper⟩ := Finset.mem_Ioo.1 hk
    have h_not_rank (i : ℕ) : card (ι i) ≠ k :=
      h_mono.monotone.ne_of_lt_of_lt_nat j h_lower h_upper i
    rw [h_above τ k ((h_mono.monotone j.zero_le).trans_lt h_lower)]
    simp [κ₁, h_not_rank]
  have h_next (j : ℕ) : D.gridWeight z j (ι j) = e (j + 1) := by
    ext τ
    have h_columns : κ τ (card (ι (j + 1))) = D.gap - D.t - z.toNat := by
      simp [h_above τ _ (h_mono j.succ_pos), κ₁]
    simp only [e, h_columns]
    -- `D.liftWeight` grows by `D.gap` from `j + 1` to `j + 2`, and half the rank by `D.t + z` in
    -- two steps.
    simp only [gridWeight, card_gridIndex, ι]
    cases z <;> grind
  refine ⟨κ, e, h_up, h_next, fun j hj ↦ ?_⟩
  induction j with
  | zero => exact h_param
  | succ j ih =>
    rw [← h_next j]
    exact ((ih (by lia)).paramsCorrespond_iff (h_up j)).1 (h_edge j hj)

/-- The column multiplicities of the weights along the half `z` of the last path. -/
def lastPathColumns : D.Φ → ℕ → ℕ := (D.exists_isLiftWeight_isHCParam z).choose

/-- The exponents of the determinant in the weights along the half `z` of the last path. -/
def lastPathDetExp : ℕ → D.Φ → ℤ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose

/-- The weight at the node `(z, j, m)` goes up to the rank of the node `(z, j + 1, m)`, along the
weight at the upper end of the character of the edge between them. -/
lemma isLiftWeight_lastPathColumns :
    IsLiftWeight (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
      (D.gridWeight z j (D.LastPathIndex z (j + 1))) (D.lastPathDetExp z j) := by
  obtain ⟨h_lift, -, -⟩ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec
  exact h_lift j

/-- The weight at the lower end of the character of the edge from `(z, j, m)` to `(z, j + 1, m)` is
the exponent of the determinant at `(z, j + 1, m)`. -/
lemma gridWeight_eq_lastPathDetExp :
    D.gridWeight z j (D.LastPathIndex z j) = D.lastPathDetExp z (j + 1) := by
  obtain ⟨-, h_next, -⟩ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec
  exact h_next j

/-- For `j ≤ m`, the weight at the node `(z, j, m)` has the doubled Harish-Chandra parameter
`-gridParam z 0 j m`. -/
lemma isHCParam_lastPathColumns {j : ℕ} (hj : j ≤ D.m) :
    IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z j) (-D.gridParam z 0 j D.m) := by
  obtain ⟨-, -, h_param⟩ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec
  exact h_param j hj

/-- The space of values of the algebraic forms at the node `(z, j, m)`. -/
abbrev LastPathVector : Type := WeylIndex (D.LastPathIndex z j) (D.lastPathColumns z) → ℂ

/-- Algebraic forms at the node `(z, j, m)`, of the weight given by `lastPathColumns` and
`lastPathDetExp`. -/
abbrev LastPathForm : Type := AlgForm (D.LastPathIndex z j) (D.lastPathColumns z)
  (D.lastPathDetExp z j)

/-- Finite data for the theta lift along the edge from `(z, j, m)` to `(z, j + 1, m)`. In the space
of data on the matrices (`hom`) between the standard spaces of the two ranks, this is the span
(`finitePart`) of the translates of the vacuum under the finite Heisenberg operators. -/
abbrev LastPathFiniteDatum : Type :=
  ((stdSpace D.E (D.LastPathIndex z j)).hom (stdSpace D.E (D.LastPathIndex z (j + 1)))).finitePart

/-- An integer matrix, chosen from `exists_isBranchingPairing`, that is a branching pairing between
the weight of the conjugate forms on `Y^m_m` (the node `(false, m, m)`) and the weight of the forms
on `Ỹ^m_m` (the node `(true, m, m)`). Its properties are stated in
`isBranchingPairing_lastPathBranching`. -/
def lastPathBranching : Matrix (WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false))
    (WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true)) ℤ :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose

/-- The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the
nodes `(true, m, m)` and `(false, m, m)`. -/
lemma isBranchingPairing_lastPathBranching :
    IsBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.lastPathDetExp true D.m)
      (D.lastPathDetExp false D.m)
      (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m) D.lastPathBranching :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose_spec

/-- The bilinear pairing `(v', v) ↦ v' ⬝ᵥ B *ᵥ v` of the matrix `B = D.lastPathBranching`. -/
abbrev lastPathPairing : D.LastPathVector false D.m →ₗ[ℂ] D.LastPathVector true D.m →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ (D.lastPathBranching.map (↑)).mulVecLin

/-- Let `D` be admissible data with `m = D.m` lifts and infinite places `D.Φ`. The weights on
`Y^m_m` (`false`) and `Ỹ^m_m` (`true`) have column multiplicities `lastPathColumns` and exponents of
the determinant `lastPathDetExp`; the integer matrix `B = lastPathBranching` pairs their Weyl
modules by `v' ⬝ᵥ B *ᵥ v`. There are integers `N τ` with two properties. Let `f τ : S →+* R` be
homomorphisms, one for each place `τ`, from a commutative star ring to a field of characteristic
zero, and let unitary matrices over `S` act through them (`weylRep`). Moving `v'` by `g` and `v` by
`diag (g, u)` multiplies the pairing by `∏ τ, det (f τ u) ^ N τ`. Also `|N τ|` is at most the number
of boxes of the weight on `Ỹ^m_m` plus the absolute value of its exponent of the determinant at
`τ`. -/
lemma exists_lastPathBranching_equivariant :
    ∃ N : D.Φ → ℤ,
      (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R] (f : D.Φ → S →+* R)
          (g : U (1 : Matrix (D.LastPathIndex false D.m) (D.LastPathIndex false D.m) S))
          (u : U (1 : Matrix Unit Unit S))
          (v' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → R)
          (v : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → R),
        weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m)
          (fun τ : D.Φ ↦ g.val.map (f τ)) *ᵥ
            v' ⬝ᵥ
            D.lastPathBranching.map (↑) *ᵥ weylRep (D.lastPathColumns true)
              (D.lastPathDetExp true D.m)
              (fun τ : D.Φ ↦ (U.block (D.gridDiagEquiv D.m) (g, u)).val.map (f τ)) *ᵥ v =
          (∏ τ : D.Φ, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v) ∧
      ∀ τ : D.Φ, (N τ).natAbs ≤ boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) +
        (D.lastPathDetExp true D.m τ).natAbs :=
  D.isBranchingPairing_lastPathBranching.exists_equivariant

/-- If `M` bounds the number of boxes of the weight at `(true, m, m)`, then
`‖v' ⬝ᵥ lastPathBranching *ᵥ v‖` is at most `(M ^ M) ^ 3 * √(weylNormSq v') * √(weylNormSq v)`, i.e.
`(M ^ M) ^ 3` times the product of the Gram norms of `v'` and `v`. -/
lemma norm_dotProduct_lastPathBranching_mulVec_le {M : ℕ}
    (hM : boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) ≤ M)
    (v' : D.LastPathVector false D.m) (v : D.LastPathVector true D.m) :
    ‖v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v‖ ≤
      ((M ^ M) ^ 3 : ℕ) * √(weylNormSq v') * √(weylNormSq v) :=
  D.isBranchingPairing_lastPathBranching.norm_le M hM v' v

/-- The period at `(m, m)`. For a real point `g` of `Ỹ^m_m` there is a constant `c` with the
following property. Read algebraic forms `η`, `φ` as functions on the adelic groups by `ofAlgForm`.
The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of a standard space `V` of the rank
of `Y^m_m` is `c` over the index of the level `K` times the integral (`classIntegral`) of the
branching pairing of `η(h)` and `φ(diag (h, u))` over the finite points `h` modulo the rational
points. -/
lemma exists_integral_eq_lastPathPairing (g : GInf D.E (D.gridSigns true 0 D.m D.m)) :
    ∃ c : ℂ,
      ∀ (V : Space D.E (D.LastPathIndex false D.m) (D.gridSigns false 0 D.m D.m)) [V.IsStd]
        (η : D.LastPathForm false D.m) (φ : D.LastPathForm true D.m) (u : Gf D.E Unit)
        (K : Subgroup (Gf D.E (D.LastPathIndex false D.m))) [IsLevel K],
      ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ofAlgForm (-D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) η x *
          ofAlgForm (-D.gridParam true 0 D.m D.m) (D.gridSigns true 0 D.m D.m) φ
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (G.sum (x, 1, u)) *
              (g, 1)) ∂V.quotMeasure =
        c / stdLevelIndex K *
          classIntegral stdRatPoints K fun h : Gf D.E (D.LastPathIndex false D.m) ↦
            D.lastPathPairing (η.val h) (φ.val (U.block (D.gridDiagEquiv D.m) (h, u))) :=
  D.isBranchingPairing_lastPathBranching.exists_integral_eq g

/-- The spaces of the last path are standard positive definite spaces. -/
instance isStd_gridSpace_last {D : Data P} {z : Bool} {i : ℕ} :
    (D.gridSpace 0 z i D.m).IsStd := by
  -- The space is `Y_m` at `z = false`, `i = 0`, and diagonal with all signs `1` at the other nodes.
  -- Writing `D.m` as a successor decides the case distinction in `gridSpace`.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  obtain _ | i := i
  · cases z
    · exact D.isStd_spaceY_last
    · rw [hm]; exact isStd_signedSpace (D.gridSigns_eq_one hm.le)
  · rw [hm]; cases z <;> exact isStd_signedSpace (D.gridSigns_eq_one hm.le)

/-- Forms at the outer end `(z, 0, m)` of a half of the last path, as algebraic forms. -/
def lastPathToAlgForm : D.GridForm z 0 D.m ≃ₗ[ℂ] D.LastPathForm z 0 :=
  (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le)

variable {D}

/-- The rank at the node `(z, j, m)` with `j ≤ m` is at most `2 n_m`, twice the rank `n_m = D.n m`
in the sequence `n_j = k + j (t + 1)` of the data. -/
lemma card_lastPathIndex_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    card (D.LastPathIndex z j) ≤ 2 * D.n D.m :=
  D.card_gridIndex_le hj le_rfl

/-- At the node `(z, j, m)` with `j ≤ m` the exponents of the determinant are at most `⌈20 b⌉` in
absolute value, where `b = D.b` is the large weight of the data. -/
lemma natAbs_lastPathDetExp_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) (τ : D.Φ) :
    (D.lastPathDetExp z j τ).natAbs ≤ ⌈20 * D.b⌉₊ :=
  natAbs_le_of_isHCParam (D.isHCParam_lastPathColumns z hj)
    (by simpa using D.abs_gridParam_le τ hj le_rfl)

/-- At the node `(z, j, m)` with `j ≤ m`, the number of boxes of the weight `D.lastPathColumns z` is
at most `b r ^ 4`, where `b` is `D.natB` and `r` is `D.r`. -/
lemma boxes_lastPathColumns_le_natB_mul (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    boxes (D.lastPathColumns z) (card (D.LastPathIndex z j)) ≤ D.natB * D.r ^ 4 := by
  have h_entry (τ : D.Φ) (i : D.LastPathIndex z j) :
      |(-D.gridParam z 0 j D.m) τ i| ≤ (⌈20 * D.b⌉₊ : ℕ) := by
    simpa using D.abs_gridParam_le τ hj le_rfl i
  calc boxes (D.lastPathColumns z) (card (D.LastPathIndex z j))
      ≤ card D.Φ * card (D.LastPathIndex z j) * ⌈20 * D.b⌉₊ :=
        boxes_le_card_mul_of_isHCParam (D.isHCParam_lastPathColumns z hj) h_entry
    _ ≤ card D.Φ * (2 * D.n D.m) * ⌈20 * D.b⌉₊ := by grw [card_lastPathIndex_le z hj]
    -- This compares orders of magnitude of the constants of `D`.
    _ ≤ D.natB * D.r ^ 4 := by simpa using D.nat_le_of_hasLogBound

section Twist

variable (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ)

/-- The level at the node `(z, j, m)` of the last path, inside `Gf D.E (D.LastPathIndex z j)`: the
integral points whose reduction modulo `𝔪 = gridModulus ϑ` lies in `nodeLevel`, which is trivial on
`Y_m` (the node `(false, 0, m)`) and elsewhere the kernel of the reduction modulo the part `𝔟` of
`𝔪` that does not depend on the twist `ϑ`. So it is `J(𝔪)` on `Y_m` and `J(𝔟)` on the other spaces,
where `J(𝔞)` consists of the integral points that reduce to `1` modulo `𝔞`. -/
def lastPathLevel : Subgroup (Gf D.E (D.LastPathIndex z j)) :=
  (gridModulus ϑ).levelOfSubgroup (n := D.LastPathIndex z j) (nodeLevel ϑ (z, j, D.m))
  deriving IsLevel

/-- For every twist `ϑ`, the level `lastPathLevel ϑ z j` at the node `(z, j, m)` of the last path
lies in the principal level `J(𝔟)`, the integral points that reduce to `1` modulo `𝔟`. Here `𝔟` is
generated by `D.gridLevelGen = ϖ ^ D.natB`, with `ϖ = D.piM`. It is the part of the modulus
`𝔪 = 𝔟 Q` of `ϑ` that does not depend on the places `Q` of `ϑ`. -/
theorem lastPathLevel_le_principalLevel (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ) :
    lastPathLevel ϑ z j ≤ principalLevel (D.LastPathIndex z j) D.gridLevelGen := by
  rintro _ ⟨k, hk, rfl⟩
  -- `nodeLevel` is trivial or the kernel of the reduction to the modulus of the trivial twist.
  have h_le : nodeLevel ϑ (z, j, D.m) ≤ (GeneralLinearGroup.map (reduceToTriangle ϑ true)).ker := by
    aesop (add simp nodeLevel)
  -- Reducing in two steps is reducing modulo the modulus of the trivial twist.
  have h_factor : GeneralLinearGroup.map (reduceToTriangle ϑ true)
      ((gridModulus ϑ).reductionGL k) = (gridModulus 1).reductionGL k :=
    Units.ext Modulus.factor_reductionGL
  exact (Modulus.mem_principalLevel_iff gridModulus_one_ideal k).2
    (h_factor.symm.trans (h_le hk))

/-- The character at the lower end of the edge from `(z, j, m)` to `(z, j + 1, m)` has as its weight
the exponent of the determinant at `(z, j + 1, m)`. Its tame part, the family of characters of the
residue fields that gives it on integral finite points, is `gridTamePart ϑ z j`. -/
lemma gridChar_hasWeight_lastPathDetExp :
    (gridChar ϑ z j (D.LastPathIndex z j)).HasWeight (D.lastPathDetExp z (j + 1))
      (gridTamePart ϑ z j) := by
  rw [← D.gridWeight_eq_lastPathDetExp z j]
  exact gridChar_hasWeight ϑ z j (D.LastPathIndex z j)

/-- The theta kernel of the edge from `(z, j, m)` to `(z, j + 1, m)`, for the characters `gridChar`
at the two ends and the level at `(z, j, m)`. The derivatives in the Taylor series of the theta
functions are scaled by the constant `jetScale` of the field `D.E = P.E D.towerExp`. -/
def lastPathKernel : Kernel (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
  (D.lastPathDetExp z j)
    (D.lastPathDetExp z (j + 1)) (lastPathLevel ϑ z j) (D.LastPathFiniteDatum z j) :=
  thetaKernel (D.isLiftWeight_lastPathColumns z j) (1 * P.jetScale D.towerExp)
    (gridChar_hasWeight_lastPathDetExp ϑ z j) (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1)))
    (lastPathLevel ϑ z j)

/-- The point `diag (h, u ^ m)` of `Ỹ^m_m` for a finite point `h` of `Y^m_m`, where `u` is the
scalar `flipScalar` of the modulus `𝔪`, acting on the line. -/
def lastPathBlockPoint (h : Gf D.E (D.LastPathIndex false D.m)) :
    Gf D.E (D.LastPathIndex true D.m) :=
  U.block (D.gridDiagEquiv D.m) (h, (gridModulus ϑ).flipScalar ^ D.m)

/-- The two forms have the levels at the outer ends of the last path: `J(𝔪)` for the conjugate form
`y false` on `Y_m` and `J(𝔟)` for the form `y true` on `Ỹ^m_0`. -/
abbrev FixedByOuterLevels (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∀ z : Bool, D.lastPathToAlgForm z (y z) ∈
    levelSpace (algFormRep (D.lastPathColumns z) (D.lastPathDetExp z 0)) (lastPathLevel ϑ z 0)

end Twist

variable {ϑ : D.MFoldTwist}

/-- The finite datum of an edge of the last path: the indicator of the matrix of the edge, on the
vacuum scaled by a power of `vacuumScale`. -/
def lastPathEdgeDatum (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) : D.LastPathFiniteDatum z j :=
  P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j) •
    vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
      (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)

/-- The algebraic form of `F` on the outer node `(z, 0, m)`, lifted along the first `j` edges of the
half `z` of the last path with the data that the tuple `S` gives. -/
abbrev lastPathChain (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (F : D.GridForm z 0 D.m) :
    D.LastPathForm z j :=
  chain (lastPathKernel ϑ z) (lastPathEdgeDatum S z) j (D.lastPathToAlgForm z F)

/-- The finite sum `Ξ` on the last path. An `EdgeTuple` is a matrix modulo `𝔪` for each pair of
nodes, and `tuplesOn` lists the tuples `S` that vanish off the edges of the last path. For each such
`S` the two chains of lifts of `y false` and `y true` are paired and integrated over the finite
points of `Y^m_m` modulo the rational points; `Ξ` is the sum of these integrals against `Ψ S`. -/
def lastPathPeriod (Ψ : EdgeTuple ϑ → ℂ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : ℂ :=
  ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
    classIntegral stdRatPoints (lastPathLevel ϑ false D.m)
      fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))

end LastPathDefs

/-!
## The last path: the sum over classes

The invariance of a path datum makes the integrand of the sum `Ξ = lastPathPeriod` invariant under
the levels, in each variable. These levels are sufficiently small, so `Ξ` is a plain sum over tuples
of classes.
-/

section LastPathPairingTerms

open Finset Subgroup Pointwise Exchange Rows Matrix TensorChain

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}

/-- The edges of the last path are those of the row `m` in both grids. -/
lemma edges_last : (TwoGridPath.last D.m).edges =
    (range D.m).image (fun j : ℕ ↦ rowEdge false j D.m) ∪
      (range D.m).image fun j : ℕ ↦ rowEdge true j D.m := by
  have h_row (z : Bool) (a : ℕ) :
      (GridPath.row D.m a).edges z = (range a).image fun j ↦ rowEdge z j D.m := by
    induction a with
    | zero => rfl
    | succ a ih => rw [GridPath.row, GridPath.edges, ih, range_add_one, image_insert]
  rw [← h_row, ← h_row]
  rfl

/-- For a family `g` of invertible matrices at the nodes, the product `edgeCharProd g` of the
characters of the edges of the last path splits into one factor for each of these edges. -/
lemma edgeCharProd_last (g : NodeFamily ϑ) : edgeCharProd g (TwoGridPath.last D.m).edges =
    ∏ z : Bool, ∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m} := by
  have h_inj (z : Bool) : Set.InjOn (fun j ↦ rowEdge z j D.m) (range D.m) := by simp [Set.InjOn]
  simp only [edgeCharProd, prod_singleton]
  rw [edges_last, prod_union (by simp [disjoint_left]), prod_image (h_inj false),
    prod_image (h_inj true), Fintype.prod_bool, mul_comm]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ` at the nodes. Let the integral
points `u`, `u'` reduce modulo `gridModulus ϑ` to the values of `g` at the ends `(z, j, m)`,
`(z, j + 1, m)` of the edge `rowEdge z j D.m` of the last path. For a tuple `S` of matrices on the
edges, `tupleAction g S` has the matrix `(g q)⁻¹ * S (p, q) * g p` on the edge from `p` to `q`. Then
the action `ω` of `(u, u')` for `lastPathKernel ϑ z j` takes the datum `lastPathEdgeDatum` of
`tupleAction g S` on this edge to that of `S`, times `edgeCharProd g`, the value of the character of
the edge. -/
lemma lastPathKernel_omega_lastPathEdgeDatum {g : NodeFamily ϑ} {z : Bool} {j : ℕ}
    {u : stdLevel D.E (D.LastPathIndex z j)} {u' : stdLevel D.E (D.LastPathIndex z (j + 1))}
    (hu : g (z, j, D.m) = (gridModulus ϑ).reductionGL u)
    (hu' : g (z, j + 1, D.m) = (gridModulus ϑ).reductionGL u') (S : EdgeTuple ϑ) :
    (lastPathKernel ϑ z j).ω (u.val, u'.val) (lastPathEdgeDatum (tupleAction g S) z j) =
      edgeCharProd g {rowEdge z j D.m} • lastPathEdgeDatum S z j := by
  have h_char : edgeCharProd g {rowEdge z j D.m} =
      pairChar (s := 1) (s' := 1) (gridChar ϑ z j (D.LastPathIndex z j))
        (gridChar ϑ z j (D.LastPathIndex z (j + 1))) ((1, u.1), 1, u'.1) := by
    simp [gridChar_det, edgeCharProd, edgeChar, hu, hu', div_eq_mul_inv]
  rw [h_char, lastPathEdgeDatum, lastPathEdgeDatum, map_smul, smul_comm]
  congr 1
  -- What remains is the action of `pairWeil` on the indicator of the matrix of the edge.
  refine Subtype.ext ?_
  simp_rw [vacuumDatum, ← modDatum_vacVector]
  exact pairWeil_modDatum_single _ _ (by simp [tupleAction, hu, hu'])

/-- Let `Ψ` be a path datum: a function of the matrices on the edges, fixed by admissible families
up to the characters of the edges, with sums of roots of unity as values. Let `a` be a family of
elements of the levels along the last path with `a true m = diag (a false m, 1)`. Then moving the
data of all lifts by `a` does not change the sum against `Ψ` of the pairings of linear images `β`,
`β'` of the two tensors `pure` of data. -/
lemma IsPathDatum.sum_lastPathPairing_omega_invariant
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j)
    (ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    (β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (fun j : ℕ ↦ (lastPathKernel ϑ false j).ω ((a false j).val, (a false (j + 1)).val)
          (lastPathEdgeDatum S false j)) D.m))
        (β' (pure (fun j : ℕ ↦ (lastPathKernel ϑ true j).ω ((a true j).val, (a true (j + 1)).val)
          (lastPathEdgeDatum S true j)) D.m)) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (lastPathEdgeDatum S false) D.m)) (β' (pure (lastPathEdgeDatum S true) D.m)) := by
  -- The residues of `a` form an admissible family, and `Ψ` is fixed by such families up to the
  -- characters of the edges.
  have h_mem (z : Bool) (j : ℕ) : ∃ u : stdLevel D.E (D.LastPathIndex z j),
      (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (z, j, D.m) ∧ u.1 = (a z j).1 := (a z j).2
  choose u hu h_val using h_mem
  simp_rw [← h_val] at *
  -- The family on the grids: `u` modulo `𝔪` at the nodes of the last path, `1` elsewhere.
  let g : NodeFamily ϑ := fun ⟨z, j, b⟩ ↦
    Pi.mulSingle (M := fun b : ℕ ↦ GL (D.GridIndex z j b) _) D.m
      ((gridModulus ϑ).reductionGL (u z j)) b
  have hg (z : Bool) (j : ℕ) : g (z, j, D.m) = (gridModulus ϑ).reductionGL (u z j) :=
    Pi.mulSingle_eq_same ..
  have h_adm : IsAdmissibleFamily g := by
    refine ⟨fun z ↦ by simpa [hg] using hu z 0, fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne D.m j
    · -- At `(m, m)` this is `ha`, reduced modulo `𝔪`.
      obtain ⟨h_int, h_red⟩ :=
        map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) (u false D.m) 1
      rw [hg, hg, (Subtype.ext ha : u true D.m = ⟨_, h_int⟩)]
      simpa using! h_red
    · simp [g, hj, Prod.mk_one_one]
  -- Acting by `u` on the data of `tupleAction g S` gives those of `S`, times the characters.
  have h_pure (z : Bool) (S : EdgeTuple ϑ) :
      pure (fun j : ℕ ↦ (lastPathKernel ϑ z j).ω (u z j, (u z (j + 1)).1)
          (lastPathEdgeDatum (tupleAction g S) z j)) D.m =
        (∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m}) • pure (lastPathEdgeDatum S z) D.m :=
    pure_smul (lastPathEdgeDatum S z) _ D.m fun j _ ↦
      lastPathKernel_omega_lastPathEdgeDatum (hg z j) (hg z (j + 1)) S
  refine mul_left_cancel₀
    (isOfFinOrder_edgeCharProd g (TwoGridPath.last D.m).edges).isUnit.ne_zero ?_
  rw [← hΨ.sum_tupleAction h_adm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [h_pure, edgeCharProd_last, Fintype.prod_bool, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Let `S` be a tuple of matrices on the edges, which gives the data of the lifts, and let
`y false`, `y true` be forms at the outer ends of the last path. Lift both forms `m = D.m` times
along the last path (`lastPathChain`), to `Y^m_m` and `Ỹ^m_m`. Consider the function that sends a
finite point `h` of `Y^m_m` to the branching pairing `lastPathPairing` of the value of the first
lift at `h` and the value of the second lift at `lastPathBlockPoint ϑ h`. It lies in
`smoothInvariants stdRatPoints`: it is smooth and left invariant under the rational points. -/
lemma lastPathPairing_lastPathChain_mem_smoothInvariants (S : EdgeTuple ϑ)
    (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    (fun h : Gf D.E (D.LastPathIndex false D.m) ↦
      D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
        ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))) ∈
      smoothInvariants stdRatPoints := by
  -- Each lift is an algebraic form: it has an open stabiliser and is automorphic.
  obtain ⟨h_open, h_aut⟩ := (lastPathChain S false D.m (y false)).2
  obtain ⟨h_open', h_aut'⟩ := (lastPathChain S true D.m (y true)).2
  constructor
  · -- Both lifts are automorphic, and the pairing is invariant under `diag(γ, 1)`.
    rintro _ ⟨γ, rfl⟩ g
    obtain ⟨K, h_equiv, -⟩ := D.exists_lastPathBranching_equivariant
    have h_point : lastPathBlockPoint ϑ ((stdSpace D.E (D.LastPathIndex false D.m)).embFin γ * g) =
        (stdSpace D.E (D.LastPathIndex true D.m)).embFin (U.block (D.gridDiagEquiv D.m) (γ, 1)) *
          lastPathBlockPoint ϑ g := by
      simp [lastPathBlockPoint, ← map_mul, ← block_embFin]
    have h_false := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_true := (h_aut' (U.block (D.gridDiagEquiv D.m) (γ, 1)) (lastPathBlockPoint ϑ g)).trans
      (stdSpace_weightRep_apply ..)
    dsimp only
    rw [h_point, h_false, h_true]
    exact (h_equiv D.E ℂ _ γ 1 _ _).trans (by simp)
  · -- The stabiliser contains the open intersection of that of the first lift with the
    -- preimage of that of the second under `h ↦ diag(h, 1)`.
    let incl : Gf D.E (D.LastPathIndex false D.m) →* Gf D.E (D.LastPathIndex true D.m) :=
      (U.block (D.gridDiagEquiv D.m)).comp (.inl _ _)
    have h_cont : Continuous incl := by
      change Continuous fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        (G.blockEmb (s := 1) Sum.elim_one_one.symm ⟨⟨1, h⟩, 1⟩).2
      fun_prop
    refine Subgroup.isOpen_mono (H₁ := rightStabilizer (lastPathChain S false D.m (y false)).1 ⊓
      comap incl (rightStabilizer (lastPathChain S true D.m (y true)).1)) ?_
      (.and h_open (h_open'.preimage h_cont))
    rintro a ⟨ha_false, ha_true⟩ g
    have h_true : (lastPathChain S true D.m (y true)).1 (lastPathBlockPoint ϑ (g * a)) =
        (lastPathChain S true D.m (y true)).1 (lastPathBlockPoint ϑ g) := by
      simpa [incl, lastPathBlockPoint, ← map_mul] using ha_true (lastPathBlockPoint ϑ g)
    simp [ha_false g, h_true]

/-- Let `Ψ` be a path datum (`IsPathDatum N`) for the edges of the last path `TwoGridPath.last D.m`.
It is a function of tuples `S` of matrices modulo `𝔪 = gridModulus ϑ` on those edges. Let the forms
`y false`, `y true` have the levels at the outer ends of the path. For each `S`, lift both forms
`m = D.m` times with the data given by `S` (`lastPathChain`). Pair (`D.lastPathPairing`) the values
of the lifts at a finite point `g` of `Y^m_m` and at the block point `lastPathBlockPoint ϑ g` of
`Ỹ^m_m`. The sum over `S` of `Ψ S` times this pairing does not change if `g` is replaced by `g * u`.
Here `u` is an integral point whose reduction modulo `𝔪` lies in the level
`nodeLevel ϑ (false, D.m, D.m)` at `Y^m_m`. -/
lemma IsPathDatum.sum_lastPathPairing_mul_level (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    {u : stdLevel D.E (D.LastPathIndex false D.m)}
    (hu : (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (false, D.m, D.m))
    (g : Gf D.E (D.LastPathIndex false D.m)) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val (g * u.val))
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ (g * u.val))) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) := by
  -- Act by `u` and `diag(u, 1)` at the node `(m, m)` of the two grids.
  obtain ⟨h_int, h_red⟩ :=
    map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) u 1
  have h_level : U.block (D.gridDiagEquiv D.m) (u.1, 1) ∈ lastPathLevel ϑ true D.m := by
    refine ⟨⟨_, h_int⟩, ?_, rfl⟩
    -- By `h_red` its residue is `diag(r, 1)`, where `r` is that of `u` and lies in the level.
    simp_all [Modulus.reductionGL, nodeLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff,
      ← submatrix_map, fromBlocks_map]
  -- The family that is `u`, `diag(u, 1)` at `(m, m)` in the two grids and `1` elsewhere.
  let a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j
    | false => Pi.mulSingle D.m ⟨u.1, u, hu, rfl⟩
    | true => Pi.mulSingle D.m ⟨U.block (D.gridDiagEquiv D.m) (u.1, 1), h_level⟩
  have ha : (a true D.m).1 = U.block (D.gridDiagEquiv D.m) ((a false D.m).1, 1) := by simp [a]
  -- The values of the two chains at `g` and at `lastPathBlockPoint ϑ g` are linear images of the
  -- tensors of their data.
  obtain ⟨β, hβ⟩ :=
    exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ false) D.m
      (D.lastPathToAlgForm false (y false)) g
  obtain ⟨β', hβ'⟩ :=
    exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ true) D.m
      (D.lastPathToAlgForm true (y true))
      (lastPathBlockPoint ϑ g)
  convert hΨ.sum_lastPathPairing_omega_invariant a ha β β' <;>
    simp [a, ← hβ, ← hβ', chain_equivariant, hy _, lastPathBlockPoint, ← map_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `Ψ` be a path datum whose values are sums of at most `N` roots of unity, and let the forms
`y` have the levels at the outer ends. Let `σ` be a homomorphism from `ℂ` to a normed field. Let
`IsReached z j g v` be a property of a vector `v` at a finite point `g` of the node `(z, j, m)`,
such as membership in a set that contains all vectors reached by the lifts: it holds at `j = 0` for
the values of the two forms and is preserved by the kernels. Suppose that `‖σ (M * a)‖ ≤ R`, for a
fixed number `M`, for each pairing `a` of vectors with this property at corresponding points `g` and
`lastPathBlockPoint g` of `Y^m_m` and `Ỹ^m_m`.

Then the sum `Ξ = lastPathPeriod Ψ y` over the last path is a sum of numbers with this bound. The
number of summands is `L` times the product of the numbers of classes (`StdClasses`) of the
`2 * m + 1` levels that occur, for some `L ≤ N * edgeMatrixCountBound ^ (2 * m)`. -/
theorem exists_lastPathPeriod_mem_smul_norm_le {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (lastPathBlockPoint ϑ g) v →
      ‖σ (M * D.lastPathPairing v' v)‖ ≤ R) :
    ∃ L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m), lastPathPeriod Ψ y ∈
      (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (lastPathLevel ϑ z j))) • {a : ℂ | ‖σ (M * a)‖ ≤ R} := by
  -- The sum against `Ψ` is invariant under the levels, so the last integral and both chains of
  -- lifts are plain sums over classes. Each term is a sum over the tuples `S` of pairings of
  -- reached vectors, with coefficients `Ψ S`.
  let W : Finset (EdgeTuple ϑ) := tuplesOn ϑ (TwoGridPath.last D.m).edges
  let A : Set ℂ := {a : ℂ | ‖σ (M * a)‖ ≤ R}
  let classes (z : Bool) : ℕ := ∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ z j))
  -- For the half `z` and the tuple `S`: the tensor of the data of the lifts, and the lifted form.
  let data (z : Bool) (S : EdgeTuple ϑ) : TensorChain (D.LastPathFiniteDatum z) D.m :=
    pure (lastPathEdgeDatum S z) D.m
  let value (z : Bool) (S : EdgeTuple ϑ) :
      Gf D.E (D.LastPathIndex z D.m) → D.LastPathVector z D.m :=
    (lastPathChain S z D.m (y z)).val
  have h_free (z : Bool) (j : ℕ) (hj : j ≤ D.m) :
      ∀ g : Gf D.E (D.LastPathIndex z j), classAut stdRatPoints (lastPathLevel ϑ z j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel ((lastPathLevel_le_principalLevel ϑ z j).trans
      (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen)) (card_lastPathIndex_le z hj)
  -- As `Ψ S` is a sum of at most `N` roots of unity, each tuple gives `N` numbers in `A`.
  have h_tuples {g : Gf D.E (D.LastPathIndex false D.m)}
      {v' : EdgeTuple ϑ → D.LastPathVector false D.m} {v : EdgeTuple ϑ → D.LastPathVector true D.m}
      (hv' : ∀ S ∈ W, IsReached false D.m g (v' S))
      (hv : ∀ S ∈ W, IsReached true D.m (lastPathBlockPoint ϑ g) (v S)) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (v' S) (v S) ∈ #W • N • A := by
    rw [← sum_const]
    refine Set.finsetSum_mem_finsetSum _ _ _ fun S hS ↦ ?_
    have h_pair : ‖σ (M * D.lastPathPairing (v' S) (v S))‖ ≤ R := h_bound (hv' S hS) (hv S hS)
    have h_zero : 0 ∈ A := by simpa [A] using (norm_nonneg _).trans h_pair
    refine (hΨ.isSumOfRootsOfUnity S).mul_mem_nsmul h_zero fun c hc ↦ ?_
    have h_norm : ‖σ c‖ = 1 := (σ.isOfFinOrder hc).norm_eq_one
    rwa [Set.mem_ofPred_eq, mul_left_comm, map_mul, norm_mul, h_norm, one_mul]
  -- The chain in the grid of the `Ỹ` is a sum over classes.
  have h_sum_tilde_chain (g : Gf D.E (D.LastPathIndex false D.m))
      (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
      (hβ : ∀ S ∈ W, IsReached false D.m g (β (data false S))) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (β (data false S)) (value true S (lastPathBlockPoint ϑ g)) ∈
        classes true • #W • N • A := by
    have h_inv : IsJointlyInvariant (lastPathKernel ϑ true) D.m W
        (fun S ↦ Ψ S • D.lastPathPairing (β (data false S)))
        fun S ↦ lastPathEdgeDatum S true := by
      -- Use the family that is `a` in this grid and `1` in the other one.
      intro a ha β'
      have h_ends : (a D.m).val =
          U.block (D.gridDiagEquiv D.m) ((1 : lastPathLevel ϑ false D.m).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [data, Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec 1 a)
        h_ends β β'
    exact h_inv.sum_chain_mem_nsmul (lastPathKernel ϑ true) (fun j hj ↦ h_free true j hj.le)
      (hy true) (IsReached true) (fun S _ ↦ h_step S true) (h_start true)
      fun _ hβ' ↦ h_tuples hβ hβ'
  -- So is the chain in the grid of the `Y`.
  have h_sum_both_chains (g : Gf D.E (D.LastPathIndex false D.m)) :
      ∑ S ∈ W, Ψ S * D.lastPathPairing (value false S g) (value true S (lastPathBlockPoint ϑ g)) ∈
        classes false • classes true • #W • N • A := by
    obtain ⟨β', hβ'⟩ :
        ∃ β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m,
          ∀ S : EdgeTuple ϑ, value true S (lastPathBlockPoint ϑ g) = β' (data true S) :=
      (exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ true) D.m
        (D.lastPathToAlgForm true (y true)) (lastPathBlockPoint ϑ g)).imp
        fun _ h_value S ↦ h_value (lastPathEdgeDatum S true)
    have h_inv : IsJointlyInvariant (lastPathKernel ϑ false) D.m W
        (fun S ↦ Ψ S • D.lastPathPairing.flip (value true S (lastPathBlockPoint ϑ g)))
        fun S ↦ lastPathEdgeDatum S false := by
      intro a ha β
      have h_ends : (1 : lastPathLevel ϑ true D.m).val =
          U.block (D.gridDiagEquiv D.m) ((a D.m).val, 1) := by
        simp [ha, Prod.mk_one_one]
      simpa [hβ', data, Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec a 1)
        h_ends β β'
    exact h_inv.sum_chain_mem_nsmul (lastPathKernel ϑ false) (fun j hj ↦ h_free false j hj.le)
      (hy false) (IsReached false) (fun S _ ↦ h_step S false) (h_start false) (h_sum_tilde_chain g)
  -- The integrands are smooth and left invariant, so the integral commutes with the sum.
  have h_swap : lastPathPeriod Ψ y = classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun g ↦
      ∑ S ∈ W, Ψ S * D.lastPathPairing (value false S g) (value true S (lastPathBlockPoint ϑ g)) :=
    (classIntegral_sum W (fun S ↦ .mulLeft (Ψ S)) 1
      (fun S ↦ lastPathPairing_lastPathChain_mem_smoothInvariants S y) (by simp [value])).symm
  have h_count : ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
      Nat.card (StdClasses (lastPathLevel ϑ z j)) =
        classes true * classes false * Nat.card (StdClasses (lastPathLevel ϑ false D.m)) := by
    simp [classes, prod_range_succ, mul_assoc]
  refine ⟨N * #W, Nat.mul_le_mul_left N (card_tuplesOn_edges_le _), ?_⟩
  rw [h_swap, h_count, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  refine classIntegral_mem_nsmul (h_free false D.m le_rfl) ?_ h_sum_both_chains
  -- The integrand is right invariant under the level of `Y^m_m`.
  rintro _ ⟨u, hu, rfl⟩ g
  exact hΨ.sum_lastPathPairing_mul_level hy hu g

end LastPathPairingTerms

/-!
## The last path: the periods

On the last path the lifts are multiples of algebraic lifts, and the period over `U(Y^m_m)` is a
multiple of the branching pairing.
-/

section LastPathPeriods

open Space Fintype Modulus

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data with `m = D.m` lifts, let `z` be a half of the last path, through
the nodes `(z, i, m)`, and let `j ≤ m`. Here `GridPath.row m j` is the path along the first `j`
edges of this half, from the node `(z, 0, m)` to `(z, j, m)`, and its map `formMap` is the composite
of the theta lifts along these edges, for the data given by a tuple `S` of matrices on the
edges. There is a constant `c` such that, for every twist `ϑ`, tuple `S` and form `F` at
`(z, 0, m)`, the function of the lifted form is that given by `ofAlgForm` from `c` times the ratio
of the indices of the levels at the two ends (`levelIndex`) times the algebraic chain of lifts
`lastPathChain S z j F`. -/
theorem exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain (D : Data P) (z : Bool) {j : ℕ}
    (hj : j ≤ D.m) :
    ∃ c : ℂ, ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
      ((GridPath.row D.m j).formMap S z F).val =
        ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m)
          ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F) := by
  -- Each edge multiplies the lift by a constant over the index of the level at its lower end, and
  -- the index at its upper end does not depend on `ϑ`.
  induction j with
  | zero =>
    -- No lift is made, and `F` is recovered from its algebraic form by `ofAlgForm`.
    refine ⟨1, fun ϑ S F ↦ ?_⟩
    suffices h_form :
        F.val = ofAlgForm (-D.gridParam z 0 0 D.m) (D.gridSigns z 0 0 D.m)
          (lastPathChain S z 0 F) by
      simpa [GridPath.row, GridPath.formMap, Subgroup.index_ne_zero_of_finite] using h_form
    -- By definition `lastPathChain S z 0 F` is the algebraic form of `F`.
    exact (ofAlgForm_toAlgForm (D.isHCParam_lastPathColumns z hj) F).symm
  | succ j ih =>
    have hj_le : j ≤ D.m := Nat.le_of_succ_le hj
    obtain ⟨c, hc⟩ := ih hj_le
    obtain ⟨β, hβ⟩ := exists_lift_ofAlgForm_eq_smul
      (D.isHCParam_lastPathColumns z hj_le) (D.isHCParam_lastPathColumns z hj)
      (D.isLiftWeight_lastPathColumns z j) (c := 1 * P.jetScale D.towerExp) (by simp)
    -- `s` is the factor of the vacuum in `lastPathEdgeDatum`.
    let s : ℂ :=
      P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)
    refine ⟨β * c / s / D.levelIndex 1 z (j + 1) D.m, fun ϑ S F ↦ ?_⟩
    -- `f` is the datum of the last edge without the factor `s`, and `T` its algebraic lift.
    let f : D.LastPathFiniteDatum z j :=
      vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
        (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)
    let T : D.LastPathForm z j →ₗ[ℂ] D.LastPathForm z (j + 1) := (lastPathKernel ϑ z j).lift f
    have h_chain : lastPathChain S z (j + 1) F = s • T (lastPathChain S z j F) := by
      change (lastPathKernel ϑ z j).lift (s • f) (lastPathChain S z j F) =
        s • T (lastPathChain S z j F)
      rw [map_smul, LinearMap.smul_apply]
    -- The last edge is a theta lift between standard definite spaces. So it is `β` over the index
    -- of the level, times the algebraic lift.
    have h_edge (y : D.GridForm z j D.m) (φ : D.LastPathForm z j)
        (hy : y.val = ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m) φ) :
        (liftMove (S (rowEdge z j D.m)) y).val = (β / stdLevelIndex (lastPathLevel ϑ z j)) •
          ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m) (T φ) := by
      refine ((isEdgeFamily_grid_succ_left id hj le_rfl).isArrow_modDatum.1.coe_formLift y).trans ?_
      rw [hy, gridHarmonic, D.gridWeight_eq_lastPathDetExp z j]
      -- Replace both spaces by `stdSpace`, where `hβ` applies.
      refine isStd_gridSpace_last.std_induction ?_
      refine isStd_gridSpace_last.std_induction ?_
      exact hβ (gridChar_hasWeight_lastPathDetExp ϑ z j)
        (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1))) (lastPathLevel ϑ z j) f φ
    -- Compare the constants.
    have h_lower : (stdLevelIndex (lastPathLevel ϑ z j) : ℂ) = levelIndex ϑ z j D.m :=
      congrArg Nat.cast stdLevelIndex_levelOfSubgroup
    have h_upper : levelIndex ϑ z (j + 1) D.m = D.levelIndex 1 z (j + 1) D.m := by
      rw [levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero),
        levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero)]
    have h_const : β / levelIndex ϑ z j D.m * (c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) =
        β * c / s / D.levelIndex 1 z (j + 1) D.m * levelIndex ϑ z (j + 1) D.m /
          levelIndex ϑ z 0 D.m * s := by
      have hs : s ≠ 0 := by simp [s]
      have h_index (ϑ' : D.MFoldTwist) (i : ℕ) : levelIndex ϑ' z i D.m ≠ 0 :=
        Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
      rw [h_upper]
      field_simp [h_index]
    calc ((GridPath.row D.m (j + 1)).formMap S z F).val
        = (liftMove (S (rowEdge z j D.m)) ((GridPath.row D.m j).formMap S z F)).val := rfl
      _ = (β / stdLevelIndex (lastPathLevel ϑ z j)) •
            ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
              (T ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F)) :=
          h_edge _ _ (hc ϑ S F)
      _ = _ := by
          rw [h_lower, h_chain, map_smul T, map_smul, smul_smul, h_const, smul_smul, map_smul]

/-- Let `Ψ` be a family of functions on edge tuples, one for each twist. At each real point `g`
there is a number `β` such that, for every twist `ϑ`, conjugate form `y` on `Y_m` and form `φ` on
`Ỹ^m_0`, the period of `Ψ` on the last path at `g` is `β` times the sum `lastPathPeriod (Ψ ϑ)` at
`(y, φ)` divided by `triangleGLCard false ϑ m`. This last number is the order of the general linear
group of the rank of `Y_m` modulo `𝔪₀ = ϖ Q`, with `ϖ = D.piM` and `Q` the product of the places of
`ϑ`. -/
theorem isProportional_lastPathPeriod (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) :
    IsProportional (.last D.m) Ψ fun ((ϑ, y, φ) : D.PeriodTriple) ↦
      lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m := by
  intro g
  have h_chain (z : Bool) : ∃ c : ℂ,
      ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
        ((GridPath.row D.m D.m).formMap S z F).1 =
          ofAlgForm (-D.gridParam z 0 D.m D.m) (D.gridSigns z 0 D.m D.m)
            ((c * levelIndex ϑ z D.m D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z D.m F) :=
    D.exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain z le_rfl
  choose c hc using h_chain
  obtain ⟨β, hβ⟩ := D.exists_integral_eq_lastPathPairing g
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ ϑ : D.MFoldTwist,
      D.triangleGLCard false ϑ D.m = κ * levelIndex ϑ false 0 D.m :=
    D.exists_triangleGLCard_eq_mul_levelIndex D.m
  let γ : ℂ := β * (∏ z : Bool, c z) * D.levelIndex 1 true D.m D.m / D.levelIndex 1 true 0 D.m
  refine ⟨γ * κ, fun ⟨ϑ, y, φ⟩ ↦ ?_⟩
  -- Compare the two sides for each tuple `S`; `I S` is its term of `Ξ` without the factor `Ψ S`.
  let I (S : EdgeTuple ϑ) : ℂ := classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun h ↦
    D.lastPathPairing ((lastPathChain S false D.m y).1 h)
      ((lastPathChain S true D.m φ).1 (lastPathBlockPoint ϑ h))
  have h_term (S : EdgeTuple ϑ) :
      diagonalPeriodForm ϑ le_rfl g ((GridPath.row D.m D.m).formMap S false y)
          ((GridPath.row D.m D.m).formMap S true φ) = γ / levelIndex ϑ false 0 D.m * I S := by
    suffices h_integral : ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ((GridPath.row D.m D.m).formMap S false y).1 x *
          ((GridPath.row D.m D.m).formMap S true φ).1
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (.sum (x, 1, (gridModulus ϑ).flipScalar ^ D.m)) *
              ((g, 1) : New.G D.E (D.gridSigns true 0 D.m D.m)))
          ∂(D.gridSpace 0 false D.m D.m).quotMeasure = γ / levelIndex ϑ false 0 D.m * I S by
      simpa [periodPairing] using h_integral
    -- `erw`, as the grid spaces at `(m, m)` agree with those of `hc` and `hβ` by definition.
    erw [hc, hc, hβ _ _ _ _ (lastPathLevel ϑ false D.m)]
    -- The index at `Y^m_m` cancels, and those in the grid of the `Ỹ` do not depend on the twist.
    simp [I, γ, lastPathLevel, stdLevelIndex_levelOfSubgroup, levelIndex_eq_card_GL_untwisted,
      lastPathBlockPoint]
    field_simp [Subgroup.index_ne_zero_of_finite]
  -- The index of the level on `Y_m` and `triangleGLCard` differ by the constant `κ`.
  have h_index : γ / levelIndex ϑ false 0 D.m = γ * κ / triangleGLCard false ϑ D.m := by
    have h_order_ne : (triangleGLCard false ϑ D.m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have hκ_ne : κ ≠ 0 := left_ne_zero_of_mul (by rwa [← hκ ϑ])
    rw [hκ ϑ, mul_comm γ κ, mul_div_mul_left _ _ hκ_ne]
  change gridPeriod (.last D.m) Ψ g (ϑ, y, φ) =
    γ * κ * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m)
  rw [mul_div_assoc', ← div_mul_eq_mul_div, ← h_index, gridPeriod, lastPathPeriod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_left_comm, ← h_term S]
  -- The period along `TwoGridPath.last` is `diagonalPeriodForm` at `(m, m)` by definition.
  rfl

end LastPathPeriods

end New.Data

end

end GrhPort0

-- New.Determinant.AuxiliaryForms.SpanningForms
section GrhPort1

/-!
# Denominators and sizes on the last path, and the auxiliary forms

Let `Ξ = New.Data.lastPathPeriod Ψ y` be the sum attached to the last path. Its denominators are
small at the primes that do not divide `Nm Q` and, for the trivial twist, its conjugates are small.
Going back through the turns to the first path, and reading the values of a form from its pairings
with delta forms, we get integrality and size for the chain of lifts from `Y₀` to `Y_m` on the
restrictions of short forms. Throughout, `ϑ` is an `m`-fold twist, `Q` is its finite set of places,
`ϑ.normQ` is `Nm Q`, and sizes are measured by the parameters `x = D.x` and `b = D.b`. The
modulus `𝔪 = gridModulus ϑ` of the twist is the product of the chosen places to the power
`D.natB` (the number `b` as a natural number), times `Q`. The other numbers of the data that occur
are the level `D.M`, the order `D.q₁` of the root of unity that generates `E` over
`K = ℚ(√-P.d)`, the prime `P.d`, the ranks `D.n j` and the parameter `D.r`; at most
`D.natB * D.r ^ 4` boxes occur in each diagram of a weight on the last path.

## Main definitions and results

* `New.Data.exists_mul_lastPathPeriod_mem_embValRing`, `New.Data.norm_lastPathPeriod_le`:
  denominators and conjugates of `Ξ`.
* `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod`: the index of the level times the
  pairing with the chain of lifts of a restriction is a constant multiple of `Ξ` divided by the
  constants of the turns.
* `New.Data.exists_dualPairing_eq_mul_lastPathPeriod`: the values of the chain of lifts, read by
  delta forms, with one constant for all twists, points and forms.
* `New.Data.exists_span_short_lifts_eq_top`: the space of forms on `Y₀` is spanned by forms with two
  properties: for every twist their scaled lifts are integral at the primes not dividing `Nm Q`, and
  for the trivial twist the conjugates of their lifts are small. The passage to target forms is
  `New.Data.exists_span_isAuxiliaryForm_eq_top`, in `New.Determinant.Twist.LongForms`.

Notions from other files:
* `New.Data.lastPathPeriod Ψ y`: the sum over the tuples of matrices `S` of `Ψ S` times the pairing
  of the lifts of the two forms `y` along the halves of the last path, integrated over the finite
  points of `Y^m_m`.
* `New.Data.gridLevelForms m`: the forms of level `J(𝔟)` on `Ỹ^m_0`, where the half `true` of the
  last path starts; `𝔟` is generated by `New.Data.gridLevelGen`.
* `New.Data.levelY ϑ m`: the level `J(𝔪₀)` on `Y_m`, where `𝔪₀` is the product of the chosen places
  and `Q`.
* `New.weylGauge κ e g v`: the largest `p`-adic absolute value of a coordinate of `g⁻¹ v`.
* `New.weylNormSq v`: the squared norm of `v` for the integral Gram matrix of the Weyl module.
* `New.Data.lowerChain ϑ`: the chain of lifts, that is the composite of the `m` theta lifts from
  `Y₀` to `Y_m`, with values in algebraic forms. `New.Data.lowerChainAtLevel ϑ` is the same map with
  values in the forms of the last level and its character; `levelY ϑ m` fixes these forms.
-/

noncomputable section

namespace New.Data

open Real Matrix Fintype Submodule LevelPlaces.LevelForm Space Rows Finset Function

variable {P : Parameters} (D : Data P)

variable {D} in
/-- The bound for the number of roots of unity in a value of the data on the last path: that for
the first path, times one factor for each of the `m ^ 2` turns. Here `vectorCountBound ϑ` bounds the
number of column vectors modulo `𝔪` at a node of the grids and `edgeMatrixCountBound ϑ` the number
of matrices modulo `𝔪` at an edge. -/
abbrev lastPathBound (ϑ : D.MFoldTwist) : ℕ :=
  vectorCountBound ϑ ^ D.m ^ 2 * edgeMatrixCountBound ϑ ^ (2 * D.m)

/-! ### Denominators on the last path -/

/-- A product of powers of `M` and `P.d` that, at the primes not dividing `Nm Q`, clears the
denominators of each kernel on the last path. The first factor takes the datum of an edge to
standard data, and the second pays for the boxes of the diagram: `2 * D.n D.m` bounds the ranks on
that path and `D.natB * D.r ^ 4` the numbers of boxes. -/
def liftDenominator : ℕ :=
  (D.M ^ D.natB) ^ (2 * Core.numInfPlaces D.E * (2 * D.n D.m * (2 * D.n D.m))) *
    (D.M ^ D.natB * P.d) ^ (D.natB * D.r ^ 4)

section Denominators

variable {D}

/-- Let `p` be a prime that does not divide the product `ϑ.normQ` of the norms of the set `Q` of
places of the `m`-fold twist `ϑ`, and fix an embedding of `ℂ` into `ℂ_[p]` (`PadicPlace p`). The
half `z` of the last path is a sequence of `m + 1` spaces, and the theta kernel
`lastPathKernel ϑ z j` lifts forms from the `j`-th to the next. For a tuple `S` of matrices on the
edges, the finite datum `lastPathEdgeDatum S z j` of this lift, multiplied by the number
`liftDenominator`, lies in `raises 1 1 1` of the kernel. The first two `1`s are translations of the
source point and of the target point, here trivial, and the third is a factor: for all finite points
`g` of the source and `h` of the target, the lift from `g` to `h` does not increase `p`-adic
gauges. -/
lemma liftDenominator_smul_lastPathEdgeDatum_mem_raises {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp : p.Coprime ϑ.normQ) (S : EdgeTuple ϑ) (z : Bool) {j : ℕ} (hj : j < D.m) :
    (D.liftDenominator : ℂ) • lastPathEdgeDatum S z j ∈ (lastPathKernel ϑ z j).raises 1 1 1 := by
  have h_dvd : (D.M ^ D.natB) ^
        (2 * Core.numInfPlaces D.E * card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)) *
      (D.M ^ D.natB * P.d) ^ boxes (D.lastPathColumns z) (card (D.LastPathIndex z (j + 1))) ∣
      D.liftDenominator := by
    grw [card_prod, boxes_lastPathColumns_le_natB_mul z hj, card_lastPathIndex_le z hj,
      card_lastPathIndex_le z hj.le, liftDenominator]
  unfold lastPathKernel
  exact P.smul_mem_raises_of_dvd (lastPathEdgeDatum S z j)
    (P.smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by simp [ite_mem, Pi.single_apply]) hp)
    embValRing.one_mem h_dvd

/-- Let `t` be the idele that generates the modulus `𝔪 = gridModulus ϑ` of the `m`-fold twist `ϑ`
and `α = P.α D.towerExp` the fixed idele of the CM field `D.E`, for which `q₁ * α` and `α⁻¹` are
integral, with `q₁ = P.q₁ D.towerExp`. Write `star` for complex conjugation on the finite adeles of
`D.E`, `normQ` for the product of the norms of the places in the set `Q` of `ϑ`, `M = D.M` for the
level and `natB = D.natB` for the exponent of the chosen places in `𝔪`. The flip scalar
`u = star (t * α) / (t * α)` becomes an integral adele after multiplication by
`normQ * M ^ natB * q₁`. -/
lemma generator_inv_mul_normQ_mul_star_mem (ϑ : D.MFoldTwist) :
    (gridModulus ϑ).generator⁻¹.val *
        algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) ↑(ϑ.normQ * D.M ^ D.natB) *
      (star ((gridModulus ϑ).generator.val * (P.q₁ D.towerExp * (P.α D.towerExp).val)) *
        (P.α D.towerExp)⁻¹.val) ∈
      Ô D.E := by
  -- `t`, `q₁ * α` and `α⁻¹` are integral, and `t` divides `normQ * M ^ natB`.
  have h_red : (gridModulus ϑ).reduction (algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E)
      ↑(ϑ.normQ * D.M ^ D.natB)) = 0 :=
    (Modulus.reduction_eq_zero_iff _).2 (Ideal.mem_map_of_mem _ normQ_mul_M_pow_mem_modulus)
  rw [Modulus.reduction_eq_zero_iff_generator_inv_mul_mem] at h_red
  exact mul_mem h_red (mul_mem
    (star_mem_Ô (mul_mem (gridModulus ϑ).generator_mem P.q₁_mul_alpha_mem)) P.inv_alpha_mem)

/-- Let `ϑ` be an `m`-fold twist, `ϑ.normQ` the product of the norms of its places, and `p` a prime
that does not divide it. Let `u` be the flip scalar `star (t * α) / (t * α)` of the modulus
`gridModulus ϑ` (`t` generates the modulus, `α` is a fixed idele), as a `1 × 1` matrix (index type
`Unit`) over the finite adeles. For an infinite place `τ : D.Φ` of the CM field `D.E`, map the
matrix `(u ^ m)⁻¹` to `ℂ_[p]`. The map is the component at the prime above `p` of the embedding
`weightEmbedding ιₚ τ`. Let `δ` be the determinant of the image. For every integer `l`, the product
of `(M ^ natB * q₁) ^ (m * |l|)` and `(δ ^ l)⁻¹` has absolute value at most `1`. -/
lemma norm_mul_det_flipScalar_zpow_le_one {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : p.Coprime ϑ.normQ) (τ : D.Φ) (l : ℤ) :
    ‖((D.M ^ D.natB * D.q₁) ^ (D.m * l.natAbs) : ℕ) *
      (((((gridModulus ϑ).flipScalar Unit).val ^ D.m)⁻¹.map
        (adeleExtension (weightEmbedding ιₚ τ))).det ^ l)⁻¹.val‖ ≤ 1 := by
  -- According to the sign of `l`, the number has the norm of a power of the integral adele `a` or
  -- of its conjugate, because `ϑ.normQ` is a `p`-adic unit.
  let a : 𝔸f D.E := (gridModulus ϑ).generator⁻¹.1 *
      algebraMap (NumberField.RingOfIntegers D.E) (Ô D.E) ↑(ϑ.normQ * D.M ^ D.natB) *
    (star ((gridModulus ϑ).generator.1 * (P.q₁ D.towerExp * (P.α D.towerExp).1)) *
      (P.α D.towerExp)⁻¹.1)
  obtain ⟨k, c, hc, hlc⟩ : ∃ k : ℕ, ∃ c ∈ Ô D.E, (l = k ∧ c = a) ∨ (l = -k ∧ c = star a) := by
    obtain ⟨k, h | h⟩ := l.eq_nat_or_neg
    exacts [⟨k, a, generator_inv_mul_normQ_mul_star_mem ϑ, .inl ⟨h, rfl⟩⟩,
      ⟨k, star a, star_mem_Ô (generator_inv_mul_normQ_mul_star_mem ϑ), .inr ⟨h, rfl⟩⟩]
  calc _ = ‖adeleExtension (weightEmbedding ιₚ τ) (c ^ (D.m * k))‖ := by
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hlc <;>
        · simp [a, Modulus.flipScalar, weightEmbedding, scalarFin, coe_divStar, WeilData.α,
            ← inv_pow, adeleExtension_star, hp.norm_natCast_eq_one, -Nat.cast_prod]
          ring
    _ ≤ 1 := norm_adeleExtension_le_one _ (pow_mem hc _)

end Denominators

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The pairing `lastPathPairing v' v = v' ⬝ᵥ lastPathBranching *ᵥ v` of the two halves at the
middle of the last path, given by an integer branching matrix, is cleared by one natural number
`N ≠ 0` with `log N ≤ x ^ 98 * b ^ 2`. For every twist `ϑ` and every prime `p` prime to the norm
`ϑ.normQ` of its places, if `v'` has gauge at most `1` at `g` and `v` at the block point
`lastPathBlockPoint ϑ g = diag (g, u ^ m)`, with `u` the flip scalar of the modulus `gridModulus ϑ`,
then `N` times the pairing of `v'` and `v`, read `p`-adically by `ιₚ`, is integral. -/
lemma exists_norm_mul_lastPathPairing_le_one : ∃ N ≠ (0 : ℕ),
    log N ≤ D.x ^ 98 * D.b ^ 2 ∧
    ∀ {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.normQ →
      ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
        {v : D.LastPathVector true D.m},
        weylGauge (D.lastPathColumns false) (D.lastPathDetExp false D.m) g v' ≤ 1 →
        weylGauge (D.lastPathColumns true) (D.lastPathDetExp true D.m) (lastPathBlockPoint ϑ g) v ≤
          1 →
        ‖ιₚ (N * D.lastPathPairing v' v)‖ ≤ 1 := by
  -- By equivariance the pairing is the inverse of the character `∏ τ, det u' ^ L τ` at
  -- `u' = (flipScalar ^ m)⁻¹` times the pairing of the translated vectors, which have integral
  -- entries; the product of the numbers `N τ` clears the character.
  obtain ⟨L, h_equiv, hL⟩ := D.exists_lastPathBranching_equivariant
  have hL_le (τ : D.Φ) : (L τ).natAbs ≤ D.natB * D.r ^ 4 + ⌈20 * D.b⌉₊ :=
    (hL τ).trans (add_le_add (boxes_lastPathColumns_le_natB_mul true le_rfl)
      (natAbs_lastPathDetExp_le true le_rfl τ))
  let N (τ : D.Φ) : ℕ := (D.M ^ D.natB * D.q₁) ^ (D.m * (L τ).natAbs)
  have h_log : log (∏ τ, N τ : ℕ) ≤ D.x ^ 98 * D.b ^ 2 :=
    calc _ = ∑ τ, D.m * (L τ).natAbs *
          (D.natB * log D.M + (log P.q₀ + log (towerDeg D.towerExp))) := by
          simp [N, log_prod, log_mul, NeZero.ne, -Nat.cast_natAbs]
      _ ≤ _ := by
          grw [hL_le]
          simpa using D.le_of_hasLogBound
  refine ⟨∏ τ, N τ, by simp [N, NeZero.ne, prod_eq_zero_iff], h_log,
    fun {ϑ p _ _} hp g v' v hv' hv ↦ ?_⟩
  let f (τ : D.Φ) : 𝔸f D.E →+* ℂ_[p] := adeleExtension (weightEmbedding ιₚ τ)
  let u' : Gf D.E Unit := ((gridModulus ϑ).flipScalar ^ D.m)⁻¹
  let χ (τ : D.Φ) : ℂ_[p]ˣ := (u'.1.map (f τ)).det ^ L τ
  let w' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → ℂ_[p] :=
    weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m) (fun τ ↦ g⁻¹.1.map (f τ)) *ᵥ ιₚ ∘
      v'
  let w : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → ℂ_[p] :=
    weylRep (D.lastPathColumns true) (D.lastPathDetExp true D.m)
      (fun τ ↦ (U.block (D.gridDiagEquiv D.m) (g⁻¹, u')).1.map (f τ)) *ᵥ ιₚ ∘ v
  have hw' : ∀ i, ‖w' i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg one_pos.le).1 hv'
  have hw : ∀ i, ‖w i‖ ≤ 1 := by
    simpa [w, u', weylGauge, lastPathBlockPoint, ← map_inv, pi_norm_le_iff_of_nonneg] using hv
  -- Elements of norm at most `1` form a subring, which contains the entries of `w'` and `w`.
  have h_int : ‖w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w‖ ≤ 1 :=
    NormedField.valuation.integer.sum_mem fun i _ ↦
      mul_mem (hw' i) (sum_mem fun k _ ↦ mul_mem (by simp) (hw k))
  have h_char : w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w = (∏ τ, χ τ : ℂ_[p]ˣ) * ιₚ
    (D.lastPathPairing v' v) :=
    (h_equiv _ _ f g⁻¹ u' _ _).trans (by simp [χ, dotProduct, mulVec])

  calc _ = (∏ τ, ‖N τ * (χ τ)⁻¹.1‖) * ‖w' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ w‖ := by
        rw [h_char, ← norm_prod, ← norm_mul, ← mul_assoc, Units.coe_prod, ← prod_mul_distrib]
        simp
    _ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _)
        (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦
      norm_mul_det_flipScalar_zpow_le_one hp τ (L τ))).trans h_int

/-- There is a natural number `0 < N ≤ exp (x ^ 99 * b ^ 2)`, with `x = D.x` and `b = D.b` the size
parameters of the data, such that for every twist `ϑ`, path datum `Ψ` on the last path, pair of
forms `y` fixed by the levels at the outer ends of the two halves and prime `p` prime to the norm
`ϑ.normQ` of the places of `ϑ`: if both forms, read as algebraic forms by `lastPathToAlgForm`, have
gauge at most `1` at every point, then `N * lastPathPeriod Ψ y` lies in `embValRing`, the ring of
`p`-integral complex numbers. -/
lemma exists_mul_lastPathPeriod_mem_embValRing : ∃ N ≠ (0 : ℕ),
    N ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ : D.MFoldTwist} {n : ℕ} {Ψ : EdgeTuple ϑ → ℂ} {y : ∀ z : Bool, D.GridForm z 0 D.m}
      {p : ℕ} [Fact p.Prime] [PadicPlace p],
      IsPathDatum n (TwoGridPath.last D.m).edges Ψ → FixedByOuterLevels ϑ y →
      p.Coprime ϑ.normQ →
      (∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
        weylGauge (D.lastPathColumns z) (D.lastPathDetExp z 0) g
          ((D.lastPathToAlgForm z (y z)).val g) ≤ 1) →
      N * lastPathPeriod Ψ y ∈ embValRing := by
  -- By `exists_lastPathPeriod_mem_smul_norm_le` the sum `lastPathPeriod Ψ y` consists of branching
  -- pairings of vectors got from `y` by `m` lifts each. Here `d = liftDenominator` clears each lift
  -- and `M` clears the pairing, so `N = M * d ^ (2 * m)`.
  obtain ⟨M, hM_ne, hM_le, h_pair⟩ := D.exists_norm_mul_lastPathPairing_le_one
  let d : ℕ := D.liftDenominator
  have hd_ne : d ≠ 0 := by simp [d, liftDenominator, NeZero.ne]
  have h_log_d : log d ≤ 2 * Core.numInfPlaces D.E * (2 * D.n D.m * (2 * D.n D.m)) *
      (D.natB * log D.M) + D.natB * D.r ^ 4 * (D.natB * log D.M + log P.d) := by
    simp [d, liftDenominator, log_mul, NeZero.ne]
  have h_log : log (M * (d ^ D.m * d ^ D.m) : ℕ) ≤ D.x ^ 99 * D.b ^ 2 :=
    calc _ = log M + (D.m * log d + D.m * log d) := by simp [log_mul, hM_ne, hd_ne]
      _ ≤ _ := by
        grw [hM_le, h_log_d]
        exact D.le_of_hasLogBound
  refine ⟨M * (d ^ D.m * d ^ D.m), by simp [hM_ne, hd_ne], le_exp_of_log_le h_log,
    fun {ϑ n Ψ y p _ _} hΨ hy hp h_int ↦ ?_⟩
  -- After `j` lifts, `d ^ j • v` has gauge at most `1`.
  let IsCleared (z : Bool) (j : ℕ) (g : Gf D.E (D.LastPathIndex z j)) (v : D.LastPathVector z j) :
    Prop :=
    weylGauge (D.lastPathColumns z) (D.lastPathDetExp z j) g ((d : ℂ) ^ j • v) ≤ 1
  have h_lift (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) (hv : IsCleared z j g v) :
      IsCleared z (j + 1) h
        ((lastPathKernel ϑ z j).jetMap ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j))
          v) :=
    le_trans (by simpa [pow_succ, mul_smul] using
      liftDenominator_smul_lastPathEdgeDatum_mem_raises hp S z hj g h ((d : ℂ) ^ j • v)) hv
  have h_end {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m} (hv' : IsCleared false D.m g v')
      (hv : IsCleared true D.m (lastPathBlockPoint ϑ g) v) :
      ‖ιₚ ((M * (d ^ D.m * d ^ D.m) : ℕ) * D.lastPathPairing v' v)‖ ≤ 1 := by
    simpa [mul_assoc] using h_pair hp hv' hv
  obtain ⟨L, -, h_sum⟩ := exists_lastPathPeriod_mem_smul_norm_le hΨ hy IsCleared ιₚ h_lift
    (fun z g ↦ by simpa [IsCleared] using h_int z g) h_end
  -- The numbers that `N` makes integral form an additive group, so it contains this multiple sum.
  let A : AddSubgroup ℂ := embValRing.toAddSubgroup.comap
    (AddMonoidHom.mulLeft ((M * (d ^ D.m * d ^ D.m) : ℕ) : ℂ))
  exact A.nsmul_subset .rfl h_sum

/-! ### Sizes on the last path -/

/-- For the trivial twist, the class numbers of the levels along the last path are at most
`exp (x ^ 99 * b ^ 2)`. -/
lemma card_stdClasses_lastPathLevel_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) ≤ exp (D.x ^ 99 * D.b ^ 2) := by
  have h_level : principalLevel _ (1 * D.M ^ D.natB : ℕ) ≤ lastPathLevel (1 : D.MFoldTwist) z
    j := by
    unfold lastPathLevel
    rw [← show (1 : D.MFoldTwist).normQ = 1 by simp [toAutChar_one_and_toTwist_one_and_Q_one]]
    exact Modulus.principalLevel_le_levelOfSubgroup normQ_mul_M_pow_mem_modulus
  refine (D.card_stdClasses_le_exp_mul_log _ (card_lastPathIndex_le z hj) h_level).trans ?_
  simpa using D.le_of_hasLogBound

/-- For the trivial twist, the theta kernel `lastPathKernel 1 z j` lifts forms from the `j`-th to
the next space of the half `z` of the last path. Let `S` be a tuple of matrices on the edges. The
operator by which the datum `lastPathEdgeDatum S z j` of this edge carries a value `v` at the point
`g` to a value at `h` multiplies the norm `√(weylNormSq ·)` of the `σ`-conjugate of `v` by at most
`exp (x ^ 99 * b ^ 2)`, for each `σ` in `Aut(ℂ)`. -/
lemma sqrt_weylNormSq_lastPathKernel_le (σ : ℂ ≃+* ℂ) (S : EdgeTuple (1 : D.MFoldTwist)) (z : Bool)
    {j : ℕ} (hj : j < D.m) (g : Gf D.E (D.LastPathIndex z j))
    (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j) :
    √(weylNormSq
        (σ ∘ (lastPathKernel 1 z j).jetMap
          ((lastPathKernel 1 z j).ω (g, h) (lastPathEdgeDatum S z j)) v)) ≤
      exp (D.x ^ 99 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) := by
  have h_liftWeight := D.isLiftWeight_lastPathColumns z j
  -- The datum is the indicator of one matrix, so the operator bound for jets applies with size `1`.
  apply (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (P.isVacuumCombination_of_isAdmissibleCombination
    (P.isAdmissibleCombination_vacuumDatum_indicator (S (rowEdge z j D.m)))) g h 1 h_liftWeight
      v).trans
  simp_rw [Parameters.jetSizeBound, schurGrowthExponent, sum_range, ← sum_prod_type']
  -- Each row length is at most their sum, the number of boxes.
  have h_row (q : D.Φ × Fin (card (D.LastPathIndex z j))) :
      diagramWeight (rankAt fun _ : D.Φ ↦ D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
        (q.1, q.2.val) ≤
        D.natB * D.r ^ 4 :=
    (single_le_sum (by simp) (mem_univ q)).trans
      (h_liftWeight.1.sum_diagramWeight_eq_boxes.trans_le
        (boxes_lastPathColumns_le_natB_mul z hj))
  grw [le_abs_self (log (‖σ 1‖ ^ 2 / P.bigOmega D.towerExp)), one_mul, h_row]
  gcongr
  -- 'le_of_hasLogBound' uses these two bounds for the ranks as local instances.
  have := D.hasLogUpper_of_le (card_lastPathIndex_le z hj)
  have := D.hasLogUpper_of_le (card_lastPathIndex_le z hj.le)
  simpa using D.le_of_hasLogBound

/-- Conjugates of `Ξ = lastPathPeriod Ψ y` for the trivial twist. Let `Ψ` be a path datum on the
last path and `y` a pair of forms fixed by the levels at the outer ends of the two halves, whose
values as algebraic forms have `σ`-conjugates of squared norm at most `B false` and `B true`. Then
`‖σ Ξ‖` is at most `exp (x ^ 200 * b ^ 2) * √(B false) * √(B true)`, with `x = D.x` the length of
the prime sum and `b = D.b` the weight at the `b`-places. -/
lemma norm_lastPathPeriod_le {Ψ : EdgeTuple (1 : D.MFoldTwist) → ℂ}
    {y : ∀ z : Bool, D.GridForm z 0 D.m}
    (hΨ : IsPathDatum (lastPathBound (1 : D.MFoldTwist)) (TwoGridPath.last D.m).edges Ψ)
    (hy : D.FixedByOuterLevels 1 y) (σ : ℂ ≃+* ℂ) {B : Bool → ℝ}
    (hB : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      weylNormSq (σ ∘ (D.lastPathToAlgForm z (y z)).val g) ≤ B z) :
    ‖σ (lastPathPeriod Ψ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  -- By `exists_lastPathPeriod_mem_smul_norm_le` the sum `lastPathPeriod Ψ y` consists of branching
  -- pairings of vectors got from `y` by `m` lifts each. Each lift costs a factor `G` in norm and
  -- each class number is at most `G`.
  let G : ℝ := exp (D.x ^ 99 * D.b ^ 2)
  -- After `j` lifts the norm is at most `G ^ j` times its bound at the start.
  let IsSmall (z : Bool) (j : ℕ) (v : D.LastPathVector z j) : Prop :=
    √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z)
  have h_lift (S : EdgeTuple (1 : D.MFoldTwist)) (z : Bool) (j : ℕ) (hj : j < D.m)
      (g : Gf D.E (D.LastPathIndex z j)) (h : Gf D.E (D.LastPathIndex z (j + 1)))
        (v : D.LastPathVector z j)
      (hv : IsSmall z j v) :
      IsSmall z (j + 1)
        ((lastPathKernel 1 z j).jetMap ((lastPathKernel 1 z j).ω (g, h) (lastPathEdgeDatum S z j))
          v) :=
    calc _ ≤ G * √(weylNormSq (σ ∘ v)) := D.sqrt_weylNormSq_lastPathKernel_le σ S z hj g h v
      _ ≤ G * (G ^ j * √(B z)) := by gcongr
      _ = G ^ (j + 1) * √(B z) := by ring
  let C : ℕ := ((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3
  let R : ℝ := C * (G ^ D.m * √(B false)) * (G ^ D.m * √(B true))
  -- 'C' bounds the branching pairing, so 'R' bounds each term of the sum.
  have h_end {v' : D.LastPathVector false D.m} {v : D.LastPathVector true D.m}
      (hv' : IsSmall false D.m v') (hv : IsSmall true D.m v) :
      ‖σ (1 * D.lastPathPairing v' v)‖ ≤ R :=
    calc _ = ‖(σ ∘ v') ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ (σ ∘ v)‖ := by simp [dotProduct, mulVec]
      _ ≤ _ := D.norm_dotProduct_lastPathBranching_mulVec_le
        (boxes_lastPathColumns_le_natB_mul true le_rfl) _ _
      _ ≤ R := by grw [show √_ ≤ _ from hv', show √_ ≤ _ from hv]
  obtain ⟨L, hL, h_sum⟩ := exists_lastPathPeriod_mem_smul_norm_le hΨ hy (fun z j _ ↦ IsSmall z j)
    σ.toRingHom h_lift
    (fun z g ↦ by simp [IsSmall, sqrt_le_sqrt, hB]) h_end
  -- The number of terms is `L` times the `2 * m + 1` class numbers of the nodes `j < m` of the
  -- half `true` and `j ≤ m` of the half `false`; `(!z).toNat` counts the extra node.
  set n : ℕ := L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
    Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) with hn
  have h_prod (z : Bool) (k : ℕ) (hk : k ≤ D.m + 1) :
      ∏ j ∈ range k, (Nat.card (StdClasses (lastPathLevel (1 : D.MFoldTwist) z j)) : ℝ) ≤ G ^
        k := by
    grw [D.card_stdClasses_lastPathLevel_le z (by grind), prod_const, card_range]
  have hn_le : n ≤ L * (G ^ D.m * G ^ (D.m + 1)) := by
    grw [← h_prod true D.m (by simp), ← h_prod false (D.m + 1) le_rfl]
    simp [hn, -Nat.card_eq_fintype_card]
  have h_const : L * (G ^ D.m * G ^ (D.m + 1)) * (C * G ^ D.m * G ^ D.m) ≤
      exp (D.x ^ 200 * D.b ^ 2) := by
    grw [hL, ← le_exp_of_log_le]
    simpa [C, log_mul, G, NeZero.ne, card_residueRing_twistModulus, prod_q_chosenPlace,
      toAutChar_one_and_toTwist_one_and_Q_one] using
      D.le_of_hasLogBound
  obtain ⟨a, ha, ha_sum⟩ := Set.mem_nsmul_iff_sum.1 h_sum
  calc _ = ‖∑ i, σ (a i)‖ := by rw [← ha_sum, map_sum]
    _ ≤ n * R := by
      simpa using norm_sum_le_of_le univ fun i _ ↦ (by simpa using ha i : ‖σ (a i)‖ ≤ R)
    _ = n * (C * G ^ D.m * G ^ D.m) * √(B false) * √(B true) := by ring
    _ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by grw [hn_le, h_const]

/-! ### Going back through the turns -/

/-- There are constants `c ϑ`, path data `Ψ ϑ` on the last path, a number `β` and a restriction map
`r` from `gridLevelForms` onto the forms on `Y₀` of principal level at the chosen places, such that
the index of the level `levelY ϑ m` times the pairing of `y'` with the chain of lifts of `r φ`
equals `β * Ξ / c ϑ`. Here `Ξ` is `lastPathPeriod` of `Ψ ϑ` at the pair `(y', φ)`, the sum over the
tuples `S` of matrices on the last path of `Ψ ϑ S` times the integral of the pairing of the lifts of
`y'` and `φ` along its two halves. `HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is
`C * ϑ.normQ ^ k * (f ϑ) ^ 2`, with `C` and `k` independent of `ϑ` and `ϑ.normQ` the product of the
norms of the places in the set `Q` of `ϑ`, and `f` is the product over the `m ^ 2` turns of
`turnRatio i j`, a product of ratios of Hecke values at the twist `ϑ`. -/
lemma exists_integral_lowerChainUpTo_eq_lastPathPeriod : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (lastPathBound ϑ) (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (y' : D.GridForm false 0 D.m) (φ : D.gridLevelForms D.m),
          stdLevelIndex (D.levelY ϑ D.m) *
              ∫ x : New.G D.E (D.signsY D.m),
                y' x * D.lowerChainUpTo ϑ D.m (r φ) x ∂(D.spaceY D.m).quotMeasure =
            β * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y' φ.val) / c ϑ) := by
  -- Start from the data of the first path and carry them through the turns to the last path; a
  -- multiple of the sum `lastPathPeriod` of the resulting data is then the period of the first
  -- path.
  obtain ⟨Ψ₀, hΨ₀, g, α, r, hr_onto, h_first⟩ := D.exists_isPathDatum_first
  obtain ⟨c, hc, h_turns⟩ := D.exists_transfersPeriods_first_last
  obtain ⟨Ψ, hΨ, h_back⟩ := h_turns _ Ψ₀ hΨ₀
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, ∀ x : D.PeriodTriple, gridPeriod (.first D.m) Ψ₀ g x =
      β * ((lastPathPeriod (Ψ x.1) fun z ↦ z.rec x.2.1 x.2.2) / triangleGLCard false x.1 D.m / c
        x.1) :=
    h_back _ (D.isProportional_lastPathPeriod Ψ) g
  rw [prod_product' (range D.m) (range D.m) D.turnRatio] at hc
  refine ⟨c, hc, Ψ, hΨ, α * β, r, hr_onto, fun ϑ y' φ ↦ ?_⟩
  have h_index : triangleGLCard false ϑ D.m = stdLevelIndex (D.levelY ϑ D.m) :=
    LevelPlaces.card_GL_levelModulus (D.Y D.m) (D.levelPlaces ϑ)
  rw [h_first, hβ, ← h_index]
  field [show (triangleGLCard false ϑ D.m : ℂ) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero]

/-! ### Values of a form from its pairings -/

/-- The space of values of the algebraic forms on `Y_m` of the dual weight. -/
abbrev DualVector : Type := WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℂ

/-- The integer matrix of the invariant pairing of the dual weight on `Y_m`, that of the conjugate
forms, with the weight on `Y_m`. -/
def dualPairing : Matrix (WeylIndex (D.Y D.m) (D.lastPathColumns false))
    (WeylIndex (D.Y D.m) D.columnsY) ℤ :=
  (exists_isDualPairing_of_isHCParam D.isHCParam_paramY
    (D.isHCParam_lastPathColumns false zero_le)).choose

/-- The matrix `dualPairing` is a duality between the weight `(columnsY, lastEntry m)` on `Y_m` and
its dual weight `(lastPathColumns false, lastPathDetExp false 0)` (columns of the diagram, exponent
of the determinant), normalised at the highest vector of the parameter `paramY m` of `Y_m`. -/
lemma isDualPairing_dualPairing : IsDualPairing D.columnsY (D.lastPathColumns false)
    (D.lastEntry D.m) (D.lastPathDetExp false 0) (D.paramY D.m) D.dualPairing :=
  (exists_isDualPairing_of_isHCParam D.isHCParam_paramY
    (D.isHCParam_lastPathColumns false zero_le)).choose_spec

/-- The hook number of the dual of the weight on `Y_m`: the square norm of the highest weight
polynomial for the pairing by differentiation, a positive integer. -/
abbrev dualHook : ℤ := hookNumber (D.lastPathColumns false) (rankAt fun _ : D.Φ ↦ D.Y D.m)

/-- The product of the hook number of the dual weight, `exp (x ^ 99 * b ^ 2)` and
`exp (x ^ 200 * b ^ 2)` is at most `exp (x ^ 201 * b ^ 2)`. -/
lemma dualHook_mul_exp_le :
    D.dualHook * exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) ≤
      exp (D.x ^ 201 * D.b ^ 2) := by
  have h_hook : (D.dualHook : ℝ) ≤ (((D.natB * D.r ^ 4) ^ (D.natB * D.r ^ 4)) ^ 3 : ℕ) := by
    exact_mod_cast hookNumber_le (boxes_lastPathColumns_le_natB_mul false zero_le)
  grw [h_hook, ← le_exp_of_log_le]
  simpa [log_mul, NeZero.ne] using D.le_of_hasLogBound

/-- Let `ζ` be a vector of the weight on `Y_m`. Suppose that its pairing by `dualPairing` with every
integer vector `w` of the dual weight is `D.dualHook` times an element of `embValRing`. Then every
coordinate of `ζ` is `p`-integral. -/
lemma mem_embValRing_of_dualPairing_eq_dualHook_mul {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ζ : WeylIndex (D.Y D.m) D.columnsY → ℂ}
    (hζ : ∀ w : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ, ∃ a ∈ embValRing,
      (fun k : WeylIndex (D.Y D.m) (D.lastPathColumns false) ↦ (w k : ℂ)) ⬝ᵥ
        D.dualPairing.map (↑) *ᵥ ζ = D.dualHook * a)
    (i : WeylIndex (D.Y D.m) D.columnsY) : ζ i ∈ embValRing := by
  -- The hook number times `ζ i` is the pairing of `ζ` with the `i`-th row of an integer matrix `C`
  -- with `C * dualPairing = dualHook • 1`.
  obtain ⟨C, hC⟩ : ∃ C : Matrix _ _ ℤ, ∀ v : WeylIndex (D.Y D.m) D.columnsY → ℂ,
      C.map (↑) *ᵥ D.dualPairing.map (↑) *ᵥ v = (D.dualHook : ℂ) • v :=
    D.isDualPairing_dualPairing.exists_mul_eq_hookNumber
  obtain ⟨a, ha, h_pair⟩ := hζ (C i)
  have h_coord : (D.dualHook : ℂ) * ζ i = D.dualHook * a := (congrFun (hC ζ) i).symm.trans h_pair
  rwa [mul_left_cancel₀ (by simp) h_coord]


/-- Let `σ` be an automorphism of `ℂ`, `ζ` a vector of the weight on `Y_m` and `K ≥ 0`. Suppose that
for each `v : D.DualVector`, the `σ`-conjugate of the pairing `v ⬝ᵥ dualPairing *ᵥ ζ` has absolute
value at most `K * √(weylNormSq (σ ∘ v))`. Then `weylNormSq (σ ∘ ζ) ≤ K ^ 2`. -/
lemma weylNormSq_le_of_dualPairing (σ : ℂ ≃+* ℂ) {ζ : WeylIndex (D.Y D.m) D.columnsY → ℂ} {K : ℝ}
    (hK : 0 ≤ K)
    (hζ : ∀ v : D.DualVector,
      ‖σ (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ζ)‖ ≤ K * √(weylNormSq (σ ∘ v))) :
    weylNormSq (σ ∘ ζ) ≤ K ^ 2 := by
  -- The squared norm of `σ ∘ ζ` is its pairing with a vector `w` of the same norm.
  obtain ⟨w, hw_norm, hw_pair⟩ : ∃ w : D.DualVector, weylNormSq w = weylNormSq (σ ∘ ζ) ∧
      ∀ u : D.DualVector, u ⬝ᵥ D.dualPairing.map (↑) *ᵥ (σ ∘ ζ) = gramForm w u :=
    D.isDualPairing_dualPairing.exists_eq_gramForm (σ ∘ ζ)
  have h_eq : (weylNormSq w : ℂ) = σ ((σ.symm ∘ w) ⬝ᵥ D.dualPairing.map (↑) *ᵥ ζ) :=
    calc _ = w ⬝ᵥ D.dualPairing.map (↑) *ᵥ (σ ∘ ζ) := (GL.coe_weylNormSq w).trans (hw_pair w).symm
      _ = _ := by simp [dotProduct, mulVec]
  have h_le : weylNormSq w ≤ K * √(weylNormSq w) :=
    calc weylNormSq w = ‖(weylNormSq w : ℂ)‖ := by simp [abs_of_nonneg]
      _ ≤ K * √(weylNormSq (σ ∘ σ.symm ∘ w)) := by
        rw [h_eq]
        exact hζ _
      _ = _ := by simp [Function.comp_def]
  have h_root : √(weylNormSq w) ≤ K :=
    div_sqrt.ge.trans (div_le_of_le_mul₀ (sqrt_nonneg _) hK h_le)
  rw [← hw_norm]
  exact (sqrt_le_iff.1 h_root).2

section Delta

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) (x : Gf D.E (D.Y D.m)) (v : D.DualVector)

/-- The algebraic form `δ_x(v)` of the dual weight on `Y_m`, of level `levelY ϑ m`, supported on the
class of `x`. -/
def lastPathDelta :
    levelSpace (algFormRep (D.lastPathColumns false) (D.lastPathDetExp false 0)) (D.levelY ϑ D.m) :=
  deltaForm stdEmbFin
    ((stdSpace D.E (D.Y D.m)).weightRep (D.lastPathColumns false) (D.lastPathDetExp false 0)) 1 x v

/-- The form `δ_x(v)` as a conjugate form on `Y_m`. -/
def lastPathConjDelta : D.GridForm false 0 D.m :=
  (D.lastPathToAlgForm false).symm (lastPathDelta ϑ x v).val

lemma lastPathToAlgForm_lastPathConjDelta :
    D.lastPathToAlgForm false (lastPathConjDelta ϑ x v) = (lastPathDelta ϑ x v).val :=
  (D.lastPathToAlgForm false).apply_symm_apply _

/-- Let `ϑ` be an `m`-fold twist, `x` a finite point of `Y_m`, `v` a vector of the dual weight,
`δ = lastPathConjDelta ϑ x v` the delta form on `Y_m` with value `v` on the class of `x`, and `φ` a
form in `gridLevelForms`. Then the pair `(δ, φ)` satisfies `FixedByOuterLevels ϑ`: as algebraic
forms, `δ` is fixed by the integral points of `Y_m` congruent to `1` modulo `gridModulus ϑ`, and `φ`
by the level `lastPathLevel ϑ true 0` of `Ỹ^m_0`, the integral points congruent to `1` modulo the
part of that modulus that does not depend on `ϑ`. -/
lemma fixedByOuterLevels_lastPathConjDelta (φ : D.gridLevelForms D.m) :
    FixedByOuterLevels ϑ fun z : Bool ↦ z.rec (lastPathConjDelta ϑ x v) φ.val := by
  -- `lastPathLevel ϑ false 0` is the principal level of `gridModulus ϑ`, which lies in `levelY`.
  have h_level : lastPathLevel ϑ false 0 ≤ D.levelY ϑ D.m := by
    refine Subgroup.map_mono fun k hk ↦ funext fun i ↦ Units.ext ?_
    -- Reduction modulo the place of index `i` factors through reduction modulo `gridModulus ϑ`.
    have h_red : (gridModulus ϑ).reductionGL k = 1 := hk
    have h_place : (D.levelPlaces ϑ.toTameChar).placeAt i ∈ (gridModulus ϑ).places :=
      places_levelModulus.ge ⟨i, rfl⟩
    simpa using! congrArg (fun u ↦ u.1.map (modulusResidue _ h_place)) h_red
  let e := (D.gridSpace 0 true 0 D.m).algFormEquiv (D.isHCParam_lastPathColumns true zero_le)
    (principalLevel (D.LastPathIndex true 0) D.gridLevelGen)
  have h_symm : (e.symm φ).1 = D.lastPathToAlgForm true φ.1 := rfl
  refine Bool.forall_bool.2 ⟨?_, ?_⟩
  · show D.lastPathToAlgForm false (lastPathConjDelta ϑ x v) ∈ _
    rw [lastPathToAlgForm_lastPathConjDelta]
    exact levelSpace_anti h_level (lastPathDelta ϑ x v).2
  · show D.lastPathToAlgForm true φ.1 ∈ _
    rw [← h_symm]
    exact levelSpace_anti (lastPathLevel_le_principalLevel ϑ true 0) (e.symm φ).2

-- Without the seal, the `erw` steps unfold the kernel and time out.
seal HCParam.dsKernel in
/-- Pairing with a delta form reads a value. Let `ϑ` be an `m`-fold twist, `x` a finite point of
`Y_m`, `v` a vector of the dual weight and `y` a form on `Y₀`. The index of the level times the
integral of the delta form `δ_x(v) = lastPathConjDelta ϑ x v` against the chain of lifts
`lowerChainUpTo ϑ m y` is the pairing of `v` with the value at `x` of `lowerChain ϑ y`, the same
chain with values in algebraic forms, divided by the dimension of the weight.

The division by the dimension of the weight is the factor in Schur's orthogonality relations for
matrix coefficients of irreducible representations of compact groups, here for the weight on `Y_m`
paired with its dual. -/
lemma integral_lastPathConjDelta_mul (y : D.principalForms (D.spaceY 0)) :
    stdLevelIndex (D.levelY ϑ D.m) *
        ∫ g : New.G D.E (D.signsY D.m),
          lastPathConjDelta ϑ x v g * D.lowerChainUpTo ϑ D.m y g ∂(D.spaceY D.m).quotMeasure =
      (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).val x) /
        card (WeylIndex (D.Y D.m) D.columnsY) := by
  have h_fix (k : Gf D.E (D.Y D.m)) (hk : k ∈ D.levelY ϑ D.m) :
      algFormRep D.columnsY (D.lastEntry D.m) k (D.lowerChain ϑ y) = D.lowerChain ϑ y :=
    (D.lowerChainAtLevel ϑ y).algFormRep_eq_self_of_mem hk
  -- The integral is a class sum, which the delta form reduces to its term at `x`.
  let L (g : Gf D.E (D.Y D.m)) : D.DualVector →+ ℂ :=
    .mk' (fun w ↦ w ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).1 g) fun w w' ↦
      add_dotProduct w w' _
  let f (g : Gf D.E (D.Y D.m)) : ℂ := L g ((lastPathDelta ϑ x v).1.1 g)
  have h_integral : ∫ g : New.G D.E (D.signsY D.m),
      lastPathConjDelta ϑ x v g * D.lowerChainUpTo ϑ D.m y g ∂(D.spaceY D.m).quotMeasure =
        (card (WeylIndex (D.Y D.m) D.columnsY) * stdLevelIndex (D.levelY ϑ D.m) : ℂ)⁻¹ *
          classIntegral stdRatPoints (D.levelY ϑ D.m) f := by
    erw [← ofAlgForm_toAlgForm D.isHCParam_paramY (lowerChainUpTo ϑ D.m y),
      integral_mul_eq_classIntegral D.isHCParam_paramY (D.levelY ϑ D.m)
        (isAutomorphic_algFormCoeff _) _
        (D.isDualPairing_dualPairing.ofAlgForm_eq_bilin _ _)]
    rfl
  have h_sum : classSum stdRatPoints (D.levelY ϑ D.m) f = L x v := by
    refine classSum_deltaForm L fun γ k ↦ ?_
    have h_value : (D.lowerChain ϑ y).1 ((stdSpace D.E (D.Y D.m)).embFin γ * x * k.1) =
        (stdSpace D.E (D.Y D.m)).weightRep D.columnsY (D.lastEntry D.m) γ
          ((D.lowerChain ϑ y).1 x) := by
      erw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa using! h_fix)]
      exact one_smul ℂ _
    simpa [L, h_value] using! D.isDualPairing_dualPairing.invariant ..
  rw [h_integral, classIntegral_eq_classSum, h_sum]
  · simp [L, field, -Fintype.card_pi]
  · intro k hk g
    have h_left : (lastPathDelta ϑ x v).1.1 (g * k) = (lastPathDelta ϑ x v).1.1 g := by
      simpa using! congrFun (congrArg Subtype.val ((lastPathDelta ϑ x v).2 ⟨k, hk⟩)) g
    have h_right : (D.lowerChain ϑ y).1 (g * k) = (D.lowerChain ϑ y).1 g :=
      congrFun (congrArg Subtype.val (h_fix k hk)) g
    change (lastPathDelta ϑ x v).1.1 (g * k) ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).1
      (g * k) =
      (lastPathDelta ϑ x v).1.1 g ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ y).1 g
    rw [h_left, h_right]

/-- If `x` is integral above `p` and `w` is an integer vector, then the delta form `δ_x(w)` has
`p`-adic gauge at most `1` at every point. -/
lemma weylGauge_lastPathConjDelta_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hx : x ∈ integralAbove (D.Y D.m) p)
    (w : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ) (g : Gf D.E (D.Y D.m)) :
    weylGauge (D.lastPathColumns false) (D.lastPathDetExp false 0) g
      ((D.lastPathToAlgForm false (lastPathConjDelta ϑ x fun i ↦ w i)).val g) ≤ 1 := by
  rw [lastPathToAlgForm_lastPathConjDelta]
  refine (weylGauge_deltaForm_le (n := D.Y D.m) (by simp)).trans ?_
  simp [IsUltrametricDist.norm_intCast_le_one, weylGauge_le_one_iff, hx]

/-- The conjugates of the values of the delta form `δ_x(v)` are no longer than those of `v`, because
the level `levelY ϑ m` is sufficiently small. -/
lemma weylNormSq_lastPathConjDelta_le (σ : ℂ ≃+* ℂ) (g : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.lastPathToAlgForm false (lastPathConjDelta ϑ x v)).val g) ≤
      weylNormSq (σ ∘ v) := by
  rw [lastPathToAlgForm_lastPathConjDelta]
  refine (weylNormSq_deltaForm_le (n := D.Y D.m) (by simp) σ x v g).trans ?_
  simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..)
    (card_lastPathIndex_le false zero_le : card (D.LastPathIndex false 0) ≤ 2 * D.n D.m)]

end Delta

/-- There are constants `c ϑ`, whose modulus is, up to a constant and a fixed power of the norm
`ϑ.normQ` of the places of `ϑ`, the product over the `m ^ 2` turns of `turnRatio`, functions `Ψ ϑ`
of the matrices on the edges that are path data on the last path, a number `β` and a restriction map
`r` from `gridLevelForms` onto the forms on `Y₀`, such that the pairing of `v` with the value at `x`
of `(c ϑ / c 1) • lowerChain ϑ (r φ)` is `β` times `lastPathPeriod` at the pair `(δ_x(v), φ)`: the
sum over the tuples `S` of `Ψ ϑ S` times the integrated pairing of the lifts of `φ` and of the delta
form `δ_x(v) = lastPathConjDelta ϑ x v` along the two halves of the last path. -/
lemma exists_dualPairing_eq_mul_lastPathPeriod : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ,
      (∀ ϑ : D.MFoldTwist, IsPathDatum (lastPathBound ϑ) (TwoGridPath.last D.m).edges (Ψ ϑ)) ∧
      ∃ (β : ℂ) (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)),
        r.range = ⊤ ∧
        ∀ (ϑ : D.MFoldTwist) (φ : D.gridLevelForms D.m) (x : Gf D.E (D.Y D.m))
          (v : D.DualVector),
          v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ((c ϑ / c 1 : ℂ) • D.lowerChain ϑ (r φ)).val x =
            β * lastPathPeriod (Ψ ϑ) fun z : Bool ↦ z.rec (lastPathConjDelta ϑ x v) φ.val := by
  obtain ⟨c, hc, Ψ, hΨ, β, r, hr_onto, h_period⟩ :=
    D.exists_integral_lowerChainUpTo_eq_lastPathPeriod
  refine ⟨c, hc, Ψ, hΨ, card (WeylIndex (D.Y D.m) D.columnsY) * β / c 1, r, hr_onto,
    fun ϑ φ x v ↦ ?_⟩
  have h_value :
      (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain ϑ (r φ)).1 x) / card
        (WeylIndex (D.Y D.m) D.columnsY) =
        β * (lastPathPeriod (Ψ ϑ) (fun z ↦ z.rec (lastPathConjDelta ϑ x v) φ.1) / c ϑ) :=
    (integral_lastPathConjDelta_mul ϑ x v (r φ)).symm.trans (h_period ϑ _ φ)
  simpa [field, mul_comm (c ϑ : ℂ), mulVec_smul, -Fintype.card_pi] using h_value

/-! ### Integrality and size of the values -/

/-- There are constants `c ϑ` whose modulus is, up to a constant and a fixed power of the norm
`ϑ.normQ` of the places of `ϑ`, the product of the ratios `turnRatio`, a restriction map `r` from
`gridLevelForms` onto the forms on `Y₀` and a number `s ≠ 0` with two properties. (a) If the
algebraic form `lastPathToAlgForm true φ` of `φ` has `p`-integral values at a prime `p` that does
not divide `ϑ.normQ`, then `(c ϑ / c 1) • lowerChainAtLevel ϑ (s • r φ)` is in `integralForms`, the
forms with `p`-integral values. (b) For the trivial twist and `σ` in `Aut(ℂ)`, if the `σ`-conjugates
of the values of that algebraic form have squared norm `weylNormSq` at most `B`, then those of
`lowerChain 1 (s • r φ)` have squared norm at most `exp (2 * x ^ 201 * b ^ 2) * B`. -/
lemma exists_lowerChain_integral_and_weylNormSq_le : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    ∃ (r : D.gridLevelForms D.m →ₗ[ℂ] D.principalForms (D.spaceY 0)) (s : ℂ),
      r.range = ⊤ ∧ s ≠ 0 ∧
      (∀ (ϑ : D.MFoldTwist) (p : ℕ) [Fact p.Prime] (place : PadicPlace p)
          (φ : D.gridLevelForms D.m),
        p.Coprime ϑ.normQ → GaugeLe 1 1 (D.lastPathToAlgForm true φ.val) →
        (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ (s • r φ) ∈ integralForms (l := p) place) ∧
      ∀ (σ : ℂ ≃+* ℂ) (φ : D.gridLevelForms D.m) (B : ℝ),
        (∀ g : Gf D.E (D.LastPathIndex true 0),
          weylNormSq (σ ∘ (D.lastPathToAlgForm true φ.val).val g) ≤ B) →
        ∀ g : Gf D.E (D.Y D.m),
          weylNormSq (σ ∘ (D.lowerChain .one (s • r φ)).val g) ≤
            exp (2 * D.x ^ 201 * D.b ^ 2) * B := by
  obtain ⟨c, hc, Ψ, hΨ, β, r, hr_onto, h_value⟩ := D.exists_dualPairing_eq_mul_lastPathPeriod
  obtain ⟨N, hN_ne, hN_le, h_int⟩ := D.exists_mul_lastPathPeriod_mem_embValRing
  -- If `β = 0` all pairings vanish and `s = 1`, `ε = 0` will do; otherwise `s` turns `β` into the
  -- hook number times `N`.
  obtain ⟨s, ε, hs_ne, hε, hs⟩ :
      ∃ s ε : ℂ, s ≠ 0 ∧ (ε = 0 ∨ ε = 1) ∧ s * β = D.dualHook * (ε * N) := by
    obtain rfl | hβ := eq_or_ne β 0
    · exact ⟨1, 0, one_ne_zero, .inl rfl, by simp⟩
    · exact ⟨D.dualHook * N / β, 1, by simp [hβ, hN_ne], .inr rfl, by simp [hβ]⟩
  let Ξ (ϑ : D.MFoldTwist) (φ : D.gridLevelForms D.m) (x : Gf D.E (D.Y D.m))
      (v : D.DualVector) : ℂ :=
    lastPathPeriod (Ψ ϑ) fun z ↦ z.rec (lastPathConjDelta ϑ x v) φ.1
  have h_pair (ϑ : D.MFoldTwist) (φ : D.gridLevelForms D.m) (x : Gf D.E (D.Y D.m))
      (v : D.DualVector) :
      v ⬝ᵥ D.dualPairing.map (↑) *ᵥ ((c ϑ / c 1 : ℂ) • D.lowerChain ϑ (s • r φ)).1 x =
        D.dualHook * (ε * (N * Ξ ϑ φ x v)) :=
    calc _ = s * β * Ξ ϑ φ x v := by simp [Ξ, ← h_value, mulVec_smul, mul_left_comm, mul_assoc]
      _ = _ := by rw [hs, mul_assoc, mul_assoc]
  refine ⟨c, hc, r, s, hr_onto, hs_ne, fun ϑ p _ _ φ hp hφ ↦ ?_, fun σ φ B hB x ↦ ?_⟩
  · -- (a) At integral points the delta forms of integral vectors are integral.
    have hε_int : ε ∈ embValRing := by obtain rfl | rfl := hε <;> simp
    have hΞ_int {x : Gf D.E (D.Y D.m)} (hx : x ∈ integralAbove (D.Y D.m) p)
        (w : WeylIndex (D.Y D.m) (D.lastPathColumns false) → ℤ) :
        N * Ξ ϑ φ x (fun i ↦ w i) ∈ embValRing := by
      refine h_int (hΨ ϑ) (fixedByOuterLevels_lastPathConjDelta ϑ x _ φ) hp (Bool.forall_bool.2
        ⟨weylGauge_lastPathConjDelta_le_one ϑ x hx w, fun g ↦ ?_⟩)
      simpa only [mul_one] using hφ g
    exact weylGauge_le_one_of_integralAbove _ fun x hx ↦
      D.mem_embValRing_of_dualPairing_eq_dualHook_mul fun w ↦
        ⟨_, mul_mem hε_int (hΞ_int hx w), h_pair ϑ φ x _⟩
  -- (b) The conjugates of the sum `Ξ` for delta forms are small.
  have hΞ_le (v : D.DualVector) :
      ‖σ (Ξ 1 φ x v)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) * √B :=
    D.norm_lastPathPeriod_le (hΨ 1) (fixedByOuterLevels_lastPathConjDelta 1 x v φ) σ
      (B := fun z ↦ if z then B else weylNormSq (σ ∘ v))
      (Bool.forall_bool.2 ⟨weylNormSq_lastPathConjDelta_le 1 x v σ, hB⟩)
  have hε_le : ‖σ ε‖ ≤ 1 := by obtain rfl | rfl := hε <;> simp
  have h_hook : (0 : ℝ) ≤ D.dualHook := mod_cast hookNumber_pos.le
  have h_pair_le (v : D.DualVector) :
      ‖σ (v ⬝ᵥ D.dualPairing.map (↑) *ᵥ (D.lowerChain .one (s • r φ)).1 x)‖ ≤
        exp (D.x ^ 201 * D.b ^ 2) * √B * √(weylNormSq (σ ∘ v)) :=
    calc _ = ‖σ (D.dualHook * (ε * (N * Ξ 1 φ x v)))‖ := by
          rw [← h_pair, div_self (c 1).ne_zero, one_smul]
          rfl
      _ = D.dualHook * ‖σ ε‖ * N * ‖σ (Ξ 1 φ x v)‖ := by
          simp [abs_of_nonneg h_hook, mul_assoc]
      _ ≤ D.dualHook * 1 * exp (D.x ^ 99 * D.b ^ 2) *
          (exp (D.x ^ 200 * D.b ^ 2) * √(weylNormSq (σ ∘ v)) * √B) := by
          grw [hε_le, hN_le, hΞ_le]
      _ = D.dualHook * exp (D.x ^ 99 * D.b ^ 2) * exp (D.x ^ 200 * D.b ^ 2) * √B *
          √(weylNormSq (σ ∘ v)) := by ring
      _ ≤ _ := by grw [D.dualHook_mul_exp_le]
  refine (D.weylNormSq_le_of_dualPairing σ (by positivity) h_pair_le).trans_eq ?_
  rw [mul_pow, sq_sqrt ((weylNormSq_nonneg _).trans (hB 1)), ← exp_nat_mul, Nat.cast_ofNat,
    ← mul_assoc]

/-- The space `gridLevelForms` of forms of level `J(𝔟)` on `Ỹ^m_0`, the space at the outer end of
the half `true` of the last path, is spanned by the forms `φ` whose algebraic forms
`lastPathToAlgForm true φ` are short: their values are integral at every prime and all conjugates of
the values have squared norm at most `exp (x ^ 99 * b ^ 2)`, with `x = D.x` the length of the prime
sum and `b = D.b` the weight at the `b`-places. -/
lemma span_isShort_eq_top_gridLevelForms : span ℂ {φ : D.gridLevelForms D.m |
    IsShort (exp (D.x ^ 99 * D.b ^ 2)) (D.lastPathToAlgForm true φ.val)} = ⊤ := by
  have h_card : card (D.LastPathIndex true 0) ≤ 2 * D.n D.m := card_lastPathIndex_le true zero_le
  have h_alg : span ℂ {φ : levelSpace (algFormRep (D.lastPathColumns true)
    (D.lastPathDetExp true 0))
      (principalLevel (D.LastPathIndex true 0) D.gridLevelGen) |
        IsShort (exp (D.x ^ 99 * D.b ^ 2)) φ.1} = ⊤ := by
    refine New.span_isShort_eq_top
      (D.classAut_eq_bot_of_le_chosenLevel
        (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen) h_card)
      P.conductor_mem_differentIdeal (by grw [boxes_lastPathColumns_le_natB_mul true zero_le,
        h_card]) ?_
    grw [shortBasisConst, h_card]
    exact le_exp_of_log_le D.le_of_hasLogBound
  -- Transport along the isomorphism `e` between algebraic forms and forms of level `gridLevelGen`.
  let e : _ ≃ₗ[ℂ] D.gridLevelForms D.m :=
    (D.gridSpace 0 true 0 D.m).algFormEquiv (D.isHCParam_lastPathColumns true zero_le)
      (principalLevel (D.LastPathIndex true 0) D.gridLevelGen)
  have h_symm (φ : D.gridLevelForms D.m) : (e.symm φ).1 = D.lastPathToAlgForm true φ.1 := rfl
  rw [← e.range, e.range_eq_map, ← h_alg, map_span, LinearEquiv.coe_coe, e.image_eq_preimage_symm]
  simp only [Set.preimage_ofPred_eq, h_symm]

/-- The space of forms on `Y₀` of principal level at the chosen places is spanned by auxiliary forms
with integral and small lifts. There are constants `c ϑ`, whose modulus is, up to a constant and a
fixed power of the norm `ϑ.normQ` of the places of `ϑ`, the product of the ratios `turnRatio`, such
that this space is spanned by the forms `y` with two properties: for all twists `ϑ`,
`(c ϑ / c 1) • lowerChainAtLevel ϑ y` has values integral at every prime not dividing `ϑ.normQ`, and
all conjugates of the values of `lowerChain 1 y`, the chain of lifts for the trivial twist, have
squared norm `weylNormSq` at most `exp (x ^ 202 * b ^ 2)`, with `x = D.x` the length of the prime
sum and `b = D.b` the weight at the `b`-places. -/
lemma exists_span_short_lifts_eq_top : ∃ c : D.MFoldTwist → ℂˣ,
    D.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ c ϑ)
      (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧
    span ℂ {y : D.principalForms (D.spaceY 0) |
      (∀ (ϑ : D.MFoldTwist) (l : ℕ) [Fact l.Prime] (place : PadicPlace l), l.Coprime ϑ.normQ →
        (c ϑ / c 1 : ℂ) • D.lowerChainAtLevel ϑ y ∈ integralForms (l := l) place) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : Gf D.E (D.Y D.m)),
        weylNormSq (σ ∘ (D.lowerChain .one y).val g) ≤ exp (D.x ^ 202 * D.b ^ 2)} = ⊤ := by
  -- Short forms `φ` span and `r` is onto, so the forms `s • r φ` span.
  obtain ⟨c, hc, r, s, hr_onto, hs_ne, h_int, h_small⟩ :=
    D.exists_lowerChain_integral_and_weylNormSq_le
  refine ⟨c, hc, eq_top_mono ?_ hr_onto⟩
  rw [r.range_eq_map, ← D.span_isShort_eq_top_gridLevelForms, map_span_le]
  intro φ ⟨hφ_int, hφ_small⟩
  refine (smul_mem_iff _ hs_ne).1 (subset_span
    ⟨fun ϑ p _ place hp ↦ h_int ϑ p place φ hp (hφ_int p), fun σ g ↦ ?_⟩)
  calc _ ≤ exp (2 * D.x ^ 201 * D.b ^ 2) * exp (D.x ^ 99 * D.b ^ 2) :=
        h_small σ φ _ (hφ_small σ) g
    _ = exp (2 * D.x ^ 201 * D.b ^ 2 + D.x ^ 99 * D.b ^ 2) := by rw [exp_add]
    _ ≤ _ := exp_le_exp.2 D.le_of_hasLogBound

end New.Data

end

end GrhPort1

-- New.OneLift.ComparisonOperator.GluedForms
section GrhPort2

/-!
# Gluing: the descent of product forms and the denominators

This file treats forms on the definite space `V = V″ ⊕ V°` glued, in
`New.OneLift.ComparisonOperator.GluedLattices`, from a vector for `V″` and a vector for `V°`
across a change of lattice at the chosen places.

The data are a descent pair `O` (`New.DescentPair`), with the space `W = O.W` of rank `r`, and a
splitting `V : New.Rows.DividedSplitting N m a O z`. Here `N` indexes `V″`, `m` indexes `V°`,
`z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo `ϖ²`,
the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.

The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

This file computes the descent to `W` of product forms on a glued lattice, from which the slices
of a lift are read off. It also bounds the p-adic gauge of the Cartan product at the point
`(h, h') γ`.

## Main definitions and results

* Slices of lifts. `New.Rows.DividedSplitting.normalizedDescent_productForm`: if `V.IsGlued s L` and
  `b * b' = O.charV`, the descent to `W` of a product form is the complex conjugate of the product
  of `L.weilScalar` with a sum over the congruence group, whose terms are products of a kernel on
  `V″` and one on `V°`. `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm`: the
  same for the sum of product forms over the classes, with `New.Rows.kernelClassSum` on `V″`.
* The denominators. `New.Rows.DividedSplitting.weylGauge_cartanProduct_le`: for a glued lattice, a
  natural number `M ≠ 0` divisible by `ϖ` and points `h`, `h'` on the two summands, the gauge of
  the product of two vectors at the point `(h, h') γ` (with `(h, h')` made block diagonal along
  `V.ε : N ⊕ m ≃ n`) is at most `‖M‖⁻¹ ^ V.denominatorExponent` times their gauges.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`, `New.Rows.liftMod`: `levelModulus c` is the modulus ϖ^c·Q, and
  `levelModulus c false` is ϖ^c. `liftMod` is a chosen lift of an invertible matrix modulo an
  ideal to an integral point of G_f that is 1 outside the places dividing the ideal and their
  conjugates.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.modKernel`: The theta kernel at (g, h) of the datum given by a function on matrices modulo an
  ideal and the Fock vector of a polynomial.
* `New.WeylIndex`: `WeylIndex n κ` indexes the standard basis of the vectors of weight κ in n
  letters. Here `κ τ h` is the number of columns of height h at the infinite place τ.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and
`New.OneLift.ComparisonOperator.FirstFactors` for related work.
-/

noncomputable section

namespace New.Rows

/-!
## The descent of product forms

The descent `O.normalizedDescent` pairs a form on `V` with the theta kernel; it is adjoint to the
lift from `W`. So the slices of a lift are read off from the descents of product forms.

* `New.Rows.DividedSplitting.normalizedDescent_classForm_mul`: the descent of the form supported on
  the class of `h * L.point` is the complex conjugate of the product of `L.weilScalar` with a kernel
  at `h`. The datum of the kernel at `S` is nonzero only when `(ϖ γ⁻¹) S ≡ ϖ (1; 0)` modulo `ϖ²`.
  There it is a product of values of `O.tamePart` on determinants at the places of `Q`.
* `New.Rows.fockPoly_cartanProduct`: the Fock polynomial of the product of a vector on `V″` and a
  vector on `V°` is the product of their polynomials.
-/

section GluedFormTheta

open Matrix ComplexConjugate Finset Modulus MvPolynomial Sum

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z) {L : DividedLattice O}

omit [DecidableEq n] in
/-- The kernel `kernelClassSum` of `c • y` is `c` times that of `y`. It is the sum, over classes `h`
of the level fixing the rows `w` and the columns off `e`, of the theta kernel of W (signs `O.signs`)
and the standard space on `m`, with character `b` on the latter and the polynomial of `y h`. -/
lemma kernelClassSum_smul [DecidableEq m] [WeilData E]
    (b : AutChar E) (w : Matrix a m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (c : ℂ) (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) :
    kernelClassSum O b w e (fun h : Gf E m ↦ c • y h) g = c * kernelClassSum O b w e y g := by
  simp [kernelClassSum, mul_classSum, ← modKernelBilin_apply]

omit [DecidableEq r] in
/-- Let `f : N → n` map the letters `N` to the letters `n`, and let `κ` satisfy
`HasColumnsBelow n N κ`: `#N ≤ #n`, and `κ` has no column of a height `h` with `#N ≤ h < #n`. The
polynomial `letterPoly` of the image of `y` under the Schur matrix of the inclusion matrix of `f` is
the polynomial of `y` with the rows of its variables renamed along `f`. -/
lemma letterPoly_schur_inclMatrix_mulVec {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (hκ : HasColumnsBelow n N κ) (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ) (f : N → n)
    (y : WeylIndex N κ → ℂ) :
    letterPoly s ord c κ (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ y) =
      renameRowsCols f id (letterPoly s ord c κ y) := by
  -- The Schur matrix acts on polynomials by substituting the transpose, with no determinant factor.
  have h_toPoly : toPoly (fun _ : Φ ↦ n) κ (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ y) =
      rowSubst (fun _ : Φ ↦ (inclMatrix ℂ f)ᵀ) (toPoly (fun _ : Φ ↦ N) κ y) := by
    rw [toPoly_schur hκ.fitsRanks, hκ.schurDetExp_eq_zero, detPow_zero, mul_one]
  -- This substitution sends the variable in row `i` to that in row `f i`.
  rw [letterPoly, letterPoly, LinearMap.comp_apply, LinearMap.comp_apply, h_toPoly]
  simp [rowSubst, fockLetters, inclMatrix, rename_bind₁, bind₁_bind₁, Matrix.one_apply]

/-- Let `ε : N ⊕ m ≃ n` split the indices of `V = V″ ⊕ V°`, and let `O.colsPlus` and `O.colsMinus`
satisfy `HasColumnsBelow`: each column of height below the rank of `V` has height below the rank of
`V″`, respectively of `V°`. For `y` of weight `O.colsPlus` on `V″` and `η` of weight `O.colsMinus`
on `V°`, the polynomial `O.fockPoly` of `cartanProduct ε 1 y η` is the polynomial `letterPoly` of
`y` in the variables of the basis vectors of `O.W` of sign `1` on the rows of `V″`, times that of
`η` in the variables of sign `-1` on the rows of `V°`. -/
lemma fockPoly_cartanProduct [DecidableEq m] (h_plus : HasColumnsBelow n N O.colsPlus)
    (h_minus : HasColumnsBelow n m O.colsMinus) (ε : N ⊕ m ≃ n)
    (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ) :
    O.fockPoly (cartanProduct ε 1 y η) =
      renameRowsCols (ε ∘ inl) id (letterPoly O.signs O.numbering 1 O.colsPlus y) *
        renameRowsCols (ε ∘ inr) id (letterPoly O.signs O.numbering (-1) O.colsMinus η) := by
  -- The polynomial is read on the image under `mixedCartan`, the tensor of the included vectors.
  calc O.fockPoly (cartanProduct ε 1 y η)
    _ = O.tensorPoly ((mixedCartan n O.colsPlus O.colsMinus).matrix.map (↑) *ᵥ
          cartanProduct ε 1 y η) := rfl
    _ = letterPoly O.signs O.numbering 1 O.colsPlus
            (schur O.colsPlus (fun _ ↦ inclMatrix ℂ (ε ∘ inl)) *ᵥ y) *
          letterPoly O.signs O.numbering (-1) O.colsMinus
            (schur O.colsMinus (fun _ ↦ inclMatrix ℂ (ε ∘ inr)) *ᵥ η) := by
      rw [mixedCartan_mulVec_cartanProduct h_plus h_minus, transpose_vecMulVec,
        DescentPair.tensorPoly_vecMulVec]
    _ = _ := by
      rw [letterPoly_schur_inclMatrix_mulVec h_plus, letterPoly_schur_inclMatrix_mulVec h_minus]

namespace DividedSplitting

/-- Let `ϖ` generate the product of the chosen places of `O`, let `Q` be the product of its twist
places, and let `idem` be the adele that is `1` at the places dividing `ϖ² Q = O.levelModulus 2` and
`0` elsewhere. Let `γ = L.point` be a unitary point at the chosen places with `ϖ γ⁻¹` integral. If
`idem * (γ⁻¹ x)` has integral entries, then so has `idem * x`. -/
lemma idem_mul_mem_of_inv_mul_mem (x : Matrix n r (𝔸f E))
    (hx : ∀ (k : n) (j : r),
      idem (O.levelModulus 2).places * (L.point⁻¹.val.val * x) k j ∈ Ô E) (i : n) (j : r) :
    idem (O.levelModulus 2).places * x i j ∈ Ô E := by
  -- By unitarity the conjugate of `ϖ γ⁻¹` is `conj ϖ • γᵀ`, which is integral. Here `conj ϖ` is
  -- `1` at a place `w` of the level, as `star w` is not a chosen place.
  refine idem_mul_mem_Ô.2 fun w hw ↦ ?_
  have hπ : O.genIdele.val (star w) = 1 :=
    genIdele_apply_of_notMem fun ⟨t, ht⟩ ↦
      (isConjDisjoint_places _).le_bot ⟨hw, places_levelModulus.ge ⟨inl t, ht⟩⟩
  have h_int (k : n) : star (O.genIdele * L.point.val.valᴴ k i) ∈ Ô E := by
    rw [← U.inv_val_eq_conjTranspose]
    exact star_mem_Ô (L.mul_inv_mem k i)
  have h_sum : ∑ k : n, star (O.genIdele * L.point.val.valᴴ k i) *
      (idem (O.levelModulus 2).places * (L.point⁻¹.val.val * x) k j) ∈ Ô E :=
    sum_mem fun k _ ↦ mul_mem (h_int k) (hx k j)
  simpa [mul_assoc, mul_left_comm _ (idem _), ← mul_sum, ← Matrix.mul_apply,
    ← Matrix.mul_assoc, hw, hπ] using mem_Ô.1 h_sum w

omit [DecidableEq N] in
/-- Let `ϖ` generate the product of the chosen places, with class `V.genResidue` modulo `ϖ²`, let
`Q` be the product of the twist places, and let `ι` be the inclusion matrix of `O.incl : r ↪ n`. The
map `liftFn` extends a function on matrices modulo `ϖ² Q` to adelic vectors `x`, by `0` where `x` is
not integral at the places of `ϖ² Q`. Consider two functions of `T`, supported on `ϖ T ≡ ϖ ι` and on
`(ϖ γ⁻¹) T ≡ ϖ ι` modulo `ϖ²`, where `γ = L.point` and `L.reducedInverse` is `ϖ γ⁻¹` modulo `ϖ²`. On
its support each is the product over the twist places of the residue characters `O.tamePart` at the
determinant of the rows `O.incl` of `T`. Then the extension of the first at `γ⁻¹ x` equals that of
the second at `x`. -/
lemma liftFn_datum_point_inv_mul (x : n × r → 𝔸f E) :
    (O.levelModulus 2).liftFn
        ((fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if V.genResidue • T.map reduceToChosenModulusSq =
              V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
            ∏ i : O.TwistIndex, O.tamePart (O.placeAt (inr i))
              ((T.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0) ∘ vecToMatrix)
        (matrixToVec (L.point⁻¹.val.val * vecToMatrix x)) =
      (O.levelModulus 2).liftFn
        ((fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if L.reducedInverse * T.map reduceToChosenModulusSq =
              V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
            ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
              ((T.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0) ∘ vecToMatrix) x := by
  classical
  -- Each side is `0` unless its vector, `γ⁻¹ x` or `x`, is integral on the level.
  simp only [liftFn_apply, vecToMatrix, Function.comp_apply, DividedLattice.reducedInverse,
    Matrix.map,
    smul_of, ← ext_iff, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Gf.coe_inv,
    Prod.forall, factor_reduction, modulusResidue_reduction, Matrix.mul_apply, MulMemClass.mk_mul_mk,
    ← map_mul, ← map_sum]
  split
  next h_inv_mul =>
    have hx : ∀ (i : n) (j : r), idem (O.levelModulus 2).places * x (i, j) ∈ Ô E :=
      idem_mul_mem_of_inv_mul_mem (vecToMatrix x) h_inv_mul
    rw [dite_eq_left hx]
    refine ite_congr (propext (forall₂_congr fun i j ↦ ?_))
      (fun _ ↦ prod_congr rfl fun l _ ↦ ?_) fun _ ↦ rfl
    · -- The two conditions agree, as `genIdele γ⁻¹ x = (genIdele γ⁻¹) x` entrywise.
      congr! 2
      ext
      simp [matrixToVec, Matrix.mul_apply, mul_sum, mul_left_comm, mul_assoc]
    · -- At a place of `Q` the matrix `γ⁻¹` is `1`, so `γ⁻¹ x` and `x` have the same component.
      congr 3 with i j
      congrm ⟦⟨_ * ?_, _⟩⟧
      have h_one : L.point⁻¹.val.val.map (evalAt (O.twistPlace l)) = 1 :=
        congrArg Units.val (atPlace_twistPlace_eq_one (inv_mem L.mem_supportedOn) l)
      have h_comp : (L.point⁻¹.val.val * vecToMatrix x).map (evalAt (O.twistPlace l)) =
          (vecToMatrix x).map (evalAt (O.twistPlace l)) := by
        rw [Matrix.map_mul, h_one, Matrix.one_mul]
      exact congrFun₂ h_comp i j
  next h_inv_mul =>
    split_ifs with hx h_cond
    · -- If `x` is integral and satisfies the condition, multiply the condition by `genResidue`:
      -- as `genResidue ^ 2 = 0`, the entries of `genIdele ^ 2 γ⁻¹ x` vanish modulo `ϖ²`, so
      -- `γ⁻¹ x` is integral (`reduction_levelModulus_eq_zero_iff`), against `h_inv_mul`.
      refine (h_inv_mul fun i j ↦ ?_).elim
      simpa [matrixToVec, mul_assoc, Matrix.mul_apply, mul_sum, mul_left_comm, inclMatrix, sq,
        reduction_levelModulus_eq_zero_iff.2, ← map_mul, reduction_levelModulus_eq_zero_iff,
        ← map_sum, Matrix.one_apply] using congrArg (V.genResidue * ·) (h_cond i j)
    all_goals rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
omit [DecidableEq N] in
/-- Let `v` be a vector of the weight whose columns are counted by `O.columnCount`, and let
`γ = L.point`, so that `L.reducedInverse` is `ϖ γ⁻¹` modulo `ϖ²`, with `ϖ` generating the product of
the chosen places. The form `classForm O (h γ) v` on the standard definite space of rank `n` is
supported on the class of `h γ`. Its descent `O.normalizedDescent` to the space `O.W` is, at `g`,
the complex conjugate of a product of two factors. One is `L.weilScalar = χ(δ) / √|δ| ^ #r`, with
`δ` the determinant of `γ` at the chosen places and `χ` the character attached to `O.charW`. The
other is the theta kernel `modKernelStdSpace` of `O.W` and the standard space at `(g, h)`, for the
characters `O.charW`, `O.charV` of the two spaces, the Fock polynomial `O.fockPoly (star v)` of the
conjugate vector, and the following function of `S` modulo `ϖ² Q`. It is `0` unless
`(ϖ γ⁻¹) S ≡ ϖ • inclMatrix _ O.incl` modulo `ϖ²`, and it is then the product over the twist places,
those of `Q`, of the residue characters `O.tamePart` at the determinant of the rows `O.incl` of
`S`. -/
lemma normalizedDescent_classForm_mul [WeilData E]
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) (h : Gf E n) :
    O.normalizedDescent (classForm O (h * L.point) v) g =
      conj (L.weilScalar * modKernelStdSpace O.W O.charW O.charV (O.levelModulus 2)
        (fun S : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if L.reducedInverse * S.map reduceToChosenModulusSq =
            V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
          ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
            ((S.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0)
        (O.fockPoly (star v)) g h) := by
  -- Split off `L.point` from the point `(g, h γ)`. By `pairWeil_schrodingerOp_of_mem_supportedOn`
  -- it acts on the finite datum by the scalar `L.weilScalar` and the substitution `y ↦ γ⁻¹ y`, and
  -- `liftFn_datum_point_inv_mul` compares the data.
  have h_supp_chosen : L.point ∈ Gf.supportedOn n (Set.range O.chosenPlace) := L.mem_supportedOn
  -- `γ` lies at the places of the level and is `1` at those of `Q`, which do not change `det γ`.
  obtain ⟨h_supp_level, h_det⟩ : L.point ∈ Gf.supportedOn n (O.levelModulus 2).places ∧
      detOn (O.levelModulus 2).places L.point.val = detOn (Set.range O.chosenPlace)
        L.point.val := by
    aesop (add simp [places_levelModulus, atPlace_twistPlace_eq_one, Set.Sum.elim_range])
  rw [normalizedDescent_classForm]
  -- `erw`: the kernel has the datum and the two points only up to unfolding their pairings.
  -- Write the point as `(g, h) * (1, γ)`, so that `γ` acts on the datum.
  erw [← mul_one g, ← Prod.one_mk_mul_one_mk, modKernel, ← Prod.mk_mul_mk, pairTheta_mul,
    pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem_supportedOn (isConjDisjoint_places _)
      (one_mem _) h_supp_level, h_det]
  simp [pairTheta, DescentPair.residueBlockDatum, ← V.genResidue_smul_eq_inclMatrix_iff,
    DividedLattice.weilScalar,
    -elim_inl, -elim_inr, -coe_units_inv]
  congr with x
  exact V.liftFn_datum_point_inv_mul x

/-- Let `Y` be invertible modulo `ϖ²` and `1` modulo `ϖ`, let `k = liftMod Y` be its chosen lift to
an integral unitary point, reduced at a place by `stdLevel.reduceAt`, and let `x` be a matrix modulo
`ϖ² Q`. Suppose that the rows `S` of `x Y` in `N` satisfy `w S = w ι` modulo `ϖ²`, where
`w = V.stackOverGenScalar s` is `s` stacked above `ϖ • 1` and `ι` is the inclusion matrix of
`V.fixedEmb`. Then the product over the twist places of the residue characters `O.tamePart` at the
determinant of the rows `O.incl` of `x` is `χ` of the determinant of the same rows of `x k`, divided
by the product of `O.tamePart (det k)` over the twist places. Here `χ = charOfTamePart` is the
product of the `O.tamePart` over all places dividing `ϖ² Q`. -/
lemma prod_twist_det_eq_inv_mul_charOfTamePart {s : Matrix a N O.chosenModulusSq.ResidueRing}
    (x : Matrix n r (O.levelModulus 2).ResidueRing) (Y : V.congruenceGroup)
    (h_stack_mul_eq : V.stackOverGenScalar s *
        (x.map reduceToChosenModulusSq * Y.val.val).submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb) :
    ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
        ((x.map (levelResidueAt (inr i))).submatrix O.incl id).det =
      (∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
          (stdLevel.reduceAt ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i)) (liftMod Y.val)).val.det)⁻¹ *
        charOfTamePart (O.levelModulus 2) O.tamePart
          ((x * ((O.levelModulus 2).reductionGL (liftMod Y.val)).val).submatrix
            ((V.ε ∘ inl) ∘ V.fixedEmb) id).det := by
  -- The character modulo `ϖ² Q` is the product of the `O.tamePart` over the places of the level.
  have h_char (t : (O.levelModulus 2).ResidueRing) :
      charOfTamePart (O.levelModulus 2) O.tamePart t =
        ∏ᶠ j, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) j) (levelResidueAt j t) :=
    (finprod_comp_equiv (.trans (.ofInjective _ O.apart.1)
      (.subtypeEquivRight fun _ ↦ by rw [places_levelModulus]))).symm
  -- The rows `V.genResidue • 1` in `V.stackOverGenScalar s` give `S ≡ inclMatrix V.fixedEmb`
  -- modulo `ϖ` for the rows `S` of `x Y` in `N`.
  let S : Matrix N r (O.levelModulus 2).ResidueRing :=
    (x * ((O.levelModulus 2).reductionGL (liftMod Y.val)).val).submatrix (V.ε ∘ inl) id
  have hS : V.genResidue • S.map reduceToChosenModulusSq =
      V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb := by
    simpa [S, stackOverGenScalar, ← submatrix_map] using congrArg toRows₂ h_stack_mul_eq
  -- So at the chosen places the rows `V.fixedEmb` of `S` have determinant `1`.
  have h_tame (i : O.ChosenIndex) :
      O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))
        (levelResidueAt (inl i) (S.submatrix V.fixedEmb id).det) = 1 := by
    simp [RingHom.map_det, ← submatrix_map, (V.genResidue_smul_eq_inclMatrix_iff S V.fixedEmb).1 hS,
      inclMatrix, -elim_inl]

  -- At the places of `Q` the lift of `Y` reduces to `1`.
  have h_lift (i : O.TwistIndex) :
    stdLevel.reduceAt ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i)) (liftMod Y.val) = 1 :=
    stdLevel.reduceAt_eq_one_of_atPlace (atPlace_twistPlace_eq_one (liftMod_mem_supportedOn Y.val)
      i)
  change _ = _ * charOfTamePart (O.levelModulus 2) O.tamePart (S.submatrix V.fixedEmb id).det
  rw [h_char, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, prod_eq_one fun i _ ↦ h_tame i]
  simp [S, RingHom.map_det, ← submatrix_map, h_lift, Function.comp_def, V.equiv_inl_fixedEmb,
    -elim_inr]

variable {s : Matrix a N O.chosenModulusSq.ResidueRing} {b b' : AutChar E}

open scoped Classical in
/-- Let `V.ε : N ⊕ m ≃ n` split the standard definite space on `n` as `V″ ⊕ V°`, with indices `N`
and `m`. Let `ϖ` generate the product of the chosen places, let the lattice `L` with point `γ` be
glued for `s` (`IsGlued`), and let the characters `b`, `b'` have product `O.charV`. The product form
is the form supported on the class of `diag(h, h') γ` built from the Cartan product of `y` and `η`.
Its descent to `O.W` is, at `g`, the complex conjugate of `L.weilScalar = χ(δ) / √|δ| ^ #r` (`δ` the
determinant of `γ` at the chosen places, `χ` attached to `O.charW`) times a sum over `Y` in
`V.congruenceGroup`, the invertible matrices modulo `ϖ²` that are `1` modulo `ϖ`. The term of `Y` is
a product of two theta kernels `modKernelStdSpace` of `O.W` with a standard space, at `g` times the
integral lift `liftMod Y`.
* On `V″`, at `h`: the finite datum `columnDatum` at `σ` is the character `charOfTamePart` of the
determinant of the rows `e = V.fixedEmb` of `σ` if `w σ ≡ w * inclMatrix _ e` modulo `ϖ²`, where
`w = V.stackOverGenScalar s` is `s` above `ϖ • 1`, and `0` otherwise. The polynomial is that of
`star y` in the basis vectors of `O.W` of sign `1`.
* On `V°`, at `h'`: the datum is the indicator of the inclusion matrix of `z : r ↪ m`, and the
polynomial is that of `star η` in the basis vectors of sign `-1`. -/
lemma normalizedDescent_productForm [DecidableEq m] [Fintype a] [WeilData E]
    (hL : V.IsGlued s L) (hb : b * b' = O.charV) (h : Gf E N)
    (h' : Gf E m) (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent (V.productForm L (h, h') y η) g =
      conj (L.weilScalar * ∑ Y : V.congruenceGroup,
        modKernelStdSpace O.W O.charW b (O.levelModulus 2)
            (columnDatum (charOfTamePart (O.levelModulus 2) O.tamePart) reduceToChosenModulusSq
              (V.stackOverGenScalar s) V.fixedEmb)
            (letterPoly O.signs O.numbering 1 O.colsPlus (star y)) (g * (liftMod Y.val).val) h *
          modKernelStdSpace O.W O.charW b' O.chosenModulusSq
            (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
            (letterPoly O.signs O.numbering (-1) O.colsMinus (star η))
            (g * (liftMod Y.val).val) h') := by
  -- Apply `normalizedDescent_classForm_mul` on the left. On the right, join the two kernels by the
  -- rule for sums `modKernelStdSpace_block` and move the lift of `Y` into the finite datum. Both
  -- sides are then values of the bilinear form `modKernelBilin`, and it remains to compare the
  -- finite data and the polynomials.
  change O.normalizedDescent (classForm O (U.block V.ε (h, h') * L.point) (cartanProduct V.ε 1 y η))
    g =
    _
  rw [V.normalizedDescent_classForm_mul]
  simp_rw [← modKernel_factor levelModulus_ideal_le, ← modKernelStdSpace_block V.ε, hb,
    modKernel_mul_stdLevel_left, ← modKernelBilin_apply, ← LinearMap.sum_apply, ← map_sum]
  refine congrArg conj (congrArg (L.weilScalar * ·)
    (congrArg₂ (fun Ψ P ↦ modKernelBilin _ _ _ _ _ _ _ Ψ P) ?_ ?_))
  · -- The finite data at a matrix `x`. By `hL.indicator_eq_sum` the left datum is a sum over `Y`
    -- with the same support conditions as on the right; compare the values on the support.
    ext x
    simp [← ite_and, ← submatrix_map, columnDatum, reduceAt_liftMod_congruenceGroup,
      hL.indicator_eq_sum, IsBlockNormalised,
      O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.1 O.tame_eq_one,
      Pi.single_apply, -elim_inl, -elim_inr]
    refine sum_congr rfl fun Y _ ↦ ite_congr rfl (fun h_supp ↦ ?_) fun _ ↦ rfl
    exact V.prod_twist_det_eq_inv_mul_charOfTamePart x Y h_supp.2
  · -- Conjugation commutes with the product `cartanProduct`, and the polynomial of a product is the
    -- product of the polynomials.
    have h_star : star (cartanProduct V.ε 1 y η) = cartanProduct V.ε 1 (star y) (star η) :=
      map_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2 _ _ _ conj
    rw [h_star, fockPoly_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2]

open scoped Classical in
/-- Let the lattice `L` with point `γ` be glued for `s`, and let `b * b' = O.charV`. Fix a point
`h'` of `Gf E m` on `V°`. Sum (`stdClassSum`) the forms supported on the class of `diag(h, h') γ`
and built from `φ h` and `η` (`productForm`) over the classes `h` of level `rowFixingLevel`. The
descent `O.normalizedDescent` of this sum to `O.W` is, at `g`, the complex conjugate of
`L.weilScalar` times a sum over the invertible matrices `Y` modulo `ϖ²` that are `1` modulo `ϖ`. The
term of `Y` is `kernelClassSum`, the theta kernel of `O.W` and `V″` summed over those classes, times
the theta kernel `modKernelStdSpace` of `O.W` and `V°` at `h'`. Both are taken at `g` times
`liftMod Y`, an integral lift of `Y`. -/
lemma normalizedDescent_stdClassSum_productForm [DecidableEq m] [Fintype a] [WeilData E]
    (hL : V.IsGlued s L) (hb : b * b' = O.charV)
    (h' : Gf E m) (φ : Gf E N → WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent
        (stdClassSum (rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb)
          fun h : Gf E N ↦ V.productForm L (h, h') (φ h) η) g =
      conj (L.weilScalar * ∑ Y : V.congruenceGroup,
        kernelClassSum O b (V.stackOverGenScalar s) V.fixedEmb (fun h : Gf E N ↦ star (φ h))
            (g * (liftMod Y.val).val) *
          modKernelStdSpace O.W O.charW b' O.chosenModulusSq
            (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
            (letterPoly O.signs O.numbering (-1) O.colsMinus (star η))
            (g * (liftMod Y.val).val) h') := by
  -- Apply `normalizedDescent_productForm` to each class; `O.normalizedDescent` and evaluation at
  -- `g` are linear.
  change (.proj g ∘ₗ O.normalizedDescent) _ = _
  simp [kernelClassSum, map_classSum, ← classSum_sum, mul_classSum,
    ↓V.normalizedDescent_productForm hL hb,
    mul_sum]

end DividedSplitting

end GluedFormTheta

end New.Rows

/-!
## A p-adic gauge bound for the Cartan product

In this section `V` is a divided splitting of the descent pair `O` along `z`, `p` is a prime, `ι` is
a p-adic place (an embedding of ℂ in ℂ_p) and `M` is a nonzero natural number. The bounds assume
that `M` is divisible by `ϖ`.

* `New.Rows.DividedSplitting.denominatorExponent`: the exponent of `M` that the change of lattice
  costs. On `V″`, where the columns of the diagram are long, it costs `card a` for each column,
  whatever the height.

The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a coordinate of `g⁻¹`
applied to `ι ∘ ξ` in the weight `(κ, e)`. The place `ι` is not a positional argument. It comes from
the `PadicPlace p` instance, or it is given by name as `(ι := …)`.
-/

namespace New.Rows.DividedSplitting

open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus

variable {E r n N m a : Type} {l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] [Fintype a] [Fintype l]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z)
  {p : ℕ} [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M]

/-- The exponent of `M` in the denominator: at each infinite place `τ`, `card a` times the number of
columns of `O.colsPlus` of height below `card N` (a column has distinct entries, so at most `card a`
of them lie in the range of `V.dividedEmb`, the copy of `a` in `N`), plus `card m` times the number
of columns of `O.colsMinus` of height below `card m`, a bound for the number of their boxes. In both
diagrams the entry at `τ h` counts the columns of height `h`. -/
noncomputable def denominatorExponent : ℕ :=
  ∑ τ : NumberField.InfinitePlace E,
    (#(univ.map V.dividedEmb) * ∑ h ∈ range (Fintype.card N), O.colsPlus τ h +
      Fintype.card m * ∑ h ∈ range (Fintype.card m), O.colsMinus τ h)

omit [PadicPlace p] in
/-- For a prime `p`, a natural number `M ≠ 0` and a set `S` of indices, the Schur matrix of weight
`κ` over `ℂ_[p]` of the diagonal matrix that is `M⁻¹` on `S` and `1` elsewhere has entries of p-adic
norm at most `‖M‖⁻¹ ^ (Σ_τ #S · c_τ)`, with c_τ the number of columns of `κ τ` of height below
`card l` (`κ τ h` counts those of height `h`). -/
lemma norm_schur_diagonal_piecewise_inv_le [DecidableEq l] (S : Finset l)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (i j : WeylIndex l κ) :
    ‖schur κ (fun _ : NumberField.InfinitePlace E ↦
        diagonal (S.piecewise (M : l → ℂ_[p])⁻¹ 1)) i j‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^
        (∑ τ : NumberField.InfinitePlace E, #S * (range (card l)).sum (κ τ)) := by
  -- The diagonal entry at a filling `i` is `M⁻¹` to the number of entries of `i` in `S`. These
  -- number at most the boxes in the first `#S` rows, and a row has one box at most in each column.
  simp only [schur_diagonal, diagonal_apply]
  split_ifs with hij
  swap
  · simp
  have h_entry : ∏ τ : NumberField.InfinitePlace E, ∏ b : l,
      S.piecewise (M : l → ℂ_[p])⁻¹ 1 b ^ tableauWeight i τ b =
        (M : ℂ_[p])⁻¹ ^ ∑ τ : NumberField.InfinitePlace E, ∑ b ∈ S, tableauWeight i τ b := by
    simp [piecewise, prod_pow_eq_pow_sum, Finset.univ_inter]
  rw [h_entry, norm_pow, norm_inv] -- the exponent is the number of entries in `S`
  gcongr with τ
  · simp [one_le_inv₀, NeZero.ne, norm_natCast_le_one]
  · calc
      _ ≤ ∑ k ∈ range #S, diagramWeight _ κ (τ, k) := (sum_tableauWeight_le i τ S).1
      _ ≤ ∑ _k ∈ range #S, (range (Fintype.card l)).sum (κ τ) := sum_le_sum fun k _ ↦ by
        simpa only [diagramWeight_apply] using sum_le_sum_of_subset fun h hh ↦ by simp_all
      _ = _ := by simp

omit [Fintype a] in
/-- The bound for one block of columns `f : l → n`. Let `ι` be a p-adic place, with map
`ιₚ : ℂ → ℂ_[p]`, and let `M ≠ 0` lie in the ideal `(ϖ) = O.levelModulus 1 false`, the product of
the chosen places of `O`. Let `κ` have no column of height in `[card l, card n)`. Let `γ = L.point`
be a point of the finite adelic unitary group `Gf E n` at the chosen places with `ϖ γ⁻¹` integral,
and `L.reducedInverse` the matrix `ϖ γ⁻¹` modulo `ϖ²`. After an invertible change of its
`f`-columns, let those with index `j ∉ S` be killed by `V.genResidue`, the class of `ϖ`. Let the
`f`-columns of `g⁻¹` be those of `h⁻¹` placed along `f`. Read the `f`-columns of `(g γ)⁻¹` in
`ℂ_[p]` at each `τ` by the extension (`adeleExtension`) of the embedding `weightEmbedding ιₚ τ` of
`E` to the finite adeles. Then their Schur matrix sends `ιₚ ∘ v` to a vector of norm at most
`‖M‖⁻¹ ^ (Σ_τ #S · c_τ)` times `weylGauge κ 0 h v`, the sup norm of `h⁻¹` applied to `ιₚ ∘ v` in
weight `κ` twisted by the power `0` of the determinant. Here c_τ is the number of columns of `κ τ`
of height below `card l`. -/
lemma norm_schur_inv_cols_le_weylGauge [DecidableEq l]
    (hM : (M : NumberField.RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    (L : DividedLattice O) {κ : NumberField.InfinitePlace E → ℕ → ℕ} {h : Gf E l}
    {v : WeylIndex l κ → ℂ} {g : Gf E n} {S : Finset l} {f : l → n}
    (hκ_cols : HasColumnsBelow n l κ)
    (hS : ∃ K : GL l O.chosenModulusSq.ResidueRing, ∀ i : n, ∀ j : l, j ∉ S →
      V.genResidue * (L.reducedInverse.submatrix id f * K.val) i j = 0)
    (h_cols : g⁻¹.val.val.submatrix id f = inclMatrix (𝔸f E) f * h⁻¹.val.val) :
    ‖schur κ (fun τ : NumberField.InfinitePlace E ↦
        ((g * L.point)⁻¹.val.val.submatrix id f).map
          (adeleExtension (weightEmbedding ιₚ τ))) *ᵥ ιₚ ∘ v‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^
          (∑ τ : NumberField.InfinitePlace E, #S * (range (Fintype.card l)).sum (κ τ)) *
        weylGauge κ 0 h v := by
  -- Lift `K` to an integral `k` and write `h = h' k⁻¹`; the gauges at `h` and `h'` agree. With
  -- `h'` again called `h`, the `f`-columns of `(g γ)⁻¹` factor as `A * Δ * h⁻¹`, with `A` integral
  -- at all places and `Δ` diagonal (`M⁻¹` on `S`, `1` elsewhere). The Schur matrix of `A` does not
  -- increase norms; that of `Δ` is diagonal.
  obtain ⟨k, hk⟩ : ∃ k : stdLevel E l, ∀ i : n, ∀ j : l, j ∉ S →
      V.genResidue *
        (L.reducedInverse.submatrix id f * (O.chosenModulusSq.reductionGL k).val) i j = 0 :=
    reductionGL_surjective.exists.1 hS
  obtain ⟨h, rfl⟩ := mul_right_surjective k⁻¹.val h
  rw [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k⁻¹.2)]
  let A : Matrix n l (𝔸f E) := of fun (i : n) (j : l) ↦
    (L.point⁻¹.val.val.submatrix id f * k.val.val.val) i j * if j ∈ S then (M : 𝔸f E) else 1
  let Δ : Matrix l l ℂ_[p] := diagonal (S.piecewise (M : l → ℂ_[p])⁻¹ 1)
  -- `A` is integral because the integral matrix `ϖ A` vanishes modulo the chosen places: the
  -- columns in `S` are multiples of `M`, and `ϖ` times the others is 0 modulo `ϖ²` by `hk`.
  have hA (i : n) (j : l) : A i j ∈ Ô E := by
    have h_red : (O.levelModulus 1 false).reduction
        ((∑ c : l, ⟨O.genIdele * L.point⁻¹.val.val i (f c), L.mul_inv_mem i (f c)⟩ *
            ⟨k.val.val.val c j, k.2.isIntMatrix c j⟩) *
          if j ∈ S then (M : Ô E) else 1) = 0 := by
      split
      · -- `M` lies in the ideal of the modulus.
        simp_all [← Quotient.eq_zero_iff_mem]
      · -- By `hk`, `ϖ` times the sum is `0` modulo `ϖ²`.
        simp_all [Matrix.mul_apply, DividedLattice.reducedInverse, reductionGL, ← map_mul, ← map_sum,
          reduction_levelModulus_eq_zero_iff, sq, mul_assoc]
    convert reduction_levelModulus_eq_zero_iff.1 h_red
    by_cases hj : j ∈ S <;> simp [A, hj, Matrix.mul_apply, mul_assoc, ← mul_sum]
  let φ (τ : NumberField.InfinitePlace E) := adeleExtension (E := E) (weightEmbedding ιₚ τ)
  have h_inv : (g * L.point)⁻¹.val.val.submatrix id f =
      L.point⁻¹.val.val.submatrix id f * k.val.val.val * h⁻¹.val.val := by
    simp_all [← Matrix.mul_assoc, mul_inclMatrix, submatrix_mul (e₂ := id)]
  have h_factor (τ : NumberField.InfinitePlace E) :
      ((g * L.point)⁻¹.val.val.submatrix id f).map (φ τ) =
        A.map (φ τ) * Δ * h⁻¹.val.val.map (φ τ) := by
    rw [h_inv, Matrix.map_mul]
    congr 1 with i j
    by_cases hj : j ∈ S <;> simp [A, Δ, hj, NeZero.ne, Matrix.mul_apply, diagonal_apply]
  -- the vector whose norm is the gauge of `v` at `h`
  let w : WeylIndex l κ → ℂ_[p] :=
    schur κ (fun τ : NumberField.InfinitePlace E ↦ h⁻¹.val.val.map (φ τ)) *ᵥ ιₚ ∘ v
  calc
    _ = ‖schur κ (fun τ ↦ A.map (φ τ)) *ᵥ schur κ (fun _ ↦ Δ) *ᵥ w‖ := by
      simp only [w, mulVec_mulVec, ← Matrix.mul_assoc, hκ_cols.schur_mul_schur, ← h_factor, φ]
    _ ≤ ‖schur κ (fun _ ↦ Δ) *ᵥ w‖ :=
      norm_schur_mulVec_le hκ_cols.1 (fun τ i j ↦ norm_adeleExtension_le_one _ (hA i j)) _
    _ ≤ _ * ‖w‖ := norm_mulVec_le (norm_schur_diagonal_piecewise_inv_le (M := M) S κ) w
    _ = _ := by simp [weylGauge, weylRep, w, φ, -map_inv]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ι` be a p-adic place, and let `M ≠ 0` lie in the
ideal of `O.levelModulus 1 false`, the product of the chosen places of `O`. Let the lattice `L` with
point `γ = L.point` be glued for `s`. The diagrams `O.colsPlus` and `O.colsMinus` count the columns
of each height at each infinite place. The vector `y` has the first weight in the letters `N` and
`η` has the second in the letters `m`. Their product `cartanProduct V.ε 1 y η` includes both in the
letters `n` (it is moved by `1`) and projects their tensor product to the weight with column numbers
`O.columnCount` and determinant exponents `O.detExp`. Then the gauge of the product at
`U.block V.ε (h, h') * γ`, with `U.block` the block diagonal matrix, is at most
`‖M‖⁻¹ ^ V.denominatorExponent` times the gauge of `y` at `h` and the gauge of `star η` at `h'`, the
latter through the conjugate embedding. -/
lemma weylGauge_cartanProduct_le [DecidableEq m] [DecidableEq N]
    (hM : (M : NumberField.RingOfIntegers E) ∈ (O.levelModulus 1 false).ideal)
    {s : Matrix a N O.chosenModulusSq.ResidueRing} {L : DividedLattice O} (hL : V.IsGlued s L)
    (h : Gf E N) (h' : Gf E m) (y : WeylIndex N O.colsPlus → ℂ)
    (η : WeylIndex m O.colsMinus → ℂ) :
    weylGauge (ι := ι) O.columnCount O.detExp (U.block V.ε (h, h') * L.point)
        (cartanProduct V.ε 1 y η) ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ V.denominatorExponent *
        (weylGauge (ι := ι) O.colsPlus 0 h y *
          weylGauge (ι := ⟨ιₚ.comp conj⟩) O.colsMinus 0 h' (star η)) := by
  -- `cartanProduct` is an integral matrix applied to the tensor product of two Schur images, one
  -- for each block of `V.ε`; so its norm is at most the product of their norms.
  -- `norm_schur_inv_cols_le_weylGauge` bounds each.
  set g : Gf E n := U.block V.ε (h, h') * L.point
  -- The block `N`: only the columns in the image of `V.dividedEmb` cost a power of `M`.
  have h_big : ‖schur O.colsPlus (fun τ : NumberField.InfinitePlace E ↦
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inl)).map
          (adeleExtension (weightEmbedding ιₚ τ))) *ᵥ ιₚ ∘ y‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ (∑ τ : NumberField.InfinitePlace E,
          #(univ.map V.dividedEmb) * (range (card N)).sum (O.colsPlus τ)) *
        weylGauge (ι := ι) O.colsPlus 0 h y :=
    V.norm_schur_inv_cols_le_weylGauge hM L V.hasColumnsBelow.1 hL.exists_cols_eq_zero
      (by simp [reindex_equiv V.ε, ← ext_iff, Matrix.mul_apply, inclMatrix, ← map_inv,
        Matrix.one_apply])
  -- The block `m`, read through the conjugate embedding: every column may cost a power of `M`.
  have h_small : ‖schur O.colsMinus (fun τ : NumberField.InfinitePlace E ↦
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inr)).map
          (adeleExtension (weightEmbedding (ιₚ.comp conj) τ))) *ᵥ ιₚ.comp conj ∘ star η‖ ≤
      ‖(M : ℂ_[p])‖⁻¹ ^ (∑ τ : NumberField.InfinitePlace E,
          card m * (range (card m)).sum (O.colsMinus τ)) *
        weylGauge (ι := ⟨ιₚ.comp conj⟩) O.colsMinus 0 h' (star η) :=
    V.norm_schur_inv_cols_le_weylGauge (ι := ⟨ιₚ.comp conj⟩) (S := univ) hM L V.hasColumnsBelow.2
      (by simp) (by simp [reindex_equiv V.ε, ← ext_iff, Matrix.mul_apply, inclMatrix, ← map_inv,
        Matrix.one_apply])
  -- Move the action of `g⁻¹` into `cartanProduct` (`weylRep_mulVec_cartanProduct`) and split the
  -- power of `M` by blocks.
  -- `erw`: `O.columnCount` and `O.detExp` are the mixed weight and its twist by unfolding.
  erw [weylGauge, map_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2 (f := ιₚ),
    show ιₚ ∘ η = ιₚ.comp conj ∘ star η by
      aesop, weylRep_mulVec_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2]
  rw [denominatorExponent, sum_add_distrib, pow_add, mul_mul_mul_comm]
  refine (norm_mulVec_le (c := 1) (by simp [norm_intCast_le_one]) _).trans
    ((one_mul _).trans_le ?_)
  -- `g` is unitary, so the transpose of `g` is the conjugate of `g⁻¹`, and conjugation on `E`
  -- turns the conjugate embedding back into the given one.
  have h_conj (τ : NumberField.InfinitePlace E) :
      (weightEmbedding (E := E) (ιₚ.comp conj) τ).comp conj = weightEmbedding ιₚ τ :=
    RingHom.ext (by simp [starRingEnd_apply (R := E)])
  have h_transpose (τ : NumberField.InfinitePlace E) :
      ((GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ))
          g⁻¹.val)⁻¹).valᵀ.submatrix id (V.ε ∘ .inr) =
        (g⁻¹.val.val.submatrix id (V.ε ∘ .inr)).map
          (adeleExtension (weightEmbedding (ιₚ.comp conj) τ)) := by
    rw [U.inv_val_eq_conjTranspose]
    ext i j
    exact ((adeleExtension_star ..).trans (by rw [h_conj]; rfl)).symm
  exact norm_mul_le_of_le ((pi_norm_comp_le (_ *ᵥ _) _).trans h_big)
    ((pi_norm_comp_le (_ *ᵥ _) _).trans (by simpa only [h_transpose] using h_small))

end New.Rows.DividedSplitting

end

end GrhPort2

-- Lib.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
section GrhPort3

/-!
# The peaks of a bounded holomorphic form lie away from the cusps

`(V.move g).firstMinimum` is the length of a shortest vector of the lattice at g, cut off at 1. It
is small deep in a cusp.

* `New.Rows.IsPeak`: a peak of a bounded function F is a point where |F| exceeds half of its
  supremum. At a peak x, |F| is at most 2|F(x)| everywhere and F(x) ≠ 0. A point where |F| is at
  least |F(x)| is again a peak.
* `New.Rows.exists_isPeak`: a bounded nonzero function has a peak.
* `New.Rows.IsPeak.le_firstMinimum`: let the order put the signs +1 first, and let F be a bounded
  form, holomorphic of a weight with gap 1 and entries in [-A, A] where A ≥ 2, and of a level
  p = -p̄ with im (Φ w p) in (0, A'] where A' ≥ 1. At every peak g of F the first minimum is at
  least (A A')^(-1/2).

A short lattice vector v is isotropic, and the transvection 1 - p v v^* J fixes F(g ·). Completing
squares writes the points n(z) = 1 - p z v v^* J of its one-parameter group, for im z > -1, as h b
with h real and b triangular (`New.Rows.exists_unitary_mul_triangular_of_pos`). The factor b^u is
bounded and tends to 0 as im z → ∞ (`New.Rows.exists_unitary_mul_triangular`). So z ↦ F(g n(z))
extends to a bounded holomorphic function of period 1 on im z > -1 that vanishes at i∞, and the
Schwarz lemma makes F(g) too small for a peak (`New.Rows.norm_le_of_transvection_invariant`). The
parameter is shifted by i, so that the half plane im z > -1 becomes the upper half plane and z = 0
becomes i.

Notions from other files:
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Rows.IsAdelicHol`: For every adelic g, some φ is analytic at all products h b (h preserving
  diag(s), b invertible and triangular for o, at each infinite place) and φ(h b) = b^u F(g·(h,1))
  (`New.IsHolOfWeight`).
* `New.HasHolGap`: The condition on signs ε, integer vector w and natural number γ that
  w_i + γ ≤ w_j whenever ε_i = +1 and ε_j = −1.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places. `V.vecAtPoint y` is the adelic vector
  x⁻¹y, and `V.move g` is the space (J, xg).
* `New.Rows.rapidOfLevel`: The functions F that are continuous, left invariant under the rational
  points of V and right invariant under the principal level K(a), and that decay rapidly (members of
  `V.rapidFunctions`).

## Relation to the literature

Known result: Siegel's argument that a cusp form is large only away from the cusps. Here it is
proved for unitary groups over a CM field, for scalar functions of vector-valued weight and for
bounded forms, with half the supremum in place of an attained maximum. The distance from the cusp is
measured by the first minimum of the lattice, bounded below explicitly in weight and level. Source:
C. Poor, D. Yuen, Linear dependence among Siegel modular forms, Math. Ann. 318 (2000) 205-234, Thm
1.3; M. Eichler, Math. Ann. 213 (1975) 281-291; for the factorisation, Gill, Golub, Murray,
Saunders, Math. Comp. 28 (1974) 505-535.
-/

open NumberField Matrix Real Finset UpperHalfPlane Function Prod ComplexConjugate New Space G
  Norms.L2Operator

/-- An integer vector `u` with gap `1` for the signs `s` (`u i + 1 ≤ u j` whenever `s i = 1` and
`s j = -1`) is separated by an integer `A`: its entries at the signs `+1` are less than `A`, those
at the signs `-1` are at least `A`. -/
lemma New.Rows.exists_int_separating {n : Type} [Fintype n] [Nonempty n] {s : n → ℤˣ} {u : n → ℤ}
    (hu : HasHolGap s u 1) :
    ∃ A : ℤ, (∀ k : n, s k = 1 → u k + 1 ≤ A) ∧ ∀ k : n, s k = -1 → A ≤ u k := by
  -- at a maximum `m` of `s * u`, take `u m + 1` if `s m = 1` and `u m` if `s m = -1`
  obtain ⟨m, hm⟩ := Finite.exists_max fun k : n ↦ s k * u k
  obtain h_sign | h_sign := Int.units_eq_one_or (s m)
  · refine ⟨u m + 1, fun k hk ↦ ?_, fun k hk ↦ hu m k h_sign hk⟩
    simpa [h_sign, hk] using hm k
  · refine ⟨u m, fun k hk ↦ hu k m hk h_sign, fun k hk ↦ ?_⟩
    simpa [h_sign, hk] using hm k

/-- For an injective `o`, the sum of `x l` over `o l < o k + 1` is the sum over `o l < o k` plus
`x k`. -/
lemma New.Rows.sum_filter_lt_add_one {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}
    (o_inj : Injective o) (x : n → ℝ) (k : n) :
    ∑ l : n with o l < o k + 1, x l = (∑ l : n with o l < o k, x l) + x k := by
  simp [le_iff_eq_or_lt, o_inj.eq_iff, filter_or, filter_eq', add_comm]

/-- If `v` is isotropic for `J = diag s`, then `M = 1 - t v v^* J` has the Gram matrix
`Mᴴ J M = J - 2 re t J v v^* J`. -/
lemma New.Rows.transvection_gram {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {v : n → ℂ}
    (t : ℂ) (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) :
    (1 - t • vecMulVec v (star v) * signMatrix s)ᴴ * signMatrix s *
        (1 - t • vecMulVec v (star v) * signMatrix s) =
      signMatrix s -
        ((2 * t.re : ℝ) : ℂ) • (signMatrix s * vecMulVec v (star v) * signMatrix s) := by
  -- expand the product; the term quadratic in `t` has the factor `v^* J v = 0`
  simp [hv, t.re_eq_add_conj, vecMulVec_mul, sub_mul, star_vecMul, mul_sub,
    mul_vecMulVec, vecMulVec_mulVec, ← dotProduct_mulVec, mul_div]
  module

/-- Completing squares. Let `o` be injective, `v` isotropic for `J = diag s`, put
`x k = s k |v k|²`, and suppose that the numbers `p a = 1 - 2 re t ∑ (x l, o l < a)` are positive.
Then `1 - t v v^* J = h b` with `h` in `USign s` (preserving `diag s`) and `b` invertible and
triangular for `o` (`IsBorelMatrix`), with diagonal entries `√(p (o k + 1) / p (o k))`. -/
lemma New.Rows.exists_unitary_mul_triangular_of_pos {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {o : n → ℤ} {v : n → ℂ} {t : ℂ} {x : n → ℝ} {p : ℤ → ℝ} (o_inj : Injective o)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0)
    (hx : ∀ k : n, (x k : ℂ) = conj (v k) * (s k * v k))
    (hp : ∀ a : ℤ, p a = 1 - 2 * t.re * ∑ l : n with o l < a, x l) (p_pos : ∀ a : ℤ, 0 < p a) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - t • vecMulVec v (star v) * signMatrix s = h * b ∧
      ∀ k : n, b k k = Real.exp (((p (o k + 1)).log - (p (o k)).log) / 2) := by
  -- The leading minors of `Mᴴ J M` are, up to sign, the numbers `p a`, and an explicit triangular
  -- `c` makes `M * c` unitary; take `b = c⁻¹`.
  let τ : ℝ := 2 * t.re
  replace hp (a : ℤ) : p a = 1 - τ * ∑ l with o l < a, x l := hp a
  have p_succ (k : n) : p (o k + 1) = p (o k) - τ * x k := by
    rw [hp, hp, sum_filter_lt_add_one o_inj]
    ring
  -- `L k` is the logarithm of the ratio of consecutive minors, and `c k k = exp (-L k / 2)`
  let L (k : n) : ℝ := (p (o k + 1)).log - (p (o k)).log
  let r (k : n) : ℝ := (-L k / 2).exp / p (o k)
  let β (l : n) : ℂ := s l * conj (v l) * r l
  let c : Matrix n n ℂ :=
    of fun k l ↦ if o k < o l then v k * τ * β l else if k = l then r l * p (o l) else 0
  have c_block : c.BlockTriangular o := by grind [BlockTriangular, Matrix.of_apply]
  have c_tri : IsBorelMatrix o c := by
    refine ⟨c_block, ?_⟩
    rw [DiscreteSeries.det_eq_prod_diag_of_blockTriangular o_inj c_block]
    simp [prod_ne_zero_iff, c, r, p_pos, ne_of_gt]
  set M : Matrix n n ℂ := 1 - t • vecMulVec v (star v) * signMatrix s
  have unitary : (M * c)ᴴ * signMatrix s * (M * c) = signMatrix s := by
    have row : star v ᵥ* (signMatrix s * c) = β := by
      ext
      simp [vecMul, dotProduct, signMatrix, c, hp, ← mul_assoc, hx, mul_sub, sum_ite,
        ← sum_mul]
      ring
    have gram : (M * c)ᴴ * signMatrix s * (M * c) =
        cᴴ * (signMatrix s * (c - (τ : ℂ) • vecMulVec v β)) := by
      rw [show (M * c)ᴴ * signMatrix s * (M * c) = cᴴ * (Mᴴ * signMatrix s * M) * c by
        simp [mul_assoc], transvection_gram t hv]
      simp [τ, ← row, mul_sub, sub_mul, mul_assoc, vecMulVec_mul]
    ext i l
    wlog! hil : o i ≤ o l generalizing i l
    · simpa [← Matrix.conjTranspose_apply, mul_assoc] using congr_arg star (this l i hil.le)
    -- `cᴴ` and `c - τ v β` are lower triangular, so for `o i ≤ o l` only the term `l` of the
    -- product can survive; it is `0` for `i ≠ l` and `s l` for `i = l`
    have right_apply (j : n) : (signMatrix s * (c - (τ : ℂ) • vecMulVec v β)) j l =
        s j * (c j l - τ * (v j * β l)) := by
      simp [signMatrix, vecMulVec_apply]
    rw [gram, Matrix.mul_apply, sum_eq_single l]
    · rw [right_apply, Matrix.conjTranspose_apply]
      obtain rfl | hne := eq_or_ne i l
      · have diag : r i * p (o i) * r i * (p (o i) - τ * x i) = 1 := by
          simp [r, L, exp_sub, p_pos, ← p_succ, ne_of_gt, mul_div, ← exp_add, exp_log,
            div_mul_eq_mul_div]
        calc star (c i i) * (s i * (c i i - τ * (v i * β i)))
            = (s i : ℂ) * (r i * p (o i) * r i * (p (o i) - τ * x i) : ℝ) := by
              simp [c, β, hx]
              ring
          _ = signMatrix s i i := by simp [diag, signMatrix]
      · simp [c_block (hil.lt_of_ne (o_inj.ne hne) : o i < o l), signMatrix, hne]
    · intro j _ hj
      obtain h_lt | h_gt := (o_inj.ne hj).lt_or_gt
      · rw [right_apply]
        simp [c, h_lt, mul_assoc, mul_left_comm]
      · simp [c_block (hil.trans_lt h_gt : o i < o j)]
    · simp
  refine ⟨U.of IsHermitianInvolution.isUnit (M * c) unitary, c⁻¹, c_tri.inv, by simp [c_tri.2],
    fun k ↦ ?_⟩
  have c_diag : c k k = Real.exp (-L k / 2) := by simp [c, r, (p_pos _).ne']
  rw [c_tri.inv_apply_diag o_inj, c_diag, ← Complex.ofReal_inv, ← Real.exp_neg, neg_div, neg_neg]

/-- If the real numbers `L k` sum to `0` and have the signs `s k`, and the integer vector `u` has
gap `1` for `s`, then `∑ L k * u k` is at most minus the sum of `L k` over the signs `+1`. -/
lemma New.Rows.sum_mul_le_of_sign_mul_nonneg {n : Type} [Fintype n] [Nonempty n] {s : n → ℤˣ}
    {u : n → ℤ} {L : n → ℝ} (hu : HasHolGap s u 1) (sum_L : ∑ k : n, L k = 0)
    (h_sign : ∀ k : n, 0 ≤ (s k : ℝ) * L k) :
    ∑ k : n, L k * u k ≤ -∑ k : n with s k = 1, L k := by
  obtain ⟨A, hA_pos, hA_neg⟩ := exists_int_separating hu
  have term_le (k : n) : L k * u k ≤ L k * A - if s k = 1 then L k else 0 := by
    obtain hk | hk := Int.units_eq_one_or (s k)
    · have h_le : (u k : ℝ) + 1 ≤ A := mod_cast hA_pos k hk
      simp only [hk, ite_true]
      nlinarith [show 0 ≤ L k by simpa [hk] using h_sign k]
    · have h_nonpos : L k ≤ 0 := by simpa [hk] using h_sign k
      simpa [hk] using mul_le_mul_of_nonpos_left (mod_cast hA_neg k hk : (A : ℝ) ≤ u k) h_nonpos
  refine (sum_le_sum fun k _ ↦ term_le k).trans_eq ?_
  rw [sum_sub_distrib, ← sum_mul, sum_L, ← sum_filter, zero_mul, zero_sub]

/-- If the real numbers `L k` sum to `0` and have the signs `-s k`, and the entries of the integer
vector `u` have absolute value at most `B`, then `∑ L k * u k` is at most `-2 B` times the sum of
`L k` over the signs `+1`. -/
lemma New.Rows.sum_mul_le_of_sign_mul_nonpos {n : Type} [Fintype n] {s : n → ℤˣ} {u : n → ℤ}
    {L : n → ℝ} {B : ℝ} (hB : ∀ k : n, |(u k : ℝ)| ≤ B) (sum_L : ∑ k : n, L k = 0)
    (h_sign : ∀ k : n, (s k : ℝ) * L k ≤ 0) :
    ∑ k : n, L k * u k ≤ -(2 * B * ∑ k : n with s k = 1, L k) := by
  have term_le (k : n) : L k * u k ≤ L k * B - 2 * B * if s k = 1 then L k else 0 := by
    obtain ⟨h_lower, h_upper⟩ := abs_le.1 (hB k)
    obtain hk | hk := Int.units_eq_one_or (s k)
    · simp only [hk, ite_true]
      nlinarith [show L k ≤ 0 by simpa [hk] using h_sign k]
    · have h_nonneg : 0 ≤ L k := by simpa [hk] using h_sign k
      simpa [hk] using mul_le_mul_of_nonneg_left h_upper h_nonneg
  refine (sum_le_sum fun k _ ↦ term_le k).trans_eq ?_
  rw [sum_sub_distrib, ← sum_mul, sum_L, ← mul_sum, ← sum_filter, zero_mul, zero_sub]

/-- Let `o` put the signs `1` first and let `x` have total `0` and the signs `s`. If
`τ ∑ |x l| < 1`, then `1 - τ ∑ (x l, o l < a)` is positive for every `a`. -/
lemma New.Rows.one_sub_mul_sum_filter_pos {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {o : n → ℤ} {x : n → ℝ} {τ : ℝ} (ho : IsPosFirstOrder s o)
    (hx : ∀ k : n, 0 ≤ (s k : ℝ) * x k) (sum_x : ∑ k : n, x k = 0)
    (hτ : τ * ∑ k : n, |x k| < 1) (a : ℤ) : 0 < 1 - τ * ∑ l : n with o l < a, x l := by
  obtain ⟨o_inj, o_lt⟩ := ho
  -- the positive `x l` come first and the total is `0`, so the partial sums are nonnegative
  have h_nonneg : 0 ≤ ∑ l with o l < a, x l := by
    by_cases! h : ∀ l : n, o l < a → 0 ≤ x l
    · exact sum_nonneg fun l hl ↦ h l (mem_filter.1 hl).2
    · obtain ⟨k, hk, hk_neg⟩ := h
      have h_outside (l : n) (hl : ¬o l < a) : x l ≤ 0 := by
        obtain h_sign | h_sign := Int.units_eq_one_or (s l)
        · have hk' : s k = -1 := (Int.units_eq_one_or _).resolve_left fun hk' ↦
            hk_neg.not_ge (by simpa [hk'] using hx k)
          exact absurd ((o_lt l k h_sign hk').trans hk) hl
        · simpa [h_sign] using hx l
      rw [← sum_x, sum_filter]
      exact sum_le_sum (by grind)
  have h_le : ∑ l with o l < a, x l ≤ ∑ l : n, |x l| :=
    (sum_le_sum fun l _ ↦ le_abs_self _).trans (sum_le_univ_sum_of_nonneg fun l ↦ abs_nonneg _)
  obtain hτ₀ | hτ₀ := le_total τ 0 <;> nlinarith

/-- For an injective `o` and numbers `p a = 1 - τ ∑ (x l, o l < a)`, the sum of
`log (p (o k + 1)) - log (p (o k))` over an initial segment `T` of the order `o` is
`log (1 - τ ∑ (x k, k ∈ T))`. -/
lemma New.Rows.sum_log_sub_log_eq {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}
    {x : n → ℝ} {τ : ℝ} {p : ℤ → ℝ} (o_inj : Injective o)
    (hp : ∀ a : ℤ, p a = 1 - τ * ∑ l : n with o l < a, x l) (T : Finset n)
    (hT : ∀ l ∉ T, ∀ k ∈ T, o k < o l) :
    ∑ k ∈ T, ((p (o k + 1)).log - (p (o k)).log) = Real.log (1 - τ * ∑ k ∈ T, x k) := by
  induction T using Finset.induction_on_max_value o with
  | empty => simp
  | insert a S haS h_max ih =>
    have h_below : univ.filter (o · < o a) = S := by grind
    rw [sum_insert haS, sum_insert haS, ih (by grind), hp, hp, sum_filter_lt_add_one o_inj,
      h_below, sub_add_cancel, add_comm (x a)]

/-- If `c (b - a)` is nonnegative for positive `a` and `b`, then so is `c (log b - log a)`. -/
lemma New.Rows.mul_log_sub_log_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h_mul_sub : 0 ≤ c * (b - a)) : 0 ≤ c * (b.log - a.log) := by
  obtain hc | rfl | hc := lt_trichotomy c 0
  · exact mul_nonneg_of_nonpos_of_nonpos hc.le (sub_nonpos.2 (log_le_log hb (by nlinarith)))
  · simp
  · exact mul_nonneg hc.le (sub_nonneg.2 (log_le_log ha (by nlinarith)))

/-- Let `o` be injective and put the signs `1` of `J = diag s` first, let the weight `u` have gap
`1` (`u i + 1 ≤ u j` whenever `s i = 1` and `s j = -1`) and size at most `B ≥ 2`, and let `v` be
isotropic. If `y - η = 1 - re t |v|²` with `1 < y` and `0 < η ≤ 1 / 2`, then `1 - t v v^* J = h b`
with `h` in `USign s` (preserving `diag s`), `b` invertible and triangular for `o`
(`IsBorelMatrix`), and `|b ^ u| ≤ exp (2 B η) / √y` (here `b ^ u` is `diagChar u b`, the product of
the `b k k ^ u k`). -/
lemma New.Rows.exists_unitary_mul_triangular {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {o u : n → ℤ} {B η y : ℝ} {v : n → ℂ} {t : ℂ} (ho : IsPosFirstOrder s o)
    (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ht : y - η = 1 - t.re * ∑ i : n, ‖v i‖ ^ 2) (hy : 1 < y)
    (hη : 0 < η) (hη' : η ≤ 2⁻¹) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - t • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √y := by
  -- Complete squares; then bound the product of the diagonal entries, raised to the weights.
  -- The leading minors `p a` of the Gram matrix, divided by those of `J`, move from `1` to
  -- `y - η`, the value at the last sign `+1`, and back to `1`.
  have o_inj : Injective o := ho.1
  let x (k : n) : ℝ := if s k = 1 then ‖v k‖ ^ 2 else -‖v k‖ ^ 2
  have x_conj (k : n) : x k = conj (v k) * (s k * v k) := by
    obtain hk | hk := Int.units_eq_one_or (s k) <;> simp [hk, x, RCLike.conj_mul]
  have sign_mul (k : n) : (s k : ℝ) * x k = ‖v k‖ ^ 2 := by
    obtain hk | hk := Int.units_eq_one_or (s k) <;> simp [hk, x]
  have sum_x : ∑ k : n, x k = 0 := by
    simpa [← Complex.ofReal_sum, ← x_conj, signMatrix, mulVec_diagonal, dotProduct] using hv
  let τ : ℝ := 2 * t.re
  let p (a : ℤ) : ℝ := 1 - τ * ∑ l with o l < a, x l
  have p_pos (a : ℤ) : 0 < p a := by
    refine one_sub_mul_sum_filter_pos ho (fun k ↦ by simp [sign_mul]) sum_x ?_ a
    simp only [x, τ, apply_ite abs, abs_neg, abs_pow, abs_norm, ite_self]
    linarith
  obtain ⟨h, b, b_tri, h_eq, b_diag⟩ :=
    exists_unitary_mul_triangular_of_pos o_inj hv x_conj (fun _ ↦ rfl) p_pos
  refine ⟨h, b, b_tri, h_eq, ?_⟩
  -- `L k` is the logarithm of the ratio of consecutive minors, and `b k k = exp (L k / 2)`
  let L (k : n) : ℝ := (p (o k + 1)).log - (p (o k)).log
  replace b_diag (k : n) : b k k = Real.exp (L k / 2) := b_diag k
  -- `L` telescopes over every initial segment of the order
  have telescope (T : Finset n) (hT : ∀ l ∉ T, ∀ k ∈ T, o k < o l) :
      T.sum L = Real.log (1 - τ * T.sum x) := sum_log_sub_log_eq o_inj (fun _ ↦ rfl) T hT
  have sum_all : ∑ k : n, L k = 0 := by simp [telescope, sum_x]
  have sum_pos : ∑ k : n with s k = 1, L k = Real.log (y - η) := by
    -- the positive `x k` make up half of `|v|²`
    have sq_eq (k : n) : ‖v k‖ ^ 2 = 2 * (if s k = 1 then x k else 0) - x k := by grind
    have h_first (l : n) (hl : s l ≠ 1) (k : n) (hk : s k = 1) : o k < o l :=
      ho.2 k l hk ((Int.units_eq_one_or (s l)).resolve_left hl)
    rw [telescope _ (by simpa using h_first), ht]
    simp only [sq_eq, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_x, τ]
    ring_nf
  have log_le : Real.log y ≤ Real.log (y - η) + 2 * η := by
    calc Real.log y ≤ Real.log ((y - η) * (2 * η + 1)) := log_le_log (by linarith) (by nlinarith)
      _ = Real.log (y - η) + Real.log (2 * η + 1) := log_mul (by linarith) (by linarith)
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (show 0 < 2 * η + 1 by linarith)]
  -- `L k` has the sign of `-τ * s k`
  have h_diff (k : n) : (s k : ℝ) * (p (o k + 1) - p (o k)) = -τ * ‖v k‖ ^ 2 := by
    simp only [p, ← sign_mul k, sum_filter_lt_add_one o_inj]
    ring
  have h_log : (∑ k : n, L k * u k) / 2 ≤ 2 * (B * η) - Real.log y * 2⁻¹ := by
    obtain hτ | hτ := le_total τ 0
    · have h_sign (k : n) : 0 ≤ (s k : ℝ) * L k :=
        mul_log_sub_log_nonneg (p_pos _) (p_pos _) (by nlinarith [h_diff k])
      nlinarith [sum_mul_le_of_sign_mul_nonneg hu sum_all h_sign, sum_pos]
    · have h_sign (k : n) : (s k : ℝ) * L k ≤ 0 := by
        linarith [mul_log_sub_log_nonneg (c := -(s k : ℝ)) (p_pos (o k)) (p_pos (o k + 1))
          (by nlinarith [h_diff k])]
      nlinarith [sum_mul_le_of_sign_mul_nonpos hB sum_all h_sign, sum_pos, log_pos hy]
  calc ‖diagChar u b‖ = Real.exp ((∑ k : n, L k * u k) / 2) := by
        simp [diagChar, b_diag, Complex.norm_exp, ← rpow_intCast, ← exp_mul, div_mul_eq_mul_div,
          ← exp_sum, ← sum_div]
    _ ≤ Real.exp (2 * (B * η) - Real.log y * 2⁻¹) := exp_le_exp.2 h_log
    _ = _ := by
      rw [exp_sub, sqrt_eq_rpow, rpow_def_of_pos (one_pos.trans hy), one_div, mul_assoc]

/-- Two transvections `1 - a y y^* J`, `1 - c y y^* J` along one vector `y` isotropic for
`J = diag s` (`signMatrix s`) multiply by adding their parameters. -/
lemma New.Rows.transvection_mul {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {y : n → ℂ}
    (a c : ℂ) (iso : star y ⬝ᵥ signMatrix s *ᵥ y = 0) :
    (1 - a • vecMulVec y (star y) * signMatrix s) * (1 - c • vecMulVec y (star y) * signMatrix s) =
      1 - (a + c) • vecMulVec y (star y) * signMatrix s := by
  simp [iso, mul_sub, vecMulVec_mul, sub_mul, mul_vecMulVec, vecMulVec_mulVec, ← dotProduct_mulVec]
  module

/-- The factorisation `exists_unitary_mul_triangular` along the upper half plane. Let the signs `1`
of `J = diag s` come first in `o`, let the weight `u` have gap `1` and size at most `B ≥ 2` and let
`v` be isotropic. For purely imaginary `a` with `η = im a |v|²` in `(0, 1 / 2]`, the matrix
`1 - a (z - i) v v^* J` is `h b` (`h` preserves `J`, `b` is triangular for `o`) with
`|b ^ u| ≤ exp (2 B η) / √(1 + im z η)`. -/
lemma New.Rows.exists_unitary_mul_triangular_upperHalfPlane {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} {o u : n → ℤ} {B η : ℝ} {v : n → ℂ} {a : ℂ}
    (ho : IsPosFirstOrder s o) (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ha : a.re = 0)
    (hη_eq : η = a.im * ∑ i : n, ‖v i‖ ^ 2) (hη : 0 < η) (hη' : η ≤ 2⁻¹) (z : ℍ) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - (a * (z - .I)) • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η) := by
  have h_re : 1 + z.im * η - η = 1 - (a * (z - .I)).re * ∑ i : n, ‖v i‖ ^ 2 := by
    simp [ha, hη_eq, mul_sub]
    ring
  exact exists_unitary_mul_triangular ho hu hB hB₂ hv h_re
    (lt_add_of_pos_right 1 (mul_pos z.im_pos hη)) hη hη'

/-- The Schwarz lemma at the cusp: a holomorphic function on the upper half plane of period `1`
that vanishes at `i∞` and is bounded by `M` is at most `M exp (-2 π)` at `i`. -/
lemma New.Rows.norm_I_le_of_periodic {f : ℍ → ℂ} {M : ℝ} (f_per : Periodic (f ∘ ofComplex) 1)
    (f_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (f_zero : IsZeroAtImInfty f) (f_bdd : ∀ z : ℍ, ‖f z‖ ≤ M) :
    ‖f UpperHalfPlane.I‖ ≤ M * Real.exp (-(2 * π)) := by
  -- in the variable `q = exp (2 π i z)`, `f` maps the unit disc into the disc of radius `M`
  have maps : Set.MapsTo (cuspFunction 1 f) (Metric.ball 0 1)
      (Metric.closedBall (cuspFunction 1 f 0) M) := by
    intro q _
    obtain hq | rfl : q ≠ 0 ∨ q = 0 := ne_or_eq q 0
    · rw [f_zero.cuspFunction_apply_zero one_pos, mem_closedBall_zero_iff, cuspFunction,
        Periodic.cuspFunction_eq_of_nonzero _ _ hq]
      exact f_bdd _
    · exact Metric.mem_closedBall_self ((norm_nonneg _).trans (f_bdd .I))
  -- the point `z = i` corresponds to `q = exp (-2 π)`
  have h_dist : dist (cuspFunction 1 f (Periodic.qParam 1 UpperHalfPlane.I)) (cuspFunction 1 f 0) ≤
      M / 1 * dist (Periodic.qParam 1 UpperHalfPlane.I) 0 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (differentiableOn_cuspFunction_ball one_pos f_per f_hol f_zero.boundedAtFilter) maps
      (by simpa [-coe_I] using norm_qParam_lt_one 1 .I)
  rw [eq_cuspFunction _ one_ne_zero f_per, f_zero.cuspFunction_apply_zero one_pos] at h_dist
  simpa [Periodic.norm_qParam] using h_dist

/-- A peak of a bounded function is a point where its modulus exceeds half of its supremum. -/
structure New.Rows.IsPeak {X : Type} (F : X → ℂ) (x : X) : Prop where
  /-- The function is bounded. -/
  bddAbove : BddAbove (Set.range fun y : X ↦ ‖F y‖)
  /-- The modulus at `x` exceeds half of the supremum. -/
  half_lt : (⨆ y : X, ‖F y‖) / 2 < ‖F x‖

namespace New.Rows.IsPeak

lemma norm_le {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) (y : X) : ‖F y‖ ≤ 2 * ‖F x‖ := by
  linarith [le_ciSup hx.bddAbove y, hx.half_lt]

lemma ne_zero {X : Type} {F : X → ℂ} {x : X} (hx : IsPeak F x) : F x ≠ 0 :=
  norm_pos_iff.1 (by linarith [le_ciSup hx.bddAbove x, hx.half_lt])

lemma of_norm_le {X : Type} {F : X → ℂ} {x y : X} (hx : IsPeak F x) (hxy : ‖F x‖ ≤ ‖F y‖) :
    IsPeak F y :=
  ⟨hx.bddAbove, hx.half_lt.trans_le hxy⟩

end New.Rows.IsPeak

/-- A nonzero bounded function has a peak. -/
lemma New.Rows.exists_isPeak {X : Type} {F : X → ℂ} {C : ℝ} (hF : ∀ x : X, ‖F x‖ ≤ C)
    (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x := by
  have bdd : BddAbove (Set.range fun y : X ↦ ‖F y‖) := ⟨C, Set.forall_mem_range.2 hF⟩
  obtain ⟨y, hy⟩ := ne_iff.1 hF₀
  have sup_pos : 0 < ⨆ y : X, ‖F y‖ := (norm_pos_iff.2 hy).trans_le (le_ciSup bdd y)
  have : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ : ∃ x : X, (⨆ y : X, ‖F y‖) / 2 < ‖F x‖ :=
    exists_lt_of_lt_ciSup (half_lt_self sup_pos)
  exact ⟨x, bdd, hx⟩

/-- A nonzero member of `rapidOfLevel V a` (a rapidly decreasing form on the space `V` of level
`a`) has a peak. -/
lemma New.Rows.exists_isPeak_of_mem_rapidOfLevel {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {a : 𝓞 E} {F : G E s → ℂ}
    (hF : F ∈ rapidOfLevel V a) (hF₀ : F ≠ 0) : ∃ g : G E s, IsPeak F g := by
  obtain ⟨h_rapid, _⟩ := Submodule.mem_inf.1 hF
  obtain ⟨C, hC⟩ := h_rapid.2.bounded
  exact exists_isPeak hC hF₀

/-- For positive `η i`, the product of `c i / √(1 + im z * η i)` over a nonempty finite type tends
to `0` as `im z → ∞`. -/
lemma New.Rows.tendsto_prod_div_sqrt_atImInfty {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → ℝ}
    (c : ι → ℝ) (hη : ∀ i : ι, 0 < η i) :
    Filter.Tendsto (fun z : ℍ ↦ ∏ i : ι, c i / √(1 + z.im * η i)) atImInfty (nhds 0) := by
  have h_tendsto (i : ι) :
      Filter.Tendsto (fun z : ℍ ↦ c i / √(1 + z.im * η i)) atImInfty (nhds 0) :=
    (tendsto_sqrt_atTop.comp <| tendsto_const_nhds.add_atTop
      (Filter.tendsto_comap.atTop_mul_const (hη i))).const_div_atTop _
  simpa [-prod_div_distrib] using tendsto_finsetProd univ fun i _ ↦ h_tendsto i

/-- The analytic part of `IsPeak.le_firstMinimum`. Let the order `o` put the signs `+1` first. Let
`F` on the real group `GInf E s` be holomorphic of a weight `u` for `o` (`IsHolOfWeight`: `F` times
the weight-`u` character of invertible `o`-triangular `b` extends analytically to products `h b`).
Let `u` have gap `1` (`u w i + 1 ≤ u w j` whenever `s i = 1`, `s j = -1`) and entries in `[-A, A]`,
`A ≥ 2`. Let `F` be bounded by `C > 0` and left invariant under `t`, which at each place is the
transvection `1 - a y y^* J` along an isotropic vector `y`, with `a` purely imaginary and
`J = diag s`. If the sizes `η w = im (a w) |y w|²` are positive and `A ∑ η ≤ 1`, then
`|F 1| ≤ C exp (2 - 2 π)`.

The bound is that of Schwarz's lemma for the extension of `F` along the complexified transvections
`1 - a (z - i) y y^* J`, `im z > 0`. As a function of `q = exp (2 π i z)` on the unit disc it is
bounded by `C exp 2`, vanishes at `0` and takes the value `F 1` at `q = exp (-2 π)`. -/
lemma New.Rows.norm_le_of_transvection_invariant {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : GInf E s → ℂ} {A C : ℝ} {a : InfinitePlace E → ℂ} {y : InfinitePlace E → n → ℂ}
    {t : GInf E s} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (h_hol : IsHolOfWeight s o u F) (le_sup : ∀ h : GInf E s, ‖F h‖ ≤ C) (C_pos : 0 < C)
    (re_eq : ∀ w : InfinitePlace E, (a w).re = 0)
    (iso : ∀ w : InfinitePlace E, star (y w) ⬝ᵥ signMatrix s *ᵥ y w = 0)
    (η_pos : ∀ w : InfinitePlace E, 0 < (a w).im * ∑ i : n, ‖y w i‖ ^ 2)
    (η_sum : A * ∑ w : InfinitePlace E, (a w).im * ∑ i : n, ‖y w i‖ ^ 2 ≤ 1)
    (t_eq : ∀ w : InfinitePlace E,
      ((t w : USign s) : Matrix n n ℂ) =
        1 - a w • vecMulVec (y w) (star (y w)) * signMatrix s)
    (t_fix : ∀ h : GInf E s, F (t * h) = F h) :
    ‖F 1‖ ≤ C * exp (2 + -(2 * π)) := by
  -- Along the one-parameter group of `t`, `F` continues to a periodic holomorphic function `f` on
  -- the upper half plane that vanishes at `i∞`; apply the Schwarz lemma at `i`.
  -- `x ζ` is the point `ζ - i` of the one-parameter group, so `1 = x i` and `t = x (1 + i)`
  let x (ζ : ℂ) (w : InfinitePlace E) : Matrix n n ℂ := 1 -
    (a w * (ζ - .I)) • vecMulVec (y w) (star (y w)) * signMatrix s
  have x_add (ζ : ℂ) (w : InfinitePlace E) : t w * x ζ w = x (ζ + 1) w := by
    simp only [t_eq, x, transvection_mul _ _ (iso w)]
    ring_nf
  let η (w : InfinitePlace E) : ℝ := (a w).im * ∑ i, ‖y w i‖ ^ 2
  have η_le (w : InfinitePlace E) : η w ≤ 2⁻¹ := by
    nlinarith [single_le_sum (fun w _ ↦ (η_pos w).le) (mem_univ w), η_pos w]
  -- factor `x z` as an element of `USign s` times a triangular matrix
  have factor (z : ℍ) (w : InfinitePlace E) :
      ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧ x z w = h * b ∧
        ‖diagChar (u w) b‖ ≤ (2 * A * η w).exp / √(1 + z.im * η w) :=
    exists_unitary_mul_triangular_upperHalfPlane ho (h_gap w) (h_wt w) hA (iso w) (re_eq w) rfl
      (η_pos w) (η_le w) z
  choose h b b_tri x_eq b_le using factor
  -- `φ` is the holomorphic extension of `F`
  obtain ⟨φ, hφ⟩ := h_hol
  have φ_eq (h : InfinitePlace E → USign s) (b : InfinitePlace E → Matrix n n ℂ)
      (hb : ∀ w, IsBorelMatrix o (b w)) :
      φ (fun w ↦ h w * b w) = (∏ w, diagChar (u w) (b w)) * F h := (hφ h b hb (by simp)).2
  let f (z : ℍ) : ℂ := φ (x z)
  have f_I : f .I = F 1 := by
    simpa [f, x, diagChar, IsBorelMatrix, blockTriangular_one, mk_one_one] using φ_eq 1 1
  have f_eq (z : ℍ) : f z = (∏ w, diagChar (u w) (b z w)) * F (h z) :=
    (congr_arg φ (funext (x_eq z))).trans (φ_eq _ _ (b_tri z))
  have f_le (z : ℍ) : ‖f z‖ ≤ C * ∏ w, (2 * A * η w).exp / √(1 + z.im * η w) := by
    rw [f_eq, norm_mul, norm_prod, mul_comm]
    gcongr with w
    exacts [le_sup _, b_le z w]
  -- the product is at most `exp (2 A ∑ η) ≤ e ^ 2`, and tends to `0` as `im z → ∞`
  have f_bdd (z : ℍ) : ‖f z‖ ≤ C * exp 2 := by
    grw [f_le, ← mul_pos z.im_pos (η_pos _)]
    simpa [C_pos, mul_assoc, ← exp_sum, ← mul_sum] using η_sum
  have f_zero : IsZeroAtImInfty f := by
    refine squeeze_zero_norm f_le ?_
    simpa using (tendsto_prod_div_sqrt_atImInfty (fun w ↦ (2 * A * η w).exp) η_pos).const_mul C
  -- periodicity: `x (z + 1) = t * x z`, and `t` leaves `F` unchanged
  have f_per : Periodic (f ∘ ofComplex) 1 := by
    intro z
    by_cases hz : 0 < z.im
    · let z' : ℍ := ⟨z, hz⟩
      have x_shift : x (z + 1) = fun w ↦ ((t * h z') w : USign s) * b z' w := funext fun w ↦ by
        simp [← x_add, x_eq z' w, mul_assoc, z']
      calc (f ∘ ofComplex) (z + 1) = φ (x (z + 1)) := by simp [f, ofComplex_apply_eq_ite, hz]
        _ = f z' := by rw [x_shift, φ_eq _ _ (b_tri z'), t_fix, f_eq]
        _ = (f ∘ ofComplex) z := by simp [ofComplex_apply_eq_ite, hz, z']
    · simp [hz, ofComplex_apply_eq_ite]
  have f_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f := fun z ↦ by
    have φ_analytic : AnalyticAt ℂ φ (x z) := by
      simpa [funext (x_eq z)] using (hφ _ _ (b_tri z) (by simp)).1
    exact (φ_analytic.differentiableAt.comp _ (by fun_prop)).comp_mdifferentiableAt
      z.mdifferentiable_coe
  -- the Schwarz lemma with the bound `C * e ^ 2`
  rw [← f_I, exp_add, ← mul_assoc]
  exact norm_I_le_of_periodic f_per f_hol f_zero f_bdd

/-- Let `m = 1 - p Y Y^* S`, with `Y` the adelic coordinates of a rational vector `y` and
`S = stdForm E s` the diagonal form of signs, preserve `S`. Then the element `ofMatrix m hm` of the
adelic unitary group is a rational point of the space `V` (a member of `V.Γ`). -/
lemma New.Rows.ofMatrix_transvection_mem_Gamma {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (y : n → E) (p : E)
    {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p • vecMulVec (V.vecAtPoint y) (star (V.vecAtPoint y)) * stdForm E s) :
    ofMatrix m hm ∈ V.Γ := by
  rw [mem_Gamma_iff_range]
  -- the conjugate by the point of `V` is the rational transvection `1 - p y y^* V.J`
  have h_conj : (V.x : Matrix n n (𝔸 E)) * (ofMatrix m hm).adeleMatrix * V.x⁻¹.val =
      (1 - p • vecMulVec y (star y) * V.J).map toAdele := by
    ext1 i j
    simp [m_eq, Space.vecAtPoint, star_mulVec, -coe_units_inv, vecMulVec_mul, mul_sub,
      mul_vecMulVec, sub_mul, ← Space.map_J, vecMul_apply_eq_sum, Matrix.one_apply, vecMulVec_apply,
      apply_ite toAdele]
  exact fun i j ↦ ⟨_, (Matrix.ext_iff.2 h_conj i j).symm⟩

/-- Let `m = 1 - p Y Y^* S`, with `S = stdForm E s`, preserve `S`. If the finite components of `Y`
are integral (in `Ô E`), the finite part of `ofMatrix m hm` lies in the principal level `p`
(integral and congruent to `1` modulo `p`). -/
lemma New.Rows.ofMatrix_transvection_snd_mem_principalLevel {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {Y : n → 𝔸 E} {p : 𝓞 E} (hY : ∀ i : n, (Y i).2 ∈ Ô E)
    {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p.val • vecMulVec Y (star Y) * stdForm E s) :
    (ofMatrix m hm).2 ∈ principalLevel n p := by
  have h_int (i j : n) : (Y i).2 * star (Y j).2 ∈ Ô E := mul_mem (hY i) (star_mem_Ô (hY j))
  have h_entry (i j : n) : ((ofMatrix m hm).2.val : Matrix n n (𝔸f E)) i j =
      (1 : Matrix n n (𝔸f E)) i j - algebraMap (𝓞 E) (𝔸f E) p * ((Y i).2 * star (Y j).2) := by
    simp [m_eq, stdForm, Matrix.one_apply, apply_ite snd, vecMulVec_mul, ← adeleMatrix_snd,
      vecMulVec_apply,
      vecMul_diagonal, ← coe_algebraMap_Ô]
    rfl
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, fun i j ↦
    ⟨-((Y i).2 * star (Y j).2), neg_mem (h_int i j), ?_⟩⟩
  · rw [h_entry]
    exact sub_mem (by simp [Matrix.one_apply, ite_mem]) (mul_mem (algebraMap (𝓞 E) (Ô E) p).2 (h_int i j))
  · simp [h_entry]

/-- Peaks of a holomorphic form lie away from the cusp. The order `o` puts the signs `+1` first. Let
`F` on the adelic unitary group `G E s` be left invariant under the rational points `V.Γ` of the
space `V`. Let it be holomorphic at every translate (`IsAdelicHol`) of a weight `u` with gap `1`
(`u w i + 1 ≤ u w j` when `s i = 1`, `s j = -1`) and entries in `[-A, A]`, `A ≥ 2`. Let it be right
invariant under the principal level `p`, where `p = -p̄` and `im (Φ w p) ∈ (0, A']` for the
embedding `Φ w` at each infinite place `w`, `A' ≥ 1`. Then at a peak `g` of `F` (where `|F g|`
exceeds half the supremum of `|F|`), the first minimum of the moved space `V.move g` is at least
`(A A')^(-1/2)`. This first minimum is the length, in the norm of `archCoords`, of the shortest
nonzero vector of `baseLattice`, cut off at `1`. -/
theorem New.Rows.IsPeak.le_firstMinimum {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ}
    {u : InfinitePlace E → n → ℤ} {F : G E s → ℂ} {g : G E s} (hg : IsPeak F g) (A A' : ℝ)
    {p : 𝓞 E} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A) (hA' : 1 ≤ A')
    (hp : star p = -p) (hp_im : ∀ w : InfinitePlace E, (Φ w p.val).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.Γ, ∀ x : G E s, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalLevel n p, ∀ x : G E s, F (x * (1, k)) = F x)
    (h_hol : IsAdelicHol o u F) : (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum := by
  -- If the first minimum at `g` is small, a short lattice vector is isotropic, and the transvection
  -- along it fixes `F (g ·)`. The Schwarz lemma then makes `F g` too small for a peak.
  let C : ℝ := ⨆ x, ‖F x‖
  have le_sup (x : G E s) : ‖F x‖ ≤ C := le_ciSup hg.bddAbove x
  have C_pos : 0 < C := (norm_pos_iff.2 hg.ne_zero).trans_le (le_sup g)
  have le_one : (√(A * A'))⁻¹ ≤ 1 := by
    have hA0 : (0 : ℝ) ≤ A := le_trans (by norm_num) hA
    have hprod : (2 : ℝ) * 1 ≤ A * A' := mul_le_mul hA hA' (by norm_num) hA0
    have hAA : (1 : ℝ) ≤ A * A' := le_trans (by norm_num) hprod
    refine inv_le_one_of_one_le₀ ?_
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(A * A') := Real.sqrt_le_sqrt hAA
  refine le_firstMinimum_iff.2 ⟨le_one, fun y hy hy₀ ↦ ?_⟩
  by_contra! short
  -- a lattice vector `y` of length less than `1` is isotropic; `Y` are its coordinates at `g`
  set Y : n → 𝔸 E := (V.move g).vecAtPoint y
  have iso : star Y ⬝ᵥ stdForm E s *ᵥ Y = 0 := by
    rw [stdForm_vecAtPoint, form_eq_zero_of_norm_mul_lt_one hy hy
      (by grw [← sq, short, le_one, one_pow]), map_zero]
  replace short : ∑ w, ∑ i, ‖(Y i).1 w‖ ^ 2 < A'⁻¹ * A⁻¹ := by
    simpa [lt_sqrt, Space.archCoords, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← sqrt_inv] using short
  replace hy (i : n) : (Y i).2 ∈ Ô E := hy i
  -- the transvection `t`: `g * t * g⁻¹` is rational and the finite part of `t` has level `p`
  let m : Matrix n n (𝔸 E) := 1 - toAdele p.val • vecMulVec Y (star Y) * stdForm E s
  have m_unitary : mᴴ * stdForm E s * m = stdForm E s := by
    simp [m, add_mul, *, vecMulVec_mul, ← coe_star_ringOfIntegers, star_vecMul, mul_sub,
      mul_vecMulVec, vecMulVec_mulVec, ← dotProduct_mulVec]
  let t : G E s := ofMatrix m m_unitary
  have t_rat : g * t * g⁻¹ ∈ V.Γ :=
    (V.mem_move_Gamma g).1 (ofMatrix_transvection_mem_Gamma _ y p.val m_unitary rfl)
  have t_cong : t.2 ∈ principalLevel n p :=
    ofMatrix_transvection_snd_mem_principalLevel hy m_unitary rfl
  have t_fix (h : GInf E s) : F (g * (t.1 * h, 1)) = F (g * (h, 1)) := by
    have t_split : t * ((h, 1) * (1, t.2⁻¹)) = (t.1 * h, 1) := by simp [t.mul_def]
    calc F (g * (t.1 * h, 1)) = F (g * t * g⁻¹ * (g * (h, 1) * (1, t.2⁻¹))) := by
          simp [← t_split, mul_assoc]
      _ = F (g * (h, 1) * (1, t.2⁻¹)) := h_rat _ t_rat _
      _ = F (g * (h, 1)) := h_level _ (inv_mem t_cong) _
  have re_eq (w : InfinitePlace E) : (Φ w p.val).re = 0 := self_eq_neg.1 <| by
    simpa [coe_star_ringOfIntegers] using congr_arg (fun q : 𝓞 E ↦ (Φ w q.val).re) hp
  have iso_inf (w : InfinitePlace E) :
      star (fun i ↦ (Y i).1 w) ⬝ᵥ signMatrix s *ᵥ (fun i ↦ (Y i).1 w) = 0 := by
    simp [← stdForm_dotProduct_fst, iso]
  have size_pos (w : InfinitePlace E) : 0 < (Φ w p.val).im * ∑ i, ‖(Y i).1 w‖ ^ 2 := by
    simpa [ne_iff, (hp_im w).1, sq_pos_iff, sum_pos_iff_of_nonneg]
      using eq_zero_of_vecAtPoint_fst_eq_zero.mt hy₀
  have size_sum : A * ∑ w, (Φ w p.val).im * ∑ i, ‖(Y i).1 w‖ ^ 2 ≤ 1 := by
    grw [(hp_im _).2, ← mul_sum, short]
    simp [field]
  have t_eq (w : InfinitePlace E) : ((t.1 w : USign s) : Matrix n n ℂ) =
      1 - Φ w p.val • vecMulVec (fun i ↦ (Y i).1 w) (star fun i ↦ (Y i).1 w) * signMatrix s := by
    simp [← ext_iff, t, m, stdForm, signMatrix, Matrix.one_apply, apply_ite, ite_apply,
      ← adeleMatrix_fst, vecMulVec_apply]
  have schwarz : ‖F g‖ ≤ C * exp (2 + -(2 * π)) := by
    simpa [Prod.mk_one_one] using norm_le_of_transvection_invariant ho h_gap h_wt hA (h_hol g)
      (fun h ↦ le_sup _) C_pos re_eq iso_inf size_pos size_sum t_eq t_fix
  -- so `C / 2 < ‖F g‖ ≤ C * exp (2 - 2 π) ≤ C / e < C / 2`
  nlinarith [hg.half_lt,
    exp_neg_one_lt_half.trans_le' (show exp (2 + -(2 * π)) ≤ exp (-1) by bound [two_le_pi])]

end GrhPort3

-- New.OneLift.ComparisonOperator.ThetaKernelEstimates
section GrhPort4

/-!
# Decay of Fock matrix coefficients, sparse theta sums and the isolation estimate

This file holds the estimates behind the theorem that products span. The Heisenberg matrix
coefficients of a homogeneous Fock vector decay faster than any power. So in a theta sum over a
sparse lattice the term of `0` dominates, and a mean over additive characters produces such a sum.
Bounds for integrals of matrix coefficients of holomorphic discrete series then give the isolation
estimate `New.Data.norm_apply_one_le_of_forall_isPeak`, the last step of the proof: the mean over a
circle of peaks.

## Main definitions and results

* `New.Fock.norm_fockInner_realHeisenbergOp_le`: the decay of the coefficient `⟨v, ϱ(y) ω(σ) v⟩` in
  `y`.
* `New.Rows.firstMinimum_mul_le_hom`: the first minimum of `Hom (S, T)` is bounded below by the
  product of the first minima of `S` and `T`, up to an explicit constant.
* `New.Rows.exists_norm_modKernel_sub_fockInner_le`: for a suitable finite datum `Ψ` modulo `𝔪`, the
  theta kernel at real translates of `(g, h)` differs from a Fock matrix coefficient by a small
  error if the lattice of `Hom (S, T)` has no short vectors.
* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: the integral of the basic function of a weight
  with a large gap against a power of the norm, compared with a squared `L²` norm.
* `New.Data.norm_apply_one_le_of_forall_isPeak`: let a bounded function `K₀` be close, for every
  peak of a holomorphic `F`, to a holomorphic `K` whose weighted integral against the translate of
  `F` vanishes. Then `K₀ 1` is small.

Notions from other files:
* `New.Fock.fockSpace`: The Fock space: integrable functions c on ℂ^ι with c(x) = ∫ c(y)β(y,x)e(x−y)
  dy, β the Heisenberg bicharacter, e the Gaussian exp(−|x|²/2), under the L¹ norm.
* `New.Fock.fockInner`: The bounded sesquilinear form on the Fock space, conjugate-linear in the
  first variable, (c, c′) ↦ ∫ c̄ c′.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Space.vecAtPoint`: the adelic vector x⁻¹y of a rational vector y at the point x of a space;
  the lattice `New.Space.baseLattice` consists of the y for which it has integral finite part.
* `New.realCoord`: the Fock coordinates of an adelic vector: its components at the infinite places
  τ, times √(2π Im τ(j)), with j the element fixed by the Weil data.

## Relation to the literature

See `New.OneLift.ComparisonOperator.ProductsSpan` for related work. See
`Lib.Weil.DualPair.ThetaLiftConvergence` and `Lib.Adelic.Reduction.FiniteVolume` for sources.
-/

/-!
## Decay of Heisenberg matrix coefficients of homogeneous Fock vectors

One estimate, `New.Fock.norm_fockInner_realHeisenbergOp_le`: for a homogeneous polynomial P and v =
v_P in the Fock space, the coefficient ⟨v, ϱ(y)ω(σ)v⟩ decays faster than any power of |y|, with
explicit constants and polynomial growth in ‖σ‖. Here ϱ = `New.Fock.realHeisenbergOp` is the
Heisenberg action, ω = `New.Fock.realWeil` the Weil representation of U(ε), and v_P =
`New.Fock.polyVector` ε P.
-/

section FockCoeffDecay

open MeasureTheory Real Fintype MvPolynomial Matrix.Norms.L2Operator New.Heisenberg IsVacuum Rep
  WithLp

/-- For `σ` in `U(ε)` and vectors `x`, `y`, the points `x` and `σ x + y` cannot both be
small: `|y|² ≤ 2 ‖σ‖² (|x|² + |σ x + y|²)`, with Euclidean norms and the ℓ² operator norm. -/
lemma New.Fock.norm_sq_le_norm_sq_add_norm_mulVec_add_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ε : ι → ℤˣ} (σ : USign (n := ι) ε) (x y : ι → ℂ) :
    ‖toLp 2 y‖ ^ 2 ≤ 2 * ‖(σ : Matrix ι ι ℂ)‖ ^ 2 *
      (‖toLp 2 x‖ ^ 2 + ‖toLp 2 ((σ : Matrix ι ι ℂ).mulVec x) + toLp 2 y‖ ^ 2) := by
  set M : Matrix ι ι ℂ := ↑σ
  have Mx_le : ‖toLp 2 (M.mulVec x)‖ ≤ ‖M‖ * ‖toLp 2 x‖ := M.l2_opNorm_mulVec (toLp 2 x)
  calc ‖toLp 2 y‖ ^ 2 ≤ (‖M‖ * ‖toLp 2 (M.mulVec x) + toLp 2 y‖ + ‖M‖ * ‖toLp 2 x‖) ^ 2 := by
        grw [norm_le_add_norm_add' (toLp 2 (M.mulVec x)), ← Mx_le, ← U.one_le_norm σ, one_mul]
    _ ≤ 2 * ((‖M‖ * ‖toLp 2 (M.mulVec x) + toLp 2 y‖) ^ 2 + (‖M‖ * ‖toLp 2 x‖) ^ 2) := add_sq_le
    _ = _ := by ring

/-- Let ι be nonempty, P a complex polynomial with P(cx) = c^d P(x) for real c, v = v_P its Fock
vector (`polyVector`), σ in U(ε), and y ≠ 0 in ℂ^ι. For natural numbers A ≥ d + |ι| and n,
|⟨v, ϱ(y)ω(σ)v⟩| ≤ (4(A + n))^n |y|^{−2n} ‖σ‖^{|ι| + 2n} ⟨v, v⟩.
Here ϱ = `realHeisenbergOp` is the Heisenberg action on the Fock space and ω = `realWeil` the Weil
representation of U(ε), |y| = `‖toLp 2 y‖` is the Euclidean norm, ‖σ‖ the ℓ² operator norm of the
matrix of σ, and ⟨v, v⟩ is real. -/
theorem New.Fock.norm_fockInner_realHeisenbergOp_le {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    {ε : ι → ℤˣ} {P : MvPolynomial ι ℂ} {v : fockSpace ε} {y : ι → ℂ} (σ : USign (n := ι) ε)
    (hv : v = polyVector ε P) {d A n : ℕ}
    (hP : ∀ (c : ℝ) (x : ι → ℂ), eval (c • x) P = c ^ d * eval x P) (hA : d + card ι ≤ A)
    (hy : 0 < ‖toLp 2 y‖) :
    ‖fockInner v (realHeisenbergOp y (realWeil σ v))‖ ≤
      ‖(σ : Matrix ι ι ℂ)‖ ^ (card ι + 2 * n) * (fockInner v v).re * (4 * (A + n)) ^ n *
        ‖toLp 2 y‖⁻¹ ^ (2 * n) := by
  -- The coefficient is at most `‖σ‖^|ι| ∫ ‖v x‖ ‖v (σ x + y)‖ dx`. Dilating by `c = √(n/A + 1)`
  -- takes a Gaussian factor out of `v`, which is small at `x` or at `σ x + y`; the rest is bounded
  -- by `2ab ≤ a² + b²`, which does the work of the Cauchy–Schwarz inequality as `a²` and `b²` have
  -- the same integral. The dilation costs the factor `c^(2(d + |ι|)) ≤ eⁿ`.
  have A_ne : A ≠ 0 := by linarith [card_pos (α := ι)]
  let c : ℝ := √(n / A + 1)
  let v_scaled : fockSpace ε := (c : ℂ) ^ d • v
  let G (x : ι → ℂ) : ℝ := ‖v_scaled (c⁻¹ • x)‖ ^ 2
  let K : ℝ := (4 * (A + n) * ((‖(σ : Matrix ι ι ℂ)‖ / ‖toLp 2 y‖) ^ 2 / exp 1)) ^ n
  -- Homogeneity of `P`, and `1 - c⁻² = n / (n + A)`.
  have norm_v (x : ι → ℂ) :
      ‖v x‖ = ‖v_scaled (c⁻¹ • x)‖ / exp (‖toLp 2 x‖ ^ 2 / (n + A) / 2) ^ n := by
    simp (disch := positivity) [v_scaled, *, realVac, star_dotProduct_self_eq_norm_sq, sq, c,
      ← exp_nat_mul, mul_assoc, ← exp_add, field, star_trivial, Complex.norm_exp]
  have G_int : Integrable G (normalizedVolume ι) :=
    (integrable_norm_sq v_scaled).comp_smul (by positivity)
  have preserving : MeasurePreserving (σ • · + y) (normalizedVolume ι) (normalizedVolume ι) :=
    ((realAction ε).2 σ).add_right _ y
  -- Undoing the dilation gives `c^(2d)` from `v_scaled` and the Jacobian `c^(2|ι|)`.
  have G_le : ∫ x, G x ∂normalizedVolume ι ≤ exp n * ∫ x, ‖v x‖ ^ 2 ∂normalizedVolume ι := by
    have exponent_le : ((card ι + d : ℕ) : ℝ) * (n / A) ≤ n := by
      grw [add_comm, hA]
      simp [field]
    have c_pow : (c ^ 2) ^ (card ι + d) ≤ exp n := by
      grw [sq_sqrt (by positivity), add_one_le_exp, ← exp_nat_mul, exponent_le]
    calc _ = (c ^ 2) ^ card ι * ((c ^ 2) ^ d * ∫ x, ‖v x‖ ^ 2 ∂normalizedVolume ι) := by
          -- ↓ changes variables before simp rewrites inside the integral.
          simp [G, ↓(normalizedVolume ι).integral_comp_inv_smul (‖v_scaled ·‖ ^ 2), v_scaled,
            mul_pow, integral_const_mul, pow_mul, finrank_real_of_complex, pow_right_comm _ d]
      _ ≤ _ := by grw [← mul_assoc, ← pow_add, c_pow]
  -- As `x` and `σ x + y` are not both small, the two denominators multiply to at least `K⁻¹`.
  have pointwise (x : ι → ℂ) :
      ‖v x‖ * ‖v ((σ : Matrix ι ι ℂ).mulVec x + y)‖ ≤ K / 2 * (G x + G (σ • x + y)) := by
    let e : ℝ := ‖toLp 2 x‖ ^ 2 / (n + A) / 2 +
      ‖toLp 2 ((σ : Matrix ι ι ℂ).mulVec x) + toLp 2 y‖ ^ 2 / (n + A) / 2
    have one_le :
        1 ≤ exp e * (4 * (A + n) * ((‖(σ : Matrix ι ι ℂ)‖ / ‖toLp 2 y‖) ^ 2 / exp 1)) := by
      grw [← exp_one_mul_le_exp]
      simp only [e]
      field_simp
      linear_combination 2 * (n + A) * norm_sq_le_norm_sq_add_norm_mulVec_add_sq σ x y
    calc _ = ‖v_scaled (c⁻¹ • x)‖ * ‖v_scaled (c⁻¹ • (σ • x + y))‖ / exp e ^ n := by
          simp [norm_v, unitary_smul_eq_mulVec, e, exp_add, mul_pow, div_mul_div_comm]
      _ ≤ (G x + G (σ • x + y)) / 2 / exp e ^ n := by
          gcongr
          linarith [two_mul_le_add_sq ‖v_scaled (c⁻¹ • x)‖ ‖v_scaled (c⁻¹ • (σ • x + y))‖]
      _ ≤ (G x + G (σ • x + y)) / 2 / exp e ^ n * (exp e ^ n * K) := by
          grw [← mul_pow, ← one_le_pow₀ one_le, mul_one]
      _ = _ := by field_simp
  -- By the reproducing property of the vacuum, the integrand below has the norm just bounded.
  have integrand_le (x : ι → ℂ) :
      ‖v x * fockInner (realHeisenbergOp (-y) v)
        (realHeisenbergOp ((σ : Matrix ι ι ℂ).mulVec x) vacElem)‖ ≤
        K / 2 * (G x + G (σ • x + y)) := by
    rw [← conj_modelInner, modelInner_heisenbergOp_vacElem]
    simpa [norm_eq_one] using pointwise x
  -- Move `realHeisenbergOp y` to the left and write `realWeil σ v` as an integral of translated
  -- vacua.
  have coeff_eq : ‖fockInner v (realHeisenbergOp y (realWeil σ v))‖ = ‖realMultiplier σ‖ *
      ‖∫ x, v x * fockInner (realHeisenbergOp (-y) v)
        (realHeisenbergOp ((σ : Matrix ι ι ℂ).mulVec x) vacElem)
        ∂normalizedVolume ι‖ := by
    rw [← modelInner_heisenbergOp (-y), mul, neg_add_cancel, Rep.rho_zero_apply]
    simp [weilRep, map_integrated_eq_integral, realAction, self_eq_one]
  -- The multiplier has norm at most `‖σ‖^|ι|`, and both terms of the bound have integral `∫ G`,
  -- since `x ↦ σ x + y` preserves the measure.
  rw [coeff_eq]
  calc _ ≤ ‖(σ : Matrix ι ι ℂ)‖ ^ card ι * (K / 2 *
        (exp n * ∫ x, ‖v x‖ ^ 2 ∂normalizedVolume ι + exp n * ∫ x,
          ‖v x‖ ^ 2 ∂normalizedVolume ι)) := by
        have G_int' : Integrable (G ∘ (σ • · + y)) _ :=
          preserving.integrable_comp_of_integrable G_int
        grw [norm_integral_le_of_norm_le ((G_int.add G_int').const_mul (K / 2))
          (.of_forall integrand_le), integral_const_mul, integral_add' G_int G_int',
          preserving.hasLaw.integral_comp G_int.aestronglyMeasurable, norm_realMultiplier_le, G_le]
    _ = _ := by
      simp [modelInner_self, K, mul_pow, pow_mul, div_pow, pow_add, field, one_add_one_eq_two]

end FockCoeffDecay

/-!
## First minimum of Hom(S, T) and sparse theta sums

`New.Space.firstMinimum V` is the length of a shortest nonzero vector of the lattice of `V`, cut off
at `1`. A point `g` enters by moving the space, as in `V.move g`. `New.modKernel S T a b 𝔪 Ψ Q` is
the theta kernel of `(S, T)` for the characters `a`, `b`, the function `Ψ` on matrices modulo `𝔪`
and the polynomial `Q`.
-/

namespace New.Rows

open NumberField Matrix ComplexConjugate Fock WeilData Norms.L2Operator Fintype Space G
  EuclideanSpace Complex BigOperators Modulus Finset Prod Set AddChar Circle

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
  {S : Space E n s} (T : Space E n' s')

/-- For a space `V` let `λ(V) = V.firstMinimum` be the minimum of `1` and the length of a shortest
nonzero vector of the lattice of `V`. If the natural number `N ≠ 0` lies in the different of `E`,
then `λ(S) λ(T) / (C |n'| |n|) ≤ λ(Hom (S, T))`, where `C = shortBasisConst E n N = 6 N (f |n|)²`
and `f` is the number of infinite places of `E`. -/
theorem firstMinimum_mul_le_hom [Nonempty n] [Nonempty n']
    {S : Space E n s} (T : Space E n' s') {N : ℕ} [NeZero N]
    (hN_mem : ↑N ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum / (shortBasisConst E n N * Fintype.card n' * Fintype.card n) ≤
      (S.hom T).firstMinimum := by
  -- Read a nonzero lattice vector `z` of `Hom (S, T)` as a matrix and apply it to a short basis `Y`
  -- of the lattice of `S`. Some image is a nonzero lattice vector of `T`, so it has length at least
  -- `T.firstMinimum`; and its length is at most `card n' * card n * ‖z‖` times that of the basis
  -- vector.
  refine le_firstMinimum_iff.2 ⟨?_, fun z hz z_ne ↦ ?_⟩
  · -- both minima are at most `1` and the denominator is a natural number
    grw [firstMinimum_le_one, firstMinimum_le_one]
    · simp [Nat.cast_inv_le_one, ← Nat.cast_mul]
    all_goals simp [firstMinimum_pos, le_of_lt]
  choose Y Y_mem Y_short using S.exists_short_basis hN_mem
  -- `k`, the matrix of `z` in adelic coordinates, takes the coordinates of `y` to those of `z y`
  let k : Matrix n' n (𝔸 E) := vecToMatrix ((S.hom T).vecAtPoint z)
  have vec_eq (y : n → E) : T.vecAtPoint (vecToMatrix z *ᵥ y) = k *ᵥ S.vecAtPoint y := by
    -- `z` is `matrixToVec (vecToMatrix z)` by definition.
    simp [k, show (S.hom T).vecAtPoint z = matrixToVec (T.ratMap S (vecToMatrix z)) from
      vecAtPoint_hom _ _ (vecToMatrix z), ratMap_mulVec_vecAtPoint]
  have norm_k (w : InfinitePlace E) :
      ‖k.map (·.1 w)‖ ≤ card n' * card n * ‖(S.hom T).archCoords z‖ :=
    l2_opNorm_le_of_apply fun i j ↦ ((S.hom T).archCoords z).norm_apply_le (w, i, j)
  have k_int (i : n') (j : n) : (k i j).2 ∈ Ô E := hz (i, j)
  -- As `Y` is invertible and `z ≠ 0`, some basis vector has a nonzero image.
  obtain ⟨j, hj⟩ : ∃ j : n, vecToMatrix z *ᵥ Y.1.col j ≠ 0 := by
    by_contra! h_all
    have hzY : vecToMatrix z * Y.1 = 0 := Matrix.ext fun i j ↦ congrFun (h_all j) i
    exact z_ne (by simpa [Matrix.mul_assoc] using congrArg (fun M ↦ matrixToVec (M * Y⁻¹.1)) hzY :)
  -- That image lies in the lattice of `T`, and its length is bounded by means of `norm_k`.
  obtain ⟨image_mem, norm_image⟩ :=
    T.mem_and_norm_le_of_vecAtPoint _ S (Y.1.col j) k 1 norm_k (by rw [one_smul, vec_eq])
  grw [firstMinimum_le (image_mem (by simpa using k_int) (Y_mem j)) hj, norm_image, Y_short]
  · have h_pos : 0 < S.firstMinimum := S.firstMinimum_pos
    simp [field]
  all_goals simp [firstMinimum_pos, le_of_lt]

variable [WeilData E]

/-- Let `S`, `T` be hermitian spaces over `E` with signs `s`, `s'` at the infinite places, and
`S.hom T = Hom (S, T)`. Let `t` be a matrix modulo the ideal `𝔪` and `Ψ_t(y) = ψ(tr(y t))` its
additive character (`traceChar t`), with `ψ` the chosen primitive character of the residue ring. Let
`v`, `w` be vectors of the Fock space in the variables `(τ, (i, k))`, `τ` an infinite place, with
signs `s' i * s k`, and `z` an adelic vector of `Hom (S, T)`. The datum `v ⊗ Ψ_t ⊗ vac` (`modDatum`)
is the function on adelic vectors made of `v` at the infinite places, `Ψ_t` at the places dividing
`𝔪` and the vacuum elsewhere; `dataInner` is the pairing `∫ c̄ c'` of such functions and `ϱ` the
Heisenberg action on them.

Then `⟨v ⊗ Ψ_t ⊗ vac, ϱ(z)(w ⊗ Ψ_t ⊗ vac)⟩` is a product of three factors. Write `z_f` for the
finite part of `z`, and `α`, `j` for the finite idele and the imaginary element of `E` fixed by
`WeilData E`. The first factor is `Ψ_t` read (by `liftFn`) at `finCoord z = α⁻¹ z_f`. The second is
the Fock coefficient `⟨v, ϱ(x) w⟩` at `x = realCoord z`, the components of `z` at the places `τ`
times `√(2π Im τ(j))`. The third is `vacuumFn` at `finVec (finCoord z) = (0, z_f)`: a complex number
of modulus `1` if `α⁻¹ z_f` is integral, and `0` otherwise. -/
lemma dataInner_traceChar {𝔪 : Modulus E} (t : Matrix n n' 𝔪.ResidueRing)
    (v w : fockSpace (realSigns E (homSigns s s'))) (z : n' × n → 𝔸 E) :
    (S.hom T).dataInner (modDatum S T 𝔪 (traceChar t) v)
        ((S.hom T).ϱ z (modDatum S T 𝔪 (traceChar t) w)) =
      𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord z) *
        (fockInner v (realHeisenbergOp (realCoord z) w) * vacuumFn (finVec (finCoord z))) := by
  -- The finite part of the datum of `traceChar t` is the vacuum translated by a finite vector `y`.
  -- Moving `ϱ z_f` past `ϱ y` costs the phase `β(z_f, y) ^ 2`; if `α⁻¹ z_f` is integral, this is
  -- the lift of `traceChar t` at it.
  choose lift hlift using fun i j ↦ 𝔪.reduction_surjective (t i j)
  -- `tLift` is an integral lift of the transpose of `t`, so the trace of `x * t` is a dot product
  let tLift (p : n' × n) : Ô E := lift p.2 p.1
  have h_char :
      traceChar t ∘ vecToMatrix = fun x ↦ 𝔪.primAddChar (x ⬝ᵥ 𝔪.reduction ∘ tLift) := by
    simp [funext_iff, tLift, hlift, trace, Matrix.mul_apply, dotProduct, sum_prod_type, traceChar,
      vecToMatrix]
  let y : n' × n → 𝔸 E := finVec (star (idem 𝔪.places • 𝔪.generator⁻¹.1 • Subtype.val ∘ tLift))
  let zf : n' × n → 𝔸 E := fun i ↦ (0, (z i).2)
  have h_zf : finVec (finCoord z) = zf := funext fun i ↦ by simp [finVec, finCoord, zf]
  rw [h_zf]
  -- the pairing splits into a real and a finite part; `ϱ y` is unitary and cancels after `rho_swap`
  trans fockInner v (realHeisenbergOp (realCoord z) w) *
    ((adelicHeisenberg E (homSigns s s')).β zf y ^ 2 * vacuumFn zf)
  · rw [modDatum, modDatum, rho_integrated_realCoord, dataInner_integrated, h_char,
      𝔪.schrodingerOp_char_eq_translate_projOn, rho_swap, map_smul]
    -- ↓ rewrites operators on integrated vectors before their arguments are simplified.
    simp [y, zf, finVec, ↓← rho_integrated, vacuumFn]
  by_cases hz : ∀ i, finCoord z i ∈ Ô E
  · -- The phase of `ϱ zf` past `ϱ y` is the lift of `traceChar t` at `α⁻¹ z_f`.
    have h_beta : ((adelicHeisenberg E (homSigns s s')).β zf y : ℂ) ^ 2 =
      (ψf E (algebraMap E (𝔸f E) j * ∑ x, star α.val *
        (idem 𝔪.places * (𝔪.generator⁻¹.1 * (tLift x).1)) * (z x).2) : Circle) := by
      simp [y, zf, finVec, adelicHeisenberg, stdForm, stdAddChar, dotProduct, fst_sum, snd_sum,
        mulVec_diagonal, ← Circle.coe_pow, ← map_nsmul_eq_pow, two_mul, ← map_add, ← add_mul]
    rw [h_char, 𝔪.liftFn_apply, dite_eq_left fun i ↦ mul_mem (idem_mem_Ô _) (hz i), h_beta,
      mul_left_comm]
    simp [zf, finCoord, stdLattice.selfDualAddChar_apply, dotProduct, ← map_mul, ← map_sum, mul_sum,
      mul_assoc,
      mul_left_comm, mul_comm (tLift _).1]
  · -- Otherwise `z_f` lies outside the support of the vacuum.
    have h_vac : vacuumFn zf = 0 := by simpa [zf, vacuumFn, finCoord] using hz
    simp [h_vac]

omit [WeilData E] in
/-- Let `u` and `u'` be families of matrices `u τ` in `U(diag s)` and `u' τ` in `U(diag s')`, one
for each infinite place `τ` of `E` (`GInf`). The block diagonal matrix `pairHomInf (u, u')`, which
acts on `n' × n` matrices by `x ↦ (u' τ) x (u τ)⁻¹` at `τ`, has ℓ² operator norm at most
`maxOpNorm u * maxOpNorm u'`, where `maxOpNorm u` is the largest of the norms `‖u τ‖`. -/
lemma norm_pairHomInf_le_mul (u : GInf E s) (u' : GInf E s') :
    ‖(pairHomInf (u, u') :
        Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ≤
      maxOpNorm u * maxOpNorm u' := by
  -- The block diagonal map is a star homomorphism, so it does not increase norms, and each block
  -- is a Kronecker product.
  let B : (InfinitePlace E → Matrix (n' × n) (n' × n) ℂ) →⋆ₙₐ[ℂ]
      Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ :=
    { blockMatrix with map_smul' := by simp [submatrix_smul], map_star' := by simp [star] }
  refine (NonUnitalStarAlgHom.norm_apply_le B _).trans ((pi_norm_le_iff_of_nonempty _).2 fun τ ↦ ?_)
  refine (norm_pairHom_le ..).trans ?_
  change ‖(u τ : Matrix n n ℂ)‖ * ‖(u' τ : Matrix n' n' ℂ)‖ ≤ maxOpNorm u * maxOpNorm u'
  gcongr
  exacts [norm_le_pi_norm (fun w ↦ (u w : Matrix n n ℂ)) τ,
    norm_le_pi_norm (fun w ↦ (u' w : Matrix n' n' ℂ)) τ]

/-- Let `V` be a hermitian space over `E` with adelic point `x` (`Space`). Its lattice
`V.baseLattice` consists of the rational vectors `y` whose adelic vector `V.vecAtPoint y = x⁻¹ y`
has integral finite part, and `λ = V.firstMinimum` is the minimum of `1` and the length of a
shortest nonzero lattice vector. Let `Φ w` be the chosen complex embedding at the infinite place `w`
and `j` the element of `E` with `Im (Φ w j) > 0` fixed by `WeilData E`. Let `c ≠ 0` and `m > 0`
satisfy `m |Φ w c| ≤ √(2π Im (Φ w j)) λ` for all `w`. If `y ≠ 0` and `c y` lies in the lattice, then
the Fock coordinates of `x⁻¹ y` have Euclidean norm at least `m`. -/
lemma le_norm_realCoord {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖ := by
  -- The vector `c • y` is a nonzero lattice vector, so its length is at least the first minimum.
  refine le_of_mul_le_mul_right ?_ V.firstMinimum_pos
  calc m * V.firstMinimum ≤ ‖m • V.archCoords (c • y)‖ := by
        grw [norm_smul_of_nonneg hm_pos.le, firstMinimum_le hy_mem (smul_ne_zero hc_ne hy_ne)]
    _ ≤ ‖V.firstMinimum • WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖ := by
      -- Compare coordinate by coordinate, using `hm`.
      simp only [norm_eq]
      gcongr with ⟨w, i⟩
      calc _ = m * ‖Φ w c‖ * ‖(V.vecAtPoint y i).1 w‖ := by
            simp [abs_of_nonneg, hm_pos.le, archCoords, mul_assoc]
        _ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum * ‖(V.vecAtPoint y i).1 w‖ := by grw [hm]
        _ = _ := by simp [abs_of_nonneg, realCoord, V.firstMinimum_pos.le, val_scaleIdele_fst,
          field]
    _ = _ := by simp [norm_smul, V.firstMinimum_pos.le, mul_comm]

/-- Let `c ≠ 0` and `m > 0` satisfy `m ‖Φ w c‖ ≤ √(2π Im (Φ w j)) · V.firstMinimum` at every
infinite place `w`. If `y ≠ z` and both `c • y` and `c • z` lie in `V.baseLattice`, then the Fock
coordinates `realCoord (V.vecAtPoint y)` and `realCoord (V.vecAtPoint z)` are at distance at least
`m`. -/
lemma le_norm_realCoord_sub {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε)
    {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {y z : ι → E} (hy_mem : c • y ∈ V.baseLattice) (hz_mem : c • z ∈ V.baseLattice) (hyz : y ≠ z) :
    m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y)) -
      WithLp.toLp 2 (realCoord (V.vecAtPoint z))‖ := by
  have diff_far : m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint (y - z)))‖ :=
    le_norm_realCoord V hc_ne hm_pos hm (by simpa [smul_sub] using sub_mem hy_mem hz_mem)
      (sub_ne_zero.2 hyz)
  -- The Fock coordinates of `y - z` are the differences of those of `y` and `z`.
  simpa [← sub_div, realCoord, norm_eq] using diff_far

/-- Let `V` be a hermitian space over `E` with adelic point `x` (`Space`). Its lattice
`V.baseLattice` consists of the rational vectors `y` whose adelic vector `V.vecAtPoint y = x⁻¹ y`
has integral finite part, and `λ = V.firstMinimum` is the minimum of `1` and the length of a
shortest nonzero lattice vector. Let `Φ w` be the chosen complex embedding at the infinite place `w`
and `j` the element of `E` with `Im (Φ w j) > 0` fixed by `WeilData E`. Let `c ≠ 0` and `m > 0`
satisfy `m |Φ w c| ≤ √(2π Im (Φ w j)) λ` for all `w`. Let `y` run over the nonzero vectors with
`c y` in the lattice, and let `|y|` be the Euclidean norm of the Fock coordinates of `x⁻¹ y`. If `q`
exceeds the number of these coordinates, then `m ≤ |y|` for all such `y`, and `∑ |y| ^ (-2q)`
converges and is at most `(5 / m) ^ (2q)`. -/
lemma tsum_inv_norm_realCoord_pow_le {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) {c : E} (hc_ne : c ≠ 0) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤ √(2 * Real.pi * (Φ w j).im) * V.firstMinimum)
    {q : ℕ} (hq : Fintype.card (InfinitePlace E × ι) < q) :
    (∀ y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      m ≤ ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖) ∧
    Summable (fun y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0} ↦
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q)) ∧
    ∑' y : {y : ι → E | c • y ∈ V.baseLattice ∧ y ≠ 0},
      ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) := by
  -- The points are `m`-separated and at distance at least `m` from `0`, so the packing bound
  -- applies; by `hq`, the exponent `2 * q` exceeds the real dimension by at least `2`.
  let L : Set (ι → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let f (y : L) : EuclideanSpace ℂ (InfinitePlace E × ι) :=
    WithLp.toLp 2 (realCoord (V.vecAtPoint y))
  have h_far : ∀ y : L, m ≤ ‖f y‖ := fun ⟨_, hy, hy_ne⟩ ↦
    le_norm_realCoord V hc_ne hm_pos hm hy hy_ne
  have h_sep : Pairwise fun y z : L ↦ m ≤ ‖f y - f z‖ := fun ⟨_, hy, _⟩ ⟨_, hz, _⟩ hyz ↦
    le_norm_realCoord_sub V hc_ne hm_pos hm hy hz (Subtype.coe_ne_coe.2 hyz)
  have h_dim : Module.finrank ℝ (EuclideanSpace ℂ (InfinitePlace E × ι)) + 2 ≤ 2 * q := by
    simpa [finrank_real_of_complex, ← mul_add_one, le_of_lt] using hq
  exact ⟨h_far, tsum_inv_pow_le_of_separated hm_pos h_sep h_far h_dim⟩

open scoped Classical in
/-- Let `S`, `T` be hermitian spaces with signs `s`, `s'`, let `p` be an adelic point of the unitary
group of `S.hom T = Hom (S, T)`, whose signs are `homSigns s s' (i, k) = s' i * s k`, let `v`, `w`
be Fock vectors and let `y` be a rational vector. For a matrix `t` modulo the modulus `𝔪` with
additive character `Ψ_t = traceChar t`, the datum `v ⊗ Ψ_t ⊗ vac` (`modDatum`) is made of `v` at the
infinite places, `Ψ_t` at the places dividing `𝔪` and the vacuum vector elsewhere. Average over `t`
the pairing (`dataInner`) of `ω(p)(v ⊗ Ψ_t ⊗ vac)` with the Heisenberg translate `ϱ`, by the adelic
vector of `y` (`vecAtPoint`), of `ω(p)(w ⊗ Ψ_t ⊗ vac)`, where `ω` is the Weil action.

Let `x` be the adelic vector of `y` at the point of `Hom (S, T)` moved by `p`, with finite parts
`(x i).2`, and let `finCoord x` be these finite parts divided by the finite idele `α`. If
`finCoord x` is integral and vanishes modulo `𝔪`, the average is `fockInner v (realHeisenbergOp ξ
w) * ψf (traceOne * j / 2 * ∑ i, conj (x i).2 * (x i).2)`; otherwise it is `0`. Here
`realHeisenbergOp` is the Heisenberg action on the Fock space, `ξ = realCoord x` lists the
components of `x` at the infinite places `τ` times `√(2π Im τ(j))`, and `ψf` is the finite part of
the standard additive character. The idele `α` and the imaginary `j` in `E` are fixed by
`WeilData E`, and `traceOne = (1 - j⁻¹) / 2`. -/
lemma sum_dataInner_traceChar_div_card {𝔪 : Modulus E} (p : G E (homSigns s s'))
    (v w : fockSpace (realSigns E (homSigns s s'))) (y : n' × n → E) :
    let x : n' × n → 𝔸 E := ((S.hom T).move p).vecAtPoint y
    (∑ t : Matrix n n' 𝔪.ResidueRing,
        (S.hom T).dataInner ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v))
          ((S.hom T).ϱ ((S.hom T).vecAtPoint y)
            ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) w)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) =
      if ∃ hx : ∀ i : n' × n, finCoord x i ∈ Ô E,
          ∀ i : n' × n, 𝔪.reduction ⟨finCoord x i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord x) w) *
          ψf E ((traceOne * j / 2 : E) * ∑ i : n' × n, star (x i).2 * (x i).2)
      else 0 := by
  intro x
  -- Move `ω p` across the inner product, unfold the data and sum the characters over `t`. The
  -- idempotent of the places dividing `𝔪` does not change the class of an integral vector.
  have h_red (r : 𝔸f E) (hr : r ∈ Ô E) (hr' : idem 𝔪.places * r ∈ Ô E) :
      𝔪.reduction ⟨idem 𝔪.places * r, hr'⟩ = 𝔪.reduction ⟨r, hr⟩ := 𝔪.reduction_idem_mul ⟨r, hr⟩
  have h_term (t : Matrix n n' 𝔪.ResidueRing) :
      (S.hom T).dataInner ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) v))
          ((S.hom T).ϱ ((S.hom T).vecAtPoint y)
            ((S.hom T).ω p (modDatum S T 𝔪 (traceChar t) w))) =
        𝔪.liftFn (traceChar t ∘ vecToMatrix) (finCoord x) *
          (fockInner v (realHeisenbergOp (realCoord x) w) * vacuumFn (finVec (finCoord x))) := by
    simp [x, dataInner_omega_left, omega_rho, rep_apply_apply, dataInner_traceChar, vecAtPoint_move]
  simp only [h_term, ← sum_mul]
  by_cases hx : ∀ (i : n') (k : n), α⁻¹.val * (x (i, k)).2 ∈ Ô E
  · -- The sum of the characters `traceChar t` at a matrix vanishes unless the matrix is `0`.
    simp [finCoord, sum_addChar_trace_mul, isPrimitive_primAddChar, ← ext_iff, div_eq_inv_mul,
      liftFn_apply, traceChar, vecToMatrix, vacuumFn, finVec, hx, h_red, mul_mem, idem_mem_Ô]
  · -- Off the integral vectors the vacuum vanishes.
    simp [finCoord, vacuumFn, finVec, hx]

/-- Let the characters `a`, `b` of the unitary adeles of `E` (`AutChar`) have weights `γ`, `γ'` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones, and let `Ψ` be the average of the
characters `Ψ_t = traceChar t`, weighted by the conjugates of their theta kernels at `(g, h)`. Then
the kernel of `Ψ` at `(g u, h u')`, for real points `u`, `u'`, is the average over `t` of
`θ(ω(p)(w ⊗ Ψ_t ⊗ vac)) conj θ(ω(p)(v ⊗ Ψ_t ⊗ vac))`. Here `p = onHom (g, h)` is the point of
`Hom (S, T)` given by `(g, h)`, `ω` the untwisted adelic Weil action, `θ` the theta functional, `v`
the Fock vector of `Q` and `w = Ω(u, u') v`, with `Ω = realPairWeil γ γ'` the real Weil
representation of the pair twisted by powers of the determinants with exponents from `γ`, `γ'`. -/
lemma modKernel_expect_traceChar {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') (g : G E s) (h : G E s')
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (u : GInf E s) (u' : GInf E s') :
    modKernel S T a b 𝔪 (𝔼 t : Matrix n n' 𝔪.ResidueRing,
        conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t) Q
        (g * (u, 1)) (h * (u', 1)) =
      (∑ t : Matrix n n' 𝔪.ResidueRing, (S.hom T).θ ((S.hom T).ω (G.onHom (g, h))
          (modDatum S T 𝔪 (traceChar t) (realPairWeil γ γ' (u, u') v))) *
        conj ((S.hom T).θ ((S.hom T).ω (G.onHom (g, h)) (modDatum S T 𝔪 (traceChar t) v)))) /
        Fintype.card (Matrix n n' 𝔪.ResidueRing) := by
  classical
  -- The unit scalar that `a`, `b` contribute at `(g, h)` cancels against its conjugate.
  have phase_cancel (f f' : 𝒮 (S.hom T)) :
      pairWeil S T a b (g, h) f 0 * conj (pairWeil S T a b (g, h) f' 0) =
        (S.hom T).ω (G.onHom (g, h)) f 0 * conj ((S.hom T).ω (G.onHom (g, h)) f' 0) := by
    calc _ = (pairChar a b (g, h) : ℂ) * conj (pairChar a b (g, h) : ℂ) *
          ((S.hom T).ω (G.onHom (g, h)) f 0 * conj ((S.hom T).ω (G.onHom (g, h)) f' 0)) := by
          simp [pairWeil]
          ring
      _ = _ := by rw [Complex.mul_conj', show ‖pairChar a b (g, h)‖ = 1 from norm_coe _, ofReal_one,
          one_pow, one_mul]
  -- By `pairWeil_integrated`, which uses the weights `ha` and `hb`, the real points act on `v` by
  -- `realPairWeil γ γ'`.
  have h_real (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
      pairWeil S T a b (g * (u, 1), h * (u', 1)) (modDatum S T 𝔪 Ψ v) =
        pairWeil S T a b (g, h) (modDatum S T 𝔪 Ψ (realPairWeil γ γ' (u, u') v)) := by
    simp [← Prod.mk_mul_mk, modDatum, pairWeil_integrated (γ := γ) (γ' := γ')]
  rw [← modKernelBilin_apply]
  -- By linearity the kernel of the average is the average of the kernels.
  simp [modKernel, pairTheta, mul_comm (conj _), h_real, expect, NNRat.smul_def, ← hv,
    div_eq_inv_mul, phase_cancel]

/-- Let `S`, `T` be hermitian spaces over `E` with signs `s`, `s'`, let `g`, `h` be points of their
adelic unitary groups, and let `a`, `b` be characters of the unitary adeles of `E` with weights `γ`,
`γ'` and tame parts `ψ`, `ψ'` (`HasWeight`). The class `WeilData E` fixes an imaginary element `j`
of `E` and a finite idele `α` that makes `Ô E` self-dual for the pairing `ψ_f(j α ᾱ z z')`. Let
`c ≠ 0` be such that `c α z` is integral for every `z` in `Ô E` that vanishes modulo `𝔪`. Let `λ` be
the first minimum of `Hom (S, T)` with the points moved by `g` and `h`, let `m > 0` satisfy
`m |Φ w c| ≤ √(2π Im (Φ w j)) λ` at all infinite places `w`, and let `q` exceed the number of
complex variables. Let `Q` be homogeneous of degree `d` under real scalings, with Fock vector `v`.

For a function `Ψ` on matrices modulo `𝔪`, the theta kernel `modKernel S T a b 𝔪 Ψ Q` sends a pair
of points `p` to `θ(ω_{a,b}(p)(v ⊗ Ψ ⊗ vac))`: the theta functional of the datum made of `v` at the
infinite places, `Ψ` at the places dividing `𝔪` and the vacuum elsewhere, moved by the Weil action
twisted by `a` and `b`. Then some `Ψ` has the property that, for all real points `u`, `u'`, this
kernel at `(g u, h u')` is within `(100 (d + 2q) / m²) ^ q (‖u‖ ‖u'‖) ^ (3q) |⟨v, v⟩|` of
`⟨v, Ω(u, u') v⟩`. Here `Ω` is the real Weil representation `realPairWeil γ γ'`, on the Fock space
for the signs `(τ, (i, k)) ↦ s' i * s k`, and `‖u‖ = maxOpNorm u` is the largest operator norm of
`u` at a place. -/
theorem exists_norm_modKernel_sub_fockInner_le [Nonempty n] [Nonempty n']
    {a b : AutChar E} {γ γ' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {𝔪 : Modulus E} {g : G E s}
    (ha : a.HasWeight γ ψ) (hb : b.HasWeight γ' ψ') {c : E} (hc_ne : c ≠ 0)
    (hc : ∀ z : Ô E, 𝔪.reduction z = 0 → (c : 𝔸f E) * (α.val * z.val) ∈ Ô E) (h : G E s') (m : ℝ)
    (q : ℕ) (hm_pos : 0 < m)
    (hm : ∀ w : InfinitePlace E, m * ‖Φ w c‖ ≤
      √(2 * Real.pi * (Φ w j).im) * ((S.move g).hom (T.move h)).firstMinimum)
    (hq : Fintype.card (InfinitePlace E × n' × n) < q)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) {v : fockSpace (realSigns E (homSigns s s'))}
    (hv : v = polyVector (realSigns E (homSigns s s')) Q) (d : ℕ)
    (hQ : ∀ (r : ℝ) (x : InfinitePlace E × n' × n → ℂ), Q.eval (r • x) = r ^ d * Q.eval x) :
    ∃ Ψ : Matrix n' n 𝔪.ResidueRing → ℂ, ∀ (u : GInf E s) (u' : GInf E s'),
      ‖modKernel S T a b 𝔪 Ψ Q (g * (u, 1)) (h * (u', 1)) -
          fockInner v (realPairWeil γ γ' (u, u') v)‖ ≤
        maxOpNorm u' ^ (3 * q) * (100 * (d + 2 * q) / m ^ 2) ^ q * ‖fockInner v v‖ *
          maxOpNorm u ^ (3 * q) := by
  classical
  -- Take for `Ψ` the mean of the characters `traceChar t`, weighted by the conjugates of their
  -- kernels at `(g, h)`. Its kernel is a mean of products of thetas, hence a sum of terms `term y`
  -- over rational `y`. The term `y = 0` is the Fock coefficient; the others live on an
  -- `m`-separated set and decay fast.
  refine ⟨𝔼 t, conj (modKernel S T a b 𝔪 (traceChar t) Q g h) • traceChar t, fun u u' ↦ ?_⟩
  let p : G E (homSigns s s') := G.onHom (g, h)
  let V : Space E (n' × n) (homSigns s s') := (S.hom T).move p
  rw [show (S.move g).hom (T.move h) = V by
    simp [V, p, move, Space.hom, Units.ext_iff, mul_kronecker_mul, G.onHom]] at hm
  let L : Set (n' × n → E) := {y | c • y ∈ V.baseLattice ∧ y ≠ 0}
  let len (y : n' × n → E) : ℝ := ‖WithLp.toLp 2 (realCoord (V.vecAtPoint y))‖
  obtain ⟨h_far, h_summable, h_tsum⟩ : (∀ y : L, m ≤ len y) ∧
      Summable (fun y : L ↦ (len y)⁻¹ ^ (2 * q)) ∧
      ∑' y : L, (len y)⁻¹ ^ (2 * q) ≤ (5 / m) ^ (2 * q) :=
    tsum_inv_norm_realCoord_pow_le V hc_ne hm_pos hm hq
  -- The mean over `t` of the products of thetas is a sum over rational vectors.
  let w : fockSpace (realSigns E (homSigns s s')) := realPairWeil γ γ' (u, u') v
  let φ (t : Matrix n n' 𝔪.ResidueRing) (f : fockSpace (realSigns E (homSigns s s'))) :
    𝒮 (S.hom T) :=
    (S.hom T).ω p (modDatum S T 𝔪 (traceChar t) f)
  let mean : ℂ := (∑ t, (S.hom T).θ (φ t w) * conj ((S.hom T).θ (φ t v))) /
    card (Matrix n n' 𝔪.ResidueRing)
  let term (y : n' × n → E) : ℂ :=
    (∑ t, (S.hom T).dataInner (φ t v) ((S.hom T).ϱ ((S.hom T).vecAtPoint y) (φ t w))) /
      card (Matrix n n' 𝔪.ResidueRing)
  have h_sum : HasSum term mean :=
    (hasSum_sum fun t _ ↦ hasSum_dataInner _ (φ t w) (φ t v)).div_const _
  let x (y : n' × n → E) : n' × n → 𝔸 E := V.vecAtPoint y
  let χ (y : n' × n → E) : Circle :=
    ψf E ((traceOne * j / 2 : E) * ∑ i, star (x y i).2 * (x y i).2)
  have term_eq (y : n' × n → E) : term y =
      if ∃ hx : ∀ i, finCoord (x y) i ∈ Ô E, ∀ i, 𝔪.reduction ⟨finCoord (x y) i, hx i⟩ = 0 then
        fockInner v (realHeisenbergOp (realCoord (x y)) w) * χ y
      else 0 :=
    sum_dataInner_traceChar_div_card T p v w y
  -- By `hc`, the condition in `term_eq` puts `c • y` in the lattice.
  have h_supp : Function.support (fun y ↦ if y = 0 then 0 else term y) ⊆ L := by
    intro y hy
    obtain ⟨y_ne, term_ne⟩ := ite_ne_left_iff.1 hy
    obtain ⟨⟨hz, hz_zero⟩, -⟩ := ite_ne_right_iff.1 ((term_eq y).symm.trans_ne term_ne.symm)
    exact ⟨fun i ↦ by simpa [x, finCoord] using hc _ (hz_zero i), y_ne⟩
  -- Removing the term `y = 0` leaves the difference to be bounded, as a sum over `L`.
  have h_rest : HasSum (fun y : L ↦ if y.1 = 0 then 0 else term y) (mean - term 0) :=
    (hasSum_subtype_iff_of_support_subset h_supp).2 (hasSum_ite_sub_hasSum h_sum 0)
  -- Each term decays like a Heisenberg matrix coefficient of the Fock vector `v`.
  set dim : ℕ := card (InfinitePlace E × n' × n)
  let σ : USign (realSigns E (homSigns s s')) := pairHomInf (u, u')
  let normσ : ℝ := ‖(σ : Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖
  have term_le (y : L) :
      ‖if y.1 = 0 then 0 else term y‖ ≤
        normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          (len y)⁻¹ ^ (2 * q) := by
    calc _ ≤ ‖fockInner v (realHeisenbergOp (realCoord (x y)) (realWeil σ v))‖ := by
          rw [term_eq]
          split_ifs <;> simp [w, σ, χ, realPairWeil, prod_mul_distrib, norm_coe]
      _ ≤ _ := norm_fockInner_realHeisenbergOp_le σ hv hQ le_rfl (hm_pos.trans_le (h_far y))
  have h_zero : term 0 = fockInner v w := by
    simp [term_eq, x, χ, finCoord, ← ZeroMemClass.zero_def, realCoord.eq_unfold, ← Pi.zero_def]
  rw [modKernel_expect_traceChar T ha hb g h Q hv u u', ← h_zero]
  -- Sum the bounds of the terms, use `dim ≤ q`, and collect the constants: `100 = 4 * 5 ^ 2`.
  calc ‖mean - term 0‖
      ≤ normσ ^ (dim + 2 * q) * (fockInner v v).re * (4 * ((d + dim : ℕ) + q)) ^ q *
          ∑' y : L, (len y)⁻¹ ^ (2 * q) :=
        h_rest.norm_le_of_bounded (h_summable.hasSum.mul_left _) term_le
    _ ≤ (maxOpNorm u * maxOpNorm u') ^ (q + 2 * q) * ‖fockInner v v‖ * (4 * ((d + q : ℕ) + q)) ^ q *
        (5 / m) ^ (2 * q) := by
      have one_le : 1 ≤ normσ := U.one_le_norm σ
      have normσ_le : normσ ≤ maxOpNorm u * maxOpNorm u' := norm_pairHomInf_le_mul u u'
      grw [re_le_norm, h_tsum, hq, hq, normσ_le]
    _ = _ := by
      rw [mul_assoc _ _ ((5 / m) ^ _), pow_mul (5 / m), ← mul_pow]
      push_cast
      ring

end New.Rows

/-!
## Integrals of holomorphic discrete series coefficients and isolation

Archimedean estimates on `New.GInf E s`, the product of the groups `U(diag s)` over the `f`
infinite places. `New.holMinorsPi s k` is the basic function `Min^hol` of weight `k`, a product of
quotients of principal minors, written `m_k`. For dominant `k` (`New.IsKDominant`) with a large gap
between the two sign blocks (`New.HasHolGap`) it is a matrix coefficient of a holomorphic discrete
series. Below, `u`, `u'` are two such weights, the entries of `u` at most `5 b` in modulus, and
`b = D.b`, `n_* = New.Data.nStar D` for admissible data `D`.

* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: `∫ |m_u|²` is positive, and
  `∫ |m_u'(h)| |h| ^ (6 n_*) dh ≤ b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_mul_holMinorsPi`: a continuous function of growth at most
  `C |h| ^ (6 n_*)` is integrable against `m_u'`, with integral at most `C b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_holMinorsPi`: `m_u` is integrable; the bound on its entries is not needed.
-/

section Isolation

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField

namespace New.Rows

/-- A point of the archimedean unitary group has operator norm at least `1` at every place, so the
largest of these norms is at least `1`. -/
@[bound] theorem one_le_maxOpNorm {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} (h : GInf E s) : 1 ≤ maxOpNorm h := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact (U.one_le_norm (h w)).trans (norm_le_pi_norm (fun w ↦ (h w : Matrix n n ℂ)) w)

end New.Rows

namespace New.Data

open Rows DiscreteSeries

/-- Let `D` be admissible data, with weight `b = D.b` and rank step `t = D.t`; in such data `b` is
very large against `t`. For natural numbers `n ≤ t` and `L ≤ 10 b + t`, the constant
`8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ (10 n³)` of `New.integral_tail_le` is at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
lemma eight_mul_pow_mul_two_pow_le {P : Parameters} (D : Data P) {n L : ℕ} (hn : n ≤ D.t)
    (hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t) :
    (8 * (2000 * (n + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) : ℝ) ≤
      2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  -- `le_of_hasLogBound` compares the logarithms of both sides: `b` is huge against `t`.
  have hbase : (2000 * (n + L + 1) ^ 6 : ℝ) ≤ D.b ^ 7 := by
    grw [hL, hn]
    exact D.le_of_hasLogBound
  have hb : 1 ≤ D.b ^ 7 := D.le_of_hasLogBound
  calc _ ≤ 2 ^ (3 * 1) * (D.b ^ 7) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) := by grw [hbase]; norm_num
    _ ≤ 2 ^ (3 * D.t ^ 3) * (D.b ^ 7) ^ (2 * D.t ^ 2) * 2 ^ (10 * D.t ^ 3) := by
        gcongr
        exacts [one_le_two, Nat.one_le_pow _ _ D.t_odd.pos, one_le_two]
    _ = _ := by ring

/-- Let `D` be admissible data, with weight `b = D.b`, rank step `t = D.t`, number `f = D.f` of
infinite places and `n_* = nStar D = 2 f t³`. Then the tail bound `B = 2 ^ (13 t³) b ^ (14 t²)` of
`integrable_tail_and_integral_le` satisfies `2 ^ (6 n_*) B ^ f ≤ b ^ n_*`. -/
lemma two_pow_mul_pow_f_le_b_pow_nStar {P : Parameters} (D : Data P) :
    2 ^ (6 * nStar D) * (2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) ^ D.f ≤ D.b ^ nStar D := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have hb_large : 2 ^ 25 ≤ D.b := D.le_of_hasLogBound
  have ht : 14 ≤ D.t := D.nat_le_of_hasLogBound
  calc _ = (2 ^ 25) ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (14 * D.t ^ 2)) := by
        rw [← pow_mul]
        ring
    _ ≤ D.b ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (D.t * D.t ^ 2)) := by gcongr
    _ = _ := by ring

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {o : n → ℤ} {u u' : D.Φ → n → ℤ}

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

omit [DecidableEq n] [Nonempty n] in
/-- For admissible data `D` and rank `n ≤ t = D.t` we have `2 n³ ≤ n_*`,
where `n_* = nStar D = 2 f t³`, since there are `f ≥ 1` infinite places. -/
lemma two_mul_card_pow_three_le_nStar (h_rank : card n ≤ D.t) : 2 * card n ^ 3 ≤ nStar D :=
  (by gcongr : 2 * card n ^ 3 ≤ 2 * D.t ^ 3).trans (Nat.le_mul_of_pos_left _ card_pos)

omit [DecidableEq n] in
/-- In rank `n ≥ 1` the order of decay `10 n³` exceeds `8 n²`, the threshold for integrability on
`U(diag s)`. -/
lemma eight_mul_card_sq_lt : 8 * card n ^ 2 < 10 * card n ^ 3 := by
  linarith [Nat.pow_le_pow_right (card_pos (α := n)) (Nat.le_succ 2),
    Nat.pow_pos (n := 2) (card_pos (α := n))]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weight `v` be
dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Let
`2 ρ = twoRho (-o) ⊤`, with entries `#{j | o i < o j} - #{j | o j < o i}`. Then `l = 2 v + 2 ρ` is a
doubled Harish-Chandra parameter of gap `500 n³ + 8 n_*`, and its discrete series coefficient
`dsCoeff` is `holMinors s v`: the quotient `m_{v+c} / m_c` of products of principal minors, where
`c i = 2 ∑ |v j|` at a sign `+1` and `c i = 0` otherwise. -/
lemma hasLargeGap_and_dsCoeff_eq_holMinors (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    {v : n → ℤ} (hv_dom : IsKDominant s o v) (hv_gap : HasHolGap s v (300 * nStar D)) :
    let l : HCParam s := 2 * v + twoRho (-o) ⊤
    l.HasLargeGap (8 * nStar D) ∧ ∀ g : USign s, l.dsCoeff g = holMinors s v g := by
  have hgap : 500 * card n ^ 3 + 8 * nStar D + card n + 1 < 300 * nStar D := by
    linarith [two_mul_card_pow_three_le_nStar h_rank, Nat.le_self_pow three_ne_zero (card n),
      Fintype.card_pos (α := n)]
  exact dsCoeff_eq_holMinors ho (8 * nStar D) (300 * nStar D) v hv_dom hv_gap hgap

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, and let the rank satisfy `1 ≤ n ≤ t`. For an
integer function `o` on the indices let `2 ρ = twoRho (-o) ⊤`, with entries
`#{j | o i < o j} - #{j | o j < o i}`. Let `l = 2 v + 2 ρ` be a doubled Harish-Chandra parameter of
gap `500 n³ + gap`, with `|v i| ≤ 5 b` for all `i`. Then the tail `deg(l) (2 / ‖g‖) ^ (10 n³)`, with
`deg` the formal degree, is integrable on `U(diag s)`, with integral at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
lemma integrable_tail_and_integral_le (h_rank : card n ≤ D.t) {v : n → ℤ} {l : HCParam s}
    {gap : ℕ} (hl : l = 2 * v + twoRho (-o) ⊤) (hl_gap : l.HasLargeGap gap)
    (hv_le : ∀ i : n, |(v i : ℝ)| ≤ 5 * D.b) :
    let tail (g : USign s) : ℝ := l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
    Integrable tail ∧ ∫ g : USign s, tail g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  intro tail
  let L : ℕ := 2 * ⌊5 * D.b⌋₊ + card n
  have hl_le (i : n) : |l i| ≤ L := by
    have hv_floor : (v i).natAbs ≤ ⌊5 * D.b⌋₊ := Nat.le_floor (by simpa using hv_le i)
    have hρ : |twoRho (-o) ⊤ i| ≤ card n := abs_twoRho_le ⊤ i (-o)
    calc |l i| = |2 * v i + twoRho (-o) ⊤ i| := by simp [hl]
      _ ≤ 2 * (v i).natAbs + |twoRho (-o) ⊤ i| := (abs_add_le _ _).trans_eq (by simp)
      _ ≤ L := by lia
  have hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t := by
    push_cast [L]
    grw [Nat.floor_le (by positivity), h_rank]
  obtain ⟨hint, hle⟩ : Integrable tail ∧ ∫ g : USign s, tail g ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (10 * card n ^ 3) :=
    integral_tail_le (hg := hl_gap) hl_le (10 * card n ^ 3) eight_mul_card_sq_lt
  exact ⟨hint, hle.trans (D.eight_mul_pow_mul_two_pow_le h_rank hL)⟩

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u' τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`|m_u'(h)| |h| ^ (6 n_*) ≤ 2 ^ (6 n_*) ∏_τ (2 / ‖h τ‖) ^ (10 n³)` for `h` in the archimedean group
`GInf D.E s`. Here `τ` runs over the infinite places, `m_u' = holMinorsPi s u'` is the product
over `τ` of the quotients of minors `holMinors s (u' τ)`, and `|h| = maxOpNorm h` is the largest
of the operator norms `‖h τ‖`. -/
lemma norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D)) (h : GInf D.E s) :
    ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) := by
  -- Use `6 n_*` more powers of decay at a place `a` of largest norm.
  obtain ⟨a, ha⟩ : ∃ a : D.Φ, ‖(h a : Matrix n n ℂ)‖ = maxOpNorm h := (IsGreatest.pi_norm _).1
  have ha_ne : ‖(h a : Matrix n n ℂ)‖ ≠ 0 := (one_pos.trans_le (U.one_le_norm (h a))).ne'
  have hdecay (τ : D.Φ) : ‖holMinors s (u' τ) (h τ)‖ ≤
      (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0) := by
    let l : HCParam s := 2 * u' τ + twoRho (-o) ⊤
    obtain ⟨hgap, hcoeff⟩ : l.HasLargeGap (8 * nStar D) ∧
        ∀ g : USign s, l.dsCoeff g = holMinors s (u' τ) g :=
      hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu'_dom τ) (hu'_gap τ)
    rw [← hcoeff]
    exact norm_dsCoeff_le_pow hgap (by lia) (h τ)
  calc ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)
      ≤ (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0)) *
          ‖(h a : Matrix n n ℂ)‖ ^ (6 * nStar D) := by
        grw [holMinorsPi, norm_prod, hdecay, ha]
    _ = (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)) *
          (2 / ‖(h a : Matrix n n ℂ)‖ * ‖(h a : Matrix n n ℂ)‖) ^ (6 * nStar D) := by
        simp only [pow_add, prod_mul_distrib, pow_ite, pow_zero, Fintype.prod_ite_eq', mul_pow,
          mul_assoc]
    _ = _ := by rw [div_mul_cancel₀ _ ha_ne, mul_comm]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`|m_u(h)| |h| ^ (6 n_*)` is integrable on `GInf D.E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`, and `|h| = maxOpNorm h` is the largest of
the operator norms `‖h τ‖`. -/
lemma integrable_norm_holMinorsPi_mul_pow (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable fun h : GInf D.E s ↦ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) := by
  have hcont : Continuous (holMinorsPi s u) := (isHolOfWeight_holMinorsPi ho hu_dom).continuous
  have hdom_int : Integrable fun h : GInf D.E s ↦
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) :=
    (Integrable.fintype_prod fun _ ↦ integrable_two_div_norm_pow eight_mul_card_sq_lt).const_mul _
  exact hdom_int.mono' (by fun_prop) (.of_forall fun h ↦ by
    simpa [abs_of_nonneg] using norm_holMinorsPi_mul_pow_le h_rank ho hu_dom hu_gap h)

omit [Nonempty n] in
/-- If the factor `holMinors s (u τ)` of `m_u = holMinorsPi s u` is the discrete series coefficient
of parameter `l τ` at every infinite place `τ`, then `∫ |m_u|²` is the inverse of the product of
the formal degrees of the `l τ`. -/
lemma integral_norm_holMinorsPi_sq_eq_inv_prod {l : D.Φ → HCParam s}
    (hl_coeff : ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g) :
    ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 = (∏ τ : D.Φ, (l τ).formalDegree)⁻¹ := by
  simp [holMinorsPi, HCParam.formalDegree, prod_pow, ← integral_fintype_prod_volume_eq_prod,
    hl_coeff]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Then
`∫ |m_u|² > 0`, with the integral over `GInf D.E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`. -/
lemma integral_norm_holMinorsPi_sq_pos (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  let l (τ : D.Φ) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ : D.Φ, (l τ).HasLargeGap (8 * nStar D)) ∧
      ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu_dom τ) (hu_gap τ)
  rw [integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff]
  exact inv_pos.2 (prod_pos fun τ _ ↦ formalDegree_pos (hl_gap τ))

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy
`1 ≤ n ≤ t`. Let the order `o` put the signs `+1` first. Let the weights `u τ`, `u' τ` at the
infinite places `τ` be dominant within each sign block, with gap `300 n_*` between the blocks, and
let `u` have entries of modulus at most `5 b`. Write `m_u = holMinorsPi s u` for the product of
quotients of minors of weight `u`, and `|h| = maxOpNorm h` for the largest operator norm of `h` at
a place. Then `∫ |m_u|² > 0`, and `|m_u'(h)| |h| ^ (6 n_*)` is integrable with integral at most
`b ^ n_* ∫ |m_u|²`. -/
theorem integral_norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b) :
    0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 ∧
    Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
    ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  refine ⟨integral_norm_holMinorsPi_sq_pos h_rank ho hu_dom hu_gap,
    integrable_norm_holMinorsPi_mul_pow h_rank ho hu'_dom hu'_gap, ?_⟩
  -- At each place the factors of `m_u` and `m_u'` are discrete series coefficients. So the
  -- integrand is at most `2 ^ (6 n_*) ∫ |m_u|²` times a product of tails
  -- `deg * (2 / ‖g‖) ^ (10 n³)`; the formal degrees are those of `u`, with product `(∫ |m_u|²)⁻¹`.
  let l (τ : D.Φ) : HCParam s := 2 * u τ + twoRho (-o) ⊤
  obtain ⟨hl_gap, hl_coeff⟩ : (∀ τ, (l τ).HasLargeGap (8 * nStar D)) ∧
      ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g :=
    forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu_dom τ) (hu_gap τ)
  let tail (τ : D.Φ) (g : USign s) : ℝ :=
    (l τ).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
  obtain ⟨htail_int, htail_le⟩ : (∀ τ : D.Φ, Integrable (tail τ)) ∧
      ∀ τ : D.Φ, ∫ g, tail τ g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) :=
    forall_and.1 fun τ ↦ integrable_tail_and_integral_le h_rank rfl (hl_gap τ) (hu_le τ)
  set I : ℝ := ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2
  have hI : I = (∏ τ, (l τ).formalDegree)⁻¹ := integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff
  have hdeg_pos (τ : D.Φ) : 0 < (l τ).formalDegree := formalDegree_pos (hl_gap τ)
  have hbound (h : GInf D.E s) : ‖‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)‖ ≤
      2 ^ (6 * nStar D) * I * ∏ τ, tail τ (h τ) := by
    rw [Real.norm_of_nonneg (by positivity), hI, prod_mul_distrib, mul_assoc,
      inv_mul_cancel_left₀ (prod_pos fun τ _ ↦ hdeg_pos τ).ne']
    exact norm_holMinorsPi_mul_pow_le h_rank ho hu'_dom hu'_gap h
  have hI_pos : 0 < I := integral_norm_holMinorsPi_sq_pos h_rank ho hu_dom hu_gap
  calc _ ≤ ∫ h : GInf D.E s, 2 ^ (6 * nStar D) * I * ∏ τ, tail τ (h τ) :=
        (le_abs_self _).trans (norm_integral_le_of_norm_le
          ((Integrable.fintype_prod htail_int).const_mul _) (.of_forall hbound))
    _ = 2 ^ (6 * nStar D) * (∏ τ, ∫ g, tail τ g) * I := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, mul_right_comm]
    _ ≤ 2 ^ (6 * nStar D) * (∏ _τ : D.Φ, 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) * I := by
        gcongr with τ
        exacts [fun τ _ ↦ integral_nonneg fun g ↦ mul_nonneg (hdeg_pos τ).le (by positivity),
          htail_le τ]
    _ ≤ D.b ^ nStar D * I := by grw [prod_const, card_univ, D.two_pow_mul_pow_f_le_b_pow_nStar]

/-- Let `D` be admissible data (`Data P`), `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the index
type `n` be nonempty with `card n ≤ t`. Let `s` be signs and let the order `o` put the indices of
sign `+1` first. Let the weights `u`, `u'` be K-dominant for `o` within each sign block, with gap
`300 n_*` between the blocks, and let the entries of `u` be at most `5 b` in modulus. Write
`m_u = holMinorsPi s u` and `|h| = maxOpNorm h` for `h` in `GInf D.E s`. If `A` is continuous on
`GInf D.E s` and `|A h| ≤ C |h| ^ (6 n_*)`, then `A m_u'` is integrable and
`|∫ A m_u'| ≤ C b ^ n_* ∫ |m_u|²`. -/
theorem integrable_mul_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {A : GInf D.E s → ℂ} {C : ℝ} (hA : Continuous A)
    (hA_le : ∀ h : GInf D.E s, ‖A h‖ ≤ C * maxOpNorm h ^ (6 * nStar D)) :
    Integrable (A * holMinorsPi s u') ∧
    ‖∫ h : GInf D.E s, A h * holMinorsPi s u' h‖ ≤
      C * D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  obtain ⟨-, hint, hle⟩ : 0 < ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 ∧
      Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
        D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 :=
    integral_norm_holMinorsPi_mul_pow_le h_rank ho hu_dom hu'_dom hu_gap hu'_gap hu_le
  have hC : 0 ≤ C := by simpa [maxOpNorm] using (norm_nonneg _).trans (hA_le 1)
  have hcont : Continuous (holMinorsPi s u') := (isHolOfWeight_holMinorsPi ho hu'_dom).continuous
  have hbound (h : GInf D.E s) : ‖A h * holMinorsPi s u' h‖ ≤
      C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) := by
    grw [norm_mul, hA_le, mul_assoc, mul_comm (maxOpNorm h ^ _)]
  refine ⟨(hint.const_mul C).mono' (by fun_prop) (.of_forall hbound), ?_⟩
  calc _ ≤ ∫ h : GInf D.E s, C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) :=
        norm_integral_le_of_norm_le (hint.const_mul C) (.of_forall hbound)
    _ ≤ _ := by grw [integral_const_mul, hle, mul_assoc]

/-- Let `D : Data P`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy `1 ≤ n ≤ t`. Let the
order `o` put the signs `+1` first, and let the weights `u τ` be dominant within each sign block,
with gap `300 n_*` between the blocks. Then `holMinorsPi s u`, the product of quotients of minors of
weight `u`, is integrable. -/
theorem integrable_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D)) :
    Integrable (holMinorsPi s u) := by
  have hbound (h : GInf D.E s) :
      ‖holMinorsPi s u h‖ ≤ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm h))
  exact (integrable_norm_holMinorsPi_mul_pow h_rank ho hu_dom hu_gap).mono'
    (isHolOfWeight_holMinorsPi ho hu_dom).continuous.aestronglyMeasurable (.of_forall hbound)

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy
`1 ≤ n ≤ t`. Let the order `o` put the signs `+1` first, let the weights `u`, `u'` be dominant
within each sign block with gap `300 n_*` between the blocks, the entries of `u` at most `5 b` in
modulus. Write `m_u = holMinorsPi s u` and `|h| = maxOpNorm h`. Let `W`, `K`, `K'` be continuous,
`|W| ≤ M`, and `K`, `K'` both within `δ |h| ^ (6 n_*)` of a function `K₀`. If `∫ W K' m_u' = 0` and
`K m_u' W` is integrable, then `|∫ K m_u' W| ≤ 2 δ M b ^ n_* ∫ |m_u|²`. -/
lemma norm_integral_mul_holMinorsPi_mul_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {W K K' K₀ : GInf D.E s → ℂ} {M δ : ℝ} (hW : Continuous W) (hK : Continuous K)
    (hK' : Continuous K') (hW_le : ∀ h : GInf D.E s, ‖W h‖ ≤ M)
    (hK_close : ∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (hK'_close : ∀ h : GInf D.E s, ‖K' h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (h_orth : ∫ h : GInf D.E s, W h * K' h * holMinorsPi s u' h = 0)
    (h_int : Integrable fun h : GInf D.E s ↦ (K * holMinorsPi s u') h * W h) :
    ‖∫ h : GInf D.E s, (K * holMinorsPi s u') h * W h‖ ≤
      2 * δ * M * D.b ^ nStar D * ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 := by
  -- Orthogonality lets us replace `K` by the small function `K - K'`.
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW_le 1)
  have hdiff_le (h : GInf D.E s) :
      ‖(W * (K - K')) h‖ ≤ 2 * δ * M * maxOpNorm h ^ (6 * nStar D) :=
    calc ‖W h * (K h - K' h)‖ ≤ M * (‖K h - K₀ h‖ + ‖K' h - K₀ h‖) := by
          grw [norm_mul, hW_le, norm_sub_le_norm_sub_add_norm_sub _ (K₀ h), norm_sub_rev (K₀ h)]
      _ ≤ M * (δ * maxOpNorm h ^ (6 * nStar D) + δ * maxOpNorm h ^ (6 * nStar D)) := by
          grw [hK_close, hK'_close]
      _ = _ := by ring
  obtain ⟨hdiff_int, hdiff⟩ : Integrable (W * (K - K') * holMinorsPi s u') ∧
      ‖∫ h, (W * (K - K')) h * holMinorsPi s u' h‖ ≤
        2 * δ * M * D.b ^ nStar D * ∫ h, ‖holMinorsPi s u h‖ ^ 2 :=
    integrable_mul_holMinorsPi h_rank ho hu_dom hu'_dom hu_gap hu'_gap hu_le
      (hW.mul (hK.sub hK')) hdiff_le
  have hsub : ∫ h, (K * holMinorsPi s u') h * W h - (W * (K - K') * holMinorsPi s u') h = 0 :=
    (integral_congr_ae (.of_forall fun h ↦ by simp; ring)).trans h_orth
  rw [integral_sub h_int hdiff_int, sub_eq_zero] at hsub
  rwa [hsub]

omit [Nonempty n] in
/-- Let the order `o` put the signs `+1` first, let `u` be dominant within each sign block, write
`m_u = holMinorsPi s u`, and let `f` be holomorphic of weight `u`: it extends analytically to
products with `o`-triangular matrices, on which it transforms by the character `u`. Let `W θ` be a
family of functions on the group whose mean over the circle is the conjugate of `c m_u`, with
`c ≠ 0`. If `f(h) W θ h` is jointly integrable and `|∫ f W θ| ≤ B` whenever this integral converges,
then `(∫ |m_u|²) |f 1| |c| ≤ B`. -/
lemma integral_mul_norm_apply_one_mul_le (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) {f : GInf D.E s → ℂ} (hf : IsHolOfWeight s o u f)
    {W : UnitAddCircle → GInf D.E s → ℂ} {c : ℂ} {B : ℝ} (hc : c ≠ 0)
    (hW_mean : ∀ h : GInf D.E s,
      ∫ θ : UnitAddCircle, W θ h = starRingEnd ℂ (holMinorsPi s u h * c))
    (h_int : Integrable (Function.uncurry fun (θ : UnitAddCircle) (h : GInf D.E s) ↦ f h * W θ h)
      (volume.prod volume))
    (h_le : ∀ θ : UnitAddCircle, Integrable (fun h : GInf D.E s ↦ f h * W θ h) →
      ‖∫ h : GInf D.E s, f h * W θ h‖ ≤ B) :
    (∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2) * ‖f 1‖ * ‖c‖ ≤ B := by
  -- Exchange the integrals over `θ` and `h`, then use the reproducing formula for `f`.
  set I : ℝ := ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2 with hI
  have hI_nonneg : 0 ≤ I := integral_nonneg fun h ↦ sq_nonneg _
  let A (h : GInf D.E s) : ℂ := f h * starRingEnd ℂ (holMinorsPi s u h)
  have hA (h : GInf D.E s) : ∫ θ, f h * W θ h = A h * starRingEnd ℂ c := by
    rw [integral_const_mul, hW_mean, map_mul, ← mul_assoc]
  have hA_int : Integrable A := by
    simpa [hA, integrable_mul_const_iff, hc] using h_int.integral_prod_right
  have hrepr : ∫ h, A h = I * f 1 := by
    simpa [A, ← hI] using hf.integral_mul_conj_holMinorsPi ho hu_dom hA_int
  calc _ = ‖∫ h, ∫ θ, f h * W θ h‖ := by
        simp [hA, integral_mul_const, hrepr, abs_of_nonneg hI_nonneg]
    _ = ‖∫ θ, ∫ h, f h * W θ h‖ := by rw [integral_integral_swap h_int]
    _ ≤ B * (volume : Measure UnitAddCircle).real .univ :=
        norm_integral_le_of_norm_le_const (h_int.prod_right_ae.mono h_le)
    _ = B := by simp [Measure.real]

/-- Let `D` be admissible data (`Data`), of which only these are used: the CM field `E = D.E`, the
set `D.Φ` of its `f` infinite places `τ`, the number `t = D.t`, the weight `b = D.b`, which is very
large against `t`, and `n_* = nStar D = 2 f t³`. For signs `s` on `n` indices, `1 ≤ n ≤ t`, the
group `GInf D.E s` is the product of the groups `U(diag s)` over `τ`, with its Haar measure `dh`,
and `G D.E s` is its product with the finite adelic unitary group. Let the order `o` put the signs
`+1` first. Let the weights `u τ`, `u' τ` be dominant within each sign block, with entries at the
sign `-1` larger by at least `300 n_*` than those at the sign `+1` (`HasHolGap`), and let `u` have
entries of modulus at most `5 b`. Write `m_u' = holMinorsPi s u'` for the product over `τ` of the
quotients of principal minors `holMinors s (u' τ)`, and `|h| = maxOpNorm h` for the largest operator
norm of `h` at a place.

Let `F` on `G D.E s` be continuous and holomorphic of weight `u` in the archimedean variable, with a
peak `z` (`F` is bounded and `|F z|` exceeds half of `sup |F|`), and let `K₀` be bounded. Suppose
that at every peak `x` we have `∫ conj F(x h) K(h) m_u'(h) dh = 0` for some `K` that is holomorphic
of weight `u - u'` and has `|K h - K₀ h| ≤ δ |h| ^ (6 n_*)`. Then `|K₀ 1| ≤ (4 b ^ n_* + 1) δ`. -/
theorem norm_apply_one_le_of_forall_isPeak (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) (hu'_dom : ∀ τ : D.Φ, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : D.Φ, HasHolGap s (u τ) (300 * nStar D))
    (hu'_gap : ∀ τ : D.Φ, HasHolGap s (u' τ) (300 * nStar D))
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {F : New.G D.E s → ℂ} {z : New.G D.E s} {K₀ : GInf D.E s → ℂ} {C δ : ℝ}
    (hF : Continuous F) (hF_hol : IsAdelicHol o u F) (hz : IsPeak F z)
    (hK₀_le : ∀ h : GInf D.E s, ‖K₀ h‖ ≤ C)
    (h_orth : ∀ x : New.G D.E s, IsPeak F x → ∃ K : GInf D.E s → ℂ,
      IsHolOfWeight s o (u - u') K ∧
      (∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h : GInf D.E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) :
    ‖K₀ 1‖ ≤ (4 * D.b ^ nStar D + 1) * δ := by
  -- Rotate `z` by a circle `rot θ`: all `z * rot θ` are peaks, so `h_orth` gives functions `K θ`.
  -- Replacing `K θ` by `K 0` has a small cost, the mean over `θ` turns the translate of `F` into
  -- `F z * m_u`, and the reproducing formula evaluates the integral.
  set I : ℝ := ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2
  have hI_pos : 0 < I := integral_norm_holMinorsPi_sq_pos h_rank ho hu_dom hu_gap
  let rot (θ : UnitAddCircle) : GInf D.E s := fun _ ↦ diagTorus s fun i ↦ θ.toCircle ^ o i
  have hpeak (θ : UnitAddCircle) : IsPeak F (z * (rot θ, 1)) := by
    have hF_rot : F (z * (rot θ, 1)) = (∏ τ, ∏ i, (↑(θ.toCircle ^ o i) : ℂ) ^ u τ i) * F z := by
      simpa [Prod.mk_one_one] using (hF_hol z).apply_mul_diagTorus 1 fun i ↦ θ.toCircle ^ o i
    exact hz.of_norm_le (by simp [hF_rot, Circle.norm_coe])
  have hK (θ : UnitAddCircle) : ∃ K : GInf D.E s → ℂ, IsHolOfWeight s o (u - u') K ∧
      (∀ h, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K h * holMinorsPi s u' h = 0 :=
    h_orth (z * (rot θ, 1)) (hpeak θ)
  choose K hK_hol hK_close hK_orth using hK
  -- `W θ` is the conjugate of the quotient of the rotated translate of `F` by the character.
  let W (θ : UnitAddCircle) (h : GInf D.E s) : ℂ :=
    starRingEnd ℂ (F (z * (rot θ * h, 1)) * ∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹)
  have hW_orth (θ : UnitAddCircle) : ∫ h, W θ h * K θ h * holMinorsPi s u' h = 0 :=
    calc _ = ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K θ h * holMinorsPi s u' h *
          starRingEnd ℂ (∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹) := by
          congr with h
          simp [W, mul_assoc z]
          ring
      _ = 0 := by rw [integral_mul_const, hK_orth, zero_mul]
  -- As `h ↦ F (z h)` is holomorphic of weight `u`, this quotient has circle mean `m_u * F z`.
  have hW_mean (h : GInf D.E s) : ∫ θ, W θ h = starRingEnd ℂ (holMinorsPi s u h * F z) := by
    rw [← mul_one z, ← Prod.mk_one_one, ← (hF_hol z).circle_mean_holMinorsPi ho hu_dom h,
      integral_conj]
  have hW_le (θ : UnitAddCircle) (h : GInf D.E s) : ‖W θ h‖ ≤ 2 * ‖F z‖ := by
    simpa [W, Circle.norm_coe] using hz.norm_le (z * (rot θ * h, 1))
  have hK_le (h : GInf D.E s) : ‖K 0 h‖ ≤ (C + δ) * maxOpNorm h ^ (6 * nStar D) := by
    grw [norm_le_insert' _ (K₀ h), hK_close, hK₀_le, add_mul,
      ← le_mul_of_one_le_right ((norm_nonneg _).trans (hK₀_le h))
        (one_le_pow₀ (one_le_maxOpNorm h))]
  have hK_int : Integrable (K 0 * holMinorsPi s u') :=
    (integrable_mul_holMinorsPi h_rank ho hu_dom hu'_dom hu_gap hu'_gap hu_le
      (hK_hol 0).continuous hK_le).1
  have hprod_int : Integrable
      (Function.uncurry fun θ h ↦ (K 0 * holMinorsPi s u') h * W θ h) (volume.prod volume) :=
    (hK_int.comp_snd volume).mul_bdd (g := W.uncurry) (by fun_prop)
      (.of_forall fun x ↦ hW_le x.1 x.2)
  have hslice (θ : UnitAddCircle) (hθ : Integrable fun h ↦ (K 0 * holMinorsPi s u') h * W θ h) :
      ‖∫ h, (K 0 * holMinorsPi s u') h * W θ h‖ ≤ 2 * δ * (2 * ‖F z‖) * D.b ^ nStar D * I :=
    norm_integral_mul_holMinorsPi_mul_le h_rank ho hu_dom hu'_dom hu_gap hu'_gap hu_le
      (by fun_prop) (hK_hol 0).continuous (hK_hol θ).continuous (hW_le θ) (hK_close 0) (hK_close θ)
      (hW_orth θ) hθ
  -- `K 0 * m_u'` is holomorphic of weight `u`, and its value at `1` is `K 0 1`.
  have hhol : IsHolOfWeight s o u (K 0 * holMinorsPi s u') := by
    simpa using (hK_hol 0).mul ho.1 (isHolOfWeight_holMinorsPi ho hu'_dom)
  have h_le : I * ‖K 0 1‖ * ‖F z‖ ≤ 2 * δ * (2 * ‖F z‖) * D.b ^ nStar D * I := by
    simpa using
      integral_mul_norm_apply_one_mul_le ho hu_dom hhol hz.ne_zero hW_mean hprod_int hslice
  have hK_one : ‖K 0 1‖ ≤ 4 * δ * D.b ^ nStar D :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hI_pos (norm_pos_iff.2 hz.ne_zero))
  have hK_diff : ‖K 0 1 - K₀ 1‖ ≤ δ := by simpa [maxOpNorm] using hK_close 0 1
  linarith [norm_le_insert (K 0 1) (K₀ 1)]

end New.Data

end Isolation

end GrhPort4

-- New.OneLift.ComparisonOperator.ProductsSpan
section GrhPort5

/-!
# Products span

For admissible data D (`New.Data`) and 1 ≤ j ≤ m, let 𝖥_i = `New.Data.choiceFn j i` be the functions
on the unitary group of W_j = `New.Data.spaceW j`, one for each choice i, and let θ° be the theta
kernel of (W_j, V°). A good form (`New.Data.goodForms`) is a form of principal level at the chosen
places in the image of the idempotent `New.Data.e₀`. We show that a good form y on W_j with
∫ y(g) 𝖥_i(g) θ°(g, ·) dg = 0 for all i is zero.

We write λ₁(g) for the first minimum `New.Space.firstMinimum` of the lattice at g, cut off at 1, |h|
for the largest operator norm `New.Rows.maxOpNorm` of a real point h, and m_u for the basic
holomorphic function `New.holMinorsPi` of a weight u, a quotient of products of minors. A peak
(`New.Rows.IsPeak`) of a bounded function is a point where its modulus exceeds half of the supremum.
Suppose y ≠ 0. The peaks of y are not deep in a cusp, and the proof has four steps.

1. The integral 𝖥^g of the carrier times a kernel on (S, W̃) times m_u₁ over the real group of S is
   a combination of the 𝖥_i (`New.Data.exists_sum_choiceFn_eq_integral`).
2. For every combination 𝖥 of the 𝖥_i, the integral of y 𝖥 m_u° over the real group at any point is
   zero (`New.Data.integral_mul_sum_choiceFn_eq_zero`).
3. At every peak g, 𝖥^g(g h) is close to 𝖥⁰(h), for one bounded function 𝖥⁰ with 𝖥⁰(1) ≠ 0
   (`New.Data.exists_choiceFn_approx`).
4. The mean over a circle of peaks makes 𝖥⁰(1) too small
   (`New.Data.norm_apply_one_le_of_forall_isPeak`).

Steps 1 and 3 do not involve y and come first in this file.

## Main definitions and results

* `New.Data.exists_datum_norm_modKernel_sub_polyMatrixCoeff_le` (sparse sums): for V, V' of ranks at
  most t and Q homogeneous of degree at most b^(3/2), if λ₁(g) λ₁(g') ≥ b^(−13), then for some datum
  Ψ the theta kernel `New.modKernel` at (g h, g' h') is close to the coefficient c_Q(h, h').
* `New.Data.exists_isPeak_carrierForm`: the carrier `New.Rows.carrierForm` has a peak g₁, and
  λ₁(g₁) ≥ (5 b √b)^(−1/2).
* `New.Data.exists_choiceFn_approx`: there is a bounded F₀ with F₀(1) ≠ 0 such that, when λ₁(g) ≥ (5
  b²⁴)^(−1/2), some combination F of the 𝖥_i satisfies |F(g h) − F₀(h)| ≤ 2 b^(−19 n_*) |F₀(1)|
  |h|^(6 n_*).
* `New.Data.thetaKernelPairing`: the pairing of a form on V°, given by its values at the classes,
  with the kernel θ°.
* `New.Data.eq_zero_of_integral_choiceFn_thetaKernelPairing`: products span.

Notions from other files:
* `New.Data.b`: The large scale b of the data, the weight at the b-places, as a real number.
* `New.Data.nStar`: The number n_* = 2ft³, where f is the number of infinite places of E and t = 5r.
* `New.Data.SecondFactorIndex`: The index set of V°: the r indices of W_j and t − 9m − 1 − r further
  ones.
* `New.Data.CarrierIndex`: The index set of the space S of signature (2m, m).
* `New.Data.conjHolomorphicWeight`, `New.Data.kernelWeight`: The weights u of the conjugate of y and
  u° of θ° on W_j. The 𝖥_i have the weight u − u°.

## Relation to the literature

For a finite family of choices with small integral data, a good form on U(W_j) orthogonal to all
products of the twist-free theta forms with theta kernels of the complementary block is zero. This
makes the map Θ° on good forms injective. It is a basis problem, the spanning of a space of forms by
theta series (Eichler, The basis problem for modular forms and the traces of the Hecke operators,
1973; Waldspurger, Engendrement par des séries thêta de certains espaces de formes modulaires,
1978/79; Böcherer, Siegel modular forms and theta series, 1989). It is known that stable-range theta
kernels reach all forms, that maxima of forms avoid the cusps, and that products span for GL(2).
Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients,
1992; Poor–Yuen, Linear dependence among Siegel modular forms, 2000; Khuri-Makdisi, Moduli
interpretation of Eisenstein series, 2012.
-/

namespace New.Data

/-!
## Approximation by combinations of the 𝖥_i away from the cusps

Here S is the space of signature (2m, m), W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3m−j) is `New.Data.paddedSpace`,
W♭ = E^(6m+1), and P = `New.Data.paddedMinorProd j` is the fixed polynomial on (S, W̃).
-/

section NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-- Let `1 ≤ j ≤ m`, let `W_j` be the diagonal hermitian space of rank `r` with signs `D.signsW j`,
and pad it with `j` signs `-1` and `3 m - j` signs `1` to the space `W̃` with signs `padSigns j`.
The polynomial `paddedMinorProd j` is a product of minors whose rows are indices of `W̃`: one minor
has the `m` rows `negIndex j a`, and for each column height `h` one has the `2 m` rows
`posRowIndex j h a`, which start at the basis vector of number `h` of `W_j`. Each of these families
of rows is injective; the rows `negIndex j a` have sign `-1` and the rows `posRowIndex j h a` have
sign `1`. -/
theorem negIndex_posRowIndex_injective_and_padSigns :
    ((negIndex j).Injective ∧ ∀ h : ℕ, (posRowIndex j h).Injective) ∧
    (∀ a : Fin D.m, padSigns j (negIndex j a) = -1) ∧
    ∀ (h : ℕ) (a : Fin (2 * D.m)), padSigns j (posRowIndex j h a) = 1 := by
  -- Each value of these maps is either the index `D.rowIndexOfNumber i` of number `i` in `W_j` or
  -- a padding index, so the claims become inequalities between natural numbers.
  unfold Function.Injective negIndex posRowIndex
  refine ⟨⟨fun a b ↦ ?_, fun h a b ↦ ?_⟩, fun a ↦ ?_, fun h a ↦ ?_⟩
  all_goals split_ifs
  all_goals simp [signsW, rowIndexOfNumber] <;> grind

/-- Sparse sums. The data `D` give the CM field `E` with its `f` infinite places `D.Φ`, a large real
scale `b = D.b`, the numbers `t = D.t` and `n_* = nStar D = 2 f t ^ 3`, and the modulus
`untwistedModulus 2 = ϖ²`. Let `V`, `V'` be hermitian spaces of ranks at most `t`, let the
characters `χ`, `χ'` of `U(1)` have weights `γ`, `e` at the infinite places and residue characters
`ψ`, `ψ'`, and let the polynomial `Q` be homogeneous of degree `d ≤ b ^ (3 / 2)`. Write `λ₁(g)` for
the first minimum, cut off at `1`, of the lattice of `V` moved by the adelic point `g`, `|h|` for
the operator norm `maxOpNorm h`, and `c_Q = polyMatrixCoeff s s' γ e Q` for the matrix coefficient
of the real Weil representation at the Fock vector of `Q`. If `λ₁(g) λ₁(g') ≥ b ^ (-13)`, then for
some function `Ψ` on matrices modulo `ϖ²` the theta kernel `modKernel` with data `Ψ`, `Q` at
`(g h, g' h')` differs from `c_Q(h, h')` by at most
`b ^ (-20 n_*) (|h| |h'|) ^ (6 n_*) |c_Q(1, 1)|`, for all real points `h`, `h'`. -/
theorem exists_datum_norm_modKernel_sub_polyMatrixCoeff_le {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space D.E n s) (V' : Space D.E n' s') (h_rank : card n ≤ D.t) (h_rank' : card n' ≤ D.t)
    {χ χ' : AutChar D.E} {γ e : D.Φ → ℤ} {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (D.Φ × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : D.Φ × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    (hd : d ≤ D.b * √D.b) {g : New.G D.E s} {g' : New.G D.E s'}
    (h_min : (D.b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    ∃ Ψ : Matrix n' n (D.untwistedModulus 2).ResidueRing → ℂ, ∀ (h : GInf D.E s) (h' : GInf D.E s'),
      ‖modKernel V V' χ χ' (D.untwistedModulus 2) Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * nStar D) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by
  -- The scale `c = q₁ / piM ^ 2` clears the denominators of `α` times the ideal of the modulus.
  let c : D.E := D.q₁ / algebraMap (𝓞 D.E) D.E (D.piM ^ 2)
  have piM_sq_ne_zero : algebraMap (𝓞 D.E) D.E (D.piM ^ 2) ≠ 0 := by simp
  have h_int : ∀ z : Ô D.E, (D.untwistedModulus 2).reduction z = 0 →
      algebraMap D.E (𝔸f D.E) c * (α.val * z.val) ∈ Ô D.E := by
    intro z hz
    rw [Modulus.reduction_eq_zero_iff, ideal_untwistedModulus_eq_span, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton] at hz
    obtain ⟨y, rfl⟩ := hz
    have h_cancel : algebraMap D.E (𝔸f D.E) c *
        (algebraMap (𝓞 D.E) (Ô D.E) (D.piM ^ 2) : Ô D.E) = D.q₁ := by
      change _ * algebraMap D.E (𝔸f D.E) (algebraMap (𝓞 D.E) D.E (D.piM ^ 2)) = _
      rw [← map_mul, div_mul_cancel₀ _ piM_sq_ne_zero, map_natCast]
    rw [MulMemClass.coe_mul, mul_left_comm α.val, ← mul_assoc, h_cancel, ← mul_assoc]
    exact mul_mem P.q₁_mul_alpha_mem y.prop
  -- The points of the sparse lattice are `b ^ 6`-separated: the first minimum of the lattice of
  -- homomorphisms is at least `λ₁(g) λ₁(g')` over a constant, and `|Φ w c| = q₁ / M` is small.
  have h_sep (w : D.Φ) : D.b ^ 6 * ‖Φ w c‖ ≤
      √(2 * .pi * (Φ w WeilData.j).im) * ((V.move g).hom (V'.move g')).firstMinimum := by
    have h_norm : ‖Φ w c‖ = (D.q₁ : ℝ) / D.M := by
      simpa [c, sq, -Nat.cast_mul] using
        congrArg (fun x : 𝓞 D.E ↦ (D.q₁ : ℝ) / ‖Φ w (x : D.E)‖) D.piM_mul_star
    have h_cond : D.cyclotomicConductor ≠ 0 := NeZero.ne _
    have ht_pos : 0 < D.t := D.t_odd.pos
    have h_hom : (D.b ^ 13)⁻¹ / (6 * D.cyclotomicConductor * (D.f * D.t : ℝ) ^ 2 * D.t * D.t) ≤
        ((V.move g).hom (V'.move g')).firstMinimum := by
      grw [← firstMinimum_mul_le_hom _ P.conductor_mem_differentIdeal, Space.shortBasisConst,
        ← h_min, h_rank, h_rank', h_rank]
      simp [Data.f]
    grw [← h_hom, h_norm, P.phi_weilData_j]
    simpa using D.le_of_hasLogBound
  have h_dim : card (D.Φ × n' × n) < 2 * nStar D := by
    grw [card_prod, card_prod, h_rank, h_rank']
    exact D.nat_lt_of_hasLogBound
  -- The bound for the other terms of the lattice sum, to be raised to the power `2 n_*`.
  have h_ratio : 100 * (d + 2 * (2 * nStar D : ℕ)) / (D.b ^ 6) ^ 2 ≤ (D.b ^ 10)⁻¹ := by
    grw [hd]
    exact D.le_of_hasLogBound
  obtain ⟨Ψ, hΨ⟩ := exists_norm_modKernel_sub_fockInner_le (g := g) V' hχ hχ'
    (div_ne_zero (NeZero.ne (D.q₁ : D.E)) piM_sq_ne_zero) h_int g' (D.b ^ 6) (2 * nStar D)
    (by positivity) h_sep h_dim Q rfl d hQ
  refine ⟨Ψ, fun h h' ↦ (hΨ h h').trans ?_⟩
  grw [h_ratio]
  simp only [polyMatrixCoeff, Prod.mk_one_one, map_one, one_apply_eq_self]
  exact le_of_eq (by ring)

/-- Give a variable of `paddedMinorProd j` the sign `padSigns j` of its row times the sign `1 ⊕ᵥ -1`
of its column in `D.CarrierIndex`. Each of its variables has row and column of the same sign, so
`paddedMinorProd j` is a polynomial in the variables of sign `1`. -/
lemma paddedMinorProd_mem_supported :
    paddedMinorProd j ∈ supported ℂ
      {p | realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j)) p = 1} := by
  simp (maxDischargeDepth := 9) [paddedMinorProd, variableMinor, det_apply', prod_mem, mul_mem,
    pow_mem,
    sum_mem, negIndex_posRowIndex_injective_and_padSigns j, pairSign]

/-- Extending a point of the group of `W_j` by the identity on the padding does not increase its
norm. -/
lemma maxOpNorm_sum_one_le (y : GInf D.E (D.signsW j)) :
    maxOpNorm (G.sum ((y, 1), (1 : New.G D.E (-1 ⊕ᵥ 1 : PadIndex j → ℤˣ)))).1 ≤ maxOpNorm y := by
  simp [G.sum, U.sum, pi_norm_le_iff_of_nonempty, one_le_maxOpNorm,
    norm_le_pi_norm (fun w ↦ (y w).1.1)]

/-- Let `S` be the space of signature `(2 m, m)`, with index set `D.CarrierIndex` and signs
`1 ⊕ᵥ -1`, and let `W̃` be the space `W_j` (`1 ≤ j ≤ m`) padded to the signs `padSigns j`. Let
`P = paddedMinorProd j` be the fixed product of minors in the variables of `(S, W̃)`. For characters
of any weights `γ`, `e`, the matrix coefficient `polyMatrixCoeff` of the real Weil representation at
the Fock vector of `P` does not vanish at the identity, and it is bounded on the product of the real
unitary groups of `S` and `W̃`. -/
lemma polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded (γ e : D.Φ → ℤ) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) 1 1 ≠ 0 ∧
    ∃ B : ℝ, ∀ (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) (h' : GInf D.E (padSigns j)),
      ‖polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) h h'‖ ≤ B := by
  -- The Fock representation is unitary: `l` carries `fockInner` to an inner product and the action
  -- to isometries.
  let ε := realSigns D.E (homSigns (n := D.CarrierIndex) (1 ⊕ᵥ -1) (padSigns j))
  let v := polyVector ε (paddedMinorProd j)
  obtain ⟨_, _, _, l, h_inner, h_unitary⟩ :=
    (isUnitaryRep_detTwist (ε := ε) (f := .id _) (γ := 0) (one_mul _).ge).exists_innerProductSpace
  refine ⟨?_, ‖l v‖ * ‖l v‖, fun h h' ↦ ?_⟩
  · -- Each minor in `paddedMinorProd` has distinct rows and distinct columns.
    simp [polyMatrixCoeff, ε, ← h_inner, paddedMinorProd, prod_eq_zero_iff,
      negIndex_posRowIndex_injective_and_padSigns j,
      inl_injective, inr_injective, mk_one_one]
  · -- Up to factors of modulus one this is an inner product; apply Cauchy–Schwarz.
    have h_phase : ‖polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ e (paddedMinorProd j) h h'‖ =
        ‖inner ℂ (l v) (l (realWeil (pairHomInf (h, h')) v))‖ := by
      simp [polyMatrixCoeff, realPairWeil, v, ε, ← h_inner]
    have h_iso : ‖l (realWeil (pairHomInf (h, h')) v)‖ = ‖l v‖ := by
      simpa [ε] using h_unitary (pairHomInf (h, h')) v
    grw [h_phase, norm_inner_le_norm, h_iso]

/-- The product of minors `paddedMinorProd j` is homogeneous of degree at most `b ^ (3 / 2)`, where
`b = D.b` is the large scale of the data. Its variables are indexed by an infinite place, a basis
vector of `W_j` (`D.RowIndex`) or of its padding (`PadIndex j`), and a basis vector of the space of
signature `(2 m, m)` (`D.CarrierIndex`). -/
lemma exists_eval_smul_paddedMinorProd : ∃ d : ℕ, d ≤ D.b * √D.b ∧
    ∀ (r : ℝ) (y : D.Φ × (D.RowIndex ⊕ PadIndex j) × D.CarrierIndex → ℂ),
      (paddedMinorProd j).eval (r • y) = r ^ d * (paddedMinorProd j).eval y := by
  let deg (w : D.Φ) : ℕ := ∑ h : Fin (D.posRank j),
    2 * D.m * (untwistedDescentPair j).colsPlus w h +
    D.m * (card (DetIndex j w) + card (FirstFactorIndex j) + D.m)
  have h_deg (w : D.Φ) : (deg w : ℝ) ≤ 2 * D.m * (5 * D.b) := by
    have h_cols : ∑ h : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w h ≤
        card (DetIndex j w) := by simp
    grw [← two_mul_card_detIndex_add_le j w]
    norm_cast
    simp only [deg, ← mul_sum]
    grw [h_cols]
    lia
  refine ⟨∑ w, deg w, ?_, fun r y ↦ ?_⟩
  · grw [Nat.cast_sum, sum_le_card_nsmul _ _ _ fun w _ ↦ h_deg w]
    simpa using D.le_of_hasLogBound
  · have h_minor {p : Type} [Fintype p] [DecidableEq p] (τ : D.Φ)
        (row : p → D.RowIndex ⊕ PadIndex j) (col : p → D.CarrierIndex) :
        (variableMinor τ row col).eval (r • y) =
          r ^ card p * (variableMinor τ row col).eval y := by
      simp [variableMinor, det_apply', mul_sum, prod_mul_distrib, mul_left_comm]
    simp only [paddedMinorProd, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun w _ ↦ ?_
    simp only [deg, map_mul, map_pow, map_prod, h_minor, Fintype.card_fin, mul_pow,
      prod_mul_distrib, pow_add, ← pow_mul, prod_pow_eq_pow_sum]
    ring

variable (D) in
/-- The weight `u₁ = (-Δ'; 6 m + 1)` of the kernels on `(S, W♭)`, the same at every place. Here
`Δ' = reducedHalfGap` is `Δ / 2 - (t + 1) / 2`, where the gap `Δ = 2 r ^ 8` is the difference of the
weights of consecutive lifts, and `6 m + 1` is the rank of `W♭`. Here and below `(a; b)` has the
entry `a` at the signs `+1` and `b` at the signs `-1` of `S`. -/
def flatKernelWeight (_ : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ -D.reducedHalfGap) ⊕ᵥ fun _ ↦ 6 * D.m + 1

/-- The weight `(Δ'; μ₁⁺ + r + 2 m)` of the holomorphic factor in the coefficient of
`paddedMinorProd`. Here `Δ' = reducedHalfGap` is `Δ / 2 - (t + 1) / 2` for the gap `Δ`, and
`μ₁⁺ = #(DetIndex j w)` is the number of columns of the diagram `μ⁺` at the place `w`: the sum of
the column counts `colsPlus` of `untwistedDescentPair j`, plus `Δ'`. The weight is `u₂ + μ₁⁺`, where
`u₂ = (Δ' - μ₁⁺; r + 2 m)` is the weight for the standard character `υ ^ m`. The shift by `μ₁⁺` in
every entry arises because the character `carrierChar j` of the kernel has weight `m - μ₁⁺` instead
of `m`. -/
noncomputable def holomorphicWeight (w : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ D.reducedHalfGap) ⊕ᵥ fun _ ↦ card (DetIndex j w) + D.r + 2 * D.m

/-- The weight `u₃ = (0; μ₁⁺ + n'' + 2 m)` of the antiholomorphic factor in the coefficient of
`paddedMinorProd`. Here `μ₁⁺ = #(DetIndex j w)` is the number of columns of the diagram `μ⁺` at the
place `w` (the sum of the column counts `colsPlus` of `untwistedDescentPair j`, plus
`reducedHalfGap`), and `n'' = #(FirstFactorIndex j) = r + 9 m + 1` is the rank of `W̃ ⊕ W♭`. -/
noncomputable def antiholomorphicWeight (w : D.Φ) : D.CarrierIndex → ℤ :=
  (fun _ ↦ 0) ⊕ᵥ fun _ ↦ card (DetIndex j w) + card (FirstFactorIndex j) + 2 * D.m

/-- Let `S` be the space of signature `(2 m, m)`, with signs `1 ⊕ᵥ -1`, and let `W̃` be the padded
space of rank `r + 3 m` with signs `padSigns j`. Let `c_P` be the matrix coefficient
`polyMatrixCoeff` of the Fock vector of the product of minors `P = paddedMinorProd j` on `(S, W̃)`;
the weight `γ` of the first character is arbitrary, and that of the second is `m - μ₁⁺`, where
`μ₁⁺ = #(DetIndex j w)` is the number of columns of the partition `μ⁺` of the `j`-th lift at the
place `w`. Then for every real point `h` of the group of `S`,
`c_P(h, 1) = c_P(1, 1) m₂(h) conj(m₃(h))`. Here `m₂`, `m₃` are the quotients of minors `holMinorsPi`
of the weights `holomorphicWeight j = (Δ'; μ₁⁺ + r + 2 m)` and
`antiholomorphicWeight j = (0; μ₁⁺ + r + 11 m + 1)`, with `Δ' = D.reducedHalfGap` and with the
entries at the signs `+1`, `-1` before and after the semicolon. -/
lemma polyMatrixCoeff_paddedMinorProd (γ : D.Φ → ℤ) (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      h 1 =
    polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
      (paddedMinorProd j)
      1 1 * holMinorsPi (1 ⊕ᵥ -1) (holomorphicWeight j) h *
        starRingEnd ℂ (holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h) := by
  obtain ⟨-, h_neg_rows, h_pos_rows⟩ := negIndex_posRowIndex_injective_and_padSigns j
  have h_neg : Exchange.negCount (padSigns j) = D.m := by simp [negCount_signsW, j.2.2]
  let ν (w : D.Φ) : ℕ := ∑ k : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w k
  let κ (w : D.Φ) : ℕ := card (DetIndex j w) + card (FirstFactorIndex j) + D.m
  -- Each minor in `paddedMinorProd` uses all columns of one sign, so a substitution multiplies it
  -- by a principal minor.
  have h_scale (u : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
      linSubst (complexLinearPart (pairHomInf (s' := padSigns j) (u⁻¹, 1))) (paddedMinorProd j) =
        (∏ w, principalMinor (u w).1.1 (fun k ↦ (1 ⊕ᵥ -1 : _ → ℤˣ) k = 1) ^ ν w *
          principalMinor (u w).1.1 (fun k ↦ (1 ⊕ᵥ -1 : _ → ℤˣ) k = -1) ^ κ w) • paddedMinorProd
            j := by
    simp [ν, κ, paddedMinorProd, prod_pow_eq_pow_sum, -card_sum,
      linSubst_variableMinor (h_pos_rows _) inl_injective,
      linSubst_variableMinor h_neg_rows inr_injective, smul_pow, prod_smul, smul_smul]
  -- Entry by entry, `holomorphicWeight j` is the weight `(-ν; rank W̃ - m) + μ₁⁺` and
  -- `antiholomorphicWeight j` is the weight `(0; κ + m)`.
  have holomorphicWeight_eq : holomorphicWeight j = fun (w : D.Φ) (i : D.CarrierIndex) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (-ν w + (D.m - (D.m - card (DetIndex j w))) : ℤ)
      else (card (D.RowIndex ⊕ PadIndex j) - D.m : ℕ) + (D.m - (D.m - card (DetIndex j w))) := by
    ext w (_ | _)
    · simp [ν, holomorphicWeight]
    · simp [holomorphicWeight, ↓card_rowIndex]
      grind
  have antiholomorphicWeight_eq : antiholomorphicWeight j = fun (w : D.Φ) (i : D.CarrierIndex) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (0 : ℤ) else κ w + D.m := by
    ext w (_ | _)
    · simp [antiholomorphicWeight]
    · simp [κ, antiholomorphicWeight]
      ring
  rw [holomorphicWeight_eq, antiholomorphicWeight_eq,
    polyMatrixCoeff_eq_holMinorsPi_mul_conj (1 ⊕ᵥ -1) (padSigns j) (paddedMinorProd j)
      (paddedMinorProd_mem_supported j) γ _ h_scale h, h_neg]

/-- Let `S` be the space of signature `(2 m, m)`, with index set `D.CarrierIndex` and signs
`1 ⊕ᵥ -1`. The weights `u₁ = flatKernelWeight D` and `u₃ = antiholomorphicWeight j` are integer
vectors on the indices of `S`, one for each infinite place. For every order `o` on the indices they
are `K`-dominant and have gap `300 n_*`, and `u₃` has entries of modulus at most `5 b`. Here
`b = D.b` is the large scale of the data and `n_* = nStar D = 2 f t ^ 3`, with `f` the number of
infinite places and `t = 5 r`. -/
lemma flatKernelWeight_antiholomorphicWeight_bounds (o : D.CarrierIndex → ℤ) :
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (flatKernelWeight D w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (flatKernelWeight D w) (300 * nStar D)) ∧
    (∀ w : D.Φ, IsKDominant (1 ⊕ᵥ -1) o (antiholomorphicWeight j w)) ∧
    (∀ w : D.Φ, HasHolGap (1 ⊕ᵥ -1) (antiholomorphicWeight j w) (300 * nStar D)) ∧
    ∀ (w : D.Φ) (i : D.CarrierIndex), |(antiholomorphicWeight j w i : ℝ)| ≤ 5 * D.b := by
  have h_gap : 300 * nStar D + D.t ≤ D.halfGap := D.mul_nStar_add_t_le_halfGap
  refine ⟨by simp [flatKernelWeight, IsKDominant], ?_,
    by simp [antiholomorphicWeight, IsKDominant], ?_, fun w i ↦ ?_⟩
  · simp [flatKernelWeight, reducedHalfGap, HasHolGap]
    lia
  · simp [antiholomorphicWeight, -Nat.cast_sum, HasHolGap]
    grind [reducedHalfGap]
  · have h_le : D.m ≤ card (FirstFactorIndex j) := by grind [card_firstFactorIndex j]
    grw [← two_mul_card_detIndex_add_le j w]
    norm_cast
    cases i <;> simp [antiholomorphicWeight, -card_sum] <;> grind

/-- The character `carrierChar j` of the kernels on `(S, W̃)` and `(S, W̃ ⊕ W♭)` has weight
`m - μ₁⁺`, with `μ₁⁺ = #(DetIndex j w)` at the place `w`, and trivial tame part. -/
lemma carrierChar_hasWeight_sub_card :
    (carrierChar j).HasWeight (fun w : D.Φ ↦ D.m - card (DetIndex j w)) 1 := by
  have h_weight (w : D.Φ) :
      (D.m : ℤ) - card (DetIndex j w) = (D.m + firstFactorCharExp j : ℕ) - D.liftWeight j w := by
    grind [card_detIndex_add_firstFactorCharExp j w]
  simpa only [h_weight] using carrierChar_hasWeight j

variable (D) in
/-- Let `S = signedSpace D.E (1 ⊕ᵥ -1)` be the space of signature `(2 m, m)`, and let
`φ° = carrierForm D.E D.m` be the carrier, the theta lift of the constant function `1` from the
negative definite space of rank `m` to `S`. Assume that `φ°` is automorphic of every level and
rapidly decreasing (`rapidOfLevel`), and holomorphic in the real variable of weight `(0; 3 m)` for
an order `o` with the signs `+1` first. Then `φ°` has a peak `g₁`, and the first minimum of the
lattice of `S` at `g₁`, cut off at `1`, is at least `(5 b √b) ^ (-1 / 2)`, where `b = D.b` is the
large scale of the data. -/
lemma exists_isPeak_carrierForm {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_hol : IsAdelicHol o (fun _ : D.Φ ↦ 0 ⊕ᵥ 3 * D.m) (carrierForm D.E D.m)) :
    ∃ g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), IsPeak (carrierForm D.E D.m) g₁ ∧
      (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := by
  obtain ⟨g₁, hg₁⟩ := exists_isPeak_of_mem_rapidOfLevel (h_level 1) carrierForm_ne_zero
  have h_gap (w : D.Φ) : HasHolGap (1 ⊕ᵥ -1) (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ) 1 := by
    simp [HasHolGap]
    grind
  have h_wt (w : D.Φ) :
      ∀ i : D.CarrierIndex, |((0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ) i : ℝ)| ≤ 5 * D.b := by
    simpa [Real.exp_nonneg] using D.le_of_hasLogBound
  obtain ⟨⟨h_autom, -⟩, -⟩ := h_level 1
  refine ⟨g₁, hg₁, hg₁.le_firstMinimum _ _ ho h_gap h_wt D.le_of_hasLogBound D.le_of_hasLogBound
    P.star_sqrtNegDInE ?_ h_autom.rat_mul (apply_mul_of_mem_rapidOfLevel (h_level _)) h_hol⟩
  -- The level used is `√(-d)`, with `d = P.d` and `K = ℚ(√(-d))`; its norm `√d` is at most `√b`.
  simpa [P.d_prime.pos] using D.le_of_hasLogBound

/-- The space `W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3 m - j)`. -/
noncomputable abbrev paddedSpace : Space D.E (D.RowIndex ⊕ PadIndex j) (padSigns j) :=
  (D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))

/-- For `g` in the group of `W_j = D.spaceW j`, the first minimum (cut off at `1`) of `W_j` moved by
`g` is at most that of the padded space `W̃ = paddedSpace j` moved by `G.sum (g, 1)`. So extending
`g` by `1` to `W̃` does not lower the first minimum. -/
lemma firstMinimum_le_paddedSpace (g : New.G D.E (D.signsW j)) :
    ((D.spaceW j).move g).firstMinimum ≤ ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by
  have h_pad : 1 ≤ (((stdSpace D.E (Fin j)).neg.sum
      (stdSpace D.E (Fin (2 * D.m + (D.m - j))))).move 1).firstMinimum := by
    rw [← G.sum.map_one]
    -- Both summands are definite, so both have first minimum at least `1`.
    exact (le_inf (Space.one_le_firstMinimum fun _ _ ↦ rfl)
      (Space.one_le_firstMinimum fun _ _ ↦ rfl)).trans inf_le_firstMinimum_sum
  grw [← inf_le_firstMinimum_sum, ← h_pad, inf_of_le_left Space.firstMinimum_le_one]

/-- Step 1 of the proof that products span. Let `1 ≤ j ≤ m`, let `W_j` be the diagonal space with
signs `D.signsW j`, let `W̃ = paddedSpace j` be its sum with a definite space of each sign, and let
`S = signedSpace D.E (1 ⊕ᵥ -1)` be the space of signature `(2 m, m)`. Assume that the order `o` puts
the signs `+1` of `S` first, that the carrier `φ° = carrierForm D.E D.m` is automorphic of every
level and rapidly decreasing (`rapidOfLevel`), and that the quotient of minors
`m_u₁ = holMinorsPi _ u₁` is integrable on the real group of `S`, where `u₁ = flatKernelWeight D` is
the weight of the kernels on `S` and `W♭ = E^(6 m + 1)`. Let `g₁` be a point of the group of `S`,
let `Ψ` be a function on matrices modulo `ϖ²` (`untwistedModulus 2`, with `ϖ` the product of the
chosen places above the level primes), and let `θ[Ψ, P]` be the theta kernel `modKernel` of
`(S, W̃)` with datum `Ψ`, polynomial the product of minors `P = paddedMinorProd j`, and characters
`υ ^ m` and `carrierChar j` of `U(1)`, where `υ = upsilonU1` has weight `1`. Then, as a function of
the point `g` of the group of `W_j`, the integral of `φ°(g₁ h) θ[Ψ, P](g₁ h, (g, 1)) m_u₁(h)` over
the real points `h` is a linear combination of the functions `choiceFn j i`. These are the integrals
of `φ°` against theta kernels of `(S, W̃ ⊕ W♭)`, one for each choice `i` of an additive character
of the matrices modulo `ϖ²`, a class of `U(W♭)` at level `ϖ²` and rows of determinants. -/
lemma exists_sum_choiceFn_eq_integral {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)))
    (g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ))
    (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing → ℂ) :
    ∃ c : ChoiceIndex j → ℂ, ∀ g : New.G D.E (D.signsW j),
      ∑ i : ChoiceIndex j, c i * choiceFn j i g =
      ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), carrierForm D.E D.m (g₁ * (h, 1)) *
        modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
          (D.untwistedModulus 2) Ψ (paddedMinorProd j) (g₁ * (h, 1)) (G.sum (g, 1)) *
        holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h := by
  -- The reproducing formula on `(S, W♭)` turns the real integral into pairings with kernels `θ₂ r`.
  -- The product of `θ[Ψ, P]` with `θ₂ r` is a kernel on `W̃ ⊕ W♭`, and Fourier expansion of its
  -- datum writes it as a combination of the kernels that define `choiceFn`.
  let S : Space D.E D.CarrierIndex (1 ⊕ᵥ -1) := signedSpace D.E (1 ⊕ᵥ -1)
  let φ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) → ℂ := carrierForm D.E D.m
  let 𝔪 : Modulus D.E := D.untwistedModulus 2
  have h_card : 2 * card D.CarrierIndex < card D.FlatIndex := by
    simp only [card_sum, Fintype.card_fin]
    omega
  obtain ⟨e⟩ : Nonempty (D.CarrierIndex ↪ D.FlatIndex) :=
    Function.Embedding.nonempty_of_card_le (by omega)
  let δ : Matrix D.FlatIndex D.CarrierIndex 𝔪.ResidueRing → ℂ :=
    Pi.single (inclMatrix 𝔪.ResidueRing e) 1
  let Q (r : D.RowChoice) : MvPolynomial (D.Φ × D.FlatIndex × D.CarrierIndex) ℂ :=
    pairedDetProd (fun τ a b ↦ .X (τ, a, inl b)) fun w k ↦
      ((D.shortRows r).map (Φ w)).submatrix (r.rows w k) id
  -- The kernels on `(S, W̃)`, on `(S, W♭)` and on `(S, W̃ ⊕ W♭)`.
  let θ₁ (g : New.G D.E (D.signsW j)) (x : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) : ℂ :=
    modKernel S (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j) 𝔪 Ψ (paddedMinorProd j) x
      (G.sum (g, 1))
  let θ₂ (r : D.RowChoice) (x : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) : ℂ :=
    modKernelStdSpace S (upsilonU1 ^ D.m) 1 𝔪 δ (Q r) x r.classRep
  let θ (i : ChoiceIndex j) (g : New.G D.E (D.signsW j))
      (x : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) : ℂ :=
    modKernel S ((paddedSpace j).sum (stdSpace D.E D.FlatIndex)) (upsilonU1 ^ D.m) (carrierChar j)
      𝔪 (traceChar i.matrix)
      (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id (Q i.rowChoice)) x
      (G.sum (G.sum (g, 1), (1, i.rowChoice.classRep)))
  have h_choiceFn (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) :
      choiceFn j i g = ∫ x, φ x * θ i g x ∂S.quotMeasure := rfl
  -- Reproduction on `(S, W♭)`: the translates of the power of one minor lie in the span of the
  -- products of determinants formed with the short basis `shortRows` of each class.
  obtain ⟨c, h_repro⟩ : ∃ c : D.RowChoice → ℂ, ∀ ψ ∈ rapidOfLevel S (D.piM ^ 2),
      ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ),
        ψ (g₁ * (h, 1)) * holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h =
      ∑ r, c r * ∫ x, ψ x * θ₂ r x ∂S.quotMeasure := by
    have h_weight : flatKernelWeight D =
        fun _ ↦ (-D.reducedHalfGap ⊕ᵥ card D.FlatIndex : D.CarrierIndex → ℤ) := by
      ext w (_ | _) <;> simp [flatKernelWeight]
    rw [h_weight] at h_int ⊢
    obtain ⟨minor_ne, minor_hol⟩ := prod_variableMinor_mem_holomorphicData (E := D.E) ho
      (Function.Embedding.inl.trans e) D.reducedHalfGap fun _ ↦ D.m
    have h_unit (r : D.RowChoice) : IsUnit (D.shortRows r) := by simp [shortRows]
    exact reproducing_formula_modKernel ho D.ideal_untwistedModulus_eq_span
      nonempty_modulus_places S (hasWeight_upsilonU1_pow D.m) .one (by simp [IsKDominant]) h_int
      h_card e minor_ne minor_hol (fun p rows ↦ Q (p, rows))
      (fun p ↦ realPairWeil_mem_span_pairedDetProd _ (h_unit (p, 0)) _ _) g₁
  -- The product of `Ψ` with the datum `δ` is a combination of additive characters.
  obtain ⟨f, h_fourier⟩ : ∃ f : Matrix D.CarrierIndex (FirstFactorIndex j) 𝔪.ResidueRing → ℂ,
      ∑ Λ, f Λ • traceChar Λ = fun z ↦ Ψ z.toRows₁ * δ z.toRows₂ :=
    exists_sum_smul_addChar_trace_eq 𝔪.isPrimitive_primAddChar _
  -- The two kernels multiply to the kernel of the sum of the spaces, which is linear in its datum.
  have h_seesaw (r : D.RowChoice) (g : New.G D.E (D.signsW j))
      (x : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
      θ₁ g x * θ₂ r x = ∑ Λ, f Λ * θ (Λ, r) g x := by
    simp only [θ₁, θ₂, θ]
    rw [← modKernel_sum_right, ← h_fourier, mul_one]
    simp only [← modKernelBilin_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  -- The products of `φ` with the kernels are rapidly decreasing of level `ϖ²`.
  have θ₁_level (g : New.G D.E (D.signsW j)) : φ * θ₁ g ∈ rapidOfLevel S (D.piM ^ 2) :=
    mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span (hb := carrierChar_hasWeight j)
      (fun _ _ ↦ rfl) (h_level (D.piM ^ 2)) ..
  have θ_level (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) :
      φ * θ i g ∈ rapidOfLevel S (D.piM ^ 2) :=
    mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span (hb := carrierChar_hasWeight j)
      (fun _ _ ↦ rfl) (h_level (D.piM ^ 2)) ..
  have h_pairing (r : D.RowChoice) (g : New.G D.E (D.signsW j)) :
      ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure = ∑ Λ, f Λ * choiceFn j (Λ, r) g := by
    simp only [Pi.mul_apply, mul_assoc, h_seesaw, h_choiceFn]
    exact integral_mul_sum_const_mul fun Λ ↦ θ_level (Λ, r) g
  refine ⟨fun i ↦ c i.rowChoice * f i.matrix, fun g ↦ ?_⟩
  calc ∑ i : ChoiceIndex j, c i.rowChoice * f i.matrix * choiceFn j i g
    _ = ∑ r, c r * ∑ Λ, f Λ * choiceFn j (Λ, r) g := by
      simp only [mul_sum, ← mul_assoc]
      exact sum_prod_type_right _
    _ = ∑ r, c r * ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure := by simp only [h_pairing]
    _ = ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ),
        (φ * θ₁ g) (g₁ * (h, 1)) * holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h :=
      (h_repro (φ * θ₁ g) (θ₁_level g)).symm

variable (D) in
/-- The identity `b ^ (-20 n_*) b ^ n_* = b ^ (-19 n_*)` for `n_* = nStar D`. -/
lemma inv_pow_twenty_mul_pow_nStar :
    (D.b ^ (20 * nStar D))⁻¹ * D.b ^ nStar D = (D.b ^ (19 * nStar D))⁻¹ := by
  field_simp
  ring

/-- Let `S = signedSpace D.E (1 ⊕ᵥ -1)`. Suppose the first minimum of `S` moved by `g₁` is at least
`(5 b √b) ^ (-1 / 2)`. Suppose that of `D.spaceW j` moved by `g` is at least
`(5 b ^ 24) ^ (-1 / 2)`. Then the first minimum of `S` moved by `g₁`, times that of `paddedSpace j`
moved by `G.sum (g, 1)`, is at least `b ^ (-13)`. Here `b = D.b` is the large scale of the data. -/
lemma inv_pow_le_firstMinimum_mul {g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)}
    {g : New.G D.E (D.signsW j)}
    (h_g₁ : (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum)
    (h_g : (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum) :
    (D.b ^ 13)⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum *
      ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by
  have h_pos : 0 < ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := Space.firstMinimum_pos
  grw [← firstMinimum_le_paddedSpace, ← h_g, ← h_g₁]
  exact D.le_of_hasLogBound

/-- Let `S` be the space with index set `D.CarrierIndex` of `3 m` elements, and let `W̃` be the
padded space `W_j ⊕ (E^j)⁻ ⊕ E^(3 m - j)`: `j` signs `-1`, then `3 m - j` signs `1`. Both have rank
at most `t = 5 r`. The index set of `W̃` is `D.RowIndex ⊕ PadIndex j`: the `r` indices of `W_j` and
the `3 m` indices of the padding. -/
lemma card_carrierIndex_le_and_card_sum_padIndex_le :
    card D.CarrierIndex ≤ D.t ∧ card (D.RowIndex ⊕ PadIndex j) ≤ D.t := by
  simp [↓card_rowIndex]
  grind

/-- Let `f` be holomorphic of weight `(0; 3 m)` on the real group of the space `S` of signature
`(2 m, m)`, for an order `o` with the signs `+1` first. Let `1 ≤ j ≤ m` and let `W̃` be the padded
space of rank `r + 3 m` with signs `padSigns j`. Let `c_P` be the matrix coefficient
`polyMatrixCoeff` of the Fock vector of the product of minors `P = paddedMinorProd j` on `(S, W̃)`;
the weight `γ` of the first character is arbitrary, and that of the second is `m - μ₁⁺`, with
`μ₁⁺ = #(DetIndex j w)` the number of columns of the partition `μ⁺` of the `j`-th lift at the place
`w`. Let `m₁`, `m₃` be the quotients of minors `holMinorsPi` of the weights
`u₁ = flatKernelWeight D`, that of the kernels on `S` and `E^(6 m + 1)`, and
`u₃ = antiholomorphicWeight j`, that of the antiholomorphic factor of `c_P(·, 1)`. If
`f c_P(·, 1) m₁` is integrable, its integral is `f(1) c_P(1, 1)` times the integral of
`|m₃| ^ 2`. -/
lemma integral_mul_polyMatrixCoeff_paddedMinorProd {o : D.CarrierIndex → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    {f : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) → ℂ}
    (hf : IsHolOfWeight (1 ⊕ᵥ -1) o (fun _ : D.Φ ↦ (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ)) f)
    (γ : D.Φ → ℤ)
    (h_int : MeasureTheory.Integrable fun h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ) ↦ f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h) :
    ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), f h *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) h 1 *
      holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h =
    (∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h‖ ^ 2 : ℝ) * (f 1 *
      polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w : D.Φ ↦ D.m - card (DetIndex j w))
        (paddedMinorProd j) 1 1) := by
  -- The holomorphic factor of `c_P(·, 1)` times `f m₁` is holomorphic of the weight of `m₃`.
  set m₁ := holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)
  let m₂ := holMinorsPi (1 ⊕ᵥ -1) (holomorphicWeight j)
  let m₃ := holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j)
  set cP := polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) γ (fun w ↦ D.m - card (DetIndex j w))
    (paddedMinorProd j)
  obtain ⟨h_dom₁, -, h_dom₃, -⟩ := flatKernelWeight_antiholomorphicWeight_bounds j o
  have h_dom₂ (w : D.Φ) : IsKDominant (1 ⊕ᵥ -1) o (holomorphicWeight j w) := by
    simp [holomorphicWeight, IsKDominant]
  have h_weight : antiholomorphicWeight j =
      (fun _ ↦ (0 ⊕ᵥ 3 * D.m : D.CarrierIndex → ℤ)) + flatKernelWeight D +
        holomorphicWeight j := by
    ext w (_ | _) <;> simp [antiholomorphicWeight, flatKernelWeight, holomorphicWeight, -card_sum]
    grind [card_firstFactorIndex j]
  have h_const : IsHolOfWeight (1 ⊕ᵥ -1) o (holomorphicWeight j) fun h ↦ cP 1 1 * m₂ h := by
    simpa using IsHolOfWeight.sum (T := {()}) (fun _ : Unit ↦ cP 1 1)
      fun _ ↦ isHolOfWeight_holMinorsPi ho h_dom₂
  have h_hol : IsHolOfWeight (1 ⊕ᵥ -1) o (antiholomorphicWeight j)
      fun h ↦ f h * m₁ h * (cP 1 1 * m₂ h) := by
    rw [h_weight]
    exact (hf.mul ho.1 (isHolOfWeight_holMinorsPi ho h_dom₁)).mul ho.1 h_const
  have h_integrand (h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)) :
      f h * cP h 1 * m₁ h = f h * m₁ h * (cP 1 1 * m₂ h) * starRingEnd ℂ (m₃ h) := by
    simp only [cP, polyMatrixCoeff_paddedMinorProd j γ h]
    ring
  simp only [h_integrand] at h_int ⊢
  simpa [m₁, m₂, m₃] using h_hol.integral_mul_conj_holMinorsPi ho h_dom₃ h_int

/-- There is a bounded function `F₀` on the real group of `W_j` with `F₀ 1 ≠ 0` such that, at every
adelic `g` off the cusps, in the sense that the lattice of `W_j` moved by `g` has first minimum at
least `(5 b ^ 24) ^ (-1 / 2)`, some combination `F` of the `choiceFn j i` has `|F (g h) - F₀ h| ≤ 2
b ^ (-19 n_*) |F₀ 1| |h| ^ (6 n_*)` for all real `h`. Here `|h| = maxOpNorm h`, `b = D.b` is the
large scale of the data, and `n_* = nStar D = 2 f t ^ 3`, with `f` the number of infinite places and
`t = 5 r`. -/
theorem exists_choiceFn_approx : ∃ (F₀ : GInf D.E (D.signsW j) → ℂ) (C : ℝ),
    F₀ 1 ≠ 0 ∧
    (∀ h : GInf D.E (D.signsW j), ‖F₀ h‖ ≤ C) ∧
    ∀ g : New.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum →
      ∃ c : ChoiceIndex j → ℂ, ∀ h : GInf D.E (D.signsW j),
        ‖∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1)) - F₀ h‖ ≤
          2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * nStar D) := by
  -- With a peak `g₁` of `φ°` put `F₀ h = ∫ φ°(g₁ h') c_P(h', h) m_u₁(h') dh'`. Its value at `1` is
  -- `c_P(1, 1) φ°(g₁) J` with `J = ∫ |m_u₃|²`. Away from the cusps a theta kernel is close to `c_P`
  -- (`exists_datum_norm_modKernel_sub_polyMatrixCoeff_le`), and the same integral with the kernel
  -- in place of `c_P` is a combination of the `choiceFn j i`. The bound `h_bound` for the integral
  -- of the difference has the same factors `|φ°(g₁)|` and `J`, so it is small against `|F₀ 1|`.
  let φ := carrierForm D.E D.m
  let S := signedSpace D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ)
  obtain ⟨φ_level, o, ho, φ_hol⟩ : (∀ N, φ ∈ rapidOfLevel S N) ∧
      ∃ o, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧ IsAdelicHol o (fun _ ↦ 0 ⊕ᵥ 3 * D.m) φ :=
    carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even (isTameFor_twistedChiMPow (c := 2) j 1)
  obtain ⟨g₁, g₁_peak, g₁_min⟩ :
      ∃ g₁, IsPeak φ g₁ ∧ (√(5 * D.b * √D.b))⁻¹ ≤ (S.move g₁).firstMinimum :=
    exists_isPeak_carrierForm D ho φ_level φ_hol
  let cP := polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns j) (fun _ ↦ D.m) (fun w ↦ D.m - card (DetIndex j w))
    (paddedMinorProd j)
  obtain ⟨cP_ne, B, cP_le⟩ : cP 1 1 ≠ 0 ∧ ∃ B : ℝ, ∀ h h', ‖cP h h'‖ ≤ B :=
    polyMatrixCoeff_paddedMinorProd_ne_zero_and_bounded j _ _
  let m₁ := holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)
  let J : ℝ := ∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) (antiholomorphicWeight j) h‖ ^ 2
  let ι (h : GInf D.E (D.signsW j)) : GInf D.E (padSigns j) := (G.sum ((h, 1), 1)).1
  let F₀ (h : GInf D.E (D.signsW j)) : ℂ := ∫ h', φ (g₁ * (h', 1)) * cP h' (ι h) * m₁ h'
  -- The weights `u₁`, `u₃` satisfy the hypotheses of `integrable_mul_holMinorsPi`.
  obtain ⟨h_rank, h_rank'⟩ := card_carrierIndex_le_and_card_sum_padIndex_le j
  obtain ⟨u₁_dom, u₁_gap, u₃_dom, u₃_gap, u₃_le⟩ :=
    flatKernelWeight_antiholomorphicWeight_bounds j o
  have J_pos : 0 < J := integral_norm_holMinorsPi_sq_pos h_rank ho u₃_dom u₃_gap
  have h_bound {A : GInf D.E (1 ⊕ᵥ -1) → ℂ} {c : ℝ} (hA : Continuous A)
      (hA_le : ∀ h', ‖A h'‖ ≤ c * maxOpNorm h' ^ (6 * nStar D)) :
      MeasureTheory.Integrable (fun h' ↦ φ (g₁ * (h', 1)) * A h' * m₁ h') ∧
      ‖∫ h', φ (g₁ * (h', 1)) * A h' * m₁ h'‖ ≤ 2 * ‖φ g₁‖ * c * D.b ^ nStar D * J := by
    have prod_le (h' : GInf D.E (1 ⊕ᵥ -1)) :
        ‖φ (g₁ * (h', 1)) * A h'‖ ≤ 2 * ‖φ g₁‖ * c * maxOpNorm h' ^ (6 * nStar D) := by
      grw [norm_mul, g₁_peak.norm_le, hA_le, ← mul_assoc]
    exact integrable_mul_holMinorsPi h_rank ho u₃_dom u₁_dom u₃_gap u₁_gap u₃_le
      ((φ_hol g₁).continuous.fun_mul hA) prod_le
  have F₀_bound (h : GInf D.E (padSigns j)) :
      MeasureTheory.Integrable (fun h' ↦ φ (g₁ * (h', 1)) * cP h' h * m₁ h') ∧
      ‖∫ h', φ (g₁ * (h', 1)) * cP h' h * m₁ h'‖ ≤ 2 * ‖φ g₁‖ * B * D.b ^ nStar D * J :=
    h_bound (by fun_prop [polyMatrixCoeff]) fun h' ↦ (cP_le h' h).trans
      (le_mul_of_one_le_right ((norm_nonneg _).trans (cP_le 1 1))
        (one_le_pow₀ (one_le_maxOpNorm h')))
  have F₀_one : F₀ 1 = J * (φ g₁ * cP 1 1) := by
    simpa [F₀, ι, J, cP, m₁, φ, mk_one_one] using
      integral_mul_polyMatrixCoeff_paddedMinorProd j ho (φ_hol g₁) (fun _ ↦ D.m) (F₀_bound 1).1
  refine ⟨F₀, 2 * ‖φ g₁‖ * B * D.b ^ nStar D * J,
    by simp [F₀_one, J_pos.ne', g₁_peak.ne_zero, cP_ne, φ], fun h ↦ (F₀_bound (ι h)).2,
    fun g hg ↦ ?_⟩
  -- Away from the cusps the kernel `θ Ψ` of some datum `Ψ` is close to `c_P`.
  let θ (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing →
    ℂ) :=
    modKernel S (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j) (D.untwistedModulus 2) Ψ
      (paddedMinorProd j)
  obtain ⟨d, hd, h_homog⟩ := exists_eval_smul_paddedMinorProd j
  obtain ⟨Ψ, θ_near⟩ : ∃ Ψ, ∀ h' h, ‖θ Ψ (g₁ * (h', 1)) (G.sum (g, 1) * (h, 1)) - cP h' h‖ ≤
      (D.b ^ (20 * nStar D))⁻¹ * (maxOpNorm h' * maxOpNorm h) ^ (6 * nStar D) * ‖cP 1 1‖ :=
    exists_datum_norm_modKernel_sub_polyMatrixCoeff_le S (paddedSpace j) h_rank h_rank'
      (hasWeight_upsilonU1_pow D.m) (carrierChar_hasWeight_sub_card j) h_homog hd
      (inv_pow_le_firstMinimum_mul j g₁_min hg)
  obtain ⟨c, sum_eq⟩ : ∃ c : ChoiceIndex j → ℂ, ∀ x, ∑ i, c i * choiceFn j i x =
      ∫ h', φ (g₁ * (h', 1)) * θ Ψ (g₁ * (h', 1)) (G.sum (x, 1)) * m₁ h' :=
    exists_sum_choiceFn_eq_integral j ho φ_level
      (integrable_holMinorsPi h_rank ho u₁_dom u₁_gap) g₁ Ψ
  refine ⟨c, fun h ↦ ?_⟩
  -- The difference is the integral of `φ° (θ Ψ - c_P) m_u₁`, to which `h_bound` applies.
  let A (h' : GInf D.E (1 ⊕ᵥ -1)) : ℂ :=
    θ Ψ (g₁ * (h', 1)) (G.sum (g, 1) * (ι h, 1)) - cP h' (ι h)
  let ε : ℝ := (D.b ^ (20 * nStar D))⁻¹ * maxOpNorm (ι h) ^ (6 * nStar D) * ‖cP 1 1‖
  have A_le (h' : GInf D.E (1 ⊕ᵥ -1)) : ‖A h'‖ ≤ ε * maxOpNorm h' ^ (6 * nStar D) :=
    (θ_near h' (ι h)).trans_eq (by ring)
  obtain ⟨diff_int, diff_le⟩ := h_bound (by fun_prop [polyMatrixCoeff, modKernel]) A_le
  have h_diff : ∑ i, c i * choiceFn j i (g * (h, 1)) - F₀ h =
      ∫ h', φ (g₁ * (h', 1)) * A h' * m₁ h' := by
    have h_point : G.sum (g * (h, 1), 1) = G.sum (g, 1) * (ι h, 1) := by
      simp [ι, G.sum, Pi.mul_def, ← map_mul]
    rw [sum_eq, h_point, sub_eq_iff_eq_add,
      ← MeasureTheory.integral_add diff_int (F₀_bound (ι h)).1]
    simp [A, ← add_mul, ← mul_add]
  have norm_one : ‖F₀ 1‖ = J * (‖φ g₁‖ * ‖cP 1 1‖) := by simp [F₀_one, abs_of_pos J_pos]
  calc ‖∑ i, c i * choiceFn j i (g * (h, 1)) - F₀ h‖
    _ ≤ 2 * ‖φ g₁‖ * ε * D.b ^ nStar D * J := by rwa [h_diff]
    _ ≤ 2 * ‖φ g₁‖ * ((D.b ^ (20 * nStar D))⁻¹ * maxOpNorm h ^ (6 * nStar D) * ‖cP 1 1‖) *
        D.b ^ nStar D * J := by
      unfold ε
      grw [maxOpNorm_sum_one_le j h]
    _ = 2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * nStar D) := by
      rw [norm_one, ← inv_pow_twenty_mul_pow_nStar D]
      ring

end NaturalFormNear

/-!
## The proof that products span

The good form is called `F`. By the reproducing formula `New.Rows.reproducing_formula_modKernel`,
the vanishing pairings give a vanishing integral over the real group.
-/

section Separation

open ComplexConjugate Parameters Rows Submodule WeilData Finset Fintype Fock DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-- The pairing `⟨ζ, θ°(g, ·)⟩` of a form `ζ` on the definite space `V°` with the theta kernel `θ°`
of `(W_j, V°)`; it is conjugate-linear in `ζ`. The form is given by its values at the classes
`SecondFactorClasses` of `U(V°)` at principal level `ϖ²`, where `untwistedModulus 2` is the modulus
`ϖ²`. The values lie in the Weyl module, written in the basis `WeylIndexFamily`, of the diagrams
`μ⁻` with the column counts `colsMinus` of `untwistedDescentPair j`, the `j`-th descent pair at the
trivial twist. The term of a class `c` is the kernel `modKernelStdSpace` at `(g, c)` whose datum is
the indicator of the inclusion matrix of `W_j` in `V°` modulo `ϖ²` and whose polynomial is that of
the conjugate of `ζ c` in the variables of the negative basis vectors of `W_j` (`letterPoly`). -/
noncomputable def thetaKernelPairing (ζ : D.SecondFactorClasses →
      WeylIndexFamily (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ)
    (g : New.G D.E (D.signsW j)) : ℂ :=
  ∑ c : D.SecondFactorClasses,
    modKernelStdSpace (D.spaceW j) (untwistedDescentPair j).charW (upsilonU1 ^ (D.m / 2 - j : ℤ))
    (D.untwistedModulus 2) (Pi.single (inclMatrix (D.untwistedModulus 2).ResidueRing .inl) 1)
    (letterPoly (D.signsW j) (untwistedDescentPair j).numbering (-1)
      (untwistedDescentPair j).colsMinus
      (star (ζ c))) g c.out

variable {j}

/-- Let `1 ≤ j ≤ m`, let `W_j = D.spaceW j` be the diagonal hermitian space with signs `D.signsW j`,
and let `F` be a good form on `W_j`: an automorphic form whose real type is the discrete series of
doubled parameter `paramW`, fixed by the principal congruence subgroup at the chosen places above
the level primes, and in the image of the idempotent `e₀` of the group algebra of the finite groups
`GL_r` over their residue fields. Then for every adelic `g` the function `h ↦ conj F(g h)` on the
real group is holomorphic (`IsAdelicHol`). -/
lemma isAdelicHol_star_goodForms (F : D.goodForms (D.spaceW j)) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j) fun g : New.G D.E (D.signsW j) ↦
      star ((F : New.G D.E (D.signsW j) → ℂ) g) := by
  -- The lift `L` is injective, so its adjoint composed with it is injective, hence onto in finite
  -- dimension: `F` is a descent.
  let L : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.descentPair .one j).FormV := D.singleLift .one j
  obtain ⟨y, lift⟩ : ∃ y : D.principalForms (D.spaceW j), L.adjoint (L y) = F.val :=
    (L.adjoint ∘ₗ L).surjective_of_injective
      ((LinearMap.adjoint_comp_self_injective_iff L).mpr (D.singleLift_injective .one)) F.val
  have h_descent :
      (F : New.G D.E (D.signsW j) → ℂ) = (D.descentPair .one j).normalizedDescent (L y) := by
    rw [← lift, D.coe_adjoint_singleLift]
  -- The polynomial of the highest vector is a product of joint harmonics, hence holomorphic; by
  -- equivariance so is the polynomial of every vector.
  obtain ⟨⟨harm, joint, pol_top⟩, -⟩ := (D.fitsParams_descentPair .one j).exists_isJointHarmonic
  let pol := polyVector (realSigns D.E (homSigns (D.signsW j) 1)) ∘ₗ
    (untwistedDescentPair j).fockPoly
  have hol ξ : pol ξ ∈ holomorphicData (D.signsW j) 1 (orderW j) (conjHolomorphicWeight j)
      (fun _ ↦ Exchange.negCount (untwistedDescentPair j).signs)
      (fun w ↦ (card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + (D.descentPair .one j).weight w) :=
    mem_holomorphicData_of_highestVector pol (fun w ↦ (joint w).hasGap_row.injective)
      (realPairWeil_fockPoly _)
      (prod_mem_holomorphicData isPosFirstOrder_orderW paramW_lt_of_orderW_lt
        (fun w ↦ (joint w).isJointHighest) pol_top).2
  -- The conjugate of the descent is a finite combination of theta kernels with such polynomials.
  rw [h_descent]
  simpa [normalizedDescent, DescentPair.conjKernel, classSum, Rat.smul_def,
    ↓ finsum_eq_sum_of_fintype]
    using!
    fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta (hol _) g

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `1 ≤ j ≤ m`, let `F` be a good form on `W_j = D.spaceW j`, and write `F_i = choiceFn j i`
for the functions on the adelic group of `W_j` attached to the choices `i`. Let `V°` be the definite
space with index set `D.SecondFactorIndex`. A form `ζ` on `V°` assigns to each class at level `ϖ²` a
vector of the Weyl module of the diagrams with column counts `colsMinus`, in the basis
`WeylIndexFamily`, and `thetaKernelPairing j ζ g` pairs it with the theta kernel of `(W_j, V°)` at
`g`. Assume that the integrals of `F F_i` against these pairings, over the adelic group modulo its
rational points (`quotMeasure`), vanish for all `i` and `ζ`, and that the quotient of minors
`m_u° = holMinorsPi _ u°` is integrable, where `u° = kernelWeight j` is the weight of that kernel on
`W_j`. Then the integral of `F(g h) (∑ c_i F_i(g h)) m_u°(h)` over the real points `h` is zero for
every adelic `g`. -/
lemma integral_mul_sum_choiceFn_eq_zero (F : D.goodForms (D.spaceW j))
    (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
        WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0)
    (h_int : MeasureTheory.Integrable (holMinorsPi (D.signsW j) (kernelWeight j)))
    (c : ChoiceIndex j → ℂ) (g : New.G D.E (D.signsW j)) :
    ∫ h : GInf D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) (g * (h, 1)) *
      (∑ i : ChoiceIndex j, c i * choiceFn j i (g * (h, 1))) *
      holMinorsPi (D.signsW j) (kernelWeight j) h = 0 := by
  classical
  have fit : (D.descentPair .one j).FitsParams D.paramW := D.fitsParams_descentPair .one j
  have prod_level (i : ChoiceIndex j) :
      F.1.1.1 * choiceFn j i ∈ rapidOfLevel (D.spaceW j) (D.piM ^ 2) :=
    mul_choiceFn_mem_rapidOfLevel F i
  have rank_lt : 2 * card D.RowIndex < card D.SecondFactorIndex := by
    rw [D.card_rowIndex, card_sum, D.card_rowIndex, Fintype.card_fin, D.t_eq_five_mul_r]
    grind [D.hundred_mul_m_add_nine_lt_k, D.r_add_one]
  -- Reproduction on `(W_j, V°)`, for the basis polynomials `Q` in the negative letters; their span
  -- holds the translates of the highest vector.
  let Q := fockLetters (D.signsW j) (untwistedDescentPair j).numbering (-1) ∘
    nablaBasis ℂ (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus
  obtain ⟨top_ne, top_hol⟩ := letterPoly_highestVector_mem_holomorphicData
    (n' := D.SecondFactorIndex)
    (γ := fun _ ↦ Exchange.negCount (D.signsW j)) (w := fun _ ↦ D.m / 2 - j) isPosFirstOrder_orderW
    (paramW_lt_of_orderW_lt 1) (fit.paramsCorrespond 1).hasGap_left.injective (fit.numbering_eq 1) _
    fit.colsMinus_eq_zero
  obtain ⟨a, repro⟩ := reproducing_formula_modKernel isPosFirstOrder_orderW
    (D.ideal_untwistedModulus_eq_span (c := 2)) nonempty_modulus_places (D.spaceW j)
    (hasWeight_upsilonU1_pow _) (hasWeight_upsilonU1_zpow (D.m / 2 - j))
    (isKDominant_kernelWeight j) h_int rank_lt .inl top_ne top_hol (fun _ ↦ Q)
    (fun _ _ ↦ by
      -- `erw` is needed: the first weight is `negCount` only after unfolding.
      erw [realPairWeil_fockLetters]
      -- The translate of a `toPoly` is a combination of the `Q`; `clear` keeps the search short.
      clear * -
      aesop (add safe sum_mem, simp [Q, toPoly, linearCombination_apply])) g
  refine (repro _ (mul_sum_mem_rapidOfLevel prod_level)).trans
    (sum_eq_zero fun p _ ↦ mul_eq_zero_of_right _ ?_)
  -- The pairing of `F ∑ c_i F_i` with a kernel is a combination of the pairings of the `F F_i`,
  -- and each of these is that of `h_orth` for `ζ` supported at one class, where its value is the
  -- conjugate of a vector `v` whose polynomial is the basis polynomial.
  let K (x : New.G D.E (D.signsW j)) : ℂ :=
    modKernelStdSpace (D.spaceW j) (upsilonU1 ^ Exchange.negCount (D.signsW j))
      (upsilonU1 ^ (D.m / 2 - j : ℤ)) (D.untwistedModulus 2)
      (Pi.single (inclMatrix (D.untwistedModulus 2).ResidueRing .inl) 1) (Q p.2) x p.1.out
  obtain ⟨v, hv⟩ : ∃ v, toPoly _ (untwistedDescentPair j).colsMinus v = nablaBasis ℂ _ _ p.2 :=
    range_toPoly.ge prod_tableauPoly_mem_nabla
  have h_theta (x : New.G D.E (D.signsW j)) :
    thetaKernelPairing j (Pi.single p.1 (star v)) x = K x := by
    simp [thetaKernelPairing, K, Q, ← modKernelBilin_apply, apply_ite, letterPoly, hv, nablaBasis,
      Pi.single_apply]
    rfl
  have h_pair (i : ChoiceIndex j) :
      ∫ x, F.1.1 x * (choiceFn j i * K) x ∂(D.spaceW j).quotMeasure = 0 := by
    simpa [h_theta, mul_assoc] using! h_orth i (Pi.single p.1 (star v))
  calc ∫ x, (F.1.1.1 * fun y ↦ ∑ i, c i * choiceFn j i y) x * K x ∂(D.spaceW j).quotMeasure
    _ = ∫ x, F.1.1 x * ∑ i, c i * (choiceFn j i * K) x ∂(D.spaceW j).quotMeasure := by
      simp [mul_assoc, sum_mul]
    _ = ∑ i, c i * ∫ x, F.1.1 x * (choiceFn j i * K) x ∂(D.spaceW j).quotMeasure := by
      refine integral_mul_sum_const_mul (a := D.piM ^ 2) fun i ↦ ?_
      rw [← mul_assoc]
      exact mul_modKernel_mem_rapidOfLevel D.ideal_untwistedModulus_eq_span (fun _ _ ↦ rfl)
        (prod_level i) ..
    _ = 0 := by simp only [h_pair, mul_zero, sum_const_zero]

/-- Products span. For admissible data `D` and `1 ≤ j ≤ m`, let `W_j = D.spaceW j` be the diagonal
hermitian space with signs `D.signsW j` and let `V°` be the definite space with index set
`D.SecondFactorIndex`. Let `F` be a good form on `W_j`: a form of principal level at the chosen
places in the image of the idempotent `e₀` of the group algebra of the finite groups at these
places. If `∫ F(g) F_i(g) θ°(g, ·) dg = 0` for all `i`, then `F = 0`. Here the `F_i = choiceFn j i`
are integrals of the carrier `carrierForm` against theta kernels, one for each of the finitely many
choices `i` of kernel data; the integral is over the adelic group modulo its rational points
(`quotMeasure`); and `thetaKernelPairing j ζ g` is the pairing of the theta kernel `θ°(g, ·)` of
`(W_j, V°)` with a form `ζ` on `V°`. Such a form assigns to each class at level `ϖ²` a vector of the
Weyl module, in the basis `WeylIndexFamily` indexed by the infinite places `D.Φ`, of the diagrams
whose column counts `colsMinus` belong to the data `untwistedDescentPair j` of the `j`-th lift. -/
theorem eq_zero_of_integral_choiceFn_thetaKernelPairing (F : D.goodForms (D.spaceW j))
    (h_orth : ∀ (i : ChoiceIndex j) (ζ : D.SecondFactorClasses →
        WeylIndexFamily (fun _ : D.Φ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : New.G D.E (D.signsW j), (F : New.G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j ζ g ∂(D.spaceW j).quotMeasure = 0) :
    F = 0 := by
  -- Suppose `F ≠ 0`. The peaks of `conj F` lie away from the cusp, where a combination of the
  -- `F_i` is close to a fixed `F₀`. Then `norm_apply_one_le_of_forall_isPeak` makes `F₀ 1` too
  -- small.
  have h_rank : card D.RowIndex ≤ D.t := by grind [D.card_rowIndex, D.t_eq_five_mul_r]
  obtain ⟨F₀, C, F₀_ne, F₀_le, near⟩ := exists_choiceFn_approx j
  suffices h_star : star (F : New.G D.E (D.signsW j) → ℂ) = 0 from
    Subtype.ext (Subtype.ext (Subtype.ext (star_eq_zero.1 h_star)))
  by_contra F_ne
  -- `conj F` has level `M √(-d)`, so its peaks are not deep in a cusp.
  have F_level : star (F : New.G D.E (D.signsW j) → ℂ) ∈
      rapidOfLevel (D.spaceW j) (D.M * sqrtNegDInE P D.towerExp) :=
    star_mem_rapidOfLevel
      (goodForms_mem_rapidOfLevel F (.mul_right ⟨_, D.piM_mul_star.symm⟩ _))
  have gap_one (τ : D.Φ) : HasHolGap (D.signsW j) (conjHolomorphicWeight j τ) 1 := fun a b ha hb ↦
    by
    have h_one : 1 ≤ 300 * nStar D := by linarith [D.nStar_pos]
    exact le_trans (by gcongr) (hasHolGap_conjHolomorphicWeight j τ a b ha hb)
  have peak_min {g : New.G D.E (D.signsW j)} (hg : IsPeak (fun g ↦ star (F.1.1 g)) g) :
      (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((D.spaceW j).move g).firstMinimum :=
    hg.le_firstMinimum _ _ isPosFirstOrder_orderW gap_one (abs_conjHolomorphicWeight_le j)
      D.le_of_hasLogBound D.le_of_hasLogBound (by simp [star_sqrtNegDInE])
      (by simpa [NeZero.pos] using D.le_of_hasLogBound) F_level.1.1.rat_mul
      (apply_mul_of_mem_rapidOfLevel F_level) (isAdelicHol_star_goodForms F)
  obtain ⟨g, g_peak⟩ := exists_isPeak_of_mem_rapidOfLevel F_level F_ne
  have F₀_small : ‖F₀ 1‖ ≤
      (4 * D.b ^ nStar D + 1) * (2 * (D.b ^ (19 * nStar D))⁻¹ * ‖F₀ 1‖) := by
    refine norm_apply_one_le_of_forall_isPeak h_rank isPosFirstOrder_orderW
      (isKDominant_conjHolomorphicWeight j)
      (isKDominant_kernelWeight j) (hasHolGap_conjHolomorphicWeight j) (hasHolGap_kernelWeight j)
      (abs_conjHolomorphicWeight_le j) F.1.1.2.continuous.star (isAdelicHol_star_goodForms F) g_peak
        F₀_le
      fun x hx ↦ ?_
    obtain ⟨c, close⟩ := near x (peak_min hx)
    refine ⟨fun h ↦ ∑ i, c i * choiceFn j i (x * (h, 1)),
      .sum _ fun i ↦ isAdelicHol_choiceFn i x, close, ?_⟩
    simpa only [Pi.star_apply, star_star] using integral_mul_sum_choiceFn_eq_zero F h_orth
      (integrable_holMinorsPi h_rank isPosFirstOrder_orderW (isKDominant_kernelWeight j)
        (hasHolGap_kernelWeight j)) c x
  -- This is absurd: with `B = b ^ n_* > 10` we have `(4 B + 1) 2 < B ^ 2 ≤ B ^ 19`.
  have h_pow : 10 < D.b ^ nStar D :=
    have hb : 10 < D.b := D.lt_of_hasLogBound
    hb.trans_le (le_self_pow₀ (by linarith) D.nStar_pos.ne')
  have h_lt : (4 * D.b ^ nStar D + 1) * (2 * (D.b ^ (19 * nStar D))⁻¹) < 1 := by
    rw [← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul, mul_comm 19, pow_mul D.b (nStar D)]
    calc (4 * D.b ^ nStar D + 1) * 2 < (D.b ^ nStar D) ^ 2 := by nlinarith
      _ ≤ (D.b ^ nStar D) ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [norm_pos_iff.2 F₀_ne]

end Separation

end New.Data

end GrhPort5
