module

public import Predecessors.HughesDefs

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 RegNormBand249
section
/-!
# `m! * e_m(x) ≤ (∑ x)^m` for nonnegative `x` on a finset
-/

namespace Reg.Norm249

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

end Reg.Norm249
end


-- 原模块 RegNormFactor249
section
/-!
# The sum over `G` with `IsG` factorizes over the bands
-/

namespace Reg.Norm249

open Finset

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

end Reg.Norm249
end
