module

public import Predecessors.HughesDefs
public import Predecessors.HughesHead1
public import Predecessors.HughesMeasure

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 Pair641Window
section
namespace PairBound641
open Classical

lemma nat_card_le_diameter (s : Finset ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, (y:ℝ)-(x:ℝ) ≤ d) : (s.card:ℝ) ≤ d+1 := by
  by_cases hs : s.Nonempty
  · let p := s.min' hs
    let q := s.max' hs
    have hp : p ∈ s := Finset.min'_mem s hs
    have hq : q ∈ s := Finset.max'_mem s hs
    have hpq : p ≤ q := Finset.min'_le s q hq
    have hsub : s ⊆ Finset.Icc p q := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s x hx, Finset.le_max' s x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hnat : s.card + p ≤ q + 1 := by omega
    have hr : (s.card:ℝ)+(p:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hnat
    have hd' := hdiam p hp q hq
    linarith
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [this]
    linarith

lemma strip_degree (D c d u : ℕ) (Y W : ℝ)
    (hY : 0 < Y) (hd : Y ≤ (d:ℝ)) (hW : 0 ≤ W) :
    (((Finset.Icc 1 D).filter
      (fun v : ℕ => |(c:ℝ)*(u:ℝ)-(d:ℝ)*(v:ℝ)| ≤ W)).card:ℝ) ≤ 2*W/Y+1 := by
  apply nat_card_le_diameter _ _ (by positivity)
  intro v hv w hw
  have hv' := abs_le.mp (Finset.mem_filter.mp hv).2
  have hw' := abs_le.mp (Finset.mem_filter.mp hw).2
  apply (le_div_iff₀ hY).mpr
  by_cases h : (v:ℝ) ≤ w
  · have hm := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
    nlinarith
  · have : (w:ℝ)-(v:ℝ) ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this hY.le]

lemma window_degrees (D a b : ℕ) (Y T0 nν : ℝ)
    (hY : 0 < Y) (hT0 : 0 ≤ T0) (hn : 0 ≤ nν)
    (ha : Y ≤ (a:ℝ)) (hb : Y ≤ (b:ℝ)) :
    (∀ u ∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun v : ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ) ≤ 2*T0*nν+1) ∧
    (∀ v ∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun u : ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ) ≤ 2*T0*nν+1) := by
  have he : 2*(T0*nν*Y)/Y+1 = 2*T0*nν+1 := by field_simp
  constructor
  · intro u _
    simpa only [he] using strip_degree D b a u Y (T0*nν*Y) hY ha (by positivity)
  · intro v _
    have h := strip_degree D a b v Y (T0*nν*Y) hY hb (by positivity)
    simpa only [abs_sub_comm, he] using h

lemma edge_square_bound (I : Finset ℕ) (rel : ℕ → ℕ → Prop)
    (C0 : ℝ) (f : ℕ → ℝ)
    (hrow : ∀ u ∈ I, ((I.filter (rel u)).card:ℝ) ≤ C0)
    (hcol : ∀ v ∈ I, ((I.filter (fun u => rel u v)).card:ℝ) ≤ C0) :
    (∑ uv ∈ (I.product I).filter (fun uv => rel uv.1 uv.2), f uv.1*f uv.2) ≤
      C0 * ∑ j ∈ I, (f j)^2 := by
  let E := (I.product I).filter (fun uv => rel uv.1 uv.2)
  have hleft : (∑ uv ∈ E, (f uv.1)^2) ≤ C0 * ∑ j ∈ I, (f j)^2 := by
    calc
      _ = ∑ u ∈ I, ((I.filter (rel u)).card:ℝ)*(f u)^2 := by
        simp only [E, Finset.sum_filter, Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ u ∈ I, C0*(f u)^2 := Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_right (hrow u hu) (sq_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hright : (∑ uv ∈ E, (f uv.2)^2) ≤ C0 * ∑ j ∈ I, (f j)^2 := by
    calc
      _ = ∑ v ∈ I, ((I.filter (fun u => rel u v)).card:ℝ)*(f v)^2 := by
        simp only [E, Finset.sum_filter, Finset.product_eq_sprod]
        rw [Finset.sum_product, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ v ∈ I, C0*(f v)^2 := Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_right (hcol v hv) (sq_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hpt : (∑ uv ∈ E, 2*(f uv.1*f uv.2)) ≤
      ∑ uv ∈ E, ((f uv.1)^2 + (f uv.2)^2) := by
    apply Finset.sum_le_sum
    intro uv _
    nlinarith [sq_nonneg (f uv.1-f uv.2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hpt
  change (∑ uv ∈ E, _) ≤ _
  linarith

lemma box_relation_le (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (rel : ℕ → ℕ → Prop) :
    (((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv ∈ ((Finset.Icc 1 ⌊4*(M*N)⌋₊).product (Finset.Icc 1 ⌊4*(M*N)⌋₊)).filter
        (fun uv => rel uv.1 uv.2), tau uv.1 * tau uv.2 := by
  let I := Finset.Icc 1 ⌊4*(M*N)⌋₊
  let E := (I.product I).filter (fun uv => rel uv.1 uv.2)
  have hsub : (Bbox M N).filter (fun q => rel (prod1 q) (prod2 q)) ⊆
      E.biUnion (fun uv => (CF M N uv.1).product (CF M N uv.2)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    rcases Finset.mem_product.mp hq with ⟨h1,h2⟩
    have hp1 := pair_products M N hM hN q.1 h1
    have hp2 := pair_products M N hM hN q.2 h2
    refine Finset.mem_biUnion.mpr ⟨(prod1 q,prod2 q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1.1,hp1.2.1⟩, Finset.mem_Icc.mpr ⟨hp2.1,hp2.2.1⟩⟩, hr⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,rfl⟩,
        Finset.mem_filter.mpr ⟨h2,rfl⟩⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hr : (((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv ∈ E, ((CF M N uv.1).card:ℝ)*((CF M N uv.2).card:ℝ) := by
    simp only [Finset.product_eq_sprod, Finset.card_product] at hc
    exact_mod_cast hc
  apply hr.trans
  apply Finset.sum_le_sum
  intro uv _
  exact mul_le_mul (CF_le_tau M N _) (CF_le_tau M N _) (Nat.cast_nonneg _) (by unfold tau; positivity)

lemma window_count_bound (M N Y T0 nν : ℝ) (a b : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y)
    (hT0 : 0 ≤ T0) (hn : 0 ≤ nν)
    (ha : Y ≤ (a:ℝ)) (hb : Y ≤ (b:ℝ)) :
    (((Bbox M N).filter (fun q => |(detval a b q:ℝ)| ≤ T0*nν*Y)).card:ℝ) ≤
      (2*T0*nν+1) * ∑ j ∈ Finset.Icc 1 ⌊4*(M*N)⌋₊, (tau j)^2 := by
  have h1 := box_relation_le M N hM hN
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)
  have hd := window_degrees ⌊4*(M*N)⌋₊ a b Y T0 nν hY hT0 hn ha hb
  have h2 := edge_square_bound (Finset.Icc 1 ⌊4*(M*N)⌋₊)
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y) (2*T0*nν+1) tau hd.1 hd.2
  simpa only [detval, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using h1.trans h2

end PairBound641
end


-- 原模块 Pair641Compare
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

lemma Hnu_pointwise (hHnu : EngineHeadPlan.HnuBound)
    (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (a b : ℕ)
    (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 0 < k.Y)
    (hψ : ∀ u, |k.ψ1 u| ≤ ψm)
    (hcut : ∀ u, T0 < |u| → k.ψ1 u = 0) :
    0 ≤ ψm ∧ 0 ≤ L^(3*A0:ℝ) ∧ 0 ≤ ψm*(4*L^(3*A0:ℝ)/k.Y) ∧
    ∀ t : ℤ, ‖Hnu k L A0 ν t a b‖ ≤
      ψm*(4*L^(3*A0:ℝ)/k.Y) *
        (if |(t:ℝ)| ≤ T0 * |(ν:ℝ)| * k.Y then 1 else 0) := by
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hR : 0 ≤ L^(3*A0:ℝ) := Real.rpow_nonneg hL _
  refine ⟨hψ0,hR,by positivity,?_⟩
  intro t
  have h := hHnu k L A0 ψm T0 ν t a b hν hL hY hψ hcut
  split_ifs with ht
  · simpa using h.1
  · rw [h.2 (lt_of_not_ge ht)]
    simp

lemma weighted_comparison_bound
    (hTau2 : Tau2Stmt.Tau2) (hHnu : EngineHeadPlan.HnuBound)
    (k : Kern) (L A0 ψm T0 : ℝ) (ν : ℤ) (M N Sa Sb : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ)
    (hν : ν ≠ 0) (hL : 0 ≤ L) (hY : 1 ≤ k.Y) (hT0 : 0 ≤ T0)
    (hψ : ∀ u, |k.ψ1 u| ≤ ψm)
    (hcut : ∀ u, T0 < |u| → k.ψ1 u = 0)
    (hM : 0 < M) (hN : 0 < N) (hνX : |(ν:ℝ)| < M*N)
    (hα : ∀ z, ‖α z‖ ≤ Sa) (hβ : ∀ z, ‖β z‖ ≤ Sb)
    (ha : k.Y ≤ (a:ℝ)) (hb : k.Y ≤ (b:ℝ)) :
    (∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 *
        ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ) := by
  have hY0 : 0 < k.Y := by linarith
  have hX : 1 < M*N := lt_of_le_of_lt (nu_one ν hν) hνX
  obtain ⟨hψ0,hR0,hC0,hpt⟩ := Hnu_pointwise hHnu k L A0 ψm T0 ν a b hν hL hY0 hψ hcut
  let S : ℝ := (Sa*Sb)^2
  let C : ℝ := ψm*(4*L^(3*A0:ℝ)/k.Y)
  let P : PairPos → Prop := fun q => |(detval a b q:ℝ)| ≤ T0 * |(ν:ℝ)| * k.Y
  have hSC : 0 ≤ S*C := mul_nonneg (sq_nonneg _) hC0
  have hB : (∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      S*C*((Bbox M N).filter P).card := by
    calc
      _ ≤ ∑ q ∈ Bbox M N, (S*C)*(if P q then 1 else 0) := by
        apply Finset.sum_le_sum
        intro q _
        have h := mul_le_mul (wt_le Sa Sb α β hα hβ q) (hpt (detval a b q))
          (norm_nonneg _) (sq_nonneg _)
        simpa only [S,C,P,mul_assoc] using h
      _ = ∑ q ∈ (Bbox M N).filter P, S*C := by simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
      _ = _ := by simp [mul_comm]
  have hc := window_count_bound M N k.Y T0 |(ν:ℝ)| a b hM hN hY0 hT0 (abs_nonneg _) ha hb
  have ht := unshifted_square_bound hTau2 (M*N) hX
  have hB0 : 0 ≤ 2*T0*|(ν:ℝ)|+1 := by positivity
  calc
    _ ≤ S*C*((Bbox M N).filter P).card := hB
    _ ≤ S*C*((2*T0*|(ν:ℝ)|+1) * ∑ j ∈ Finset.Icc 1 ⌊4*(M*N)⌋₊, (tau j)^2) :=
      mul_le_mul_of_nonneg_left hc hSC
    _ ≤ S*C*((2*T0*|(ν:ℝ)|+1) * (4*(M*N)*(5+Real.log (M*N))^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB0) hSC
    _ = _ := by dsimp [S,C]; ring

end PairBound641
end


-- 原模块 Pair641Main
section
namespace PairBound641

open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

theorem pairBound_of (hTau1 : EngineHeadPlan.Tau1) (hTau2 : Tau2Stmt.Tau2)
    (hHnu : EngineHeadPlan.HnuBound) : EngineHeadPlan.PairBound := by
  intro k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0 hψ hcut hM hN hνX hYX hsα hα hsβ hβ
    ha0 ha1 hb0 hb1 hga hgb
  have h16 := two_raw_bound hTau1 M N k.Y Sa Sb ν a b α β hν hM hN hνX hY hYX ha0 ha1 hb0 hb1
    hga hgb hα hβ hsα hsβ
  have h24 := weighted_comparison_bound hTau2 hHnu k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0
    hψ hcut hM hN hνX hα hβ ha0 hb0
  rw [box_cast_sum M N hM.le hN.le]
  calc _ = ∑ q ∈ Bbox M N,
          (wt α β q * ((if Raw ν a b q then (1:ℝ) else 0) + (if Det ν a b q then 1 else 0)) +
            wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖) := by
        apply Finset.sum_congr rfl
        intro q _
        have hdet : ((b:ℤ) * (q.1.1:ℤ) * (q.1.2:ℤ) - (a:ℤ) * (q.2.1:ℤ) * (q.2.2:ℤ)) =
            detval a b q := by
          simp only [detval, prod1, prod2]; push_cast; ring
        have e1 : (if rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ) then (1:ℝ) else 0) =
            (if Raw ν a b q then 1 else 0) := if_congr Iff.rfl rfl rfl
        have e2 : (if Nat.Coprime a b ∧ (b:ℤ) * (q.1.1:ℤ) * (q.1.2:ℤ) - (a:ℤ) * (q.2.1:ℤ) * (q.2.2:ℤ)
              = ν * ((a:ℤ) - b) then (1:ℝ) else 0) = (if Det ν a b q then 1 else 0) :=
          if_congr (by rw [hdet]; rfl) rfl rfl
        rw [e1, e2, hdet]
        simp only [wt]
        ring
    _ = (∑ q ∈ Bbox M N,
          wt α β q * ((if Raw ν a b q then (1:ℝ) else 0) + (if Det ν a b q then 1 else 0))) +
        ∑ q ∈ Bbox M N, wt α β q * ‖Hnu k L A0 ν (detval a b q) a b‖ := Finset.sum_add_distrib
    _ ≤ 120*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 +
        16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 * ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ) :=
          add_le_add h16 h24
    _ = _ := by ring

end PairBound641
end


-- 原模块 T0Cnt643
section
/-!
# T0Bound (n68), counting part

* `tau_mul_le` : `τ(mn) ≤ τ(m) τ(n)`.
* `tau_aval_le` : `τ(aval a) ≤ 2^K` (K prime coordinates, repeats allowed).
* `count_le` : for coprime `A ≥ 1`, `B`, the number of box positions with `B m k - A r s = 0`
 is at most `∑_{1 ≤ j ≤ T} τ(Aj) τ(Bj)` whenever every `j` with `A j ≤ p q` is `≤ T`.
-/

namespace T0Cnt643

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

theorem tau_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem tau_prod_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Prime) : (∏ i ∈ s, f i).divisors.card ≤ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hp : (f i).Prime := hf i (Finset.mem_insert_self i s)
    have h2 : (f i).divisors.card = 2 := by
      rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    calc ((f i) * ∏ j ∈ s, f j).divisors.card
        ≤ (f i).divisors.card * (∏ j ∈ s, f j).divisors.card := tau_mul_le _ _
      _ ≤ 2 * 2 ^ s.card := by rw [h2]; exact Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ s.card * 2 := by ring

theorem tau_aval_le (X : Data) (a : Tup X) : (aval a).divisors.card ≤ 2 ^ X.K := by
  have hpr : ∀ i ∈ (Finset.univ : Finset (Fin X.K)), ((a i).1).Prime := by
    intro i _
    have h := (a i).2
    simp only [P, Finset.mem_filter] at h
    exact h.2
  have := tau_prod_le (Finset.univ : Finset (Fin X.K)) (fun i => (a i).1) hpr
  simpa [aval] using this

/-- Box positions with determinant zero, for a coprime pair. -/
theorem count_le (A B : ℕ) (hcop : Nat.Coprime A B) (hA : 1 ≤ A) (p q : ℤ) (T : ℕ)
    (hT : ∀ j : ℕ, (A : ℤ) * (j : ℤ) ≤ p * q → j ≤ T) :
    (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤
    ∑ j ∈ Finset.Icc 1 T, ((A * j).divisors.card : ℝ) * ((B * j).divisors.card : ℝ) := by
  classical
  set box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (1 : ℤ) p ×ˢ (Finset.Icc (1 : ℤ) q ×ˢ (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (1 : ℤ) q))
    with hbox
  set S := box.filter
    (fun x : ℤ × ℤ × ℤ × ℤ => (B : ℤ) * x.1 * x.2.1 - (A : ℤ) * x.2.2.1 * x.2.2.2 = 0) with hS
  have hsum : (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [hS, ← Finset.sum_boole, hbox]
    simp only [Finset.sum_product]
  rw [hsum]
  have hApos : (0 : ℤ) < A := by exact_mod_cast hA
  have hcopZ : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  let jf : ℤ × ℤ × ℤ × ℤ → ℕ := fun x => (x.1 * x.2.1).toNat / A
  -- the key facts at a position of S
  have key : ∀ x ∈ S, 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2 ∧
      x.1 * x.2.1 = (A : ℤ) * (jf x : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (jf x : ℤ) ∧
      1 ≤ jf x ∧ jf x ≤ T := by
    intro x hx
    rw [hS, Finset.mem_filter, hbox] at hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1, hmp⟩, ⟨hk1, hkq⟩, ⟨hr1, hrp⟩, ⟨hs1, hsq⟩⟩, heq⟩ := hx
    have heq' : (B : ℤ) * (x.1 * x.2.1) = (A : ℤ) * (x.2.2.1 * x.2.2.2) := by linear_combination heq
    have hdvd : (A : ℤ) ∣ x.1 * x.2.1 := by
      have h1 : (A : ℤ) ∣ (B : ℤ) * (x.1 * x.2.1) := ⟨x.2.2.1 * x.2.2.2, heq'⟩
      exact hcopZ.dvd_of_dvd_mul_left h1
    obtain ⟨c, hc⟩ := hdvd
    have hmk : 0 < x.1 * x.2.1 := by positivity
    have hcpos : 0 < c := by
      by_contra h
      have h : c ≤ 0 := not_lt.mp h
      have : (A : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le h
      linarith
    have hjf : jf x = c.toNat := by
      show (x.1 * x.2.1).toNat / A = c.toNat
      rw [hc]
      have h2 : ((A : ℤ) * c).toNat = A * c.toNat := by
        have h3 : (((A * c.toNat : ℕ) : ℤ)) = (A : ℤ) * c := by
          push_cast
          rw [Int.toNat_of_nonneg hcpos.le]
        rw [← h3, Int.toNat_natCast]
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    have hcj : (jf x : ℤ) = c := by rw [hjf]; exact Int.toNat_of_nonneg hcpos.le
    refine ⟨hm1, hk1, hr1, hs1, by rw [hcj]; exact hc, ?_, ?_, ?_⟩
    · rw [hcj]
      have h1 : (A : ℤ) * (x.2.2.1 * x.2.2.2) = (A : ℤ) * ((B : ℤ) * c) := by
        rw [← heq', hc]; ring
      exact mul_left_cancel₀ hApos.ne' h1
    · have : (1 : ℤ) ≤ (jf x : ℤ) := by rw [hcj]; omega
      exact_mod_cast this
    · apply hT
      rw [hcj, ← hc]
      exact mul_le_mul hmp hkq (by omega) (by omega)
  have hmaps : Set.MapsTo jf (S : Set (ℤ × ℤ × ℤ × ℤ)) (Finset.Icc 1 T : Set ℕ) := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := key x hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  let g : ℤ × ℤ × ℤ × ℤ → ℕ × ℕ := fun x => (x.1.toNat, x.2.2.1.toNat)
  have hfib : ∀ x ∈ S.filter (fun x => jf x = j), 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧
      1 ≤ x.2.2.2 ∧ x.1 * x.2.1 = (A : ℤ) * (j : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (j : ℤ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := key x hx.1
    rw [hx.2] at h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hcard : (S.filter (fun x => jf x = j)).card ≤
      ((A * j).divisors ×ˢ (B * j).divisors).card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfib x hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors]
      have e1 : ((x.1.toNat : ℕ) : ℤ) = x.1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((x.2.1.toNat : ℕ) : ℤ) = x.2.1 := Int.toNat_of_nonneg (by omega)
      have e3 : ((x.2.2.1.toNat : ℕ) : ℤ) = x.2.2.1 := Int.toNat_of_nonneg (by omega)
      have e4 : ((x.2.2.2.toNat : ℕ) : ℤ) = x.2.2.2 := Int.toNat_of_nonneg (by omega)
      have hA' : A * j = x.1.toNat * x.2.1.toNat := by
        have : ((A * j : ℕ) : ℤ) = ((x.1.toNat * x.2.1.toNat : ℕ) : ℤ) := by
          push_cast; rw [e1, e2, h5]
        exact_mod_cast this
      have hB' : B * j = x.2.2.1.toNat * x.2.2.2.toNat := by
        have : ((B * j : ℕ) : ℤ) = ((x.2.2.1.toNat * x.2.2.2.toNat : ℕ) : ℤ) := by
          push_cast; rw [e3, e4, h6]
        exact_mod_cast this
      have p1 : 0 < x.1.toNat := Int.lt_toNat.mpr (by omega)
      have p2 : 0 < x.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p3 : 0 < x.2.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p4 : 0 < x.2.2.2.toNat := Int.lt_toNat.mpr (by omega)
      have hpos1 : 0 < x.1.toNat * x.2.1.toNat := Nat.mul_pos p1 p2
      have hpos2 : 0 < x.2.2.1.toNat * x.2.2.2.toNat := Nat.mul_pos p3 p4
      refine ⟨⟨⟨x.2.1.toNat, hA'⟩, by rw [hA']; exact hpos1.ne'⟩,
        ⟨⟨x.2.2.2.toNat, hB'⟩, by rw [hB']; exact hpos2.ne'⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hfib x hx
      obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hfib y hy
      simp only [g, Prod.mk.injEq] at hxy
      obtain ⟨h1, h3⟩ := hxy
      have e1 : x.1 = y.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h1
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e3 : x.2.2.1 = y.2.2.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h3
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e2 : x.2.1 = y.2.1 := by
        have h : x.1 * x.2.1 = x.1 * y.2.1 := by rw [hx5, e1, hy5]
        exact mul_left_cancel₀ (by omega) h
      have e4 : x.2.2.2 = y.2.2.2 := by
        have h : x.2.2.1 * x.2.2.2 = x.2.2.1 * y.2.2.2 := by rw [hx6, e3, hy6]
        exact mul_left_cancel₀ (by omega) h
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard

end T0Cnt643
end


-- 原模块 T0B643
section
/-!
# T0Bound (n68; the paper line 947) from Prim (n60), Tau2 (n41), HnuBound (n54), PairCount (n70)

unit, fresh namespace `T0B643`. Constant `C = 6912 * 4^K0 * ηm^2 * ψm`,
threshold `x0 = max x1 (4 e)` with `x1` the witness of `Prim`.
-/

namespace T0B643

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan

/-- The divisor-square sum up to `4MN/Y` is at most `108 MN L^3 / Y`. -/
theorem tau_sum_le (hTau : Tau2Stmt.Tau2) (x M N Y : ℝ) (hx : 4 * Real.exp 1 ≤ x) (hY : 1 ≤ Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ x ^ (2 : ℝ)) :
    (∑ j ∈ Finset.Icc 1 ⌊4 * M * N / Y⌋₊, ((j.divisors.card : ℕ) : ℝ) ^ 2) ≤
      108 * (M * N) * Real.log x ^ 3 / Y := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hL0 : 0 ≤ Real.log x := by linarith
  by_cases hU : 4 * M * N / Y < 1
  · have h0 : ⌊4 * M * N / Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hU
    rw [h0]
    simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    have : 0 ≤ 108 * (M * N) * Real.log x ^ 3 := by positivity
    exact div_nonneg this hY0.le
  · have hU' : 1 ≤ 4 * M * N / Y := not_lt.mp hU
    refine (hTau (4 * M * N / Y) hU').trans ?_
    have hUle : 4 * M * N / Y ≤ 4 * (M * N) := by
      rw [← mul_assoc]; exact div_le_self (by positivity) hY
    have hlogU : Real.log (4 * M * N / Y) ≤ Real.log (4 * (M * N)) :=
      Real.log_le_log (by linarith) hUle
    have hlogMN : Real.log (M * N) ≤ 2 * Real.log x := by
      have h := Real.log_le_log (by linarith) hMN
      rwa [Real.log_rpow hx0] at h
    have hlog4MN : Real.log (4 * (M * N)) = Real.log 4 + Real.log (M * N) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlogU0 : 0 ≤ Real.log (4 * M * N / Y) := Real.log_nonneg hU'
    have hb : 1 + Real.log (4 * M * N / Y) ≤ 3 * Real.log x := by linarith
    have hb0 : 0 ≤ 1 + Real.log (4 * M * N / Y) := by linarith
    have hUnn : 0 ≤ 4 * M * N / Y := by linarith
    calc 4 * M * N / Y * (1 + Real.log (4 * M * N / Y)) ^ 3
        ≤ 4 * M * N / Y * (3 * Real.log x) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 3) hUnn
      _ = 108 * (M * N) * Real.log x ^ 3 / Y := by ring

/-- `‖sig σ n‖ = 1` for unimodular `σ`. -/
theorem norm_sig (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (n : ℕ) : ‖sig σ n‖ = 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)

theorem main (hPrim : EngineHeadPlan.Prim) (hTau : Tau2Stmt.Tau2) (hHnu : EngineHeadPlan.HnuBound)
    (hPC : EngineHeadPlan.PairCount) : EngineHeadPlan.T0Bound := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨x1, hP⟩ := hPrim ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨6912 * 4 ^ K0 * ηm ^ 2 * ψm, max x1 (4 * Real.exp 1), ?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hαs hα hβs hβ
  have hPx := hP x (le_trans (le_max_left _ _) hx) X hX k M N Sa Sb α β hR hJ hV hM hN hMN hαs hα
    hβs hβ
  have hx4 : 4 * Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hB, -, -, -, hη, hηs, hψeq⟩ := hR
  obtain ⟨-, -, -, -, hY1, -⟩ := hB
  have hY0 : 0 < k.Y := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx4
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ 4 * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx4
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log x := by linarith
  have hL0 : 0 ≤ Real.log x := hLpos.le
  have hM1 : 1 ≤ M := le_trans (Real.one_le_rpow hx1 (by norm_num)) hM
  have hN1 : 1 ≤ N := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hψm0 : 0 ≤ ψm := le_trans (abs_nonneg _) (hψm 0)
  have hηm0 : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψ1m : ∀ u, |k.ψ1 u| ≤ ψm := by rw [hψeq]; exact hψm
  have hψ1T : ∀ u, T0 < |u| → k.ψ1 u = 0 := by rw [hψeq]; exact hψT
  set L := Real.log x with hLdef
  set H0 : ℝ := ψm * (4 * L ^ (3 * A0) / k.Y) with hH0
  have hLA : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0 _
  have hH0nn : 0 ≤ H0 := by
    have : 0 ≤ 4 * L ^ (3 * A0) / k.Y := div_nonneg (by linarith) hY0.le
    exact mul_nonneg hψm0 this
  have hHnuB : ∀ a b : ℕ, ‖Hnu k L A0 ν 0 a b‖ ≤ H0 := fun a b =>
    (hHnu k L A0 ψm T0 ν 0 a b hν hL0 hY0 hψ1m hψ1T).1
  set F : ℝ := 4 ^ K0 * (108 * (M * N) * L ^ 3 / k.Y) with hF
  have hFnn : 0 ≤ F := by
    have : 0 ≤ 108 * (M * N) * L ^ 3 := by
      have : 0 ≤ M * N := by nlinarith
      positivity
    exact mul_nonneg (by positivity) (div_nonneg this hY0.le)
  set E : ℝ := ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) with hE
  have hEnn : 0 ≤ E := by positivity
  -- the per-pair bound
  have hpair : ∀ a b : Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
            (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
        else 0)‖ ≤
        E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then 1 else 0) := by
    intro a b
    by_cases hcop : Nat.Coprime (aval a) (aval b)
    · rw [ite_eq_left hcop, norm_mul, norm_mul, Complex.norm_conj, norm_sig σ hσ, norm_sig σ hσ,
        one_mul, one_mul, hPx a b hcop, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hη0 : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
      · rw [hη0, abs_zero, zero_mul]
        exact mul_nonneg hEnn (by split_ifs <;> norm_num)
      · have ha_ne : k.η ((aval a : ℝ) / k.Y) ≠ 0 := left_ne_zero_of_mul hη0
        have hb_ne : k.η ((aval b : ℝ) / k.Y) ≠ 0 := right_ne_zero_of_mul hη0
        have haY : k.Y ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) ha_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        have hbY : k.Y ≤ (aval b : ℝ) ∧ (aval b : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) hb_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        rw [ite_eq_left ⟨haY.2, hbY.2⟩, mul_one]
        have habs : |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm0
        -- the termwise bound
        have hterm : ∀ m kk r s : ℤ,
            ‖(if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
              -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                Hnu k L A0 ν 0 (aval a) (aval b))
            else 0)‖ ≤
              (Sa * Sb) ^ 2 * H0 *
                (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
          intro m kk r s
          by_cases h1 : ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
              (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0
          · rw [ite_eq_left h1, ite_eq_left h1.2, mul_one, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, Complex.norm_conj]
            have h2 := hα m
            have h3 := hα r
            have h4 := hβ kk
            have h5 := hβ s
            have h6 := hHnuB (aval a) (aval b)
            calc ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ * ‖Hnu k L A0 ν 0 (aval a) (aval b)‖
                ≤ Sa * Sa * Sb * Sb * H0 := by
                  have hSa0 : 0 ≤ Sa := le_trans (norm_nonneg _) h2
                  have hSb0 : 0 ≤ Sb := le_trans (norm_nonneg _) h4
                  gcongr
              _ = (Sa * Sb) ^ 2 * H0 := by ring
          · rw [ite_eq_right h1, norm_zero]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) hH0nn) (by split_ifs <;> norm_num)
        -- the count
        have hT : ∀ j : ℕ, ((aval a : ℕ) : ℤ) * (j : ℤ) ≤ ⌊2 * M⌋ * ⌊2 * N⌋ →
            j ≤ ⌊4 * M * N / k.Y⌋₊ := by
          intro j hj
          apply Nat.le_floor
          have hj' : (((aval a : ℕ) : ℤ) * (j : ℤ) : ℝ) ≤ ((⌊2 * M⌋ * ⌊2 * N⌋ : ℤ) : ℝ) := by
            exact_mod_cast hj
          push_cast at hj'
          have hfM : (⌊2 * M⌋ : ℝ) ≤ 2 * M := Int.floor_le _
          have hfN : (⌊2 * N⌋ : ℝ) ≤ 2 * N := Int.floor_le _
          have hfM0 : (0 : ℝ) ≤ (⌊2 * M⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * M⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hfN0 : (0 : ℝ) ≤ (⌊2 * N⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * N⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hprod : (⌊2 * M⌋ : ℝ) * (⌊2 * N⌋ : ℝ) ≤ (2 * M) * (2 * N) :=
            mul_le_mul hfM hfN hfN0 (by linarith)
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [le_div_iff₀ hY0]
          have h7 : (j : ℝ) * k.Y ≤ (j : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left haY.1 hj0
          nlinarith
        have hA1 : 1 ≤ aval a := by
          have : (1 : ℝ) ≤ (aval a : ℝ) := le_trans hY1 haY.1
          exact_mod_cast this
        have hcnt := T0Cnt643.count_le (aval a) (aval b) hcop hA1 ⌊2 * M⌋ ⌊2 * N⌋
          ⌊4 * M * N / k.Y⌋₊ hT
        have htau : ∀ j : ℕ, ((aval a * j).divisors.card : ℝ) * ((aval b * j).divisors.card : ℝ) ≤
            4 ^ K0 * ((j.divisors.card : ℕ) : ℝ) ^ 2 := by
          intro j
          have ha := (T0Cnt643.tau_mul_le (aval a) j).trans
            (Nat.mul_le_mul_right _ (T0Cnt643.tau_aval_le X a))
          have hb := (T0Cnt643.tau_mul_le (aval b) j).trans
            (Nat.mul_le_mul_right _ (T0Cnt643.tau_aval_le X b))
          rw [hX] at ha hb
          have h8 : (aval a * j).divisors.card * (aval b * j).divisors.card ≤
              4 ^ K0 * j.divisors.card ^ 2 := by
            calc (aval a * j).divisors.card * (aval b * j).divisors.card
                ≤ (2 ^ K0 * j.divisors.card) * (2 ^ K0 * j.divisors.card) := Nat.mul_le_mul ha hb
              _ = 4 ^ K0 * j.divisors.card ^ 2 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
          exact_mod_cast h8
        have hcount : (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤ F := by
          refine hcnt.trans ?_
          refine (Finset.sum_le_sum (fun j _ => htau j)).trans ?_
          rw [← Finset.mul_sum, hF]
          exact mul_le_mul_of_nonneg_left (tau_sum_le hTau x M N k.Y hx4 hY1 hM1 hN1 hMN)
            (by positivity)
        have hsum : ‖∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                  (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
                -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                  Hnu k L A0 ν 0 (aval a) (aval b))
              else 0)‖ ≤ (Sa * Sb) ^ 2 * H0 * F := by
          calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  (Sa * Sb) ^ 2 * H0 *
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                exact hterm m kk r s
            _ = (Sa * Sb) ^ 2 * H0 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
                  ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                simp only [Finset.mul_sum]
            _ ≤ (Sa * Sb) ^ 2 * H0 * F :=
                mul_le_mul_of_nonneg_left hcount (mul_nonneg (sq_nonneg _) hH0nn)
        calc |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| * ‖_‖
            ≤ ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) :=
              mul_le_mul habs hsum (norm_nonneg _) (sq_nonneg _)
          _ = E := rfl
    · rw [ite_eq_right hcop, norm_zero]
      exact mul_nonneg hEnn (by split_ifs <;> norm_num)
  -- assembly
  have hV0 : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV0]
  have hPC1 := (hPC X k.Y hY0.le).1
  have hsumE : (∑ a : Tup X, ∑ b : Tup X,
      E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0)) =
      E * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ) := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  have hrp : L ^ (3 * A0 + 3) = L ^ (3 * A0) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  calc (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ‖_‖
      ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ∑ a : Tup X, ∑ b : Tup X,
          E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV0)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact hpair a b
    _ = E * ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ)) := by
        rw [hsumE]; ring
    _ ≤ E * (16 * k.Y ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hEnn
        convert hPC1 using 4
    _ = 6912 * 4 ^ K0 * ηm ^ 2 * ψm * (M * N) * (Sa * Sb) ^ 2 * L ^ (3 * A0 + 3) := by
        rw [hrp, hE, hH0, hF]
        field_simp
        ring

end T0B643
end


-- 原模块 HeadGcdScalar642
section
namespace HeadGcd642
open Real

lemma size_bounds (q cθ θ x M N Y : ℝ) (hq : 0 ≤ q) (hcθ : 0 < cθ)
    (hθ : θ ≤ 1 / 2) (hx : exp (2 + 3 * q + 144 * cθ ^ 2) ≤ x)
    (hY : 0 < Y) (hlogY : log Y ≤ cθ * log x ^ θ)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N)
    (hMN : M * N ≤ x ^ (2 : ℝ)) :
    1 ≤ log x ∧ 0 < M ∧ 0 < N ∧ q < M * N ∧ Y ^ 4 ≤ M * N ∧
      0 ≤ log (M * N) ∧ (5 + log (M * N)) ^ 3 ≤ 343 * log x ^ (3 : ℕ) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hL : 2 + 3 * q + 144 * cθ ^ 2 ≤ log x := by
    simpa only [log_exp] using log_le_log (exp_pos _) hx
  have hL1 : 1 ≤ log x := by nlinarith [sq_nonneg cθ]
  have hL0 : 0 < log x := by linarith
  have hM0 : 0 < M := (rpow_pos_of_pos hx0 _).trans_le hM
  have hN0 : 0 < N := (rpow_pos_of_pos hx0 _).trans_le hN
  have hprod : exp (log x / 3) ≤ M * N := by
    have hh := mul_le_mul hM hN (le_of_lt (rpow_pos_of_pos hx0 _)) (le_of_lt hM0)
    have hid : x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = exp (log x / 3) := by
      rw [rpow_def_of_pos hx0, ← exp_add]
      congr 1 <;> ring
    rwa [hid] at hh
  have hqMN : q < M * N := by
    have he := add_one_le_exp (log x / 3)
    have hqL : q ≤ log x / 3 := by nlinarith [sq_nonneg cθ]
    exact (lt_of_le_of_lt hqL (by linarith : log x / 3 < exp (log x / 3))).trans_le hprod
  have hsqrt : 12 * cθ ≤ sqrt (log x) := by
    apply (le_sqrt (by positivity) hL0.le).mpr
    nlinarith
  have hpow : log x ^ θ ≤ sqrt (log x) := by
    exact (rpow_le_rpow_of_exponent_le hL1 hθ).trans_eq (Real.sqrt_eq_rpow _).symm
  have hlog4 : 4 * log Y ≤ log x / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ cθ)
    have hsq := sq_sqrt hL0.le
    have hmul2 := mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (log x))
    nlinarith
  have hY4 : Y ^ 4 ≤ M * N := by
    calc
      Y ^ 4 = exp (4 * log Y) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, exp_nat_mul, exp_log hY]
      _ ≤ exp (log x / 3) := exp_le_exp.mpr hlog4
      _ ≤ M * N := hprod
  have hMN1 : 1 ≤ M * N := by
    have he : 1 ≤ exp (log x / 3) := one_le_exp_iff.mpr (by positivity)
    exact he.trans hprod
  have hlogMN0 := log_nonneg hMN1
  have hlogMN : log (M * N) ≤ 2 * log x := by
    have hh := log_le_log (mul_pos hM0 hN0) hMN
    rwa [log_rpow hx0] at hh
  have hcube : (5 + log (M * N)) ^ 3 ≤ 343 * log x ^ (3 : ℕ) := by
    have hb : 5 + log (M * N) ≤ 7 * log x := by linarith
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 5 + log (M * N)) hb 3
    nlinarith [hh]
  exact ⟨hL1, hM0, hN0, hqMN, hY4, hlogMN0, hcube⟩

lemma envelope_bound (L A0 ψm T0 q M N Y Sa Sb : ℝ)
    (hL : 1 ≤ L) (hA : 0 ≤ A0) (hψ : 0 ≤ ψm) (hT : 0 ≤ T0)
    (hq : 0 ≤ q) (hM : 0 ≤ M) (hN : 0 ≤ N) (hY : 0 < Y)
    (hlog : 0 ≤ Real.log (M * N))
    (hcube : (5 + Real.log (M * N)) ^ 3 ≤ 343 * L ^ (3 : ℕ)) :
    (Sa * Sb) ^ 2 * (M * N / Y) * (5 + Real.log (M * N)) ^ 3 *
      (120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0)) ≤
    343 * (120 + 16 * ψm * (2 * T0 * q + 1)) * (Sa * Sb) ^ 2 *
      (M * N / Y) * L ^ (3 * A0 + 3) := by
  have hL0 : 0 < L := by linarith
  have hp : 1 ≤ L ^ (3 * A0) := one_le_rpow hL (by positivity)
  have hb : 120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0) ≤
      (120 + 16 * ψm * (2 * T0 * q + 1)) * L ^ (3 * A0) := by nlinarith
  have he : L ^ (3 : ℕ) * L ^ (3 * A0) = L ^ (3 * A0 + 3) := by
    rw [show (3 * A0 + 3 : ℝ) = 3 + 3 * A0 by ring, rpow_add hL0]
    norm_num
  calc
    _ ≤ (Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ (3 : ℕ)) *
        ((120 + 16 * ψm * (2 * T0 * q + 1)) * L ^ (3 * A0)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcube (by positivity)
      · exact hb
      · positivity
      · positivity
    _ = _ := by rw [← he]; ring

end HeadGcd642
end


-- 原模块 HeadGcdBands642
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd
open scoped BigOperators
noncomputable section

lemma width_mono {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → 8 * c * w i ≤ w j) : Monotone w := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hh := hs i.castSucc i.succ rfl
    have hp := mul_nonneg (show 0 ≤ 8 * c - 1 by linarith) (hw i.castSucc)
    nlinarith

lemma width_sep {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → 8 * c * w i ≤ w j)
    (i j : Fin n) (hij : i < j) : c * w i ≤ w j := by
  let s : Fin n := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt hij this⟩
  have hsj : s ≤ j := hij
  have hh := hs i s rfl
  have hm := width_mono w c hc hw hs hsj
  have hp := mul_nonneg (show 0 ≤ 7 * c by linarith) (hw i)
  nlinarith

lemma prime_band {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (hB : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hb := (Finset.mem_filter.mp hp).1
  have hprime := (Finset.mem_filter.mp hp).2
  rw [hB.1 i] at hb
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  exact ⟨hprime, (Finset.mem_filter.mp hb).2.2,
    (show (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℕ) by exact_mod_cast hn).trans
      (Nat.floor_le (Real.exp_pos _).le)⟩

lemma bands_info {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (hB : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (hc : 2 ≤ c) (hL : 1 ≤ L) (hC : 1 ≤ Cflat) :
    (∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j)) ∧
    L ≤ BFirst K0 hK0 X hX ∧
    (∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX < (p : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hw : ∀ i : Fin X.K, 0 ≤ X.w i := fun i =>
    (mul_nonneg (by linarith : 0 ≤ Cflat) (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hmono := width_mono X.w c hc hw hB.2.1
  have hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hi := prime_band hB i p hpi
    have hj := prime_band hB j p hpj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hs := width_sep X.w c hc hw hB.2.1 i j hij
      have he := Real.exp_le_exp.mpr hs
      linarith
    · have hs := width_sep X.w c hc hw hB.2.1 j i hji
      have he := Real.exp_le_exp.mpr hs
      linarith
  let i0 : Fin X.K := Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)
  have hf : L ≤ BFirst K0 hK0 X hX := by
    calc
      L = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ L ^ Cflat := Real.rpow_le_rpow_of_exponent_le hL hC
      _ = Real.exp (Cflat * Real.log L) := by rw [Real.rpow_def_of_pos hL0]; congr 1 <;> ring
      _ ≤ Real.exp (X.w i0) := Real.exp_le_exp.mpr (hB.2.2.1 i0)
      _ = BFirst K0 hK0 X hX := rfl
  refine ⟨hdis, hf, ?_⟩
  intro i p hp
  have hm : X.w i0 ≤ X.w i := hmono (show i0 ≤ i by exact Nat.zero_le _)
  exact (Real.exp_le_exp.mpr hm).trans_lt (prime_band hB i p hp).2.1

lemma tuple_coprime {X : Data} (ν : ℤ)
    (hν : ν ≠ 0) (hf : ∀ i : Fin X.K, ∀ p ∈ P X i, |(ν : ℝ)| < (p : ℝ))
    (a : Tup X) : Int.gcd (aval a : ℤ) ν = 1 := by
  have hν0 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
  have hcop : Nat.Coprime (aval a) ν.natAbs := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    have hp := (Finset.mem_filter.mp (a i).2).2
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd hν0 hd
    have hreal : ((a i).1 : ℝ) ≤ |(ν : ℝ)| := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using
        (show ((a i).1 : ℝ) ≤ (ν.natAbs : ℝ) by exact_mod_cast hle)
    exact (not_lt_of_ge hreal) (hf i (a i).1 (a i).2)
  simpa [Int.gcd_def] using hcop

lemma collision_bound (X : Data) (f v0 : ℝ) (hf : 0 < f) (hv0 : 0 < v0)
    (hV : ∀ i : Fin X.K, v0 ≤ Vb X i)
    (hdis : ∀ i j : Fin X.K, i ≠ j → Disjoint (P X i) (P X j))
    (hp : ∀ i : Fin X.K, ∀ p ∈ P X i, f < (p : ℝ)) :
    (∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)) ≤ (X.K : ℝ) / (v0 * f) := by
  classical
  have hVp : ∀ i : Fin X.K, 0 < Vb X i := fun i => hv0.trans_le (hV i)
  have hdiag : (∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
      (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)) =
      ∑ i : Fin X.K, ∑ p ∈ P X i, (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j (Ne.symm hji))]
      simp
    · simp
  rw [hdiag]
  calc
    _ ≤ ∑ i : Fin X.K, (1 / f) * (1 / v0) := by
      apply Finset.sum_le_sum
      intro i _
      have hVi := hVp i
      calc
        _ ≤ ∑ p ∈ P X i, ((1 / f) * (1 / (Vb X i * Vb X i))) * (1 / (p : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hpi
          have hp0 : 0 < (p : ℝ) := hf.trans (hp i p hpi)
          have hinv := one_div_le_one_div_of_le hf (hp i p hpi).le
          calc
            _ = (1 / (p : ℝ)) * ((1 / (Vb X i * Vb X i)) * (1 / (p : ℝ))) := by
              field_simp <;> ring
            _ ≤ (1 / f) * ((1 / (Vb X i * Vb X i)) * (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = _ := by ring
        _ = (1 / f) * (1 / Vb X i) := by
          rw [← Finset.mul_sum]
          change (1 / f * (1 / (Vb X i * Vb X i))) * Vb X i = _
          field_simp
        _ ≤ (1 / f) * (1 / v0) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv0 (hV i)) (by positivity)
    _ = (X.K : ℝ) / (v0 * f) := by simp; ring

end
end HeadGcd642
end


-- 原模块 HeadGcdLocal642
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section

open Classical in
def boxSum (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a b : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
        ((if rawQ ν a b m kk r s then 1 else 0) -
          Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b)

open Classical in
def boxAbs (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a b : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)

lemma norm_box_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ) : ‖boxSum k L A0 ν M N α β a b‖ ≤ boxAbs k L A0 ν M N α β a b := by
  classical
  unfold boxSum boxAbs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  simp only [norm_mul, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := norm_sub_le ((if rawQ ν a b m kk r s then 1 else 0) : ℂ)
    (Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b)
  have hi : ‖((if rawQ ν a b m kk r s then 1 else 0) : ℂ)‖ =
      (if rawQ ν a b m kk r s then 1 else 0 : ℝ) := by split_ifs <;> simp
  rw [hi] at ht
  have haux : (0 : ℝ) ≤
      if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
        then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  classical
  unfold sig
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ n.primeFactors, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)
    _ = 1 := by simp

lemma eta_support (k : Kern) (hY : 0 < k.Y)
    (hsupp : ∀ u, u < 1 ∨ 4 < u → k.η u = 0)
    (a : ℕ) (ha : k.η ((a : ℝ) / k.Y) ≠ 0) :
    k.Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * k.Y := by
  have hlo : 1 ≤ (a : ℝ) / k.Y := le_of_not_gt (fun h => ha (hsupp _ (Or.inl h)))
  have hhi : (a : ℝ) / k.Y ≤ 4 := le_of_not_gt (fun h => ha (hsupp _ (Or.inr h)))
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hY).mp hlo
  · exact (div_le_iff₀ hY).mp hhi

open Classical in
def badPairs (X : Data) (Y : ℝ) : Finset (Tup X × Tup X) :=
  Finset.univ.filter (fun ab => ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
    (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)

open Classical in
def pairTerm (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) (a b : Tup X) : ℂ :=
  if Nat.Coprime (aval a) (aval b) then 0 else
    sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
      ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        boxSum k L A0 ν M N α β (aval a) (aval b)

lemma normalized_bound (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N ηm R : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (hY : 0 < k.Y) (hR : 0 ≤ R)
    (hξ : ∀ p, ‖ξ p‖ ≤ 1) (hη : ∀ u, |k.η u| ≤ ηm)
    (hsupp : ∀ u, u < 1 ∨ 4 < u → k.η u = 0)
    (hbox : ∀ a b : Tup X,
      k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) ≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R) :
    ‖gcdSum X k L A0 ν M N ξ α β‖ ≤
      (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) * ηm ^ 2 * R := by
  classical
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hterm (a b : Tup X) : ‖pairTerm X k L A0 ν M N ξ α β a b‖ ≤
      if (a, b) ∈ badPairs X k.Y then ηm ^ 2 * R else 0 := by
    by_cases hcp : Nat.Coprime (aval a) (aval b)
    · simp only [pairTerm, ite_eq_left hcp, norm_zero]
      split_ifs <;> positivity
    by_cases he : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
    · simp only [pairTerm, ite_eq_right hcp, he, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
      split_ifs <;> positivity
    have ha := eta_support k hY hsupp (aval a) (left_ne_zero_of_mul he)
    have hb := eta_support k hY hsupp (aval b) (right_ne_zero_of_mul he)
    have hab : (a, b) ∈ badPairs X k.Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp, ha.2, hb.2⟩
    rw [ite_eq_left hab]
    unfold pairTerm
    rw [ite_eq_right hcp]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hs : ‖sig ξ (aval a)‖ * ‖sig ξ (aval b)‖ ≤ 1 := by
      nlinarith [sig_norm_le ξ hξ (aval a), sig_norm_le ξ hξ (aval b),
        norm_nonneg (sig ξ (aval a)), norm_nonneg (sig ξ (aval b)),
        mul_le_mul (sig_norm_le ξ hξ (aval a)) (sig_norm_le ξ hξ (aval b))
          (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    have heη : |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
      rw [abs_mul]
      nlinarith [mul_le_mul (hη ((aval a : ℝ) / k.Y)) (hη ((aval b : ℝ) / k.Y))
        (abs_nonneg _) hη0]
    calc
      _ ≤ 1 * ηm ^ 2 * R := by
        apply mul_le_mul
        · exact mul_le_mul hs (by simpa only [abs_mul] using heη) (by positivity) (by norm_num)
        · exact hbox a b he
        · exact norm_nonneg _
        · positivity
      _ = _ := by ring
  have hp : 0 ≤ ∏ i : Fin X.K, Vb X i ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have heq : gcdSum X k L A0 ν M N ξ α β =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ ab : Tup X × Tup X, pairTerm X k L A0 ν M N ξ α β ab.1 ab.2 := by
    rw [Fintype.sum_prod_type]
    rfl
  calc
    _ = (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
        ‖∑ ab : Tup X × Tup X, pairTerm X k L A0 ν M N ξ α β ab.1 ab.2‖ := by
      rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
        (∑ ab : Tup X × Tup X, if ab ∈ badPairs X k.Y then ηm ^ 2 * R else 0) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => hterm ab.1 ab.2)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [mul_assoc]

end
end HeadGcd642
end


-- 原模块 HeadGcdMain642
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section

theorem main (hPB : EngineHeadPlan.PairBound) (hPC : EngineHeadPlan.PairCount) :
    EngineHeadPlan.GcdBound := by
  classical
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ
    _hsmooth _hcompact hψbound hψcut hplateau hν hc hκ hθ hθκ hE hA _hKsum hflat hcY hcθ hv0
  have hA0 : 0 ≤ A0 := by linarith
  have hC : 1 ≤ Cflat := by
    have hKr : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
    linarith
  have hθhalf : θ ≤ 1 / 2 := by linarith
  have hψm : 1 ≤ ψm := by
    have hh := hψbound 0
    rw [hplateau 0 (by norm_num)] at hh
    simpa only [abs_one] using hh
  have hT : 0 ≤ T0 := by
    by_contra ht
    have hh := hψcut 0 (by simpa only [abs_zero] using lt_of_not_ge ht)
    rw [hplateau 0 (by norm_num)] at hh
    norm_num at hh
  let q : ℝ := |(ν : ℝ)|
  let B0 : ℝ := 120 + 16 * ψm * (2 * T0 * q + 1)
  have hq : 0 ≤ q := abs_nonneg _
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  refine ⟨5488 * ηm ^ 2 * B0 * (K0 : ℝ) / v0, Real.exp (2 + 3 * q + 144 * cθ ^ 2), ?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hRoot _hJ hV hM hN hMN hξ hαsupp hαnorm hβsupp hβnorm
  let L : ℝ := Real.log x
  let f : ℝ := BFirst K0 hK0 X hX
  have hY : 1 ≤ k.Y := hRoot.1.2.2.2.2.1
  have hY0 : 0 < k.Y := by linarith
  have hsize := size_bounds q cθ θ x M N k.Y hq hcθ hθhalf hx hY0 hRoot.2.2.1 hM hN hMN
  obtain ⟨hL, hM0, hN0, hqMN, hY4, hlogMN, hcube⟩ := hsize
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hLlow : 2 + 3 * q + 144 * cθ ^ 2 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hqL : q < L := by nlinarith [sq_nonneg cθ]
  have hband := bands_info hRoot.1 hc hL hC
  have hf : 0 < f := Real.exp_pos _
  have hgcd : ∀ a : Tup X, Int.gcd (aval a : ℤ) ν = 1 := by
    apply tuple_coprime ν hν
    intro i p hp
    exact hqL.trans_le hband.2.1 |>.trans (hband.2.2 i p hp)
  have hcoll := collision_bound X f v0 hf hv0 hV hband.1 hband.2.2
  have hcount : (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) ≤
      16 * k.Y ^ 2 * (K0 : ℝ) / (v0 * f) := by
    calc
      _ ≤ 16 * k.Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) := (hPC X k.Y hY0.le).2
      _ ≤ 16 * k.Y ^ 2 * ((X.K : ℝ) / (v0 * f)) :=
        mul_le_mul_of_nonneg_left hcoll (by positivity)
      _ = _ := by rw [hX]; ring
  let R : ℝ := 343 * B0 * (Sa * Sb) ^ 2 * (M * N / k.Y) * L ^ (3 * A0 + 3)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hbox : ∀ a b : Tup X,
      k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) ≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R := by
    intro a b he
    have ha := eta_support k hY0 hRoot.2.2.2.2.2.1 (aval a) (left_ne_zero_of_mul he)
    have hb := eta_support k hY0 hRoot.2.2.2.2.2.1 (aval b) (right_ne_zero_of_mul he)
    have habs : boxAbs k L A0 ν M N α β (aval a) (aval b) ≤
        (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
          (120 + 16 * ψm * (2 * T0 * q + 1) * L ^ (3 * A0)) := by
      apply hPB k L A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b)
        hν hL0.le hY hT
      · simpa only [hRoot.2.2.2.2.2.2] using hψbound
      · simpa only [hRoot.2.2.2.2.2.2] using hψcut
      · exact hM0
      · exact hN0
      · exact hqMN
      · exact hY4
      · exact hαsupp
      · exact hαnorm
      · intro s hs
        exact ⟨(hβsupp s hs).1, (hβsupp s hs).2.1⟩
      · exact hβnorm
      · exact ha.1
      · exact ha.2
      · exact hb.1
      · exact hb.2
      · exact hgcd a
      · exact hgcd b
    exact (norm_box_le k L A0 ν M N α β (aval a) (aval b)).trans
      (habs.trans (envelope_bound L A0 ψm T0 q M N k.Y Sa Sb hL hA0 (by linarith)
        hT hq hM0.le hN0.le hY0 hlogMN hcube))
  have hn := normalized_bound X k L A0 ν M N ηm R ξ α β hY0 hR0 hξ
    hRoot.2.2.2.2.1 hRoot.2.2.2.2.2.1 hbox
  calc
    ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
        (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((badPairs X k.Y).card : ℝ) * ηm ^ 2 * R := hn
    _ ≤ (16 * k.Y ^ 2 * (K0 : ℝ) / (v0 * f)) * ηm ^ 2 * R := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) hR0
    _ = (5488 * ηm ^ 2 * B0 * (K0 : ℝ) / v0) * (k.Y * M * N) * (Sa * Sb) ^ 2 *
        Real.log x ^ (3 * A0 + 3) * (BFirst K0 hK0 X hX)⁻¹ := by
      dsimp [R, L, f]
      field_simp
      <;> ring

end
end HeadGcd642
end


-- 原模块 WIns636A
section
/-!
# WIns (the paper lines 1031-1035): helper lemmas

Fresh namespace `WIns636`. The frozen file `HeadPlan602` is imported by name and nothing it defines is
restated. These lemmas are used by `WIns636Main.main : PairBound → PairCount → WIns`.

* `supp_bounds` : `η = 0` off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`.
* `norm_sig` : `‖σ(n)‖ = 1` for `σ` unimodular at every natural.
* `point_le`, `dprim_le` : for coprime `a, b`, `‖Dprim(a,b)‖ ≤ ηm² · (the PairBound box sum)`.
* `one_sub_w_le` : from `WIn`, if every band prime is `≥ f > 0` and `0 < v0 ≤ V_i`, then
 `1 - w(a,b) ≤ K ((J² + 3J)/2) / (f v0)`.
* `w_first_le` : under the spacing hypothesis of `BHyp` and `w_i ≥ 0`, `w_0 ≤ w_i` for every `i`.
* `band_gt` : every prime of band `i` exceeds `exp(w_i)` (the band description of `BHyp`).
* `gcd_aval` : a product of primes each `> |ν|` (with `ν ≠ 0`) has `Int.gcd` one with `ν`.
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- `η` vanishes off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`. -/
theorem supp_bounds (η : ℝ → ℝ) (Y n : ℝ) (hY : 0 < Y)
    (hη : ∀ x, (x < 1 ∨ 4 < x) → η x = 0) (hn : η (n / Y) ≠ 0) :
    Y ≤ n ∧ n ≤ 4 * Y := by
  have h1 : 1 ≤ n / Y := by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2 : n / Y ≤ 4 := by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1, h2⟩

/-- `‖σ(n)‖ = 1` when `σ` is unimodular at every natural. -/
theorem norm_sig (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ = 1) (n : ℕ) : ‖sig σ n‖ = 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)

open Classical in
/-- One box point: for `(a,b) = 1` the primitive `Dterm` is dominated by the `PairBound` summand. -/
theorem point_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (a b : ℕ) (hab : Nat.Coprime a b)
    (m kk r s : ℤ) :
    ‖(if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0)‖ ≤
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖) := by
  have hA : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ := by positivity
  have hR : (0 : ℝ) ≤ (if rawQ ν a b m kk r s then 1 else 0) := by
    split_ifs <;> norm_num
  have hC : (0 : ℝ) ≤ (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
      then 1 else 0) := by
    split_ifs <;> norm_num
  have hH : 0 ≤ ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖ := norm_nonneg _
  by_cases hp : Int.gcd m s = 1 ∧ Int.gcd r kk = 1
  · rw [ite_eq_left hp]
    unfold Dterm
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    apply mul_le_mul_of_nonneg_left _ hA
    refine le_trans (norm_sub_le _ _) ?_
    by_cases ht : (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
    · have hc1 : (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
          then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hab, ht⟩
      rw [ite_eq_left ht, norm_one]
      linarith
    · rw [ite_eq_right ht, norm_zero]
      linarith
  · rw [ite_eq_right hp, norm_zero]
    exact mul_nonneg hA (by linarith)

open Classical in
/-- For `(a,b) = 1` and `|η| ≤ ηm`: `‖Dprim(a,b)‖ ≤ ηm²` times the `PairBound` box sum. -/
theorem dprim_le (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (M N ηm : ℝ) (a b : ℕ)
    (hab : Nat.Coprime a b) (hη : ∀ x, |k.η x| ≤ ηm) :
    ‖Dprim k L A0 ν α β M N a b‖ ≤ ηm ^ 2 *
      (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
            ((if rawQ ν a b m kk r s then 1 else 0) +
              (if Nat.Coprime a b ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = ν * ((a : ℤ) - b)
                then 1 else 0) +
              ‖Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b‖)) := by
  unfold Dprim
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have h1 : |k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm
  refine mul_le_mul h1 ?_ (norm_nonneg _) (sq_nonneg _)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun kk _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
  exact point_le k L A0 ν α β a b hab m kk r s

/-- From `WIn`: if every band prime is at least `f > 0` and `0 < v0 ≤ V_i`, then
`1 - w(a,b) ≤ K ((J² + 3J)/2) (1/(f v0))`. -/
theorem one_sub_w_le (hW : WIn) (X : Data) (a b : Tup X) (f v0 : ℝ) (hf : 0 < f) (hv0 : 0 < v0)
    (hV : ∀ i : Fin X.K, v0 ≤ Vb X i) (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, f ≤ (p : ℝ)) :
    1 - wAB X a b ≤ (X.K : ℝ) * (((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0))) := by
  obtain ⟨_, _, h⟩ := hW X a b
  refine le_trans h ?_
  have hJ : 0 ≤ (X.J : ℝ) := Nat.cast_nonneg _
  have hJJ : 0 ≤ (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos X.J with h0 | h0
    · rw [h0]
      simp
    · have h1 : (1 : ℝ) ≤ X.J := by exact_mod_cast h0
      have h2 : 0 ≤ (X.J : ℝ) - 1 := by linarith
      have h3 : 0 ≤ (X.J : ℝ) * ((X.J : ℝ) - 1) := mul_nonneg hJ h2
      linarith
  have hterm : ∀ i : Fin X.K,
      (X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
          (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2 ≤
        ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) := by
    intro i
    have hVi : 0 < Vb X i := lt_of_lt_of_le hv0 (hV i)
    have hone : ∀ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) ≤ 1 / (f * v0) := by
      intro p hp
      apply one_div_le_one_div_of_le (mul_pos hf hv0)
      exact mul_le_mul (hP i p hp) (hV i) hv0.le (le_trans hf.le (hP i p hp))
    have ha := hone _ (a i).2
    have hb := hone _ (b i).2
    have hsum1 : ∑ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) = 1 := by
      have h1 : ∑ p ∈ P X i, 1 / ((p : ℝ) * Vb X i) = (∑ p ∈ P X i, (1 : ℝ) / p) / Vb X i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_div]
      rw [h1]
      exact div_self hVi.ne'
    have hsq : ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2 ≤ 1 / (f * v0) := by
      calc ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2
          ≤ ∑ p ∈ P X i, 1 / (f * v0) * (1 / ((p : ℝ) * Vb X i)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le hf (hP i p hp)
            have h2 : 0 ≤ 1 / ((p : ℝ) * Vb X i) := by positivity
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hone p hp) h2
        _ = 1 / (f * v0) := by rw [← Finset.mul_sum, hsum1, mul_one]
    have e1 := mul_le_mul_of_nonneg_left (add_le_add ha hb) hJ
    have e2 := mul_le_mul_of_nonneg_left hsq hJJ
    have e3 : (X.J : ℝ) * (1 / (f * v0) + 1 / (f * v0)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * (1 / (f * v0)) =
        ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) := by ring
    linarith
  calc _ ≤ ∑ i : Fin X.K, ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (f * v0)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Under the spacing hypothesis of `BHyp` (`c ≥ 2`) and `w_i ≥ 0`, the zeroth band parameter is the
least: `w_0 ≤ w_i` for every `i`, where `0` is the index used by `BFirst`. -/
theorem w_first_le (K0 : ℕ) (hK0 : 1 ≤ K0) (c : ℝ) (X : Data) (hX : X.K = K0) (hc : 2 ≤ c)
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hw0 : ∀ i : Fin X.K, 0 ≤ X.w i) :
    ∀ i : Fin X.K, X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) ≤ X.w i := by
  have key : ∀ n : ℕ, ∀ hn : n < X.K,
      X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0)) ≤ X.w ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact le_of_eq (congrArg X.w (Fin.ext rfl))
    | succ n ih =>
      intro hn
      have hn' : n < X.K := by omega
      have h1 := ih hn'
      have h2 := hsp ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
      have h3 := hw0 ⟨n, hn'⟩
      have h4 : X.w ⟨n, hn'⟩ ≤ 8 * c * X.w ⟨n, hn'⟩ := by nlinarith
      linarith
  intro i
  exact key i.1 i.2

/-- Every prime of band `i` exceeds `exp(w_i)`, from the band description of `BHyp`. -/
theorem band_gt (X : Data) (c : ℝ)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) : Real.exp (X.w i) < (p : ℝ) := by
  have h1 : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  rw [hband i] at h1
  exact (Finset.mem_filter.mp h1).2.2

/-- A product of one prime from each band, each prime larger than `|ν|`, is coprime to `ν ≠ 0`. -/
theorem gcd_aval (X : Data) (a : Tup X) (ν : ℤ) (hν : ν ≠ 0)
    (hbig : ∀ i : Fin X.K, |(ν : ℝ)| < ((a i).1 : ℝ)) :
    Int.gcd (aval a : ℤ) ν = 1 := by
  have hcop : Nat.Coprime (aval a) ν.natAbs := by
    unfold aval
    refine Nat.Coprime.prod_left fun i _ => ?_
    have hp : (a i).1.Prime := (Finset.mem_filter.mp (a i).2).2
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have hpos : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
    have hle : (a i).1 ≤ ν.natAbs := Nat.le_of_dvd hpos hd
    have hle' : ((a i).1 : ℝ) ≤ (ν.natAbs : ℝ) := by exact_mod_cast hle
    have hcast : (ν.natAbs : ℝ) = |(ν : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [hbig i]
  show Nat.gcd (aval a : ℤ).natAbs ν.natAbs = 1
  rw [Int.natAbs_natCast]
  exact hcop

end WIns636
end


-- 原模块 WIns636B
section
/-!
# WIns (the paper lines 1031-1035): regime and counting lemmas

Fresh namespace `WIns636`; the frozen `HeadPlan602` is imported (through `WIns636A`) by name, and nothing
it defines is restated.

* `regime` : for `x ≥ exp(1 + 3|ν| + 144 cθ²)`, `L = log x`: `1 + 3|ν| ≤ L`, `M, N > 0`,
 `L/3 ≤ log MN ≤ 2L`, `|ν| < MN`, `Y⁴ ≤ MN` (from `log Y ≤ cθ L^θ`, `2θ ≤ 1`).
* `jbound` : `0 ≤ J ≤ L^κ`, `L ≥ 1`, `2κ ≤ 1` give `J ≤ L` and `J² ≤ L`.
* `band_facts` : under `BHyp`'s band description and spacing, `Cflat ≥ 1`, `L ≥ 1`: every band prime is
 `≥ BFirst` and `> L`.
* `weight_le` : from `WIn`, `0 ≤ 1 - w ≤ 2 K0 L / (f v0)`.
* `bnd_le` : the `PairBound` right side is at most `(Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`.
* `final_eq` : `16 Y² (W (ηm² B')) = C (Y M N) (Sa Sb)² L^{3A0+4} f⁻¹`.
* `sum_le` : a `V`-normalized double sum over `Tup X` whose terms are bounded by `c0` on the pairs
 `a, b ≤ 4Y` and vanish elsewhere is at most `16 Y² c0`, by `PairCount (i)`.
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- The size facts in the regime `x ≥ exp(1 + 3|ν| + 144 cθ²)`. -/
theorem regime (ν : ℤ) (θ cθ x M N Y : ℝ) (hθ2 : θ + θ ≤ 1)
    (hx : Real.exp (1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2) ≤ x)
    (hM : x ^ (1 / 6 : ℝ) ≤ M) (hN : x ^ (1 / 6 : ℝ) ≤ N) (hMN : M * N ≤ x ^ (2 : ℝ))
    (hY1 : 1 ≤ Y) (hlogY : Real.log Y ≤ cθ * Real.log x ^ θ) :
    1 + 3 * |(ν : ℝ)| ≤ Real.log x ∧ 0 < M ∧ 0 < N ∧ Real.log x / 3 ≤ Real.log (M * N) ∧
      Real.log (M * N) ≤ 2 * Real.log x ∧ |(ν : ℝ)| < M * N ∧ Y ^ 4 ≤ M * N := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hcθ2 : 0 ≤ cθ ^ 2 := sq_nonneg _
  have hνabs : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hx6 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hM0 : 0 < M := lt_of_lt_of_le hx6 hM
  have hN0 : 0 < N := lt_of_lt_of_le hx6 hN
  have hMN0 : 0 < M * N := mul_pos hM0 hN0
  have hlogx6 : Real.log (x ^ (1 / 6 : ℝ)) = 1 / 6 * Real.log x := Real.log_rpow hxpos _
  have hlogM : 1 / 6 * Real.log x ≤ Real.log M := by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hM
  have hlogN : 1 / 6 * Real.log x ≤ Real.log N := by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hN
  have hlogMN : Real.log (M * N) = Real.log M + Real.log N := Real.log_mul hM0.ne' hN0.ne'
  have hlogMN_lo : Real.log x / 3 ≤ Real.log (M * N) := by
    rw [hlogMN]
    linarith
  have hlogMN_hi : Real.log (M * N) ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log hMN0 hMN
    rwa [Real.log_rpow hxpos] at h1
  have hνMN : |(ν : ℝ)| < M * N := by
    have h1 : Real.log (M * N) + 1 ≤ M * N := by
      have h2 := Real.add_one_le_exp (Real.log (M * N))
      rwa [Real.exp_log hMN0] at h2
    linarith
  have hY4 : Y ^ 4 ≤ M * N := by
    have hu : Real.log x ^ θ * Real.log x ^ θ ≤ Real.log x := by
      rw [← Real.rpow_add hL0]
      calc Real.log x ^ (θ + θ) ≤ Real.log x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hθ2
        _ = Real.log x := Real.rpow_one _
    have h144 : 144 * cθ ^ 2 ≤ Real.log x := by linarith
    have h12 : 12 * cθ * Real.log x ^ θ ≤ Real.log x := by
      nlinarith [sq_nonneg (12 * cθ - Real.log x ^ θ)]
    have hlog4 : Real.log (Y ^ 4) ≤ Real.log (M * N) := by
      rw [Real.log_pow]
      push_cast
      linarith
    have hY0 : 0 < Y ^ 4 := by positivity
    exact (Real.log_le_log_iff hY0 hMN0).mp hlog4
  exact ⟨by linarith, hM0, hN0, hlogMN_lo, hlogMN_hi, hνMN, hY4⟩

/-- `0 ≤ J ≤ L^κ`, `L ≥ 1` and `2κ ≤ 1` give `J ≤ L` and `J² ≤ L`. -/
theorem jbound (J L κ : ℝ) (hJ0 : 0 ≤ J) (hJL : J ≤ L ^ κ) (hL1 : 1 ≤ L) (hκ2 : κ + κ ≤ 1)
    (hκ : 0 < κ) : J ≤ L ∧ J ^ 2 ≤ L := by
  have hL0 : 0 < L := by linarith
  have h1 : J ^ 2 ≤ (L ^ κ) ^ 2 := pow_le_pow_left₀ hJ0 hJL 2
  have h2 : (L ^ κ) ^ 2 ≤ L := by
    rw [sq, ← Real.rpow_add hL0]
    calc L ^ (κ + κ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hκ2
      _ = L := Real.rpow_one _
  have h3 : L ^ κ ≤ L := by
    calc L ^ κ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L := Real.rpow_one _
  exact ⟨le_trans hJL h3, le_trans h1 h2⟩

/-- Under `BHyp`'s band description and spacing, with `Cflat ≥ 1` and `L ≥ 1`, every band prime is at
least `BFirst` and exceeds `L`. -/
theorem band_facts (K0 : ℕ) (hK0 : 1 ≤ K0) (c Cflat L : ℝ) (X : Data) (hX : X.K = K0) (hc : 2 ≤ c)
    (hCf1 : 1 ≤ Cflat) (hL1 : 1 ≤ L)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log L ≤ X.w i) :
    (∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX ≤ (p : ℝ)) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i, L < (p : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hw0 : ∀ i : Fin X.K, 0 ≤ X.w i := fun i =>
    le_trans (mul_nonneg (by linarith) hlogL) (hflat i)
  have hwL : ∀ i : Fin X.K, Real.log L ≤ X.w i := fun i => by
    have h1 := hflat i
    have h2 : 0 ≤ (Cflat - 1) * Real.log L := mul_nonneg (by linarith) hlogL
    linarith
  have hfirst := w_first_le K0 hK0 c X hX hc hsp hw0
  refine ⟨fun i p hp => ?_, fun i p hp => ?_⟩
  · have h1 := band_gt X c hband i p hp
    have h2 : BFirst K0 hK0 X hX ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hfirst i)
    linarith
  · have h1 := band_gt X c hband i p hp
    have h2 : L ≤ Real.exp (X.w i) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
        _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hwL i)
    linarith

/-- From `WIn`: `0 ≤ 1 - w(a,b) ≤ 2 K0 L / (f v0)` when band primes are `≥ f`, `0 < v0 ≤ V_i`,
`J ≤ L`, `J² ≤ L`. -/
theorem weight_le (hW : WIn) (K0 : ℕ) (hK0 : 1 ≤ K0) (X : Data) (hX : X.K = K0) (v0 L : ℝ)
    (hv0 : 0 < v0) (hV : ∀ i : Fin X.K, v0 ≤ Vb X i)
    (hPf : ∀ i : Fin X.K, ∀ p ∈ P X i, BFirst K0 hK0 X hX ≤ (p : ℝ))
    (hJ1 : (X.J : ℝ) ≤ L) (hJ2 : (X.J : ℝ) ^ 2 ≤ L) (a b : Tup X) :
    0 ≤ 1 - wAB X a b ∧ 1 - wAB X a b ≤ 2 * K0 * L / (BFirst K0 hK0 X hX * v0) := by
  have hf0 : 0 < BFirst K0 hK0 X hX := Real.exp_pos _
  obtain ⟨_, hw1, _⟩ := hW X a b
  refine ⟨by linarith, ?_⟩
  have h1 := one_sub_w_le hW X a b (BFirst K0 hK0 X hX) v0 hf0 hv0 hV hPf
  have hK : (X.K : ℝ) = K0 := by exact_mod_cast hX
  rw [hK] at h1
  have h2 : ((X.J : ℝ) ^ 2 + 3 * X.J) / 2 ≤ 2 * L := by linarith
  have hfv : 0 < BFirst K0 hK0 X hX * v0 := mul_pos hf0 hv0
  have h3 : 0 < 1 / (BFirst K0 hK0 X hX * v0) := by positivity
  have hK0r : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  calc 1 - wAB X a b
      ≤ (K0 : ℝ) * (((X.J : ℝ) ^ 2 + 3 * X.J) / 2 * (1 / (BFirst K0 hK0 X hX * v0))) := h1
    _ ≤ (K0 : ℝ) * (2 * L * (1 / (BFirst K0 hK0 X hX * v0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3.le) hK0r
    _ = 2 * K0 * L / (BFirst K0 hK0 X hX * v0) := by ring

/-- The `PairBound` right side against `(Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`. -/
theorem bnd_le (Sa Sb M N Y L A0 ψm T0 v : ℝ) (hMNY : 0 ≤ M * N / Y) (hL1 : 1 ≤ L)
    (hlo : 0 ≤ Real.log (M * N)) (hhi : Real.log (M * N) ≤ 2 * L) (hA0 : 0 ≤ A0)
    (hψm : 0 ≤ ψm) (hT0 : 0 ≤ T0) (hv : 0 ≤ v) :
    (Sa * Sb) ^ 2 * (M * N / Y) * (5 + Real.log (M * N)) ^ 3 *
        (120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0)) ≤
      (Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ 3) *
        ((120 + 16 * ψm * (2 * T0 * v + 1)) * L ^ (3 * A0)) := by
  have h5 : 0 ≤ 5 + Real.log (M * N) := by linarith
  have h7 : 5 + Real.log (M * N) ≤ 7 * L := by linarith
  have h3 : (5 + Real.log (M * N)) ^ 3 ≤ 343 * L ^ 3 := by
    calc (5 + Real.log (M * N)) ^ 3 ≤ (7 * L) ^ 3 := pow_le_pow_left₀ h5 h7 3
      _ = 343 * L ^ 3 := by ring
  have hLA1 : 1 ≤ L ^ (3 * A0) := Real.one_le_rpow hL1 (by linarith)
  have hQ : 0 ≤ 16 * ψm * (2 * T0 * v + 1) := by
    have : 0 ≤ 2 * T0 * v + 1 := by
      have := mul_nonneg hT0 hv
      linarith
    have h16 : 0 ≤ 16 * ψm := by linarith
    exact mul_nonneg h16 this
  have hP : 120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) ≤
      (120 + 16 * ψm * (2 * T0 * v + 1)) * L ^ (3 * A0) := by
    nlinarith
  have hP1 : 0 ≤ 120 + 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) := by
    have : 0 ≤ 16 * ψm * (2 * T0 * v + 1) * L ^ (3 * A0) := mul_nonneg hQ (by linarith)
    linarith
  have hSS : 0 ≤ (Sa * Sb) ^ 2 * (M * N / Y) := mul_nonneg (sq_nonneg _) hMNY
  have hL3 : 0 ≤ 343 * L ^ 3 := by
    have : 0 ≤ L := by linarith
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hSS) hP hP1 (mul_nonneg hSS hL3)

/-- The final algebra. -/
theorem final_eq (K0 ηm P0 v0 Y M N Sa Sb L A0 f : ℝ) (hY : 0 < Y) (hL : 0 < L) (hf : 0 < f)
    (hv0 : 0 < v0) :
    16 * Y ^ 2 * (2 * K0 * L / (f * v0) *
        (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / Y) * (343 * L ^ 3) * (P0 * L ^ (3 * A0))))) =
      10976 * K0 * ηm ^ 2 * P0 / v0 * (Y * M * N) * (Sa * Sb) ^ 2 * L ^ (3 * A0 + 4) * f⁻¹ := by
  have hLpow : L ^ (3 * A0 + 4) = L ^ (3 * A0) * L ^ (4 : ℕ) := by
    rw [Real.rpow_add hL, Real.rpow_ofNat]
  rw [hLpow]
  field_simp
  ring

open Classical in
/-- A `V`-normalized double sum over `Tup X`, with terms bounded by `c0` on the pairs `a, b ≤ 4Y` and
zero elsewhere, is at most `16 Y² c0` (`PairCount (i)`). -/
theorem sum_le (hPC : EngineHeadPlan.PairCount) (X : Data) (Y c0 : ℝ) (hY : 0 ≤ Y) (hc0 : 0 ≤ c0)
    (hV : ∀ i : Fin X.K, 0 < Vb X i) (F : Tup X → Tup X → ℂ)
    (hF : ∀ a b : Tup X, ‖F a b‖ ≤
      if (aval a : ℝ) ≤ 4 * Y ∧ (aval b : ℝ) ≤ 4 * Y then c0 else 0) :
    ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ * ∑ a : Tup X, ∑ b : Tup X, F a b‖ ≤
      16 * Y ^ 2 * c0 := by
  have hPi : 0 < (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) :=
    Finset.prod_pos fun i _ => pow_pos (hV i) 2
  have hcount := (hPC X Y hY).1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPi]
  have hsum : ‖∑ a : Tup X, ∑ b : Tup X, F a b‖ ≤
      ((Finset.univ.filter (fun ab : Tup X × Tup X =>
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0 := by
    calc ‖∑ a : Tup X, ∑ b : Tup X, F a b‖
        ≤ ∑ a : Tup X, ∑ b : Tup X,
            (if (aval a : ℝ) ≤ 4 * Y ∧ (aval b : ℝ) ≤ 4 * Y then c0 else 0) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
          exact hF a b
      _ = ((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0 := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
  calc (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ‖∑ a : Tup X, ∑ b : Tup X, F a b‖
      ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
          (((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) * c0) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hPi.le)
    _ = ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ *
          ((Finset.univ.filter (fun ab : Tup X × Tup X =>
            (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ)) * c0 := by ring
    _ ≤ 16 * Y ^ 2 * c0 := mul_le_mul_of_nonneg_right hcount hc0

end WIns636
end


-- 原模块 WIns636Main
section
/-!
# WIns (the paper lines 1031-1035) from PairBound and PairCount: proof of the frozen
`EngineHeadPlan.WIns`

Fresh namespace `WIns636`; the frozen file `HeadPlan602` is imported (through `WIns636A`, `WIns636B`) by
name, and nothing it defines is restated. The frozen `EngineHeadPlan.PairBound` and
`EngineHeadPlan.PairCount` are hypotheses of the theorem, in this order
(`pg lean n69 --uses n66 --uses n70`). `WIn` is the antecedent of `WIns` itself.

Constants, chosen after all fixed parameters and before all varying data:
`P0 = 120 + 16 ψm (2 T0 |ν| + 1)`, `C = 10976 K0 ηm² P0 / v0`, `x0 = exp(1 + 3|ν| + 144 cθ²)`.
For `x ≥ x0` and `L = log x`:
* `L ≥ 1 + 3|ν|`, `M, N > 0`, `L/3 ≤ log MN ≤ 2L`, `|ν| < MN`, `Y⁴ ≤ MN` (`regime`).
* band primes are `≥ f = BFirst` and `> L > |ν|` (`band_facts`), so `gcd(a, ν) = 1` (`gcd_aval`).
* `WIn` with `J ≤ L`, `J² ≤ L` (`jbound`): `0 ≤ 1 - w ≤ W = 2 K0 L / (f v0)` (`weight_le`).
* For coprime `a, b`: `Dprim = 0` unless `η(a/Y) η(b/Y) ≠ 0`, and then `Y ≤ a, b ≤ 4Y` and
 `‖Dprim‖ ≤ ηm² B` (`dprim_le`, `PairBound`),
 `B = (Sa Sb)² (MN/Y) (5 + log MN)³ (120 + 16 ψm (2T0|ν|+1) L^{3A0})`.
* The sum is at most `16 Y² W ηm² B` (`sum_le`, `PairCount (i)`); `B ≤ (Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0}`
 (`bnd_le`), and `16 Y² W ηm² (Sa Sb)² (MN/Y) 343 L³ P0 L^{3A0} = C (Y M N) (Sa Sb)² L^{3A0+4} / f`
 (`final_eq`).
-/

namespace WIns636

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

open Classical in
/-- The frozen `EngineHeadPlan.WIns`, from the frozen `PairBound` and `PairCount`. -/
theorem main (hPB : EngineHeadPlan.PairBound) (hPC : EngineHeadPlan.PairCount) :
    EngineHeadPlan.WIns := by
  intro hW ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs hψm hψT hψ4 hν hc hκ hθ hθκ
    hE0 hA0 _hKE hCf _hcY _hcθ hv0
  -- fixed-parameter facts
  have hT0 : 0 ≤ T0 := by
    by_contra h
    have h1 : ψ 0 = 0 := hψT 0 (by rw [abs_zero]; linarith)
    have h2 : ψ 0 = 1 := hψ4 0 (by rw [abs_zero]; norm_num)
    rw [h1] at h2
    exact zero_ne_one h2
  have hψm0 : 0 ≤ ψm := le_trans (abs_nonneg _) (hψm 0)
  have hνabs : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hK0r : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hCf1 : 1 ≤ Cflat := by linarith
  have hθ2 : θ + θ ≤ 1 := by linarith
  have hκ2 : κ + κ ≤ 1 := by linarith
  have hA00 : 0 ≤ A0 := by linarith
  refine ⟨10976 * K0 * ηm ^ 2 * (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1)) / v0,
    Real.exp (1 + 3 * |(ν : ℝ)| + 144 * cθ ^ 2), ?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR _hJ hV hM hN hMN hσ hα hSa hβ hSb
  obtain ⟨hBH, _hcw, hlogY, _hcmp, hηm, hηs, hψeq⟩ := hR
  obtain ⟨hband, hsp, hflat, hJL, hY1, _hfY⟩ := hBH
  obtain ⟨hL, hM0, hN0, hlo, hhi, hνMN, hY4⟩ := regime ν θ cθ x M N k.Y hθ2 hx hM hN hMN hY1 hlogY
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hY0 : 0 < k.Y := by linarith
  have hηm0 : 0 ≤ ηm := le_trans (abs_nonneg _) (hηm 0)
  have hf0 : 0 < BFirst K0 hK0 X hX := Real.exp_pos _
  obtain ⟨hPf, hPL⟩ := band_facts K0 hK0 c Cflat (Real.log x) X hX hc hCf1 hL1 hband hsp hflat
  have hPν : ∀ i : Fin X.K, ∀ p ∈ P X i, |(ν : ℝ)| < (p : ℝ) := fun i p hp => by
    have := hPL i p hp
    linarith
  obtain ⟨hJ1, hJ2⟩ := jbound (X.J : ℝ) (Real.log x) κ (Nat.cast_nonneg _) hJL hL1 hκ2 hκ
  have hw := weight_le hW K0 hK0 X hX v0 (Real.log x) hv0 hV hPf hJ1 hJ2
  have hW0 : 0 ≤ 2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) := by
    have h1 : 0 ≤ 2 * (K0 : ℝ) * Real.log x := by positivity
    exact div_nonneg h1 (mul_pos hf0 hv0).le
  have hMNY : 0 ≤ M * N / k.Y := div_nonneg (mul_pos hM0 hN0).le hY0.le
  have hlo' : 0 ≤ Real.log (M * N) := by linarith
  -- the `PairBound` right side and its comparison
  have hB := bnd_le Sa Sb M N k.Y (Real.log x) A0 ψm T0 |(ν : ℝ)| hMNY hL1 hlo' hhi hA00 hψm0 hT0
    hνabs
  have hBnd0 : 0 ≤ (Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
      (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0)) := by
    have hLA : 0 ≤ Real.log x ^ (3 * A0) := Real.rpow_nonneg hL0.le _
    have h5 : 0 ≤ 5 + Real.log (M * N) := by linarith
    have hP1 : 0 ≤ 120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0) := by
      have h1 : 0 ≤ 2 * T0 * |(ν : ℝ)| + 1 := by
        have := mul_nonneg hT0 hνabs
        linarith
      have h2 : 0 ≤ 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0) :=
        mul_nonneg (mul_nonneg (by linarith) h1) hLA
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hMNY) (pow_nonneg h5 3)) hP1
  -- per pair
  have hpair : ∀ a b : Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) * ((1 - wAB X a b : ℝ) : ℂ) *
            Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
        else 0)‖ ≤
        (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then
          2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) *
            (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
              (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0))))
        else 0) := by
    intro a b
    have hc0 : 0 ≤ 2 * K0 * Real.log x / (BFirst K0 hK0 X hX * v0) *
        (ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
          (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0)))) :=
      mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)
    by_cases hab : Nat.Coprime (aval a) (aval b)
    · rw [ite_eq_left hab]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_sig σ hσ, norm_sig σ hσ,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw a b).1, one_mul, one_mul]
      by_cases hE : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
      · have hD : Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b) = 0 := by
          unfold Dprim
          rw [hE]
          simp
        rw [hD, norm_zero, mul_zero]
        split_ifs
        · exact hc0
        · exact le_refl 0
      · have ha := supp_bounds k.η k.Y (aval a : ℝ) hY0 hηs (left_ne_zero_of_mul hE)
        have hb := supp_bounds k.η k.Y (aval b : ℝ) hY0 hηs (right_ne_zero_of_mul hE)
        rw [ite_eq_left ⟨ha.2, hb.2⟩]
        have hD := dprim_le k (Real.log x) A0 ν α β M N ηm (aval a) (aval b) hab hηm
        have hPBab := hPB k (Real.log x) A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b) hν hL0.le
          hY1 hT0 (by intro u; rw [hψeq]; exact hψm u) (by intro u hu; rw [hψeq]; exact hψT u hu)
          hM0 hN0 hνMN hY4 hα hSa (fun s hs => ⟨(hβ s hs).1, (hβ s hs).2.1⟩) hSb
          ha.1 ha.2 hb.1 hb.2 (gcd_aval X a ν hν (fun i => hPν i _ (a i).2))
          (gcd_aval X b ν hν (fun i => hPν i _ (b i).2))
        have h1 : ‖Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)‖ ≤
            ηm ^ 2 * ((Sa * Sb) ^ 2 * (M * N / k.Y) * (5 + Real.log (M * N)) ^ 3 *
              (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1) * Real.log x ^ (3 * A0))) :=
          le_trans hD (mul_le_mul_of_nonneg_left hPBab (sq_nonneg _))
        exact mul_le_mul (hw a b).2 h1 (norm_nonneg _) hW0
    · rw [ite_eq_right hab, norm_zero]
      split_ifs
      · exact hc0
      · exact le_refl 0
  -- the sum
  have hVpos : ∀ i : Fin X.K, 0 < Vb X i := fun i => lt_of_lt_of_le hv0 (hV i)
  have hS := sum_le hPC X k.Y _ hY0.le
    (mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)) hVpos _ hpair
  refine le_trans hS ?_
  rw [← final_eq K0 ηm (120 + 16 * ψm * (2 * T0 * |(ν : ℝ)| + 1)) v0 k.Y M N Sa Sb (Real.log x) A0
    (BFirst K0 hK0 X hX) hY0 hL0 hf0 hv0]
  have hY2 : 0 ≤ 16 * k.Y ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) hW0) hY2

end WIns636
end


-- 原模块 DiscCnt650
section
/-!
# DiscT0Bound (n83), counting part: a copy of the unit counting file in the fresh namespace
`DiscCnt650`

* `tau_mul_le` : `τ(mn) ≤ τ(m) τ(n)`.
* `tau_aval_le` : `τ(aval a) ≤ 2^K` (K prime coordinates, repeats allowed).
* `count_le` : for coprime `A ≥ 1`, `B`, the number of box positions with `B m k - A r s = 0`
 is at most `∑_{1 ≤ j ≤ T} τ(Aj) τ(Bj)` whenever every `j` with `A j ≤ p q` is `≤ T`.
-/

namespace DiscCnt650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

theorem tau_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem tau_prod_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Prime) : (∏ i ∈ s, f i).divisors.card ≤ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hp : (f i).Prime := hf i (Finset.mem_insert_self i s)
    have h2 : (f i).divisors.card = 2 := by
      rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    calc ((f i) * ∏ j ∈ s, f j).divisors.card
        ≤ (f i).divisors.card * (∏ j ∈ s, f j).divisors.card := tau_mul_le _ _
      _ ≤ 2 * 2 ^ s.card := by rw [h2]; exact Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ s.card * 2 := by ring

theorem tau_aval_le (X : Data) (a : Tup X) : (aval a).divisors.card ≤ 2 ^ X.K := by
  have hpr : ∀ i ∈ (Finset.univ : Finset (Fin X.K)), ((a i).1).Prime := by
    intro i _
    have h := (a i).2
    simp only [P, Finset.mem_filter] at h
    exact h.2
  have := tau_prod_le (Finset.univ : Finset (Fin X.K)) (fun i => (a i).1) hpr
  simpa [aval] using this

/-- Box positions with determinant zero, for a coprime pair. -/
theorem count_le (A B : ℕ) (hcop : Nat.Coprime A B) (hA : 1 ≤ A) (p q : ℤ) (T : ℕ)
    (hT : ∀ j : ℕ, (A : ℤ) * (j : ℤ) ≤ p * q → j ≤ T) :
    (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤
    ∑ j ∈ Finset.Icc 1 T, ((A * j).divisors.card : ℝ) * ((B * j).divisors.card : ℝ) := by
  classical
  set box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (1 : ℤ) p ×ˢ (Finset.Icc (1 : ℤ) q ×ˢ (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (1 : ℤ) q))
    with hbox
  set S := box.filter
    (fun x : ℤ × ℤ × ℤ × ℤ => (B : ℤ) * x.1 * x.2.1 - (A : ℤ) * x.2.2.1 * x.2.2.2 = 0) with hS
  have hsum : (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [hS, ← Finset.sum_boole, hbox]
    simp only [Finset.sum_product]
  rw [hsum]
  have hApos : (0 : ℤ) < A := by exact_mod_cast hA
  have hcopZ : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  let jf : ℤ × ℤ × ℤ × ℤ → ℕ := fun x => (x.1 * x.2.1).toNat / A
  -- the key facts at a position of S
  have key : ∀ x ∈ S, 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2 ∧
      x.1 * x.2.1 = (A : ℤ) * (jf x : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (jf x : ℤ) ∧
      1 ≤ jf x ∧ jf x ≤ T := by
    intro x hx
    rw [hS, Finset.mem_filter, hbox] at hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1, hmp⟩, ⟨hk1, hkq⟩, ⟨hr1, hrp⟩, ⟨hs1, hsq⟩⟩, heq⟩ := hx
    have heq' : (B : ℤ) * (x.1 * x.2.1) = (A : ℤ) * (x.2.2.1 * x.2.2.2) := by linear_combination heq
    have hdvd : (A : ℤ) ∣ x.1 * x.2.1 := by
      have h1 : (A : ℤ) ∣ (B : ℤ) * (x.1 * x.2.1) := ⟨x.2.2.1 * x.2.2.2, heq'⟩
      exact hcopZ.dvd_of_dvd_mul_left h1
    obtain ⟨c, hc⟩ := hdvd
    have hmk : 0 < x.1 * x.2.1 := by positivity
    have hcpos : 0 < c := by
      by_contra h
      have h : c ≤ 0 := not_lt.mp h
      have : (A : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le h
      linarith
    have hjf : jf x = c.toNat := by
      show (x.1 * x.2.1).toNat / A = c.toNat
      rw [hc]
      have h2 : ((A : ℤ) * c).toNat = A * c.toNat := by
        have h3 : (((A * c.toNat : ℕ) : ℤ)) = (A : ℤ) * c := by
          push_cast
          rw [Int.toNat_of_nonneg hcpos.le]
        rw [← h3, Int.toNat_natCast]
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    have hcj : (jf x : ℤ) = c := by rw [hjf]; exact Int.toNat_of_nonneg hcpos.le
    refine ⟨hm1, hk1, hr1, hs1, by rw [hcj]; exact hc, ?_, ?_, ?_⟩
    · rw [hcj]
      have h1 : (A : ℤ) * (x.2.2.1 * x.2.2.2) = (A : ℤ) * ((B : ℤ) * c) := by
        rw [← heq', hc]; ring
      exact mul_left_cancel₀ hApos.ne' h1
    · have : (1 : ℤ) ≤ (jf x : ℤ) := by rw [hcj]; omega
      exact_mod_cast this
    · apply hT
      rw [hcj, ← hc]
      exact mul_le_mul hmp hkq (by omega) (by omega)
  have hmaps : Set.MapsTo jf (S : Set (ℤ × ℤ × ℤ × ℤ)) (Finset.Icc 1 T : Set ℕ) := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := key x hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  let g : ℤ × ℤ × ℤ × ℤ → ℕ × ℕ := fun x => (x.1.toNat, x.2.2.1.toNat)
  have hfib : ∀ x ∈ S.filter (fun x => jf x = j), 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧
      1 ≤ x.2.2.2 ∧ x.1 * x.2.1 = (A : ℤ) * (j : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (j : ℤ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := key x hx.1
    rw [hx.2] at h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hcard : (S.filter (fun x => jf x = j)).card ≤
      ((A * j).divisors ×ˢ (B * j).divisors).card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfib x hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors]
      have e1 : ((x.1.toNat : ℕ) : ℤ) = x.1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((x.2.1.toNat : ℕ) : ℤ) = x.2.1 := Int.toNat_of_nonneg (by omega)
      have e3 : ((x.2.2.1.toNat : ℕ) : ℤ) = x.2.2.1 := Int.toNat_of_nonneg (by omega)
      have e4 : ((x.2.2.2.toNat : ℕ) : ℤ) = x.2.2.2 := Int.toNat_of_nonneg (by omega)
      have hA' : A * j = x.1.toNat * x.2.1.toNat := by
        have : ((A * j : ℕ) : ℤ) = ((x.1.toNat * x.2.1.toNat : ℕ) : ℤ) := by
          push_cast; rw [e1, e2, h5]
        exact_mod_cast this
      have hB' : B * j = x.2.2.1.toNat * x.2.2.2.toNat := by
        have : ((B * j : ℕ) : ℤ) = ((x.2.2.1.toNat * x.2.2.2.toNat : ℕ) : ℤ) := by
          push_cast; rw [e3, e4, h6]
        exact_mod_cast this
      have p1 : 0 < x.1.toNat := Int.lt_toNat.mpr (by omega)
      have p2 : 0 < x.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p3 : 0 < x.2.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p4 : 0 < x.2.2.2.toNat := Int.lt_toNat.mpr (by omega)
      have hpos1 : 0 < x.1.toNat * x.2.1.toNat := Nat.mul_pos p1 p2
      have hpos2 : 0 < x.2.2.1.toNat * x.2.2.2.toNat := Nat.mul_pos p3 p4
      refine ⟨⟨⟨x.2.1.toNat, hA'⟩, by rw [hA']; exact hpos1.ne'⟩,
        ⟨⟨x.2.2.2.toNat, hB'⟩, by rw [hB']; exact hpos2.ne'⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hfib x hx
      obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hfib y hy
      simp only [g, Prod.mk.injEq] at hxy
      obtain ⟨h1, h3⟩ := hxy
      have e1 : x.1 = y.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h1
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e3 : x.2.2.1 = y.2.2.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h3
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e2 : x.2.1 = y.2.1 := by
        have h : x.1 * x.2.1 = x.1 * y.2.1 := by rw [hx5, e1, hy5]
        exact mul_left_cancel₀ (by omega) h
      have e4 : x.2.2.2 = y.2.2.2 := by
        have h : x.2.2.1 * x.2.2.2 = x.2.2.1 * y.2.2.2 := by rw [hx6, e3, hy6]
        exact mul_left_cancel₀ (by omega) h
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard

end DiscCnt650
end


-- 原模块 Audit626Shapes
section
/-! Sharpened statements found in the unit audit. Statements only.
No inherited definition is repeated. PairCount drops only Y>=0.
DiscT0Bound drops only unimodularity, retaining every other frozen binder.
-/
namespace Audit626Shapes
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

open Classical in
def StrongPairCount : Prop :=
  ∀ (X : Data) (Y : ℝ),
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤ 16 * Y ^ 2 ∧
    ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)).card : ℝ) ≤
      16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j)

 def DiscT0Bound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ a : Tup X, ∑ b : Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
                  (Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
                    Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b))
              else 0‖ ≤
          C * (M * N) * (Sa * Sb) ^ 2 * Real.log x ^ (3 * A0 + 3)

end Audit626Shapes
end


-- 原模块 DiscT0B650
section
/-!
# DiscT0Bound (n83; the paper line 947) from Prim (n60), Tau2 (n41), HnuBound (n54), PairCount (n70)

unit, fresh namespace `DiscT0B650`: the unit proof of T0Bound with the coefficient premise
`‖σ p‖ ≤ 1` in place of `‖σ p‖ = 1`; the only change is `‖sig σ n‖ ≤ 1` in place of `= 1`. Constant `C = 6912 * 4^K0 * ηm^2 * ψm`,
threshold `x0 = max x1 (4 e)` with `x1` the witness of `Prim`.
-/

namespace DiscT0B650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan

/-- The divisor-square sum up to `4MN/Y` is at most `108 MN L^3 / Y`. -/
theorem tau_sum_le (hTau : Tau2Stmt.Tau2) (x M N Y : ℝ) (hx : 4 * Real.exp 1 ≤ x) (hY : 1 ≤ Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N ≤ x ^ (2 : ℝ)) :
    (∑ j ∈ Finset.Icc 1 ⌊4 * M * N / Y⌋₊, ((j.divisors.card : ℕ) : ℝ) ^ 2) ≤
      108 * (M * N) * Real.log x ^ 3 / Y := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hMN1 : 1 ≤ M * N := by nlinarith
  have hL0 : 0 ≤ Real.log x := by linarith
  by_cases hU : 4 * M * N / Y < 1
  · have h0 : ⌊4 * M * N / Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hU
    rw [h0]
    simp only [zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    have : 0 ≤ 108 * (M * N) * Real.log x ^ 3 := by positivity
    exact div_nonneg this hY0.le
  · have hU' : 1 ≤ 4 * M * N / Y := not_lt.mp hU
    refine (hTau (4 * M * N / Y) hU').trans ?_
    have hUle : 4 * M * N / Y ≤ 4 * (M * N) := by
      rw [← mul_assoc]; exact div_le_self (by positivity) hY
    have hlogU : Real.log (4 * M * N / Y) ≤ Real.log (4 * (M * N)) :=
      Real.log_le_log (by linarith) hUle
    have hlogMN : Real.log (M * N) ≤ 2 * Real.log x := by
      have h := Real.log_le_log (by linarith) hMN
      rwa [Real.log_rpow hx0] at h
    have hlog4MN : Real.log (4 * (M * N)) = Real.log 4 + Real.log (M * N) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlogU0 : 0 ≤ Real.log (4 * M * N / Y) := Real.log_nonneg hU'
    have hb : 1 + Real.log (4 * M * N / Y) ≤ 3 * Real.log x := by linarith
    have hb0 : 0 ≤ 1 + Real.log (4 * M * N / Y) := by linarith
    have hUnn : 0 ≤ 4 * M * N / Y := by linarith
    calc 4 * M * N / Y * (1 + Real.log (4 * M * N / Y)) ^ 3
        ≤ 4 * M * N / Y * (3 * Real.log x) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 3) hUnn
      _ = 108 * (M * N) * Real.log x ^ 3 / Y := by ring

/-- `‖sig σ n‖ ≤ 1` for `σ` in the closed unit disc. -/
theorem norm_sig_le (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ ≤ 1) (n : ℕ) : ‖sig σ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hσ p)

theorem main (hPrim : EngineHeadPlan.Prim) (hTau : Tau2Stmt.Tau2) (hHnu : EngineHeadPlan.HnuBound)
    (hPC : EngineHeadPlan.PairCount) : Audit626Shapes.DiscT0Bound := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨x1, hP⟩ := hPrim ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨6912 * 4 ^ K0 * ηm ^ 2 * ψm, max x1 (4 * Real.exp 1), ?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hαs hα hβs hβ
  have hPx := hP x (le_trans (le_max_left _ _) hx) X hX k M N Sa Sb α β hR hJ hV hM hN hMN hαs hα
    hβs hβ
  have hx4 : 4 * Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hB, -, -, -, hη, hηs, hψeq⟩ := hR
  obtain ⟨-, -, -, -, hY1, -⟩ := hB
  have hY0 : 0 < k.Y := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx4
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ 4 * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hL : 1 + Real.log 4 ≤ Real.log x := by
    have h1 : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := Real.log_le_log (by positivity) hx4
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLpos : 0 < Real.log x := by linarith
  have hL0 : 0 ≤ Real.log x := hLpos.le
  have hM1 : 1 ≤ M := le_trans (Real.one_le_rpow hx1 (by norm_num)) hM
  have hN1 : 1 ≤ N := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hψm0 : 0 ≤ ψm := le_trans (abs_nonneg _) (hψm 0)
  have hηm0 : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψ1m : ∀ u, |k.ψ1 u| ≤ ψm := by rw [hψeq]; exact hψm
  have hψ1T : ∀ u, T0 < |u| → k.ψ1 u = 0 := by rw [hψeq]; exact hψT
  set L := Real.log x with hLdef
  set H0 : ℝ := ψm * (4 * L ^ (3 * A0) / k.Y) with hH0
  have hLA : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0 _
  have hH0nn : 0 ≤ H0 := by
    have : 0 ≤ 4 * L ^ (3 * A0) / k.Y := div_nonneg (by linarith) hY0.le
    exact mul_nonneg hψm0 this
  have hHnuB : ∀ a b : ℕ, ‖Hnu k L A0 ν 0 a b‖ ≤ H0 := fun a b =>
    (hHnu k L A0 ψm T0 ν 0 a b hν hL0 hY0 hψ1m hψ1T).1
  set F : ℝ := 4 ^ K0 * (108 * (M * N) * L ^ 3 / k.Y) with hF
  have hFnn : 0 ≤ F := by
    have : 0 ≤ 108 * (M * N) * L ^ 3 := by
      have : 0 ≤ M * N := by nlinarith
      positivity
    exact mul_nonneg (by positivity) (div_nonneg this hY0.le)
  set E : ℝ := ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) with hE
  have hEnn : 0 ≤ E := by positivity
  -- the per-pair bound
  have hpair : ∀ a b : Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
            (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
        else 0)‖ ≤
        E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then 1 else 0) := by
    intro a b
    by_cases hcop : Nat.Coprime (aval a) (aval b)
    · rw [ite_eq_left hcop, norm_mul, norm_mul, Complex.norm_conj]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ (norm_sig_le σ hσ _) (norm_nonneg _) (norm_sig_le σ hσ _))) ?_
      rw [hPx a b hcop, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hη0 : k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) = 0
      · rw [hη0, abs_zero, zero_mul]
        exact mul_nonneg hEnn (by split_ifs <;> norm_num)
      · have ha_ne : k.η ((aval a : ℝ) / k.Y) ≠ 0 := left_ne_zero_of_mul hη0
        have hb_ne : k.η ((aval b : ℝ) / k.Y) ≠ 0 := right_ne_zero_of_mul hη0
        have haY : k.Y ≤ (aval a : ℝ) ∧ (aval a : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) ha_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        have hbY : k.Y ≤ (aval b : ℝ) ∧ (aval b : ℝ) ≤ 4 * k.Y := by
          have h := mt (hηs _) hb_ne
          rw [not_or, not_lt, not_lt] at h
          constructor
          · have := h.1; rwa [le_div_iff₀ hY0, one_mul] at this
          · have := h.2; rwa [div_le_iff₀ hY0] at this
        rw [ite_eq_left ⟨haY.2, hbY.2⟩, mul_one]
        have habs : |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| ≤ ηm ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm0
        -- the termwise bound
        have hterm : ∀ m kk r s : ℤ,
            ‖(if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
              -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                Hnu k L A0 ν 0 (aval a) (aval b))
            else 0)‖ ≤
              (Sa * Sb) ^ 2 * H0 *
                (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
          intro m kk r s
          by_cases h1 : ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
              (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0
          · rw [ite_eq_left h1, ite_eq_left h1.2, mul_one, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, Complex.norm_conj]
            have h2 := hα m
            have h3 := hα r
            have h4 := hβ kk
            have h5 := hβ s
            have h6 := hHnuB (aval a) (aval b)
            calc ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ * ‖Hnu k L A0 ν 0 (aval a) (aval b)‖
                ≤ Sa * Sa * Sb * Sb * H0 := by
                  have hSa0 : 0 ≤ Sa := le_trans (norm_nonneg _) h2
                  have hSb0 : 0 ≤ Sb := le_trans (norm_nonneg _) h4
                  gcongr
              _ = (Sa * Sb) ^ 2 * H0 := by ring
          · rw [ite_eq_right h1, norm_zero]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) hH0nn) (by split_ifs <;> norm_num)
        -- the count
        have hT : ∀ j : ℕ, ((aval a : ℕ) : ℤ) * (j : ℤ) ≤ ⌊2 * M⌋ * ⌊2 * N⌋ →
            j ≤ ⌊4 * M * N / k.Y⌋₊ := by
          intro j hj
          apply Nat.le_floor
          have hj' : (((aval a : ℕ) : ℤ) * (j : ℤ) : ℝ) ≤ ((⌊2 * M⌋ * ⌊2 * N⌋ : ℤ) : ℝ) := by
            exact_mod_cast hj
          push_cast at hj'
          have hfM : (⌊2 * M⌋ : ℝ) ≤ 2 * M := Int.floor_le _
          have hfN : (⌊2 * N⌋ : ℝ) ≤ 2 * N := Int.floor_le _
          have hfM0 : (0 : ℝ) ≤ (⌊2 * M⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * M⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hfN0 : (0 : ℝ) ≤ (⌊2 * N⌋ : ℝ) := by
            have : (0 : ℤ) ≤ ⌊2 * N⌋ := Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hprod : (⌊2 * M⌋ : ℝ) * (⌊2 * N⌋ : ℝ) ≤ (2 * M) * (2 * N) :=
            mul_le_mul hfM hfN hfN0 (by linarith)
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [le_div_iff₀ hY0]
          have h7 : (j : ℝ) * k.Y ≤ (j : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left haY.1 hj0
          nlinarith
        have hA1 : 1 ≤ aval a := by
          have : (1 : ℝ) ≤ (aval a : ℝ) := le_trans hY1 haY.1
          exact_mod_cast this
        have hcnt := DiscCnt650.count_le (aval a) (aval b) hcop hA1 ⌊2 * M⌋ ⌊2 * N⌋
          ⌊4 * M * N / k.Y⌋₊ hT
        have htau : ∀ j : ℕ, ((aval a * j).divisors.card : ℝ) * ((aval b * j).divisors.card : ℝ) ≤
            4 ^ K0 * ((j.divisors.card : ℕ) : ℝ) ^ 2 := by
          intro j
          have ha := (DiscCnt650.tau_mul_le (aval a) j).trans
            (Nat.mul_le_mul_right _ (DiscCnt650.tau_aval_le X a))
          have hb := (DiscCnt650.tau_mul_le (aval b) j).trans
            (Nat.mul_le_mul_right _ (DiscCnt650.tau_aval_le X b))
          rw [hX] at ha hb
          have h8 : (aval a * j).divisors.card * (aval b * j).divisors.card ≤
              4 ^ K0 * j.divisors.card ^ 2 := by
            calc (aval a * j).divisors.card * (aval b * j).divisors.card
                ≤ (2 ^ K0 * j.divisors.card) * (2 ^ K0 * j.divisors.card) := Nat.mul_le_mul ha hb
              _ = 4 ^ K0 * j.divisors.card ^ 2 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
          exact_mod_cast h8
        have hcount : (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤ F := by
          refine hcnt.trans ?_
          refine (Finset.sum_le_sum (fun j _ => htau j)).trans ?_
          rw [← Finset.mul_sum, hF]
          exact mul_le_mul_of_nonneg_left (tau_sum_le hTau x M N k.Y hx4 hY1 hM1 hN1 hMN)
            (by positivity)
        have hsum : ‖∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
              (if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
                  (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then
                -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
                  Hnu k L A0 ν 0 (aval a) (aval b))
              else 0)‖ ≤ (Sa * Sb) ^ 2 * H0 * F := by
          calc _ ≤ ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  (Sa * Sb) ^ 2 * H0 *
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                exact hterm m kk r s
            _ = (Sa * Sb) ^ 2 * H0 * ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
                  ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                  ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
                    (if (aval b : ℤ) * m * kk - (aval a : ℤ) * r * s = 0 then (1 : ℝ) else 0) := by
                simp only [Finset.mul_sum]
            _ ≤ (Sa * Sb) ^ 2 * H0 * F :=
                mul_le_mul_of_nonneg_left hcount (mul_nonneg (sq_nonneg _) hH0nn)
        calc |k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y)| * ‖_‖
            ≤ ηm ^ 2 * ((Sa * Sb) ^ 2 * H0 * F) :=
              mul_le_mul habs hsum (norm_nonneg _) (sq_nonneg _)
          _ = E := rfl
    · rw [ite_eq_right hcop, norm_zero]
      exact mul_nonneg hEnn (by split_ifs <;> norm_num)
  -- assembly
  have hV0 : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV0]
  have hPC1 := (hPC X k.Y hY0.le).1
  have hsumE : (∑ a : Tup X, ∑ b : Tup X,
      E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0)) =
      E * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ) := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_boole, ← Finset.univ_product_univ, Finset.sum_product]
  have hrp : L ^ (3 * A0 + 3) = L ^ (3 * A0) * L ^ 3 := by
    rw [Real.rpow_add hLpos]; norm_num
  calc (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ‖_‖
      ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ∑ a : Tup X, ∑ b : Tup X,
          E * (if (aval a : ℝ) ≤ 4 * k.Y ∧ (aval b : ℝ) ≤ 4 * k.Y then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV0)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact hpair a b
    _ = E * ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ)⁻¹ * ((Finset.univ.filter (fun ab : Tup X × Tup X =>
          (aval ab.1 : ℝ) ≤ 4 * k.Y ∧ (aval ab.2 : ℝ) ≤ 4 * k.Y)).card : ℝ)) := by
        rw [hsumE]; ring
    _ ≤ E * (16 * k.Y ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hEnn
        convert hPC1 using 4
    _ = 6912 * 4 ^ K0 * ηm ^ 2 * ψm * (M * N) * (Sa * Sb) ^ 2 * L ^ (3 * A0 + 3) := by
        rw [hrp, hE, hH0, hF]
        field_simp
        ring

end DiscT0B650
end


-- 原模块 HeadPins602
section
/-!
# Pins for Headline (the paper lines 883-898). Statements only.

Imports the frozen `HeadDefs` by name. One band `{2, 3}`, `Y = 1`, `η(u) = u`, `ψ_1(u) = (2+u)/4`,
`L = 1`, `A0 = 1` (so `M_1 = [0,1)` and `∫_{M_ν} e(θn) dθ = 1_{n=0}`), `ν = -1`, `M = 1`, `N = 2`,
`ξ_2 = 1/2`, `ξ_3 = (1+i)/3`, `α_1 = 1`, `α_2 = i`, `β_2 = 1`, `β_3 = 1+i`, `β_4 = -1`.
The instance satisfies the hypotheses of `Split` (`|ν| = 1 < MN = 2`, supports `[M,2M]`, `[N,2N]`).
Values computed exactly by two independent programs (Python Fractions, PARI/GP). The fixture is a
conclusion of an existential, not an assumption.
-/

namespace EngineHeadPins602

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- All fields of the one-band fixture, including the unused position data. -/
def Fixture (X : Data) : Prop :=
  X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2, 3}) ∧ (∀ i, X.w i = 0) ∧
  X.ρ = 0 ∧ X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0, 1))

/-- `Y = 1`, `d_0 = 1`, `η(u) = u`, `ψ_1(u) = (2+u)/4`, `cmp = 0` (unused by `Hnu`). -/
noncomputable def kernel : Kern := ⟨1, 1, fun u => u, fun u => (2 + u) / 4, fun _ => 0⟩

noncomputable def xi (p : ℕ) : ℂ :=
  if p = 2 then 1 / 2 else if p = 3 then (1 + Complex.I) / 3 else 0

noncomputable def alpha (m : ℤ) : ℂ := if m = 1 then 1 else if m = 2 then Complex.I else 0

noncomputable def beta (s : ℤ) : ℂ :=
  if s = 2 then 1 else if s = 3 then 1 + Complex.I else if s = 4 then -1 else 0

/-- `rawQ` at `ν = -1`: one true instance and two false ones (the second has common quotient `h = 0`
although `bmk - ars = ν(a-b)`); `M_1 = [0,1)` at `L = A0 = Y = 1`, hence `cmpNu = 1_{n=0}`; and the four
sums of `HeadDefs` on the fixture, all non-zero. -/
def Pins : Prop :=
  rawQ (-1) 3 2 1 4 1 3 ∧ ¬ rawQ (-1) 2 3 1 1 1 1 ∧ ¬ rawQ (-1) 2 2 1 2 1 2 ∧
  M1 1 1 1 = Set.Ico 0 1 ∧
  (∀ n : ℤ, cmpNu 1 1 1 (-1) n = if n = 0 then 1 else 0) ∧
  ∃ X : Data, Fixture X ∧ (∀ i : Fin X.K, Vb X i = 5 / 6) ∧
    QXi X kernel (-1) 1 2 xi alpha beta = 72 / 25 ∧
    QMaj X kernel 1 1 (-1) 1 2 xi alpha beta = 72 / 5 - 36 / 25 * Complex.I ∧
    copSum X kernel 1 1 (-1) 1 2 xi alpha beta = -72 / 25 + 36 / 25 * Complex.I ∧
    gcdSum X kernel 1 1 (-1) 1 2 xi alpha beta = -216 / 25

end EngineHeadPins602
end


-- 原模块 Pins648Circle
section
namespace Pins648
open Reg Count Dirty Engine EngineEnd EngineHead MeasureTheory
open EngineHeadPins602

theorem full_arc : M1 1 1 1 = Set.Ico (0 : ℝ) 1 := by
  ext θ
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    refine ⟨h.1, h.2, 1, 0, by decide, ?_, by decide, ?_⟩
    · norm_num
    · have hr := abs_sub_round θ
      norm_num [dZ] at hr ⊢
      linarith

theorem full_arc_nu : M1nu 1 1 1 (-1) = Set.Ico (0 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, full_arc, Set.mem_Ico]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cmp_fixture (n : ℤ) : cmpNu 1 1 1 (-1) n = if n = 0 then 1 else 0 := by
  unfold cmpNu
  rw [full_arc_nu, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ite_eq_right hn]
    have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn)
    have he : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
      simpa only [mul_comm] using Complex.exp_int_mul_two_pi_mul_I n
    have hf : (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))) =
        (fun θ : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * θ)) := by
      funext θ
      congr 1
      ring
    rw [hf, integral_exp_mul_complex hc]
    simp [he]

theorem hnu_fixture (t : ℤ) (a b : ℕ) :
    Hnu kernel 1 1 (-1) t a b =
      ((2 + (t : ℂ)) / 4) * (if t + (a : ℤ) - b = 0 then 1 else 0) := by
  unfold Hnu
  rw [show kernel.Y = 1 from rfl, cmp_fixture]
  norm_num [kernel, sub_eq_add_neg, add_assoc, div_neg]

end Pins648
end


-- 原模块 Pins648Fixture
section
/-! Fixture construction adapted from the reviewed n92 implementation aid. -/
namespace Pins648

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

noncomputable def positions : Count.PositionSet (0 : ℝ) where
  points := {Count.e1}
  primitive := by
    intro z hz
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    subst z
    norm_num [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    have he' : z' = Count.e1 := Finset.mem_singleton.mp hz'
    subst z
    subst z'
    norm_num [Count.tau, Count.e1]

noncomputable def companions : Count.CompanionChoice positions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have he : z.val = Count.e1 := Finset.mem_singleton.mp z.property
    rw [he]
    norm_num [Count.det, Count.e1]

noncomputable abbrev fixture : Dirty.Data where
  K := 1
  J := 0
  band := fun _ => {2, 3}
  w := fun _ => 0
  ρ := 0
  Zz := positions
  W := companions

lemma fixture_spec : EngineHeadPins602.Fixture fixture := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro z; rfl

lemma raw_true : rawQ (-1) 3 2 1 4 1 3 := by
  refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num

lemma raw_false_zero : ¬ rawQ (-1) 2 3 1 1 1 1 := by
  rintro ⟨h, hh, hm, hr⟩
  norm_num at hm
  omega

lemma raw_false_odd : ¬ rawQ (-1) 2 2 1 2 1 2 := by
  rintro ⟨h, hh, hm, hr⟩
  norm_num at hm
  omega

end Pins648

namespace Pins648
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
open EngineHeadPins602

lemma prime_band (i : Fin fixture.K) : P fixture i = {2, 3} := by
  change Finset.filter Nat.Prime {2, 3} = {2, 3}
  decide

lemma vb (i : Fin fixture.K) : Vb fixture i = 5 / 6 := by
  rw [Vb, prime_band]
  norm_num

noncomputable def a2 : Tup fixture := fun i => ⟨2, by rw [prime_band]; simp⟩
noncomputable def a3 : Tup fixture := fun i => ⟨3, by rw [prime_band]; simp⟩

lemma a2_ne_a3 : a2 ≠ a3 := by
  intro h
  have he := congrArg (fun a : Tup fixture => (a 0).val) h
  norm_num [a2, a3] at he

lemma tuple_cases (a : Tup fixture) : a = a2 ∨ a = a3 := by
  have h := (a 0).property
  have h' : (a 0).val ∈ ({2, 3} : Finset ℕ) := by simpa only [prime_band] using h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h'
  rcases h' with h | h
  · left
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    exact h
  · right
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    exact h

lemma tuple_univ : (Finset.univ : Finset (Tup fixture)) = {a2, a3} := by
  classical
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact tuple_cases a

lemma sum_tuples (f : Tup fixture → ℂ) : ∑ a, f a = f a2 + f a3 := by
  classical
  rw [tuple_univ]
  simp [a2_ne_a3]

@[simp] lemma aval_a2 : aval a2 = 2 := by
  change (∏ _i : Fin 1, (2 : ℕ)) = 2
  simp

@[simp] lemma aval_a3 : aval a3 = 3 := by
  change (∏ _i : Fin 1, (3 : ℕ)) = 3
  simp

lemma norm_factor : ((∏ i : Fin fixture.K, Vb fixture i ^ 2 : ℝ) : ℂ)⁻¹ = 36 / 25 := by
  simp_rw [vb]
  norm_num [fixture]

@[simp] lemma sig_two : sig xi 2 = 1 / 2 := by
  have h : Nat.primeFactors 2 = {2} := by norm_num [Nat.primeFactors, Nat.primeFactorsList_prime (by decide : Nat.Prime 2)]
  simp [sig, h, xi]

@[simp] lemma sig_three : sig xi 3 = (1 + Complex.I) / 3 := by
  have h : Nat.primeFactors 3 = {3} := by norm_num [Nat.primeFactors, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
  simp [sig, h, xi]

lemma box2 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
lemma box4 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide

end Pins648
end


-- 原模块 Pins648Sums
section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Pins648
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
open EngineHeadPins602

lemma raw_two (b : ℕ) (m k r s : ℤ) :
    rawQ (-1) 2 b m k r s ↔
      0 < (m*k-1)/2 ∧ m*k-1 = 2*((m*k-1)/2) ∧ r*s-1 = b*((m*k-1)/2) := by
  constructor
  · rintro ⟨h, hp, h1, h2⟩
    have hh : (m*k-1)/2 = h := by norm_num at h1; omega
    rw [hh]
    norm_num at h1 h2 ⊢
    exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    refine ⟨(m*k-1)/2, hp, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg] using h2

lemma raw_three (b : ℕ) (m k r s : ℤ) :
    rawQ (-1) 3 b m k r s ↔
      0 < (m*k-1)/3 ∧ m*k-1 = 3*((m*k-1)/3) ∧ r*s-1 = b*((m*k-1)/3) := by
  constructor
  · rintro ⟨h, hp, h1, h2⟩
    have hh : (m*k-1)/3 = h := by norm_num at h1; omega
    rw [hh]
    norm_num at h1 h2 ⊢
    exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    refine ⟨(m*k-1)/3, hp, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg] using h2

lemma qxi : QXi fixture kernel (-1) 1 2 xi alpha beta = 72 / 25 := by
  classical
  unfold QXi
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  norm_num [kernel, sig_two, sig_three, box2, box4, raw_two, raw_three,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

lemma qmaj : QMaj fixture kernel 1 1 (-1) 1 2 xi alpha beta = 72 / 5 - 36 / 25 * Complex.I := by
  classical
  unfold QMaj
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]
  all_goals ring

lemma cop : copSum fixture kernel 1 1 (-1) 1 2 xi alpha beta = -72 / 25 + 36 / 25 * Complex.I := by
  classical
  unfold copSum
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  unfold Dfull Dterm
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]
  all_goals ring

lemma gcd : gcdSum fixture kernel 1 1 (-1) 1 2 xi alpha beta = -216 / 25 := by
  classical
  unfold gcdSum
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4, raw_two, raw_three,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

end Pins648
end


-- 原模块 Pins648Main
section
namespace Pins648
open EngineHeadPins602

theorem main : Pins := by
  exact ⟨raw_true, raw_false_zero, raw_false_odd, full_arc, cmp_fixture,
    fixture, fixture_spec, vb, qxi, qmaj, cop, gcd⟩

end Pins648
end


-- 原模块 StrongPC650
section
/-!
# StrongPairCount (n79; the paper line 887) from the closed PairCount (n70)

unit, fresh namespace `StrongPC650`. For `0 ≤ Y` this is `PairCount`. For `Y < 0` both filters are
empty (`aval` is a natural number, `4 Y < 0`), so both left sides are `0`, and both right sides are
nonnegative because `V_i = ∑_{p ∈ P_i} 1/p ≥ 0`.
-/

namespace StrongPC650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

theorem Vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i := by
  unfold Vb
  exact Finset.sum_nonneg (fun p _ => by positivity)

theorem main (hPC : EngineHeadPlan.PairCount) : Audit626Shapes.StrongPairCount := by
  intro X Y
  by_cases hY : 0 ≤ Y
  · exact hPC X Y hY
  · have hY' : Y < 0 := not_le.mp hY
    have hno : ∀ ab : Tup X × Tup X, ¬ ((aval ab.1 : ℝ) ≤ 4 * Y) := by
      intro ab h
      have h0 : (0 : ℝ) ≤ (aval ab.1 : ℝ) := Nat.cast_nonneg _
      linarith
    classical
    have h1 : (Finset.univ.filter (fun ab : Tup X × Tup X =>
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro ab _ h
      exact hno ab h.1
    have h2 : (Finset.univ.filter (fun ab : Tup X × Tup X =>
        ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
        (aval ab.1 : ℝ) ≤ 4 * Y ∧ (aval ab.2 : ℝ) ≤ 4 * Y)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro ab _ h
      exact hno ab h.2.1
    have hS : 0 ≤ ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
        (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      apply Finset.sum_nonneg; intro p _
      have := Vb_nonneg X i
      have := Vb_nonneg X j
      positivity
    refine ⟨?_, ?_⟩
    · convert (show (0 : ℝ) ≤ 16 * Y ^ 2 by positivity) using 1
      convert mul_zero ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ using 2
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      convert h1
    · convert (show (0 : ℝ) ≤ 16 * Y ^ 2 * ∑ i : Fin X.K, ∑ j : Fin X.K, ∑ p ∈ P X i ∩ P X j,
          (1 : ℝ) / ((p : ℝ) ^ 2 * Vb X i * Vb X j) by positivity) using 1
      convert mul_zero ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ))⁻¹ using 2
      rw [Nat.cast_eq_zero, Finset.card_eq_zero]
      convert h2

end StrongPC650
end


-- 原模块 AuditHead
section
/-!
Outside audit of Headline. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditHead

theorem n41 : Tau2Stmt.Tau2 := Tau2Proof.main
theorem n24 : EngineHead.Split := Split608.split
theorem n30 : EngineHeadPlan.Tau2 := Tau612Bridge.from_real n41

theorem n51 : EngineHeadPlan.Tau1 := Tau1P630.main
theorem n54 : EngineHeadPlan.HnuBound := HeadHnu632.main
theorem n61 : EngineHeadPlan.PrimCore := PrimCore635.main
theorem n65 : EngineHeadPlan.Scales := Scales631.main
theorem n52 : EngineHeadPlan.Avg := AvgP637.main
theorem n70 : EngineHeadPlan.PairCount := HeadPairs632.main
theorem n60 : EngineHeadPlan.Prim := Prim635.main n61
theorem n66 : EngineHeadPlan.PairBound := PairBound641.pairBound_of n51 n41 n54
theorem n68 : EngineHeadPlan.T0Bound := T0B643.main n60 n41 n54 n70
theorem n67 : EngineHeadPlan.GcdBound := HeadGcd642.main n66 n70
theorem n69 : EngineHeadPlan.WIns := WIns636.main n66 n70
theorem n83 : Audit626Shapes.DiscT0Bound := DiscT0B650.main n60 n41 n54 n70
theorem n63 : EngineHeadPins602.Pins := Pins648.main
theorem n79 : Audit626Shapes.StrongPairCount := StrongPC650.main n70
theorem n26 : EngineHead.H := H617.h_of n24 n52 n65 n67 n68 n69

end AuditHead
end

#print axioms AuditHead.n26
