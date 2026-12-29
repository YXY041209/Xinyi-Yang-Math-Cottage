module

public import Predecessors.HughesDefs
public import Predecessors.HughesRoot4
public import Predecessors.HughesShared

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


-- 原模块 KernelSumsProof532
section
namespace KernelSumsProof532
open Count Dirty RootEdge487 KernelMeasure532 KernelRows532
open scoped BigOperators

theorem kernelSums : KernelSums := by
  classical
  intro k L A0 ηm ψm T0 ρ Z D a b hL _hA0 hY hD hη hψ hsupp hcmp rev
  have hL0 : 0 ≤ L := by linarith
  have hY0 : 0 < k.Y := by linarith
  have hM : 0 ≤ ηm ^ 2 * max ψm 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hV : 0 ≤ L ^ (3 * A0) := Real.rpow_nonneg hL0 _
  have hC : 0 ≤ 4 * L ^ (3 * A0) / k.Y := by positivity
  have hc : ∀ n, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y := by
    intro n
    rw [hcmp]
    exact cmpBound_sharp L A0 k.Y n hL0 (le_of_lt hY0)
  constructor
  · convert sum_one_fibre Z (fun z => ‖modelK k false rev e1 z D a b‖)
      (ηm ^ 2 * max ψm 0) ((D : ℤ) * ((b : ℤ) - a)) hM
      (fun z _ => model_raw_bound k ηm ψm D a b hD hη hψ rev z)
      (fun z _ => model_raw_support k D a b rev z) using 1 <;> ring
  · let N : ℤ := ⌊max T0 0 * k.Y⌋
    let I : Finset ℤ := Finset.Icc (-N) N
    have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (mul_nonneg (le_max_right _ _) (le_of_lt hY0))
    have hNl : (N : ℝ) ≤ max T0 0 * k.Y := Int.floor_le _
    have hcard : (I.card : ℝ) ≤ (2 * max T0 0 + 1) * k.Y := by
      have heZ : (I.card : ℤ) = 2 * N + 1 := by
        change ((Finset.Icc (-N) N).card : ℤ) = 2 * N + 1
        rw [Int.card_Icc_of_le (a := -N) (b := N) (by omega)]
        ring
      have he : (I.card : ℝ) = 2 * (N : ℝ) + 1 := by exact_mod_cast heZ
      rw [he]
      nlinarith
    have hsupport : ∀ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖ ≠ 0 →
        ∃ u ∈ I, z.2 = (D : ℤ) * u := by
      intro z hz hn
      obtain ⟨u, hu, hb⟩ := model_comp_support k T0 D a b hY hsupp rev z hn
      refine ⟨u, ?_, hu⟩
      apply Finset.mem_Icc.mpr
      have hh := abs_le.mp hb
      have hp : u ≤ N := Int.le_floor.mpr hh.2
      have hm : -u ≤ N := Int.le_floor.mpr (by push_cast; linarith [hh.1])
      omega
    have hrow := sum_many_fibres Z (fun z => ‖modelK k true rev e1 z D a b‖)
      ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3 * A0) / k.Y)) I (D : ℤ)
      (mul_nonneg hM hC) (fun _ => norm_nonneg _)
      (fun z _ => model_comp_bound k ηm ψm _ D a b hD hη hψ hC hc rev z) hsupport
    calc
      (∑ z ∈ Z.points, ‖modelK k true rev e1 z D a b‖) ≤
          (I.card : ℝ) * (16 * ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3*A0) / k.Y))) := hrow
      _ ≤ ((2 * max T0 0 + 1) * k.Y) *
          (16 * ((ηm ^ 2 * max ψm 0) * (4 * L ^ (3*A0) / k.Y))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * (2 * max T0 0 + 1) * ηm ^ 2 * max ψm 0 * L ^ (3*A0) := by
        field_simp [ne_of_gt hY0]
        <;> ring

end KernelSumsProof532
end


-- 原模块 RootEdgeListMass487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ListMass : Prop :=
  ∀ X : Data,
    (∀ i : Fin X.K, 0 ≤ Vb X i ∧
      ∑ q ∈ (Finset.univ : Finset (Site X)).filter (fun q => q.1 = i),
        (Vb X i * ((val q : ℝ) + 1))⁻¹ ≤ 1) ∧
    C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G ≤ 1 ∧
    ∀ G ∈ lists X,
      edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) ≤ 1

end RootEdge487
end


-- 原模块 ListBand524
section
set_option backward.isDefEq.respectTransparency false

namespace ListProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

noncomputable def S (X : Data) (i : Fin X.K) : Finset (Site X) :=
  univ.filter (fun q => q.1 = i)

noncomputable def a {X : Data} (q : Site X) : ℝ := ((Dirty.val q : ℝ) + 1)⁻¹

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
  rw [show (∑ q ∈ S X i, a q) = ∑ p ∈ P X i, ((p : ℝ) + 1)⁻¹ from (by simpa only [a] using band_sum X i (fun p => ((p : ℝ)+1)⁻¹))]
  apply sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by
    exact_mod_cast (mem_filter.mp hp).2.pos
  simpa only [one_div] using (inv_le_inv₀ (by positivity : (0 : ℝ) < p+1) hp0).mpr (by linarith)

theorem band_normalized (X : Data) (i : Fin X.K) :
    0 ≤ Vb X i ∧ ∑ q ∈ S X i, (Vb X i * ((Dirty.val q : ℝ)+1))⁻¹ ≤ 1 := by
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
    have hh := Reg.Norm249.sum_isG_prod (setup X) (fun _ T => ∏ q ∈ T, a q)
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
    have h := (Reg.Norm249.factorial_mul_esymm_le a (S X i)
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

end ListProof524
end


-- 原模块 ListSwap524
section
set_option backward.isDefEq.respectTransparency false

namespace ListProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem swap_spec {α : Type*} [DecidableEq α] (S A B : Finset α) (n : ℕ)
    (hA : A.card = n+1) (hB : B.card = n+1) (hI : (A ∩ B).card = n)
    (hBS : B ⊆ S) :
    ∃ p ∈ A ×ˢ S, A \ B = {p.1} ∧ B \ A = {p.2} := by
  have h1 : (A \ B).card = 1 := by
    have h := card_sdiff_add_card_inter A B
    omega
  have h2 : (B \ A).card = 1 := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp h1
  obtain ⟨a,ha⟩ := card_eq_one.mp h2
  have hb' : b ∈ A \ B := by rw [hb]; simp
  have ha' : a ∈ B \ A := by rw [ha]; simp
  exact ⟨(b,a), mem_product.mpr ⟨(mem_sdiff.mp hb').1,hBS (mem_sdiff.mp ha').1⟩,hb,ha⟩

theorem swap_sum_le {α : Type*} [DecidableEq α] (S A : Finset α) (n : ℕ)
    (hA : A.card = n+1) (w : α → ℝ) (hw : ∀ q, 0 ≤ w q) :
    ∑ B ∈ (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n),
      ∏ q ∈ B \ A, w q ≤ ((n:ℝ)+1) * ∑ q ∈ S, w q := by
  let T := (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n)
  have hex (B : {B // B ∈ T}) :
      ∃ p ∈ A ×ˢ S, A \ B.val = {p.1} ∧ B.val \ A = {p.2} := by
    have h := mem_filter.mp B.property
    exact swap_spec S A B.val n hA (mem_powersetCard.mp h.1).2 h.2 (mem_powersetCard.mp h.1).1
  let e : {B // B ∈ T} → α × α := fun B => Classical.choose (hex B)
  have he (B : {B // B ∈ T}) :
      e B ∈ A ×ˢ S ∧ A \ B.val = {(e B).1} ∧ B.val \ A = {(e B).2} :=
    Classical.choose_spec (hex B)
  have hinj : Function.Injective e := by
    intro B C h
    apply Subtype.ext
    have h1 : A \ B.val = A \ C.val := by rw [(he B).2.1,(he C).2.1,h]
    have h2 : B.val \ A = C.val \ A := by rw [(he B).2.2,(he C).2.2,h]
    ext q
    have h1' := Finset.ext_iff.mp h1 q
    have h2' := Finset.ext_iff.mp h2 q
    simp only [mem_sdiff] at h1' h2'
    tauto
  calc (∑ B ∈ T, ∏ q ∈ B \ A, w q)
      = ∑ B : {B // B ∈ T}, ∏ q ∈ B.val \ A, w q := by
        exact sum_subtype T (by intro B; rfl) (fun B : Finset α => ∏ q ∈ B \ A, w q)
    _ ≤ ∑ p ∈ A ×ˢ S, w p.2 := by
      apply sum_le_sum_of_injOn e (fun _ _ _ _ h => hinj h)
      · intro p hp
        obtain ⟨B,_,rfl⟩ := mem_image.mp hp
        exact (he B).1
      · intro B _
        rw [(he B).2.2]
        simp
      · intro p _ _
        exact hw p.2
    _ = ((n:ℝ)+1) * ∑ q ∈ S, w q := by
      rw [sum_product]
      simp [hA, Nat.cast_add, Nat.cast_one]

end ListProof524
end


-- 原模块 ListMassProof524
section
set_option backward.isDefEq.respectTransparency false

namespace ListProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem joined_factor (X : Data) (G : Finset (Site X)) :
    ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) =
      ∏ i : Fin X.K,
        ∑ T ∈ (S X i).powersetCard (X.J+1),
          if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
          then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0 := by
  let f : Fin X.K → Finset (Site X) → ℝ := fun i T =>
    if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
    then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0
  have hf (G' : Finset (Site X)) :
      (if JoinedG X G G' then densG X (G' \ G) else 0) =
        ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) := by
    have hI (i : Fin X.K) :
        G.filter (fun q => q.1=i) ∩ G'.filter (fun q => q.1=i) =
        (G ∩ G').filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_inter]
      tauto
    have hD (i : Fin X.K) :
        G'.filter (fun q => q.1=i) \ G.filter (fun q => q.1=i) =
        (G' \ G).filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_sdiff]
      tauto
    by_cases hj : JoinedG X G G'
    · rw [ite_eq_left hj]
      calc densG X (G' \ G) = ∏ i : Fin X.K,
          ∏ q ∈ (G' \ G).filter (fun q => q.1=i), a q :=
            (prod_fiberwise (G' \ G) (fun q : Site X => q.1) a).symm
        _ = _ := by
          apply prod_congr rfl
          intro i _
          dsimp [f]
          rw [hI, ite_eq_left (hj i), hD]
    · rw [ite_eq_right hj]
      obtain ⟨i,hi⟩ := not_forall.mp hj
      symm
      apply prod_eq_zero (mem_univ i)
      dsimp [f]
      rw [hI, ite_eq_right hi]
  calc (∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G))
      = ∑ G' ∈ lists X, if JoinedG X G G' then densG X (G' \ G) else 0 := sum_filter _ _
    _ = ∑ G' ∈ lists X, ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) :=
      sum_congr rfl (fun G' _ => hf G')
    _ = _ := by
      have hh := Reg.Norm249.sum_isG_prod (setup X) f
      unfold IsG at hh
      dsimp only [Dirty.setup] at hh
      have hlists : lists X = univ.filter (fun H : Finset (Site X) =>
          ∀ i : Fin X.K, (H.filter (fun q => q.1=i)).card = X.J+1) := by
        ext H
        unfold lists IsG
        dsimp only [Dirty.setup]
        simp only [mem_filter, mem_univ, true_and]
      rw [hlists, hh]
      rfl

theorem joined_mass (X : Data) (G : Finset (Site X)) (hG : G ∈ lists X) :
    edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) ≤ 1 := by
  have hG' : IsG (setup X) G := by
    simpa only [lists, mem_filter, mem_univ, true_and] using hG
  rw [joined_factor]
  unfold edgeC
  rw [← prod_mul_distrib]
  apply prod_le_one₀
  · intro i _
    apply mul_nonneg
    · exact inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity))
    · apply sum_nonneg
      intro T _
      split_ifs
      · exact prod_nonneg fun q _ => a_nonneg q
      · exact le_refl 0
  · intro i _
    have hle := swap_sum_le (S X i) (G.filter (fun q => q.1=i)) X.J (hG' i) a
      (fun q => a_nonneg q)
    rw [sum_filter] at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_left (sum_a_le_V X i) (by positivity))
    by_cases hz : Vb X i = 0
    · simp [hz]
    · have hm : Vb X i * ((X.J : ℝ)+1) ≠ 0 := mul_ne_zero hz (by positivity)
      calc (Vb X i * ((X.J : ℝ)+1))⁻¹ *
          (∑ T ∈ (S X i).powersetCard (X.J+1),
            if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
            then ∏ q ∈ T \ (G.filter (fun q => q.1=i)), a q else 0)
          ≤ (Vb X i * ((X.J : ℝ)+1))⁻¹ * (((X.J : ℝ)+1) * Vb X i) :=
            mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr
              (mul_nonneg (V_nonneg X i) (by positivity)))
        _ = 1 := by rw [mul_comm ((X.J : ℝ)+1), inv_mul_cancel₀ hm]

theorem listMass : RootEdge487.ListMass := by
  intro X
  exact ⟨band_normalized X, full_mass X, joined_mass X⟩

end ListProof524
end


-- 原模块 RootEdgeModelMajorant487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelMajorant : Prop :=
  ∀ (F : Fixed), Valid F →
    ∀ (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ),
    At F x X hX k A B → 1 ≤ Real.log x → 0 < A → 0 < B → 1 ≤ T →
    ∀ (comp rev : Bool) (q : ℝ × ℝ × ℝ), q ∈ rootBox →
      0 ≤ model X k F.ν A B T comp rev q ∧
      model X k F.ν A B T comp rev q ≤
        sumConstant F * Real.log x ^ (3 * F.A0) *
          (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G *
            (if badRoot X k F.ν G q.2.2 then (1 : ℝ) else 0))

end RootEdge487
end


-- 原模块 ModelMajorantProof533
section
namespace ModelMajorantProof533
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

lemma dens_nonneg (X : Data) (G : Finset (Site X)) : 0 ≤ densG X G := by
  unfold densG
  exact Finset.prod_nonneg (fun q _ => inv_nonneg.mpr (by positivity))

lemma edge_nonneg (X : Data) : 0 ≤ edgeC X := by
  unfold edgeC
  apply Finset.prod_nonneg
  intro i _
  apply inv_nonneg.mpr
  apply mul_nonneg
  · exact Finset.sum_nonneg (fun p _ => by positivity)
  · positivity

lemma dprod_pos (X : Data) (G G' : Finset (Site X)) : 1 ≤ DprodG X G G' := by
  unfold DprodG
  apply Finset.one_le_prod
  intro q _
  exact (Finset.mem_filter.mp q.2.2).2.one_le

lemma dens_union (X : Data) (G G' : Finset (Site X)) :
    densG X (G ∪ G') = densG X G * densG X (G' \ G) := by
  classical
  unfold densG
  have hd : Disjoint G (G' \ G) := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact (Finset.mem_sdiff.mp hq').2 hq
  rw [← Finset.prod_union hd]
  congr 1
  ext q
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma weight_eq (X : Data) (k : Kern) (comp rev : Bool) (p : Key X) :
    weight X k comp rev p = edgeC X *
      ‖modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
        (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖ := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edge_nonneg X)]

lemma model_nonneg (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    0 ≤ model X k ν A B T comp rev q := by
  classical
  unfold model
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg (mul_nonneg (norm_nonneg _) (dens_nonneg X _))
  split_ifs <;> norm_num

lemma row_bound (hz : EngineRoot.Z) (hk : KernelSums)
    (F : Fixed) (hF : Valid F) (x : ℝ) (X : Data) (hX : X.K = F.K0)
    (k : Kern) (A B T : ℝ) (hat : At F x X hX k A B)
    (hL : 1 ≤ Real.log x) (hA : 0 < A) (hB : 0 < B) (hT : 1 ≤ T)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) (hq : q ∈ rootBox)
    (G G' : Finset (Site X)) :
    (∑ z ∈ Zset F.ν A B T q.1 q.2.1 q.2.2,
      ‖modelK k comp rev e1 z (DprodG X G G') (aprodG X G G') (bprodG X G G')‖) ≤
      sumConstant F * Real.log x ^ (3 * F.A0) := by
  rcases hq with ⟨⟨hs1,hs16⟩,⟨ht1,ht2⟩,hr0,hr1⟩
  obtain ⟨he, hp, hr, _⟩ := hz.1 F.ν A B T q.1 q.2.1 q.2.2
    hF.1 hA hB hT hs1 hs16 ht1 ht2 hr0 hr1
  let Zr : PositionSet ((F.ν : ℝ) * q.2.2) :=
    ⟨Zset F.ν A B T q.1 q.2.1 q.2.2, hp, he, hr⟩
  have hA0 : 0 < F.A0 := lt_of_lt_of_le zero_lt_one hF.2.2.2.2.2.1
  have hψ : ∀ t, |k.ψ1 t| ≤ F.ψm := by
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.1
  have hsupport : ∀ t, F.T0 < |t| → k.ψ1 t = 0 := by
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.2
  have hb := hk k (Real.log x) F.A0 F.ηm F.ψm F.T0 _ Zr
    (DprodG X G G') (aprodG X G G') (bprodG X G G') hL hA0
    hat.1.1.2.2.2.2.1 (dprod_pos X G G') hat.1.2.2.2.2.1 hψ hsupport
    hat.1.2.2.2.1 rev
  have hpow : 1 ≤ Real.log x ^ (3 * F.A0) :=
    Real.one_le_rpow hL (by positivity)
  have hm : 0 ≤ F.ηm ^ 2 * max F.ψm 0 := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hc : 16 * F.ηm ^ 2 * max F.ψm 0 ≤ sumConstant F := by
    unfold sumConstant U
    nlinarith [le_max_right F.T0 0]
  cases comp with
  | false =>
    exact hb.1.trans (hc.trans (le_mul_of_one_le_right (by unfold sumConstant U; positivity) hpow))
  | true => exact hb.2

end ModelMajorantProof533

namespace ModelMajorantProof533
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

open Classical in
lemma model_le_rows (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
    (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    model X k ν A B T comp rev q ≤
      C (setup X) ^ 2 * ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) *
          (if badRoot X k ν G q.2.2 then (1 : ℝ) else 0)) *
        ∑ z ∈ Zset ν A B T q.1 q.2.1 q.2.2,
          ‖modelK k comp rev e1 z (DprodG X G G') (aprodG X G G') (bprodG X G G')‖ := by
  classical
  let Zs := Zset ν A B T q.1 q.2.1 q.2.2
  let H := (keys X ν T).filter (fun p => q ∈ region X k ν A B p)
  let S := Zs ×ˢ ((lists X ×ˢ lists X).filter (fun g => JoinedG X g.1 g.2))
  let f : Key X → ℝ := fun p =>
    (edgeC X * densG X p.2.1 * densG X (p.2.2 \ p.2.1) *
      (if badRoot X k ν p.2.1 q.2.2 then (1 : ℝ) else 0)) *
    ‖modelK k comp rev e1 p.1 (DprodG X p.2.1 p.2.2)
      (aprodG X p.2.1 p.2.2) (bprodG X p.2.1 p.2.2)‖
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (by split_ifs <;> norm_num)
    exact mul_nonneg (mul_nonneg (edge_nonneg X) (dens_nonneg X _)) (dens_nonneg X _)
  have hHS : H ⊆ S := by
    intro p hp
    obtain ⟨hk, hreg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprod, hj, hlines⟩ := Finset.mem_filter.mp hk
    obtain ⟨hz, hlists⟩ := Finset.mem_product.mp hprod
    obtain ⟨hbox, hc⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨hlists, hj⟩⟩
    exact Finset.mem_filter.mpr ⟨hbox, hc, hreg.2.1⟩
  have hmodel : model X k ν A B T comp rev q = C (setup X) ^ 2 * ∑ p ∈ H, f p := by
    unfold model
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hreg : q ∈ region X k ν A B p
    · simp only [hreg, ite_true, mul_one]
      rw [weight_eq, density, dens_union]
      dsimp [f]
      rw [ite_eq_left hreg.2.2]
      ring
    · simp only [hreg, ite_false, mul_zero]
  have hrows : (∑ p ∈ S, f p) =
      ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) *
          (if badRoot X k ν G q.2.2 then (1 : ℝ) else 0)) *
        ∑ z ∈ Zs, ‖modelK k comp rev e1 z
          (DprodG X G G') (aprodG X G G') (bprodG X G G')‖ := by
    dsimp [S]
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro G hG
    apply Finset.sum_congr rfl
    intro G' hG'
    by_cases hj : JoinedG X G G'
    · simp only [hj, ite_true]
      dsimp [f]
      rw [Finset.mul_sum]
    · simp only [hj, ite_false]
  rw [hmodel, ← hrows]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg hHS (fun p _ _ => hf p)

lemma majorant (hz : EngineRoot.Z) (hk : KernelSums) (hm : ListMass) : ModelMajorant := by
  classical
  intro F hF x X hX k A B T hat hL hA hB hT comp rev q hq
  refine ⟨model_nonneg X k F.ν A B T comp rev q, ?_⟩
  let S := sumConstant F * Real.log x ^ (3 * F.A0)
  let beta : Finset (Site X) → ℝ := fun G => if badRoot X k F.ν G q.2.2 then 1 else 0
  have hb : ∀ G, 0 ≤ beta G := by intro G; dsimp [beta]; split_ifs <;> norm_num
  have hs : 0 ≤ S := by dsimp [S, sumConstant, U]; positivity
  have hrow := row_bound hz hk F hF x X hX k A B T hat hL hA hB hT comp rev q hq
  have hstep : model X k F.ν A B T comp rev q ≤
      C (setup X) ^ 2 * ∑ G ∈ lists X, ∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) * beta G) * S := by
    apply (model_le_rows X k F.ν A B T comp rev q).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum
    intro G hG
    apply Finset.sum_le_sum
    intro G' hG'
    exact mul_le_mul_of_nonneg_left (hrow G G')
      (mul_nonneg (mul_nonneg (mul_nonneg (edge_nonneg X) (dens_nonneg X _))
        (dens_nonneg X _)) (hb G))
  have hmass : ∀ G ∈ lists X,
      (∑ G' ∈ (lists X).filter (JoinedG X G),
        (edgeC X * densG X G * densG X (G' \ G) * beta G) * S) ≤
      S * (densG X G * beta G) := by
    intro G hG
    calc
      _ = S * (densG X G * beta G) *
          (edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro G' hG'
        ring
      _ ≤ S * (densG X G * beta G) * 1 :=
        mul_le_mul_of_nonneg_left ((hm X).2.2 G hG)
          (mul_nonneg hs (mul_nonneg (dens_nonneg X G) (hb G)))
      _ = _ := mul_one _
  calc
    _ ≤ C (setup X) ^ 2 * ∑ G ∈ lists X, S * (densG X G * beta G) :=
      hstep.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmass) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

end ModelMajorantProof533
end


-- 原模块 RootEdgeModelBound487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelBound : Prop :=
  ∀ F : Fixed, Valid F → ∃ Cbad x0 : ℝ, 1 ≤ Cbad ∧ 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ),
      At F x X hX k A B → 1 ≤ T → ∀ comp rev : Bool,
      0 ≤ modelIntegral X k F.ν A B T comp rev ∧
      modelIntegral X k F.ν A B T comp rev ≤
        15 * sumConstant F * Cbad * Real.log x ^ (3 * F.A0) * f F X hX ^ (-(1 / 3 : ℝ))

end RootEdge487
end


-- 原模块 ModelBound528
section
namespace ModelBound528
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

/-- Lemma 1.5 piece: densG ≥ 0. -/
lemma densG_nonneg (X : Data) (G : Finset (Site X)) : 0 ≤ densG X G :=
  Finset.prod_nonneg (fun q _ => inv_nonneg.mpr (by positivity))

open Classical in
/-- Lemmas 2.1-2.10: Engine.B, n97, n106, n107, n104 → n108. -/
theorem n108_of_parts (hB : Engine.B) (h97 : BadPullback) (h106 : ModelIntegralFormula)
    (h107 : ModelMajorant) (h104 : ListMass) : ModelBound := by
  intro F hV
  obtain ⟨hν, hc, hκ, _, _, _, hCflat, hcY, _, _, _⟩ := id hV
  -- Lemma 2.2: constants before data
  obtain ⟨Cg, Lg, hEng⟩ := hB.2 F.K0 F.hK0 F.c F.κ F.Cflat F.cY hc hκ hCflat hcY
  -- Lemma 2.3
  refine ⟨max 1 Cg, max 2 (Real.exp (max 1 Lg)), le_max_left _ _, le_max_left _ _, ?_⟩
  intro x hx X hX k A B T hAt hT comp rev
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx)
  have hlog : max 1 Lg ≤ Real.log x := by
    have h1 : Real.exp (max 1 Lg) ≤ x := le_trans (le_max_right _ _) hx
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ Real.log x := le_trans (le_max_left _ _) hlog
  have hLg : Lg ≤ Real.log x := le_trans (le_max_right _ _) hlog
  -- Lemma 2.4
  obtain ⟨hRoot, hxA, hxB⟩ := id hAt
  have hx6 : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hA : 0 < A := lt_of_lt_of_le hx6 hxA
  have hBp : 0 < B := lt_of_lt_of_le hx6 hxB
  have hBH := hRoot.1
  have hβ0 : 0 ≤ BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) :=
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hCb0 : (0:ℝ) ≤ max 1 Cg := le_trans zero_le_one (le_max_left _ _)
  have hb0 : 0 ≤ max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) := mul_nonneg hCb0 hβ0
  have hsc : 0 ≤ sumConstant F := by
    unfold sumConstant U
    have h1 : 0 ≤ 2 * max F.T0 0 + 1 := by linarith [le_max_right F.T0 0]
    have h2 := le_max_right F.ψm 0
    positivity
  have hα0 : 0 ≤ sumConstant F * Real.log x ^ (3 * F.A0) :=
    mul_nonneg hsc (Real.rpow_nonneg (by linarith) _)
  -- Lemma 2.1: measurable bad-root sets, from n106's first conjunct only
  let S : Finset (Site X) → Set ℝ := fun G => {r : ℝ | r ∈ Set.Ico 0 1 ∧ badRoot X k F.ν G r}
  have hSm : ∀ G, MeasurableSet (S G) := by
    intro G
    have hreg := (h106 X k F.ν 1 1 1 false false).1 (e1, G, ∅)
    have hj : Measurable (fun r : ℝ => ((1:ℝ), (1:ℝ), r)) := by fun_prop
    have e : (fun r : ℝ => ((1:ℝ), (1:ℝ), r)) ⁻¹' region X k F.ν 1 1 (e1, G, ∅) = S G := by
      ext r
      simp [region, rootBox, InW, gEr, tau, e1, S]
    rw [← e]; exact hj hreg
  -- Lemma 2.5: Engine.B + n97 → real bound
  have hSb : ∀ G ∈ lists X, (volume (S G)).toReal ≤ max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)) := by
    intro G hG
    have hIsG : IsG (setup X) G := (Finset.mem_filter.mp hG).2
    have h1 := hEng (Real.log x) hLg X hX k G hIsG hBH
    have h2 := h97 X k G F.ν hν
    have e : {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ (Test1r X k G r ∧ Test2r X G r)} =
        {r : ℝ | r ∈ Set.Ico 0 1 ∧ bad X k G r} := by
      ext r; simp only [bad, Set.mem_setOf_eq, Set.mem_Ico, and_assoc]
    rw [e, ← h2] at h1
    have h3 : ENNReal.ofReal (Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3:ℝ))) ≤
        ENNReal.ofReal (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3:ℝ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ0)
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans h1 h3)
    rwa [ENNReal.toReal_ofReal hb0] at h4
  -- Lemma 2.6: cylinders
  obtain ⟨H, hHdef⟩ : ∃ H : Finset (Site X) → Set (ℝ × ℝ × ℝ),
      H = fun G => Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ S G := ⟨_, rfl⟩
  have hHm : ∀ G, MeasurableSet (H G) := by
    intro G; rw [hHdef]; exact measurableSet_Icc.prod (measurableSet_Icc.prod (hSm G))
  have hHsub : ∀ G, H G ⊆ rootBox := by
    intro G q hq
    rw [hHdef] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨h1, h2, h3.1⟩
  have hHvol : ∀ G, (volume (H G)).toReal = 15 * (volume (S G)).toReal := by
    intro G
    rw [hHdef]
    change ((volume.prod (volume.prod volume))
      (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ S G)).toReal = _
    rw [Measure.prod_prod, Measure.prod_prod]
    simp only [Real.volume_Icc, ENNReal.toReal_mul]
    norm_num
  -- Lemma 2.7
  obtain ⟨hWint, hWeq⟩ := fin_ind (lists X) H (fun G => densG X G) (C (setup X) ^ 2) hHm hHsub
  -- Lemma 2.8: pointwise comparison on rootBox (n107)
  have hpt : ∀ q ∈ rootBox, 0 ≤ model X k F.ν A B T comp rev q ∧
      model X k F.ν A B T comp rev q ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
        (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0)) := by
    intro q hq
    obtain ⟨h0, h1⟩ := h107 F hV x X hX k A B T hAt hL1 hA hBp hT comp rev q hq
    refine ⟨h0, ?_⟩
    have hiff : ∀ G, (q ∈ H G ↔ badRoot X k F.ν G q.2.2) := by
      intro G
      rw [hHdef]
      obtain ⟨h1q, h2q, h3q⟩ := hq
      constructor
      · rintro ⟨_, _, _, hb⟩; exact hb
      · intro hb; exact ⟨h1q, h2q, h3q, hb⟩
    have hs : ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0) =
        ∑ G ∈ lists X, densG X G * (if badRoot X k F.ν G q.2.2 then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun G _ => ?_)
      by_cases hb : badRoot X k F.ν G q.2.2
      · rw [ite_eq_left ((hiff G).mpr hb), ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb ((hiff G).mp h)), ite_eq_right hb]
    rw [hs]; exact h1
  have hmodInt : IntegrableOn (model X k F.ν A B T comp rev) rootBox :=
    (h106 X k F.ν A B T comp rev).2.1
  have hle : ∫ q in rootBox, model X k F.ν A B T comp rev q ≤
      ∫ q in rootBox, sumConstant F * Real.log x ^ (3 * F.A0) *
        (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (if q ∈ H G then (1:ℝ) else 0)) :=
    setIntegral_mono_on hmodInt (hWint.const_mul _) rootBox_meas (fun q hq => (hpt q hq).2)
  have hnn : 0 ≤ ∫ q in rootBox, model X k F.ν A B T comp rev q :=
    setIntegral_nonneg rootBox_meas (fun q hq => (hpt q hq).1)
  rw [integral_const_mul, hWeq] at hle
  -- Lemma 2.9: n104 middle conjunct
  have hsum : C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal ≤
      15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ))) := by
    calc C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal
        ≤ C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G *
            (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Finset.sum_le_sum; intro G hG
          apply mul_le_mul_of_nonneg_left _ (densG_nonneg X G)
          rw [hHvol G]; linarith [hSb G hG]
      _ = (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) *
            (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) * 1 :=
          mul_le_mul_of_nonneg_left (h104 X).2.1 (by positivity)
      _ = 15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ))) := mul_one _
  refine ⟨hnn, ?_⟩
  calc modelIntegral X k F.ν A B T comp rev
      ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
          (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G * (volume (H G)).toReal) := hle
    _ ≤ sumConstant F * Real.log x ^ (3 * F.A0) *
          (15 * (max 1 Cg * BFirst F.K0 F.hK0 X hX ^ (-(1/3 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum hα0
    _ = 15 * sumConstant F * max 1 Cg * Real.log x ^ (3 * F.A0) *
          f F X hX ^ (-(1 / 3 : ℝ)) := by
        unfold f; ring


end ModelBound528
end


-- 原模块 RootEdgeScaleFacts487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ScaleFacts : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B →
      1 ≤ Real.log x ∧ ((X.J : ℝ) + 1) ≤ 2 * Real.log x ^ F.κ ∧
      0 ≤ H X F.c ∧ H X F.c ≤ alpha * Real.log x ^ F.θ ∧
      (∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (F.c * X.w i)) ∧
      (active X k → 1 / 2 < k.d0 ∧ k.d0 ≤ Real.exp ((X.J : ℝ) * H X F.c) ∧
        1 ≤ size F k ∧ Real.log (size F k) ≤ CT F * Real.log x ^ u F)

end RootEdge487
end


-- 原模块 ScaleBase510
section
namespace ScaleBase510
open Reg Count Dirty Engine EngineRoot RootEdge487

lemma geometric_sum (n : ℕ) (a : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i j : Fin (n+1), (i:ℕ)+1 = (j:ℕ) → 16 * a i ≤ a j) :
    (∑ i, a i) ≤ (16/15:ℝ) * a (Fin.last n) := by
  induction n with
  | zero =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.sum_univ_zero, add_zero, Fin.last_zero]
      nlinarith [ha 0]
  | succ n ih =>
      have hprev := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
        (fun i j h => hstep i.castSucc j.castSucc h)
      rw [Fin.sum_univ_castSucc]
      have hlast := hstep (Fin.last n).castSucc (Fin.last (n+1)) (by simp)
      nlinarith

lemma geometric_cap (n : ℕ) (a : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i j : Fin n, (i:ℕ)+1 = (j:ℕ) → 16 * a i ≤ a j)
    (hcap : ∀ i, a i ≤ M) : (∑ i, a i) ≤ (16/15:ℝ) * M := by
  cases n with
  | zero => simp; positivity
  | succ n =>
      exact le_trans (geometric_sum n a ha hstep)
        (mul_le_mul_of_nonneg_left (hcap _) (by norm_num))

lemma band_cap (X : Data) (K0 : ℕ) (hK0 : 1 ≤ K0) (hX : X.K = K0)
    (c κ Cflat cY L : ℝ) (k : Kern) (hb : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) : (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hm := (Finset.mem_filter.mp hp).1
  rw [hb.1 i] at hm
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
  exact le_trans (by exact_mod_cast hn) (Nat.floor_le (Real.exp_pos _).le)

lemma ratio_cap (X : Data) (K0 : ℕ) (hK0 : 1 ≤ K0) (hX : X.K = K0)
    (c κ Cflat cY L : ℝ) (k : Kern) (hb : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) : ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i) := by
  have hV : 0 ≤ Vb X i := by unfold Vb; positivity
  by_cases hz : Vb X i = 0
  · rw [hz, div_zero]
    exact (Real.exp_pos _).le
  have hpV : 0 < Vb X i := lt_of_le_of_ne hV (Ne.symm hz)
  apply (div_le_iff₀ hpV).mpr
  calc ((P X i).card : ℝ) = ∑ p ∈ P X i, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ P X i, Real.exp (c * X.w i) * (1 / (p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2.pos
      have hpr : (0:ℝ) < p := by exact_mod_cast hpp
      have hcap := band_cap X K0 hK0 hX c κ Cflat cY L k hb i p hp
      rw [mul_one_div, le_div_iff₀ hpr]
      simpa using hcap
    _ = Real.exp (c * X.w i) * Vb X i := by rw [Vb, Finset.mul_sum]

lemma omission_bound (X : Data) (G : Finset (Site X)) (D : ℕ) (c : ℝ)
    (hG : IsG (setup X) G) (hD : IsOmission X G D)
    (hcap : ∀ q : Site X, (val q : ℝ) ≤ Real.exp (c * X.w q.1)) :
    1 ≤ D ∧ (D:ℝ) ≤ Real.exp ((X.J:ℝ) * H X c) := by
  classical
  obtain ⟨o, ho, rfl⟩ := hD
  let T : Finset (Site X) := G \ Finset.univ.image o
  have heq (i : Fin X.K) : T.filter (fun q => q.1 = i) =
      (G.filter (fun q => q.1 = i)).erase (o i) := by
    ext q
    simp only [T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hqG, hqo⟩, hqi⟩
      exact ⟨fun h => hqo ⟨i, h.symm⟩, hqG, hqi⟩
    · rintro ⟨hqne, hqG, hqi⟩
      refine ⟨⟨hqG, ?_⟩, hqi⟩
      rintro ⟨j, hj⟩
      have hji : j = i := by rw [← (ho j).2, hj, hqi]
      subst j
      exact hqne hj.symm
  have hcard (i : Fin X.K) : (T.filter (fun q => q.1 = i)).card = X.J := by
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr (ho i))]
    have hg : (G.filter (fun q => q.1 = i)).card = X.J+1 := hG i
    omega
  have hpos : 1 ≤ ∏ q ∈ T, val q := by
    apply Finset.one_le_prod
    intro q hq
    exact (Finset.mem_filter.mp q.2.2).2.one_le
  refine ⟨hpos, ?_⟩
  change ((∏ q ∈ T, val q : ℕ):ℝ) ≤ _
  push_cast
  calc (∏ q ∈ T, (val q:ℝ)) =
      ∏ i : Fin X.K, ∏ q ∈ T.filter (fun q => q.1 = i), (val q:ℝ) :=
        (Finset.prod_fiberwise T (fun q => q.1) (fun q => (val q:ℝ))).symm
    _ ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) ^ X.J := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.prod_nonneg (fun q hq => Nat.cast_nonneg _)
      · intro i hi
        calc (∏ q ∈ T.filter (fun q => q.1 = i), (val q:ℝ)) ≤
              ∏ q ∈ T.filter (fun q => q.1 = i), Real.exp (c * X.w i) := by
                apply Finset.prod_le_prod₀
                · intro q hq; exact Nat.cast_nonneg _
                · intro q hq
                  have hqi := (Finset.mem_filter.mp hq).2
                  simpa only [hqi] using hcap q
          _ = Real.exp (c * X.w i) ^ X.J := by rw [Finset.prod_const, hcard]
    _ = Real.exp ((X.J:ℝ) * H X c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      rw [RootEdge487.H, Finset.mul_sum]

end ScaleBase510
end


-- 原模块 ScaleFactsProof510
section
namespace ScaleFactsProof510
open Reg Count Dirty Engine EngineRoot RootEdge487 ScaleBase510

/-- The frozen scale conclusion already holds at log x ≥ 1. -/
theorem scaleFacts : RootEdge487.ScaleFacts := by
  classical
  intro F hF
  have hc : 0 ≤ F.c := by linarith [hF.2.1]
  have hκ : 0 < F.κ := hF.2.2.1
  have hθ : 0 < F.θ := hF.2.2.2.1
  have hcθ : 0 < F.cθ := hF.2.2.2.2.2.2.2.2.1
  have hflat : 0 ≤ F.Cflat := by
    have hbound := hF.2.2.2.2.2.2.1
    have hK : (0:ℝ) ≤ F.K0 := Nat.cast_nonneg _
    have hm : 0 ≤ 30 * F.κ * (F.K0:ℝ) := by positivity
    linarith
  refine ⟨max 2 (Real.exp 1), le_max_left _ _, ?_⟩
  intro x hx X hX k A B hat
  have hxp : 0 < x := by have := le_trans (le_max_left _ _) hx; linarith
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxp).mpr
    (le_trans (le_max_right _ _) hx)
  let L := Real.log x
  have hLp : 0 < L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := hLp.le
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hb := hat.1.1
  have hJ : (X.J:ℝ) ≤ L ^ F.κ := hb.2.2.2.1
  have hY : 1 ≤ k.Y := hb.2.2.2.2.1
  have hcap : ∀ i : Fin X.K, F.c * X.w i ≤ L ^ F.θ := hat.1.2.1
  have hYlog : Real.log k.Y ≤ F.cθ * L ^ F.θ := hat.1.2.2.1
  have hw : ∀ i : Fin X.K, 0 ≤ X.w i := by
    intro i
    exact le_trans (mul_nonneg hflat hlogL) (hb.2.2.1 i)
  have ha : ∀ i : Fin X.K, 0 ≤ F.c * X.w i := fun i => mul_nonneg hc (hw i)
  have hH0 : 0 ≤ H X F.c := Finset.sum_nonneg (fun i hi => ha i)
  have hstep : ∀ i j : Fin X.K, (i:ℕ)+1 = (j:ℕ) →
      16 * (F.c * X.w i) ≤ F.c * X.w j := by
    intro i j hij
    calc 16 * (F.c * X.w i) ≤ (8 * F.c) * (F.c * X.w i) :=
          mul_le_mul_of_nonneg_right (by linarith [hF.2.1]) (ha i)
      _ = F.c * (8 * F.c * X.w i) := by ring
      _ ≤ F.c * X.w j := mul_le_mul_of_nonneg_left (hb.2.1 i j hij) hc
  have hH : H X F.c ≤ alpha * L ^ F.θ := by
    exact geometric_cap X.K (fun i => F.c * X.w i) (L ^ F.θ)
      (Real.rpow_nonneg hL0 _) ha hstep hcap
  have hLK : 1 ≤ L ^ F.κ := Real.one_le_rpow hL1 hκ.le
  refine ⟨hL1, by linarith, hH0, hH, ?_, ?_⟩
  · intro i
    exact ratio_cap X F.K0 F.hK0 hX F.c F.κ F.Cflat F.cY L k hb i
  · intro hactive
    obtain ⟨G, D, hG, hD, hdlo, hdhi⟩ :
        ∃ (G : Finset (Site X)) (D : ℕ), IsG (setup X) G ∧ IsOmission X G D ∧
          k.d0 ≤ (D:ℝ) ∧ (D:ℝ) < 2 * k.d0 := by
      by_contra hn
      exact hactive (fun G hG D hD hwin => hn ⟨G, D, hG, hD, hwin⟩)
    have ho := omission_bound X G D F.c hG hD (fun q =>
      band_cap X F.K0 F.hK0 hX F.c F.κ F.Cflat F.cY L k hb q.1 (val q) q.2.2)
    have hD1 : (1:ℝ) ≤ D := by exact_mod_cast ho.1
    have hdhalf : 1/2 < k.d0 := by linarith
    have hdp : 0 < k.d0 := by linarith
    have hdup : k.d0 ≤ Real.exp ((X.J:ℝ) * H X F.c) := le_trans hdlo ho.2
    have hU : 0 ≤ U F := le_max_right _ _
    have hv : 0 ≤ v F := abs_nonneg _
    have hcp32 : 32 ≤ cp F := by
      have hm : 0 ≤ 16384 * v F * U F := by positivity
      unfold cp
      linarith
    have hcpp : 0 < cp F := by linarith
    have hsize : 1 ≤ size F k := by
      unfold size
      have hd16 : 16 < cp F * k.d0 := by nlinarith
      have hs : cp F * k.d0 ≤ cp F * k.d0 * k.Y :=
        le_mul_of_one_le_right (by positivity) hY
      linarith
    have hsizep : 0 < size F k := by linarith
    have hlogd : Real.log k.d0 ≤ (X.J:ℝ) * H X F.c :=
      (Real.log_le_iff_le_exp hdp).mpr hdup
    have hu : 0 ≤ u F := by unfold u; linarith
    have hLu : 1 ≤ L ^ u F := Real.one_le_rpow hL1 hu
    have hpow : L ^ F.κ * L ^ F.θ = L ^ u F := by
      rw [← Real.rpow_add hLp]
      congr 1
      unfold u
      ring
    have hJH : (X.J:ℝ) * H X F.c ≤ alpha * L ^ u F := by
      calc (X.J:ℝ) * H X F.c ≤ L ^ F.κ * (alpha * L ^ F.θ) :=
            mul_le_mul hJ hH hH0 (Real.rpow_nonneg hL0 _)
        _ = alpha * L ^ u F := by rw [← mul_assoc, mul_comm _ alpha, mul_assoc, hpow]
    have hcpLog : 0 ≤ Real.log (cp F) := Real.log_nonneg (by linarith)
    have hlogcp : Real.log (cp F) ≤ Real.log (cp F) * L ^ u F :=
      le_mul_of_one_le_right hcpLog hLu
    have htheta : L ^ F.θ ≤ L ^ u F :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by unfold u; linarith)
    have hlogY : Real.log k.Y ≤ F.cθ * L ^ u F :=
      le_trans hYlog (mul_le_mul_of_nonneg_left htheta hcθ.le)
    refine ⟨hdhalf, hdup, hsize, ?_⟩
    have helog : Real.log (size F k) = Real.log (cp F) + Real.log k.d0 + Real.log k.Y := by
      unfold size
      rw [Real.log_mul (mul_pos hcpp hdp).ne' (by linarith : k.Y ≠ 0),
        Real.log_mul hcpp.ne' hdp.ne']
    rw [helog]
    unfold CT
    nlinarith

end ScaleFactsProof510
end


-- 原模块 RootEdgeStartFacts487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def StartFacts : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      3600 * Real.log 4 ≤ Real.log x ∧ 2 ≤ A ∧ 2 ≤ B ∧ 1 ≤ size F k ∧
      v F * size F k ≤ A * B / 2 ∧ BandHyp X ∧
      (∀ i : Fin X.K, 0 ≤ F.c * X.w i) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i,
        (p : ℝ) ≤ Real.exp (F.c * X.w i) ∧ ¬ (p : ℤ) ∣ F.ν) ∧
      PathBoundAt F.ν k A B (size F k) 1

end RootEdge487
end


-- 原模块 StartFactsProof529
section
/-! unit: proof of the frozen n115 `RootEdge487.StartFacts` from the frozen n114
`RootEdge487.ScaleFacts` (passed to the gate with `--uses n114`).
Witness: `max s_F (exp Λ)`, where `s_F` is the n114 threshold and
`Λ = max (max (3600 log 4) (6 log (2v))) (max v (36 CT^2))`. -/

namespace StartFactsProof529
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

/-- A member of a band (under `BHyp`) is a prime in `(exp w_i, exp (c w_i)]`. -/
lemma band_facts {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ} {X : Data} {hX : X.K = K0}
    {k : Kern} (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (i : Fin X.K) {p : ℕ}
    (hp : p ∈ X.band i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  rw [hb.1 i] at hp
  obtain ⟨hr, hpr, hlt⟩ := Finset.mem_filter.mp hp
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ⟨hpr, hlt, le_trans (by exact_mod_cast hn) (Nat.floor_le (Real.exp_pos _).le)⟩

/-- Spaced nonnegative starts: `c w_i ≤ w_j` whenever `i < j`. -/
lemma spaced_mono {K : ℕ} {c : ℝ} (hc : 2 ≤ c) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) :
    ∀ (d : ℕ) (i j : Fin K), (i : ℕ) + 1 + d = (j : ℕ) → c * w i ≤ w j := by
  intro d
  induction d with
  | zero =>
    intro i j hij
    have h1 := hs i j (by simpa using hij)
    have h2 : c * w i ≤ 8 * c * w i := by nlinarith [hw i]
    linarith
  | succ d ih =>
    intro i j hij
    have hjK := j.2
    have hj : (j : ℕ) - 1 < K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj⟩ (by show (i : ℕ) + 1 + d = (j : ℕ) - 1; omega)
    have h2 := hs ⟨(j : ℕ) - 1, hj⟩ j (by show (j : ℕ) - 1 + 1 = (j : ℕ); omega)
    have h3 : w ⟨(j : ℕ) - 1, hj⟩ ≤ 8 * c * w ⟨(j : ℕ) - 1, hj⟩ := by
      nlinarith [hw ⟨(j : ℕ) - 1, hj⟩]
    linarith

/-- `BandHyp` from `BHyp` with nonnegative starts. -/
lemma bandHyp_of {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ} {X : Data} {hX : X.K = K0}
    {k : Kern} (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ X.w i) : BandHyp X := by
  have mono := spaced_mono hc X.w hw hb.2.1
  refine ⟨fun i p hp => ⟨(band_facts hb i hp).1, (band_facts hb i hp).2.1⟩, ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨_, hlo_i, hhi_i⟩ := band_facts hb i hpi
  obtain ⟨_, hlo_j, hhi_j⟩ := band_facts hb j hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℕ) < (j : ℕ) := h
    have hm := Real.exp_le_exp.mpr (mono ((j : ℕ) - (i : ℕ) - 1) i j (by omega))
    linarith
  · have h' : (j : ℕ) < (i : ℕ) := h
    have hm := Real.exp_le_exp.mpr (mono ((i : ℕ) - (j : ℕ) - 1) j i (by omega))
    linarith

lemma det_swap (z w : Vec) : det w z = -det z w := by
  unfold det; ring

/-- A nonzero one-edge envelope forces `|det z z'| ≤ 2 d0 (max T0 0) Y`. -/
lemma env_det_bound {k : Kern} {T0 : ℝ} {ψ : ℝ → ℝ} (hψ : ∀ t, T0 < |t| → ψ t = 0)
    (hk : k.ψ1 = ψ) (hY : 0 < k.Y) {z z' : Vec} {D a b : ℕ} (h : env k z z' D a b ≠ 0) :
    |((det z z' : ℤ) : ℝ)| ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
  unfold env at h
  by_cases hdvd : (D : ℤ) ∣ det z z'
  · rw [ite_eq_left hdvd] at h
    by_cases hwin : k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0
    · rw [ite_eq_left hwin] at h
      have hψne : k.ψ1 (((det z z' / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
        intro h0; apply h; rw [h0]; simp
      rw [hk] at hψne
      have hq : |(((det z z' / D : ℤ) : ℝ) / k.Y)| ≤ T0 := by
        by_contra hcon; push_neg at hcon; exact hψne (hψ _ hcon)
      have hdet : det z z' = (D : ℤ) * (det z z' / D) := (Int.mul_ediv_cancel' hdvd).symm
      have hq' : |((det z z' / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
        rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hq
        exact le_trans hq (mul_le_mul_of_nonneg_right (le_max_left _ _) hY.le)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hd0 : 0 ≤ 2 * k.d0 := by linarith [hwin.2]
      rw [hdet]
      push_cast
      rw [abs_mul, Nat.abs_cast]
      calc (D : ℝ) * |((det z z' / D : ℤ) : ℝ)|
          ≤ (2 * k.d0) * |((det z z' / D : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right hwin.2.le (abs_nonneg _)
        _ ≤ 2 * k.d0 * (max T0 0 * k.Y) := mul_le_mul_of_nonneg_left hq' hd0
    · rw [ite_eq_right hwin] at h; simp at h
  · rw [ite_eq_right hdvd] at h; exact absurd rfl h

/-- First-coordinate window at the real root forces `τ ∈ [1/16, 16]`. -/
lemma tau_bounds {A s τ : ℝ} (hA : 0 < A) (hs1 : 1 ≤ s) (hs16 : s ≤ 16)
    (h1 : A ≤ A * s * τ) (h2 : A * s * τ ≤ 16 * A) : 1 / 16 ≤ τ ∧ τ ≤ 16 := by
  have e1 : 1 ≤ s * τ := by
    by_contra hcon; push_neg at hcon; nlinarith
  have e2 : s * τ ≤ 16 := by
    by_contra hcon; push_neg at hcon; nlinarith
  have hτ : 0 < τ := by
    by_contra hcon; push_neg at hcon; nlinarith
  constructor <;> nlinarith

/-- Line 960 at `R = 1` with the frozen size `(32 + 16384 |ν| max T0 0) d0 Y`. -/
lemma path_bound {ν : ℤ} {k : Kern} {A B T0 : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t, T0 < |t| → ψ t = 0) (hk : k.ψ1 = ψ) (hY : 1 ≤ k.Y) (hd : 1 / 2 < k.d0)
    (hA : 0 < A) (hν : 1 ≤ |(ν : ℝ)|) :
    PathBoundAt ν k A B ((32 + 16384 * |(ν : ℝ)| * max T0 0) * k.d0 * k.Y) 1 := by
  intro s t0 r n z Dd a b hs1 hs16 hr0 hr1 hn1 hn2 hz0 hfirst hedge
  have hYp : 0 < k.Y := by linarith
  have hU : 0 ≤ max T0 0 := le_max_right _ _
  have hE0 : 0 ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  have htau : ∀ j ≤ n, 1 / 16 ≤ tau ((ν : ℝ) * r) (z j) ∧ tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hfirst j hj
    simp only [gEr] at h1 h2
    exact tau_bounds hA hs1 hs16 h1 h2
  have hdetb : ∀ j < n, |((det (z j) (z (j + 1)) : ℤ) : ℝ)| ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
    intro j hj
    rcases hedge j hj with h | h
    · exact env_det_bound hψ hk hYp h
    · have h' := env_det_bound hψ hk hYp h
      rwa [det_swap, Int.cast_neg, abs_neg] at h'
  -- the second coordinates
  have hsec : ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 272 * (2 * k.d0 * (max T0 0 * k.Y)) := by
    intro j hj
    have hj2 : j ≤ 2 := by omega
    interval_cases j
    · rw [hz0]; simp [e1]; positivity
    · have h := hdetb 0 (by omega)
      rw [hz0] at h
      simp only [det, e1, zero_add] at h
      push_cast at h
      simp only [one_mul, zero_mul, sub_zero] at h
      linarith
    · have h0 := hdetb 0 (by omega)
      have h1 := hdetb 1 (by omega)
      rw [hz0] at h0
      simp only [det, e1, zero_add] at h0
      push_cast at h0
      simp only [one_mul, zero_mul, sub_zero] at h0
      obtain ⟨ht1lo, ht1hi⟩ := htau 1 (by omega)
      obtain ⟨ht2lo, ht2hi⟩ := htau 2 (by omega)
      have hid : ((det (z 1) (z 2) : ℤ) : ℝ) =
          tau ((ν : ℝ) * r) (z 1) * ((z 2).2 : ℝ) - ((z 1).2 : ℝ) * tau ((ν : ℝ) * r) (z 2) := by
        simp only [det, tau]; push_cast; ring
      simp only [Nat.reduceAdd] at h1
      rw [hid] at h1
      set E := 2 * k.d0 * (max T0 0 * k.Y)
      set t1 := tau ((ν : ℝ) * r) (z 1)
      set t2 := tau ((ν : ℝ) * r) (z 2)
      have hprod : |((z 1).2 : ℝ) * t2| ≤ 16 * E := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t2)]
        nlinarith [abs_nonneg ((z 1).2 : ℝ)]
      have hmain : |t1 * ((z 2).2 : ℝ)| ≤ 17 * E := by
        have habs := abs_add_le (t1 * ((z 2).2 : ℝ) - ((z 1).2 : ℝ) * t2) (((z 1).2 : ℝ) * t2)
        simp only [sub_add_cancel] at habs
        linarith
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t1)] at hmain
      nlinarith [abs_nonneg ((z 2).2 : ℝ)]
  intro j hj
  have hs2 := hsec j hj
  obtain ⟨htlo, hthi⟩ := htau j hj
  have hfirst_eq : ((z j).1 : ℝ) = tau ((ν : ℝ) * r) (z j) + (ν : ℝ) * r * ((z j).2 : ℝ) := by
    simp only [tau]; ring
  have hνr : |(ν : ℝ) * r| ≤ |(ν : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right (abs_nonneg _) hr1.le
  have hprod2 : |(ν : ℝ) * r * ((z j).2 : ℝ)| ≤
      |(ν : ℝ)| * (272 * (2 * k.d0 * (max T0 0 * k.Y))) := by
    rw [abs_mul]
    exact mul_le_mul hνr hs2 (abs_nonneg _) (abs_nonneg _)
  have h1 : |((z j).1 : ℝ)| ≤ 16 + |(ν : ℝ)| * (272 * (2 * k.d0 * (max T0 0 * k.Y))) := by
    rw [hfirst_eq]
    have := abs_add_le (tau ((ν : ℝ) * r) (z j)) ((ν : ℝ) * r * ((z j).2 : ℝ))
    rw [abs_of_pos (by linarith : (0 : ℝ) < tau ((ν : ℝ) * r) (z j))] at this
    linarith
  have hdY : 1 / 2 ≤ k.d0 * k.Y := by nlinarith
  have hP : 0 ≤ |(ν : ℝ)| * k.d0 * max T0 0 * k.Y := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  have hQ : 0 ≤ k.d0 * max T0 0 * k.Y := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  constructor
  · nlinarith
  · nlinarith

/-- The frozen n115 statement, from the frozen n114 statement. -/
theorem startFacts (h114 : RootEdge487.ScaleFacts) : RootEdge487.StartFacts := by
  intro F hF
  obtain ⟨s0, hs0, hS⟩ := h114 F hF
  obtain ⟨hν, hc, hκ, hθ, hθκ, _hA0, hCflat, _hcY, hcθ, _hψm, hψ⟩ := hF
  refine ⟨max s0 (Real.exp (max (max (3600 * Real.log 4) (6 * Real.log (2 * v F)))
    (max (v F) (36 * CT F ^ 2)))), le_trans hs0 (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact
  obtain ⟨hL1, -, -, -, -, hactS⟩ := hS x (le_trans (le_max_left _ _) hx) X hX k A B hAt
  obtain ⟨hd, -, hsize1, hlogsize⟩ := hactS hact
  set L := Real.log x with hLdef
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
  have hLΛ : max (max (3600 * Real.log 4) (6 * Real.log (2 * v F)))
      (max (v F) (36 * CT F ^ 2)) ≤ L :=
    (Real.le_log_iff_exp_le hxpos).mpr (le_trans (le_max_right _ _) hx)
  have h3600 : 3600 * Real.log 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLΛ
  have h2v : 6 * Real.log (2 * v F) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLΛ
  have hvL : v F ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
  have hCT36 : 36 * CT F ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLΛ
  have hLp : 0 < L := by linarith
  -- fixed-data signs
  have hv1 : 1 ≤ v F := by
    unfold v
    have h := Int.one_le_abs hν
    have h' : ((1 : ℤ) : ℝ) ≤ ((|F.ν| : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_abs] using h'
  have hU : 0 ≤ U F := le_max_right _ _
  have hcp32 : 32 ≤ cp F := by
    have hm : 0 ≤ 16384 * v F * U F := by have := hv1; positivity
    unfold cp; linarith
  have hCT : 0 ≤ CT F := by
    unfold CT alpha
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ cp F)
    linarith
  have hCflat1 : 1 ≤ F.Cflat := by
    have : 0 ≤ 30 * F.κ * (F.K0 : ℝ) := by positivity
    linarith
  -- the At pieces
  have hb := hAt.1.1
  have hk : k.ψ1 = F.ψ := hAt.1.2.2.2.2.2.2
  have hY : 1 ≤ k.Y := hb.2.2.2.2.1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hstart : ∀ i, Real.log L ≤ X.w i := fun i =>
    le_trans (le_mul_of_one_le_left hlogL hCflat1) (hb.2.2.1 i)
  have hw : ∀ i, 0 ≤ X.w i := fun i => le_trans hlogL (hstart i)
  -- x^(1/6) = exp (L/6) ≥ 2
  have hx6 : x ^ (1 / 6 : ℝ) = Real.exp (L * (1 / 6)) := Real.rpow_def_of_pos hxpos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hx62 : 2 ≤ x ^ (1 / 6 : ℝ) := by
    rw [hx6]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L * (1 / 6)) := Real.exp_le_exp.mpr (by nlinarith)
  have hA2 : 2 ≤ A := le_trans hx62 hAt.2.1
  have hB2 : 2 ≤ B := le_trans hx62 hAt.2.2
  -- the product bound v * size ≤ A B / 2
  have hprod : v F * size F k ≤ A * B / 2 := by
    have hu0 : 0 ≤ u F := by unfold u; linarith
    have hu : u F ≤ 1 / 2 := by unfold u; linarith
    have hLu : L ^ u F ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hu
    have hM0 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLp.le _
    have hMM : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hLp]; norm_num
    have h6 : 6 * CT F ≤ L ^ (1 / 2 : ℝ) := by
      by_contra hcon; push_neg at hcon
      have : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) < (6 * CT F) * (6 * CT F) :=
        mul_self_lt_mul_self hM0 hcon
      nlinarith
    have hCTL : CT F * L ^ u F ≤ L / 6 := by
      calc CT F * L ^ u F ≤ CT F * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hLu hCT
        _ ≤ L / 6 := by nlinarith
    have hsizep : 0 < size F k := by linarith
    have h2vp : 0 < 2 * v F := by linarith
    have hlog : Real.log (2 * v F * size F k) ≤ L * (1 / 6) + L * (1 / 6) := by
      rw [Real.log_mul h2vp.ne' hsizep.ne']
      linarith
    have hle : 2 * v F * size F k ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [hx6, ← Real.exp_add]
      exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have hAB : x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) ≤ A * B :=
      mul_le_mul hAt.2.1 hAt.2.2 (by linarith) (by linarith)
    linarith
  refine ⟨h3600, hA2, hB2, hsize1, hprod, bandHyp_of hb hc hw,
    fun i => mul_nonneg (by linarith) (hw i), ?_, ?_⟩
  · intro i p hp
    have hpb : p ∈ X.band i := (Finset.mem_filter.mp hp).1
    obtain ⟨_, hlo, hhi⟩ := band_facts hb i hpb
    refine ⟨hhi, ?_⟩
    intro hdiv
    -- p > exp (w i) ≥ L ≥ v = |ν| ≥ p
    have hexpL : L ≤ Real.exp (X.w i) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLp).symm
        _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hstart i)
    have hνpos : 0 < |F.ν| := abs_pos.mpr hν
    have hle : (p : ℤ) ≤ |F.ν| := Int.le_of_dvd hνpos ((dvd_abs _ _).mpr hdiv)
    have hle' : (p : ℝ) ≤ v F := by
      unfold v
      have : (((p : ℤ)) : ℝ) ≤ ((|F.ν| : ℤ) : ℝ) := Int.cast_le.mpr hle
      simpa [Int.cast_abs] using this
    linarith
  · have hpb := path_bound (ν := F.ν) (A := A) (B := B) hψ hk hY hd (by linarith) hv1
    simpa [size, cp, v, U] using hpb

end StartFactsProof529
end


-- 原模块 RootEdgeGeometryEnvelopes487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def GeometryEnvelopes : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      (∀ p ∈ keys X F.ν (size F k),
        (modulus X p : ℝ) ≤ Real.exp (3 * alpha * Real.log x ^ u F)) ∧
      boundary X k F.ν F.c (size F k) ≤ Real.exp (CB F * Real.log x ^ u F)

end RootEdge487
end


-- 原模块 GeometryProduct535
section
namespace GeometryProduct535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset
open Classical

lemma band_cap (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ)
    (hat : At F x X hX k A B) (q : Site X) : (Dirty.val q:ℝ) ≤ Real.exp (F.c * X.w q.1) := by
  have hm := (mem_filter.mp q.2.2).1
  rw [hat.1.1.1 q.1] at hm
  have hn : Dirty.val q ≤ ⌊Real.exp (F.c * X.w q.1)⌋₊ := by
    have hh := mem_range.mp (mem_filter.mp hm).1
    simpa only [Dirty.val] using Nat.le_of_lt_succ hh
  exact (show (Dirty.val q:ℝ) ≤ (⌊Real.exp (F.c * X.w q.1)⌋₊:ℝ) by exact_mod_cast hn).trans
    (Nat.floor_le (Real.exp_pos _).le)

lemma union_card (X : Data) (G G' : Finset (Site X))
    (hG : IsG (setup X) G) (hG' : IsG (setup X) G') (hj : JoinedG X G G') (i : Fin X.K) :
    ((G ∪ G').filter (fun q => q.1=i)).card = X.J+2 := by
  have he : (G ∪ G').filter (fun q => q.1=i) =
      G.filter (fun q => q.1=i) ∪ G'.filter (fun q => q.1=i) := by ext q; simp; tauto
  have hi : G.filter (fun q => q.1=i) ∩ G'.filter (fun q => q.1=i) =
      (G ∩ G').filter (fun q => q.1=i) := by ext q; simp; tauto
  have hh := card_union_add_card_inter (G.filter (fun q => q.1=i)) (G'.filter (fun q => q.1=i))
  rw [← he, hi] at hh
  have hg := hG i
  have hg' := hG' i
  have hji := hj i
  change (G.filter (fun q => q.1=i)).card = X.J+1 at hg
  change (G'.filter (fun q => q.1=i)).card = X.J+1 at hg'
  omega

lemma modulus_cap (F : Fixed) (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ)
    (hat : At F x X hX k A B) (p : Key X) (hp : p ∈ keys X F.ν T) :
    (RootEdge487.modulus X p:ℝ) ≤ Real.exp (((X.J:ℝ)+2)*H X F.c) := by
  obtain ⟨hp',hj,hl⟩ := mem_filter.mp hp
  have hg := mem_product.mp (mem_product.mp hp').2
  have hG : IsG (setup X) p.2.1 := by simpa only [lists,mem_filter,mem_univ,true_and] using hg.1
  have hG' : IsG (setup X) p.2.2 := by simpa only [lists,mem_filter,mem_univ,true_and] using hg.2
  let U := p.2.1 ∪ p.2.2
  have hprod : ∏ r ∈ U.image Dirty.val, r ≤ ∏ q ∈ U, Dirty.val q := by
    apply prod_image_le_of_one_le
    intro r hr
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp q.2.2).2.one_le
  calc (RootEdge487.modulus X p:ℝ) ≤ ((∏ q ∈ U, Dirty.val q : ℕ):ℝ) := by
        exact_mod_cast hprod
    _ = ∏ i : Fin X.K, ∏ q ∈ U.filter (fun q => q.1=i), (Dirty.val q:ℝ) := by
      push_cast
      exact (prod_fiberwise U (fun q : Site X => q.1) (fun q => (Dirty.val q:ℝ))).symm
    _ ≤ ∏ i : Fin X.K, Real.exp (F.c * X.w i) ^ (X.J+2) := by
      apply prod_le_prod₀
      · intro i _; exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      · intro i _
        calc (∏ q ∈ U.filter (fun q => q.1=i), (Dirty.val q:ℝ)) ≤
            ∏ q ∈ U.filter (fun q => q.1=i), Real.exp (F.c * X.w i) := by
              apply prod_le_prod₀
              · intro q _; exact Nat.cast_nonneg _
              · intro q hq
                have hi := (mem_filter.mp hq).2
                simpa only [hi] using band_cap F x X hX k A B hat q
          _ = _ := by rw [prod_const,union_card X p.2.1 p.2.2 hG hG' hj i]
    _ = Real.exp (((X.J:ℝ)+2)*H X F.c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [RootEdge487.H,mul_sum]

end GeometryProduct535
end


-- 原模块 GeometryLog535
section
namespace GeometryLog535
open Reg Count Dirty Engine EngineRoot RootEdge487

lemma log_overhead (L u : ℝ) (hL : 0 < L) (hu : 0 < u) :
    Real.log L ≤ L^u / (Real.exp 1 * u) := by
  have hp := Real.rpow_pos_of_pos hL u
  have he := Real.exp_pos (1:ℝ)
  have hh := Real.log_le_sub_one_of_pos (div_pos hp he)
  rw [Real.log_div hp.ne' he.ne', Real.log_rpow hL, Real.log_exp] at hh
  apply (le_div_iff₀ (mul_pos he hu)).mpr
  have hb : u * Real.log L ≤ L^u / Real.exp 1 := by linarith
  have hc := (le_div_iff₀ he).mp hb
  nlinarith

lemma log_m_cap (F : Fixed) (K J : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hκ : 0 < F.κ) (hθ : 0 < F.θ) (hm : (J:ℝ)+1 ≤ 2 * L^F.κ) :
    (K:ℝ) * Real.log ((J:ℝ)+1) ≤
      ((K:ℝ)*Real.log 2 + (K:ℝ)*F.κ/(Real.exp 1*u F)) * L^u F := by
  have hLp : 0 < L := by linarith
  have hu : 0 < u F := by unfold u; linarith
  have ht : 1 ≤ L^u F := Real.one_le_rpow hL hu.le
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlm : Real.log ((J:ℝ)+1) ≤ Real.log 2 + F.κ*Real.log L := by
    calc Real.log ((J:ℝ)+1) ≤ Real.log (2*L^F.κ) := Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLp _).ne',Real.log_rpow hLp]
  calc (K:ℝ)*Real.log ((J:ℝ)+1) ≤ (K:ℝ)*(Real.log 2 + F.κ*Real.log L) :=
      mul_le_mul_of_nonneg_left hlm (Nat.cast_nonneg _)
    _ ≤ (K:ℝ)*(Real.log 2 * L^u F + F.κ*(L^u F/(Real.exp 1*u F))) := by
      gcongr
      · exact le_mul_of_one_le_right h2 ht
      · exact log_overhead L (u F) hLp hu
    _ = _ := by ring

lemma power_H (F : Fixed) (J n : ℕ) (L H : ℝ) (hL : 1 ≤ L) (hκ : 0 ≤ F.κ)
    (hJ : (J:ℝ) ≤ L^F.κ) (hH0 : 0 ≤ H) (hH : H ≤ alpha*L^F.θ) :
    ((J:ℝ)+n)*H ≤ ((n:ℝ)+1)*alpha*L^u F := by
  have hLK : 1 ≤ L^F.κ := Real.one_le_rpow hL hκ
  have hpow : L^F.κ * L^F.θ = L^u F := by
    rw [← Real.rpow_add (by linarith : 0<L)]
    congr 1
    unfold u
    ring
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  calc ((J:ℝ)+n)*H ≤ (((n:ℝ)+1)*L^F.κ)*(alpha*L^F.θ) :=
      mul_le_mul (by nlinarith [hn]) hH hH0 (by positivity)
    _ = _ := by rw [← hpow]; ring

lemma multiplier_bounds (F : Fixed) (K J : ℕ) (L H Y : ℝ)
    (hK : K = F.K0) (hL : 1 ≤ L) (hκ : 0 < F.κ) (hθ : 0 < F.θ)
    (hcθ : 0 ≤ F.cθ) (hJ : (J:ℝ) ≤ L^F.κ)
    (hm : (J:ℝ)+1 ≤ 2*L^F.κ) (hH0 : 0 ≤ H) (hH : H ≤ alpha*L^F.θ)
    (hY : 1 ≤ Y) (hlogY : Real.log Y ≤ F.cθ*L^F.θ) :
    (((J:ℝ)+1)^K * Y^(1/5:ℝ)) * (Real.exp ((J:ℝ)*H)*Y^(1/5:ℝ)) ≤
        Real.exp (D1 F * L^u F) ∧
    (2^K * ((J:ℝ)+1)^(2*K) * Real.exp (2*H)) * Real.exp (((J:ℝ)+1)*H) ≤
        Real.exp (D2 F * L^u F) := by
  have hLp : 0 < L := by linarith
  have hYp : 0 < Y := by linarith
  have hmp : 0 < (J:ℝ)+1 := by positivity
  have ht : 1 ≤ L^u F := Real.one_le_rpow hL (by unfold u; linarith)
  have hmLog := log_m_cap F K J L hL hκ hθ hm
  have hJH : (J:ℝ)*H ≤ alpha*L^u F := by
    have hh := power_H F J 0 L H hL hκ.le hJ hH0 hH
    simpa using hh
  have hJ3H : ((J:ℝ)+3)*H ≤ 4*alpha*L^u F := by
    have hh := power_H F J 3 L H hL hκ.le hJ hH0 hH
    norm_num at hh
    exact hh
  have hθu : L^F.θ ≤ L^u F := Real.rpow_le_rpow_of_exponent_le hL (by unfold u; linarith)
  have hlogYu : Real.log Y ≤ F.cθ*L^u F := hlogY.trans (mul_le_mul_of_nonneg_left hθu hcθ)
  constructor
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hmp K).ne' (Real.rpow_pos_of_pos hYp _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hYp _).ne',
      Real.log_pow, Real.log_exp, Real.log_rpow hYp]
    have hsum := add_le_add (add_le_add hmLog hJH)
      (mul_le_mul_of_nonneg_left hlogYu (by norm_num : (0:ℝ)≤2/5))
    rw [hK] at hsum
    unfold D1
    rw [hK]
    nlinarith
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hmp _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
    have hconst : (K:ℝ)*Real.log 2 ≤ (K:ℝ)*Real.log 2 * L^u F :=
      le_mul_of_one_le_right (by positivity) ht
    have hsum := add_le_add (add_le_add hconst (mul_le_mul_of_nonneg_left hmLog (by norm_num : (0:ℝ)≤2))) hJ3H
    rw [hK] at hsum
    push_cast
    unfold D2
    rw [hK]
    simp only [div_eq_mul_inv] at hsum ⊢
    nlinarith only [hsum]

end GeometryLog535
end


-- 原模块 GeometryBoundary535
section
namespace GeometryBoundary535
open Reg Count Dirty Engine EngineRoot RootEdge487
open GeometryLog535

lemma absorb_coefficient (a d t b : ℝ) (ha : 1 ≤ a) (ht : 1 ≤ t)
    (hb : b ≤ Real.exp (d*t)) : a*b ≤ Real.exp ((Real.log a+d)*t) := by
  have hap : 0 < a := by linarith
  calc a*b ≤ a*Real.exp (d*t) := mul_le_mul_of_nonneg_left hb hap.le
    _ = Real.exp (Real.log a+d*t) := by rw [Real.exp_add,Real.exp_log hap]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := le_mul_of_one_le_right (Real.log_nonneg ha) ht
      nlinarith

lemma root_bound (F : Fixed) (X : Data) (k : Kern) (L : ℝ)
    (hK : X.K = F.K0) (hL : 1 ≤ L) (hκ : 0 < F.κ) (hθ : 0 < F.θ)
    (hcθ : 0 ≤ F.cθ) (hJ : (X.J:ℝ) ≤ L^F.κ)
    (hm : (X.J:ℝ)+1 ≤ 2*L^F.κ) (hH0 : 0 ≤ H X F.c)
    (hH : H X F.c ≤ alpha*L^F.θ) (hY : 1 ≤ k.Y)
    (hlogY : Real.log k.Y ≤ F.cθ*L^F.θ) :
    rootBound X k F.ν F.c ≤ Real.exp (CN F * L^u F) := by
  let t := L^u F
  let A1 := ((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ)
  let M1 := Real.exp ((X.J:ℝ)*H X F.c)*k.Y^(1/5:ℝ)
  let A2 := (2:ℝ)^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X F.c)
  let M2 := Real.exp (((X.J:ℝ)+1)*H X F.c)
  let E := Real.exp (max (D1 F) (D2 F)*t)
  have ht : 1 ≤ t := Real.one_le_rpow hL (by unfold u; linarith)
  have hYp : 1 ≤ k.Y^(1/5:ℝ) := Real.one_le_rpow hY (by norm_num)
  have hmpos : (1:ℝ) ≤ (X.J:ℝ)+1 := by
    have hn : (0:ℝ) ≤ X.J := Nat.cast_nonneg _
    linarith
  have hA1 : 1 ≤ A1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmpos) hYp
  have hM1 : 1 ≤ M1 := one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) hH0)) hYp
  have hM2 : 1 ≤ M2 := Real.one_le_exp_iff.mpr (by positivity)
  have hA20 : 0 ≤ A2 := by dsimp [A2]; positivity
  have hp := multiplier_bounds F X.K X.J L (H X F.c) k.Y hK hL hκ hθ hcθ hJ hm hH0 hH hY hlogY
  have hp1 : A1*M1 ≤ E := hp.1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have hp2 : A2*M2 ≤ E := hp.2.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
  have hA1E : A1 ≤ E := (le_mul_of_one_le_right (by linarith : 0≤A1) hM1).trans hp1
  have hA2E : A2 ≤ E := (le_mul_of_one_le_right hA20 hM2).trans hp2
  have hE : 1 ≤ E := (one_le_mul_of_one_le_of_one_le hA1 hM1).trans hp1
  have hv : 0 ≤ v F := abs_nonneg _
  have hvp1 := mul_le_mul_of_nonneg_left hp1 hv
  have hvp2 := mul_le_mul_of_nonneg_left hp2 hv
  have hrb : rootBound X k F.ν F.c = 2+2*A1*(v F*M1+1)+2*A2*(v F*M2+1) := by
    dsimp [rootBound,A1,M1,A2,M2,v]
    ring
  have hmain : rootBound X k F.ν F.c ≤ (4*v F+6)*E := by
    rw [hrb]
    nlinarith
  exact hmain.trans (by
    simpa only [CN,t,E] using absorb_coefficient (4*v F+6) (max (D1 F) (D2 F)) t E
      (by linarith) ht (le_refl E))

lemma boundary_bound (F : Fixed) (X : Data) (k : Kern) (L T : ℝ)
    (ht : 1 ≤ L^u F) (hT : 1 ≤ T) (hlogT : Real.log T ≤ CT F*L^u F)
    (hr : rootBound X k F.ν F.c ≤ Real.exp (CN F*L^u F)) :
    boundary X k F.ν F.c T ≤ Real.exp (CB F*L^u F) := by
  let E := Real.exp (max (CT F) (CN F)*L^u F)
  have hE0 : 0 ≤ L^u F := by linarith
  have hTE : T ≤ E := ((Real.log_le_iff_le_exp (by linarith : 0<T)).mp hlogT).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0))
  have hRE : rootBound X k F.ν F.c ≤ E := hr.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0))
  have hv : 0 ≤ v F := abs_nonneg _
  have hVE := mul_le_mul_of_nonneg_left hTE hv
  have hmain : boundary X k F.ν F.c T ≤ (10240*(v F+1)+30)*E := by
    change 10240*(v F*T+1)+30*rootBound X k F.ν F.c ≤ _
    nlinarith
  exact hmain.trans (by
    simpa only [CB,E] using absorb_coefficient (10240*(v F+1)+30) (max (CT F) (CN F)) (L^u F) E
      (by linarith) ht (le_refl E))

end GeometryBoundary535
end


-- 原模块 GeometryEnvelopeProof535
section
namespace GeometryEnvelopeProof535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479
open GeometryProduct535 GeometryLog535 GeometryBoundary535

 theorem geometryEnvelopes (hScale : RootEdge487.ScaleFacts) : RootEdge487.GeometryEnvelopes := by
  intro F hF
  obtain ⟨x0,hx02,hs⟩ := hScale F hF
  refine ⟨x0,hx02,?_⟩
  intro x hx X hX k A B hat ha
  obtain ⟨hL,hm,hH0,hH,hr,hactive⟩ := hs x hx X hX k A B hat
  obtain ⟨hd,hdup,hT,hlogT⟩ := hactive ha
  have hκ : 0 < F.κ := hF.2.2.1
  have hθ : 0 < F.θ := hF.2.2.2.1
  have hcθ : 0 ≤ F.cθ := hF.2.2.2.2.2.2.2.2.1.le
  have hJ : (X.J:ℝ) ≤ (Real.log x)^F.κ := hat.1.1.2.2.2.1
  have hY : 1 ≤ k.Y := hat.1.1.2.2.2.2.1
  have hlogY : Real.log k.Y ≤ F.cθ*(Real.log x)^F.θ := hat.1.2.2.1
  have ht : 1 ≤ (Real.log x)^u F := Real.one_le_rpow hL (by unfold u; linarith)
  constructor
  · intro p hp
    calc (RootEdge487.modulus X p:ℝ) ≤ Real.exp (((X.J:ℝ)+2)*H X F.c) := modulus_cap F x X hX k A B (size F k) hat p hp
      _ ≤ Real.exp (3*alpha*(Real.log x)^u F) := by
        apply Real.exp_le_exp.mpr
        have hh := power_H F X.J 2 (Real.log x) (H X F.c) hL hκ.le hJ hH0 hH
        norm_num at hh
        exact hh
  · exact boundary_bound F X k (Real.log x) (size F k) ht hT hlogT
      (root_bound F X k (Real.log x) hX hL hκ hθ hcθ hJ hm hH0 hH hY hlogY)

end GeometryEnvelopeProof535
end


-- 原模块 RootEdgeMassEnvelope487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def MassEnvelope : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k → ∀ comp rev : Bool,
      C (setup X) ^ 2 * ∑ p ∈ keys X F.ν (size F k), weight X k comp rev p ≤
        Real.exp (CM F * Real.log x ^ u F)

end RootEdge487
end


-- 原模块 MassCounts535
section
set_option backward.isDefEq.respectTransparency false
namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

noncomputable def S (X : Data) (i : Fin X.K) : Finset (Site X) :=
  univ.filter (fun q => q.1 = i)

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

theorem C_sq (X : Data) : C (setup X)^2 =
    ∏ i : Fin X.K, ((Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ)) := by
  unfold C
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  apply Real.sq_sqrt
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)


theorem lists_factor (X : Data) :
    ((lists X).card : ℝ) = ∏ i : Fin X.K, (((S X i).powersetCard (X.J+1)).card : ℝ) := by
  have hh := Reg.Norm249.sum_isG_prod (setup X) (fun _ _ => (1:ℝ))
  simpa [lists, S, Dirty.setup] using hh

theorem full_count (X : Data) (c : ℝ)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i)) :
    C (setup X)^2 * ((lists X).card : ℝ) ≤ Real.exp (((X.J:ℝ)+1) * H X c) := by
  rw [C_sq, lists_factor, ← prod_mul_distrib]
  calc (∏ i : Fin X.K, (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
      (((S X i).powersetCard (X.J+1)).card : ℝ))
      ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) ^ (X.J+1) := by
        apply prod_le_prod₀
        · intro i _
          exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        · intro i _
          have hf := Reg.Norm249.factorial_mul_esymm_le (fun _ : Site X => (1:ℝ))
            (S X i) (fun _ _ => by norm_num) (X.J+1)
          simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at hf
          have he : ((S X i).card : ℝ) = ((P X i).card : ℝ) := by
            simpa using band_sum X i (fun _ => (1:ℝ))
          rw [he] at hf
          calc (Vb X i ^ (X.J+1))⁻¹ * ((X.J+1).factorial : ℝ) *
              (((S X i).powersetCard (X.J+1)).card : ℝ)
              ≤ (Vb X i ^ (X.J+1))⁻¹ * ((P X i).card : ℝ) ^ (X.J+1) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (pow_nonneg (V_nonneg X i) _))
            _ = (((P X i).card : ℝ) / Vb X i) ^ (X.J+1) := by
              rw [div_pow, div_eq_mul_inv, mul_comm]
            _ ≤ Real.exp (c * X.w i) ^ (X.J+1) :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (V_nonneg X i)) (hr i) _
    _ = Real.exp (((X.J:ℝ)+1) * H X c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      simp only [Nat.cast_add, Nat.cast_one]
      rw [RootEdge487.H, mul_sum]

end MassCounts535
end


-- 原模块 MassSwap535
section
set_option backward.isDefEq.respectTransparency false

namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem swap_spec {α : Type*} [DecidableEq α] (S A B : Finset α) (n : ℕ)
    (hA : A.card = n+1) (hB : B.card = n+1) (hI : (A ∩ B).card = n)
    (hBS : B ⊆ S) :
    ∃ p ∈ A ×ˢ S, A \ B = {p.1} ∧ B \ A = {p.2} := by
  have h1 : (A \ B).card = 1 := by
    have h := card_sdiff_add_card_inter A B
    omega
  have h2 : (B \ A).card = 1 := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp h1
  obtain ⟨a,ha⟩ := card_eq_one.mp h2
  have hb' : b ∈ A \ B := by rw [hb]; simp
  have ha' : a ∈ B \ A := by rw [ha]; simp
  exact ⟨(b,a), mem_product.mpr ⟨(mem_sdiff.mp hb').1,hBS (mem_sdiff.mp ha').1⟩,hb,ha⟩

theorem swap_sum_le {α : Type*} [DecidableEq α] (S A : Finset α) (n : ℕ)
    (hA : A.card = n+1) (w : α → ℝ) (hw : ∀ q, 0 ≤ w q) :
    ∑ B ∈ (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n),
      ∏ q ∈ B \ A, w q ≤ ((n:ℝ)+1) * ∑ q ∈ S, w q := by
  let T := (S.powersetCard (n+1)).filter (fun B => (A ∩ B).card = n)
  have hex (B : {B // B ∈ T}) :
      ∃ p ∈ A ×ˢ S, A \ B.val = {p.1} ∧ B.val \ A = {p.2} := by
    have h := mem_filter.mp B.property
    exact swap_spec S A B.val n hA (mem_powersetCard.mp h.1).2 h.2 (mem_powersetCard.mp h.1).1
  let e : {B // B ∈ T} → α × α := fun B => Classical.choose (hex B)
  have he (B : {B // B ∈ T}) :
      e B ∈ A ×ˢ S ∧ A \ B.val = {(e B).1} ∧ B.val \ A = {(e B).2} :=
    Classical.choose_spec (hex B)
  have hinj : Function.Injective e := by
    intro B C h
    apply Subtype.ext
    have h1 : A \ B.val = A \ C.val := by rw [(he B).2.1,(he C).2.1,h]
    have h2 : B.val \ A = C.val \ A := by rw [(he B).2.2,(he C).2.2,h]
    ext q
    have h1' := Finset.ext_iff.mp h1 q
    have h2' := Finset.ext_iff.mp h2 q
    simp only [mem_sdiff] at h1' h2'
    tauto
  calc (∑ B ∈ T, ∏ q ∈ B \ A, w q)
      = ∑ B : {B // B ∈ T}, ∏ q ∈ B.val \ A, w q := by
        exact sum_subtype T (by intro B; rfl) (fun B : Finset α => ∏ q ∈ B \ A, w q)
    _ ≤ ∑ p ∈ A ×ˢ S, w p.2 := by
      apply sum_le_sum_of_injOn e (fun _ _ _ _ h => hinj h)
      · intro p hp
        obtain ⟨B,_,rfl⟩ := mem_image.mp hp
        exact (he B).1
      · intro B _
        rw [(he B).2.2]
        simp
      · intro p _ _
        exact hw p.2
    _ = ((n:ℝ)+1) * ∑ q ∈ S, w q := by
      rw [sum_product]
      simp [hA, Nat.cast_add, Nat.cast_one]

end MassCounts535
end


-- 原模块 MassJoined535
section
set_option backward.isDefEq.respectTransparency false
namespace MassCounts535
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical
theorem joined_factor (X : Data) (G : Finset (Site X)) :
    ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ) =
      ∏ i : Fin X.K,
        ∑ T ∈ (S X i).powersetCard (X.J+1),
          if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
          then (1:ℝ) else 0 := by
  let f : Fin X.K → Finset (Site X) → ℝ := fun i T =>
    if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J
    then (1:ℝ) else 0
  have hf (G' : Finset (Site X)) :
      (if JoinedG X G G' then (1:ℝ) else 0) =
        ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) := by
    have hI (i : Fin X.K) :
        G.filter (fun q => q.1=i) ∩ G'.filter (fun q => q.1=i) =
        (G ∩ G').filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_inter]
      tauto
    have hD (i : Fin X.K) :
        G'.filter (fun q => q.1=i) \ G.filter (fun q => q.1=i) =
        (G' \ G).filter (fun q => q.1=i) := by
      ext q
      simp only [mem_filter, mem_sdiff]
      tauto
    by_cases hj : JoinedG X G G'
    · rw [ite_eq_left hj]
      calc (1:ℝ) = ∏ i : Fin X.K, (1:ℝ) := by simp
        _ = _ := by
          apply prod_congr rfl
          intro i _
          dsimp [f]
          rw [hI, ite_eq_left (hj i)]
    · rw [ite_eq_right hj]
      obtain ⟨i,hi⟩ := not_forall.mp hj
      symm
      apply prod_eq_zero (mem_univ i)
      dsimp [f]
      rw [hI, ite_eq_right hi]
  calc (∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ))
      = ∑ G' ∈ lists X, if JoinedG X G G' then (1:ℝ) else 0 := sum_filter _ _
    _ = ∑ G' ∈ lists X, ∏ i : Fin X.K, f i (G'.filter (fun q => q.1=i)) :=
      sum_congr rfl (fun G' _ => hf G')
    _ = _ := by
      have hh := Reg.Norm249.sum_isG_prod (setup X) f
      unfold IsG at hh
      dsimp only [Dirty.setup] at hh
      have hlists : lists X = univ.filter (fun H : Finset (Site X) =>
          ∀ i : Fin X.K, (H.filter (fun q => q.1=i)).card = X.J+1) := by
        ext H
        unfold lists IsG
        dsimp only [Dirty.setup]
        simp only [mem_filter, mem_univ, true_and]
      rw [hlists, hh]
      rfl


theorem joined_count (X : Data) (c : ℝ)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i))
    (G : Finset (Site X)) (hG : G ∈ lists X) :
    edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ) ≤ Real.exp (H X c) := by
  have hG' : IsG (setup X) G := by
    simpa only [lists, mem_filter, mem_univ, true_and] using hG
  rw [joined_factor]
  unfold edgeC
  rw [← prod_mul_distrib]
  calc (∏ i : Fin X.K, (Vb X i * ((X.J:ℝ)+1))⁻¹ *
      ∑ T ∈ (S X i).powersetCard (X.J+1),
        if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J then (1:ℝ) else 0)
      ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) := by
        apply prod_le_prod₀
        · intro i _
          apply mul_nonneg (inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity)))
          exact sum_nonneg (fun T _ => by split_ifs <;> norm_num)
        · intro i _
          have hle := swap_sum_le (S X i) (G.filter (fun q => q.1=i)) X.J (hG' i)
            (fun _ => (1:ℝ)) (fun _ => by norm_num)
          simp only [prod_const_one] at hle
          rw [sum_filter] at hle
          have he : (∑ q ∈ S X i, (1:ℝ)) = ((P X i).card : ℝ) := by
            simpa using band_sum X i (fun _ => (1:ℝ))
          rw [he] at hle
          calc (Vb X i * ((X.J:ℝ)+1))⁻¹ *
              (∑ T ∈ (S X i).powersetCard (X.J+1),
                if ((G.filter (fun q => q.1=i)) ∩ T).card = X.J then (1:ℝ) else 0)
              ≤ (Vb X i * ((X.J:ℝ)+1))⁻¹ * (((X.J:ℝ)+1) * ((P X i).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg (V_nonneg X i) (by positivity)))
            _ = ((P X i).card : ℝ) / Vb X i := by
              simp only [mul_inv_rev, div_eq_mul_inv]
              have hm : (X.J:ℝ)+1 ≠ 0 := by positivity
              field_simp
            _ ≤ Real.exp (c * X.w i) := hr i
    _ = Real.exp (H X c) := (Real.exp_sum _ _).symm

end MassCounts535
end


-- 原模块 MassKernel535
section
namespace MassKernel535
open Reg Count Dirty Engine EngineRoot RootEdge487 MeasureTheory

theorem env_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hη0 : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  unfold env
  split_ifs with hd hs
  · have hdpos : 0 < (Dd : ℝ) := by linarith [hs.1, hs.2]
    have hscale : |k.d0 / Dd| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hs.2]) hdpos.le)]
      exact (div_le_one hdpos).2 hs.1
    simp only [mul_one, abs_mul]
    calc |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| *
            |k.η ((b : ℝ) / k.Y)| * |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by gcongr; exact hη _; exact hη _; exact hψ _
      _ = ηm ^ 2 * ψm := by ring
  · simp; positivity
  · simp; positivity

theorem raw_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm := by
  unfold PsiRaw
  split_ifs
  · simpa using env_bound k ηm ψm hη hψ z z' Dd a b
  · simp; exact mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0))


lemma cmp_bound (L A0 Y : ℝ) (n : ℤ) : ‖cmpM1 L A0 Y n‖ ≤ 1 := by
  have hs : M1 L A0 Y ⊆ Set.Ico (0:ℝ) 1 := fun _ h => ⟨h.1,h.2.1⟩
  have hm : volume (M1 L A0 Y) ≤ 1 := (measure_mono hs).trans (by simp)
  calc ‖cmpM1 L A0 Y n‖ ≤ 1 * volume.real (M1 L A0 Y) := by
        unfold cmpM1
        apply norm_setIntegral_le_of_norm_le_const (hm.trans_lt (by simp))
        intro θ _
        simp [Complex.norm_exp]
    _ ≤ 1 := by simpa only [one_mul, Measure.real, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hm

lemma comp_bound (k : Kern) (ηm ψm : ℝ)
    (hη : ∀ t, |k.η t| ≤ ηm) (hψ : ∀ t, |k.ψ1 t| ≤ ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (z z' : Vec) (D a b : ℕ) :
    ‖PsiComp k z z' D a b‖ ≤ ηm ^ 2 * ψm := by
  rw [PsiComp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |env k z z' D a b| * ‖k.cmp (det z z' / D - b + a)‖ ≤
      (ηm ^ 2 * ψm) * 1 :=
        mul_le_mul (env_bound k ηm ψm hη hψ z z' D a b) (hc _) (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hψ 0)))
    _ = _ := mul_one _

lemma model_bound (F : Fixed) (k : Kern)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (comp rev : Bool) (z z' : Vec) (D a b : ℕ) :
    ‖modelK k comp rev z z' D a b‖ ≤ W F := by
  have hs : F.ηm ^ 2 * F.ψm ≤ W F := by
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)).trans (le_max_right _ _)
  cases comp <;> cases rev <;> simp only [modelK, Bool.false_eq_true, ite_false, ite_true]
  · exact (raw_bound k F.ηm F.ψm hη hψ _ _ _ _ _).trans hs
  · exact (raw_bound k F.ηm F.ψm hη hψ _ _ _ _ _).trans hs
  · exact (comp_bound k F.ηm F.ψm hη hψ hc _ _ _ _ _).trans hs
  · exact (comp_bound k F.ηm F.ψm hη hψ hc _ _ _ _ _).trans hs

lemma edge_nonneg (X : Data) : 0 ≤ edgeC X := by
  unfold edgeC Vb
  positivity

lemma weight_bound (F : Fixed) (X : Data) (k : Kern)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1) (comp rev : Bool) (p : Key X) :
    weight X k comp rev p ≤ edgeC X * W F := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (edge_nonneg X)]
  exact mul_le_mul_of_nonneg_left (model_bound F k hη hψ hc comp rev _ _ _ _ _) (edge_nonneg X)

end MassKernel535
end


-- 原模块 MassSum535
section
namespace MassSum535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset MeasureTheory
open MassCounts535 MassKernel535
open Classical

lemma box_card (T : ℝ) (hT : 1 ≤ T) : ((boxT T).card : ℝ) ≤ 9 * T^2 := by
  have hf : (0:ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc : ((Icc (-⌊T⌋) ⌊T⌋).card : ℝ) = 2 * (⌊T⌋:ℝ) + 1 := by
    rw [Int.card_Icc]
    have hh : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) = 2 * ⌊T⌋ + 1 := by omega
    exact_mod_cast hh
  have hfloor : (⌊T⌋:ℝ) ≤ T := Int.floor_le T
  have hfl0 : (0:ℝ) ≤ (⌊T⌋:ℝ) := by exact_mod_cast hf
  rw [boxT, card_product, Nat.cast_mul, hc]
  nlinarith

lemma sum_keys (F : Fixed) (X : Data) (k : Kern) (T c : ℝ) (comp rev : Bool)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i)) :
    C (setup X)^2 * ∑ p ∈ keys X F.ν T, weight X k comp rev p ≤
      ((boxT T).card : ℝ) * W F * Real.exp (((X.J:ℝ)+2) * H X c) := by
  have hW : 0 ≤ W F := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have heW : 0 ≤ edgeC X * W F := mul_nonneg (edge_nonneg X) hW
  let M := ∑ G ∈ lists X, edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ)
  have hsum : (∑ p ∈ keys X F.ν T, weight X k comp rev p) ≤
      ((boxT T).card:ℝ) * W F * M := by
    calc (∑ p ∈ keys X F.ν T, weight X k comp rev p)
        ≤ ∑ p ∈ ((boxT T).filter (Cnu F.ν)) ×ˢ (lists X ×ˢ lists X),
            if JoinedG X p.2.1 p.2.2 then edgeC X * W F else 0 := by
          rw [keys, sum_filter]
          apply sum_le_sum
          intro p _
          split_ifs with hh hj hj
          · exact weight_bound F X k hη hψ hc comp rev p
          · exact False.elim (hj hh.1)
          · exact heW
          · exact le_refl 0
      _ = ∑ z ∈ (boxT T).filter (Cnu F.ν), ∑ G ∈ lists X,
          ∑ G' ∈ lists X, if JoinedG X G G' then edgeC X * W F else 0 := by
            rw [sum_product]
            apply sum_congr rfl
            intro z _
            rw [sum_product]
      _ ≤ ∑ z ∈ boxT T, ∑ G ∈ lists X,
          ∑ G' ∈ lists X, if JoinedG X G G' then edgeC X * W F else 0 := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro z _ _
            exact sum_nonneg (fun G _ => sum_nonneg (fun G' _ => by split_ifs <;> positivity))
      _ = ((boxT T).card:ℝ) * W F * M := by
        simp_rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
        dsimp [M]
        simp only [sum_const, nsmul_eq_mul]
        simp only [mul_sum]
        apply sum_congr rfl
        intro G _
        ring
  have hM : M ≤ ((lists X).card:ℝ) * Real.exp (H X c) := by
    calc M ≤ ∑ G ∈ lists X, Real.exp (H X c) := sum_le_sum (fun G hG => joined_count X c hr G hG)
      _ = _ := by simp
  calc C (setup X)^2 * ∑ p ∈ keys X F.ν T, weight X k comp rev p
      ≤ C (setup X)^2 * (((boxT T).card:ℝ) * W F * M) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ C (setup X)^2 * (((boxT T).card:ℝ) * W F * (((lists X).card:ℝ) * Real.exp (H X c))) := by
      gcongr
    _ = ((boxT T).card:ℝ) * W F * (C (setup X)^2 * ((lists X).card:ℝ)) * Real.exp (H X c) := by ring
    _ ≤ ((boxT T).card:ℝ) * W F * Real.exp (((X.J:ℝ)+1)*H X c) * Real.exp (H X c) := by
      gcongr
      exact full_count X c hr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

end MassSum535
end


-- 原模块 MassEnvelopeProof535
section
namespace MassEnvelopeProof535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset
open MassCounts535 MassKernel535 MassSum535
open Classical

lemma exponent_cap (F : Fixed) (X : Data) (L : ℝ)
    (hL : 1 ≤ L) (hκ : 0 ≤ F.κ)
    (hJ : (X.J:ℝ) ≤ L^F.κ) (hH0 : 0 ≤ H X F.c)
    (hH : H X F.c ≤ alpha * L^F.θ) :
    ((X.J:ℝ)+2)*H X F.c ≤ 3*alpha*L^u F := by
  have hLK : 1 ≤ L^F.κ := Real.one_le_rpow hL hκ
  have hpow : L^F.κ * L^F.θ = L^u F := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    unfold u
    ring
  calc ((X.J:ℝ)+2)*H X F.c ≤ (3*L^F.κ)*(alpha*L^F.θ) :=
      mul_le_mul (by linarith) hH hH0 (by positivity)
    _ = 3*alpha*L^u F := by rw [← hpow]; ring

lemma scalar_absorb (F : Fixed) (T t E : ℝ) (hT : 1 ≤ T) (ht : 1 ≤ t)
    (hlog : Real.log T ≤ CT F * t) (hE : E ≤ 3*alpha*t) :
    9 * T^2 * W F * Real.exp E ≤ Real.exp (CM F * t) := by
  have hW : 1 ≤ W F := le_max_left _ _
  have hWp : 0 < W F := by linarith
  have hTp : 0 < T := by linarith
  have hlogW : 0 ≤ Real.log (W F) := Real.log_nonneg hW
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc 9 * T^2 * W F * Real.exp E =
      Real.exp (2*Real.log 3 + 2*Real.log T + Real.log (W F) + E) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, show 2 * Real.log 3 = Real.log 3 + Real.log 3 by ring,
          show 2 * Real.log T = Real.log T + Real.log T by ring, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<3),
          Real.exp_log hTp, Real.exp_log hWp]
        ring
    _ ≤ Real.exp (CM F * t) := by
      apply Real.exp_le_exp.mpr
      have hh : 2*Real.log 3 + Real.log (W F) ≤ (2*Real.log 3 + Real.log (W F))*t :=
        le_mul_of_one_le_right (by positivity) ht
      unfold CM
      nlinarith

theorem massEnvelope (hScale : RootEdge487.ScaleFacts) : RootEdge487.MassEnvelope := by
  intro F hF
  obtain ⟨x0,hx02,hs⟩ := hScale F hF
  refine ⟨x0,hx02,?_⟩
  intro x hx X hX k A B hat ha comp rev
  obtain ⟨hL1,hm,hH0,hH,hr,hactive⟩ := hs x hx X hX k A B hat
  obtain ⟨hd,hdup,hT,hlogT⟩ := hactive ha
  have hη : ∀ t, |k.η t| ≤ F.ηm := hat.1.2.2.2.2.1
  have hψ : ∀ t, |k.ψ1 t| ≤ F.ψm := by
    intro t
    rw [hat.1.2.2.2.2.2.2]
    exact hF.2.2.2.2.2.2.2.2.2.1 t
  have hcmp : ∀ n, ‖k.cmp n‖ ≤ 1 := by
    intro n
    rw [hat.1.2.2.2.1]
    exact cmp_bound _ _ _ _
  have hJ : (X.J:ℝ) ≤ (Real.log x)^F.κ := hat.1.1.2.2.2.1
  have hκ : 0 ≤ F.κ := hF.2.2.1.le
  have ht : 1 ≤ (Real.log x)^u F := Real.one_le_rpow hL1 (by unfold u; linarith [hF.2.2.2.1])
  have hE := exponent_cap F X (Real.log x) hL1 hκ hJ hH0 hH
  have hW : 0 ≤ W F := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  calc C (setup X)^2 * ∑ p ∈ keys X F.ν (size F k), weight X k comp rev p
      ≤ ((boxT (size F k)).card:ℝ) * W F * Real.exp (((X.J:ℝ)+2)*H X F.c) :=
        sum_keys F X k (size F k) F.c comp rev hη hψ hcmp hr
    _ ≤ 9*(size F k)^2 * W F * Real.exp (((X.J:ℝ)+2)*H X F.c) := by
      gcongr
      exact box_card _ hT
    _ ≤ Real.exp (CM F * (Real.log x)^u F) := scalar_absorb F _ _ _ hT ht hlogT hE

end MassEnvelopeProof535
end


-- 原模块 RootEdgeEnvelopes487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def Envelopes : Prop :=
  ∀ F : Fixed, Valid F → ∃ x0 : ℝ, 2 ≤ x0 ∧
    ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = F.K0) (k : Kern) (A B : ℝ),
      At F x X hX k A B → active X k →
      3600 * Real.log 4 ≤ Real.log x ∧ 2 ≤ A ∧ 2 ≤ B ∧ 1 ≤ size F k ∧
      v F * size F k ≤ A * B / 2 ∧ BandHyp X ∧
      (∀ i : Fin X.K, 0 ≤ F.c * X.w i) ∧
      (∀ i : Fin X.K, ∀ p ∈ P X i,
        (p : ℝ) ≤ Real.exp (F.c * X.w i) ∧ ¬ (p : ℤ) ∣ F.ν) ∧
      PathBoundAt F.ν k A B (size F k) 1 ∧
      (∀ p ∈ keys X F.ν (size F k),
        (modulus X p : ℝ) ≤ Real.exp (3 * alpha * Real.log x ^ u F)) ∧
      boundary X k F.ν F.c (size F k) ≤ Real.exp (CB F * Real.log x ^ u F) ∧
      (∀ comp rev : Bool,
        C (setup X) ^ 2 * ∑ p ∈ keys X F.ν (size F k), weight X k comp rev p ≤
          Real.exp (CM F * Real.log x ^ u F))

end RootEdge487
end


-- 原模块 EnvelopesProof522
section
/-! unit: n119 `RootEdge487.Envelopes` from n115 `StartFacts`, n116 `GeometryEnvelopes`
and n117 `MassEnvelope`. Envelopes is the conjunction of the three conclusions, so the
threshold is the maximum of the three thresholds, chosen after `F` and before `x`. -/

namespace EnvelopesProof522
open RootEdge487

theorem envelopes (h1 : RootEdge487.StartFacts) (h2 : RootEdge487.GeometryEnvelopes)
    (h3 : RootEdge487.MassEnvelope) : RootEdge487.Envelopes := by
  intro F hF
  obtain ⟨x1, hx1, H1⟩ := h1 F hF
  obtain ⟨x2, _hx2, H2⟩ := h2 F hF
  obtain ⟨x3, _hx3, H3⟩ := h3 F hF
  refine ⟨max x1 (max x2 x3), le_trans hx1 (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact
  have e1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have e2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have e3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H1 x e1 X hX k A B hAt hact
  obtain ⟨b1, b2⟩ := H2 x e2 X hX k A B hAt hact
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2,
    fun comp rev => H3 x e3 X hX k A B hAt hact comp rev⟩

end EnvelopesProof522
end


-- 原模块 RootEdgeArithmeticExpansion487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ArithmeticExpansion : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ),
    ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → BandHyp X →
    (∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) → k.cmp = cmpM1 L A0 k.Y →
    PathBoundAt ν k A B T 1 → ∀ comp rev : Bool,
      oneMass X k L A0 ν A B comp rev =
        C (setup X) ^ 2 * ∑ p ∈ keys X ν T,
          weight X k comp rev p * (count X k ν A B p : ℝ)

end RootEdge487
end


-- 原模块 AE519Measure
section
namespace AE519Measure
open Reg Count Dirty Matrix Engine
theorem measurable_dZ : Measurable dZ := by
  have h : dZ = fun x : ℝ => |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| := by
    funext x; unfold dZ; rw [round_eq]
  rw [h]
  have hc : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
  have hf : Measurable (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ)) :=
    hc.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  exact continuous_abs.measurable.comp (measurable_id.sub hf)

theorem measurableSet_M1 (L A0 Y : ℝ) : MeasurableSet (M1 L A0 Y) := by
  have e : M1 L A0 Y = Set.Ici 0 ∩ Set.Iio 1 ∩ ⋃ kk : ℕ, ⋃ h : ℤ,
      ({θ : ℝ | 1 ≤ kk ∧ (kk : ℝ) ≤ L ^ A0 ∧ Int.gcd h kk = 1} ∩
        (fun θ : ℝ => dZ (θ - h / kk)) ⁻¹' Set.Iic (2 * L ^ A0 / Y)) := by
    ext θ
    simp only [M1, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_Iic, and_assoc]
  rw [e]
  refine (measurableSet_Ici.inter measurableSet_Iio).inter
    (MeasurableSet.iUnion fun kk => MeasurableSet.iUnion fun h => ?_)
  exact (MeasurableSet.const _).inter
    ((measurable_dZ.comp (measurable_id.sub_const _)) measurableSet_Iic)

theorem measurableSet_M1nu (L A0 Y : ℝ) (ν : ℤ) : MeasurableSet (M1nu L A0 Y ν) := by
  have e : M1nu L A0 Y ν =
      Set.Ici 0 ∩ Set.Iio 1 ∩ (fun θ : ℝ => Int.fract (-(ν : ℝ) * θ)) ⁻¹' M1 L A0 Y := by
    ext θ
    simp only [M1nu, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio,
      Set.mem_preimage, and_assoc]
  rw [e]
  exact (measurableSet_Ici.inter measurableSet_Iio).inter
    ((measurable_fract.comp (measurable_const.mul measurable_id)) (measurableSet_M1 L A0 Y))


end AE519Measure
end


-- 原模块 AE519Fourier
section
open MeasureTheory Set AddCircle Engine Dirty

open scoped Classical

namespace AE519Fourier

abbrev T := AddCircle (1 : ℝ)

noncomputable def arc (L A0 Y : ℝ) : Set T :=
  {x | (AddCircle.equivIco (1:ℝ) 0 x : ℝ) ∈ M1 L A0 Y}

lemma measurable_arc {L A0 Y : ℝ} (hM : MeasurableSet (M1 L A0 Y)) :
    MeasurableSet (arc L A0 Y) := by
  exact hM.preimage (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)

lemma rep_coe (x : ℝ) :
    (AddCircle.equivIco (1:ℝ) 0 (x : T) : ℝ) = Int.fract x := by
  simp

lemma fourier_real (n : ℤ) (x : ℝ) :
    fourier n (x : T) = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma integral_circle (f : T → ℂ) :
    (∫ x in Ico (0:ℝ) 1, f x) = ∫ x, f x := by
  rw [integral_Ico_eq_integral_Ioc]
  simpa using AddCircle.integral_preimage (1:ℝ) 0 f

lemma integral_subinterval (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Ico 0 1)
    (f : ℝ → ℂ) : (∫ x in s, f x) = ∫ x in Ico (0:ℝ) 1, s.indicator f x := by
  rw [integral_indicator hs, Measure.restrict_restrict hs, inter_eq_left.mpr hsub]

lemma bridge_nu (L A0 Y : ℝ) (ν n : ℤ) (hM : MeasurableSet (M1nu L A0 Y ν)) :
    cmpNu L A0 Y ν n =
      ∫ x : T, (if (-ν) • x ∈ arc L A0 Y then fourier n x else 0) := by
  rw [cmpNu, integral_subinterval (M1nu L A0 Y ν) hM (fun _ h => ⟨h.1,h.2.1⟩),
    ← integral_circle]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hcoe : (-ν) • (x : T) = ((-(ν : ℝ) * x : ℝ) : T) := by
    rw [← AddCircle.coe_zsmul]
    simp
  dsimp only
  rw [hcoe]
  simp only [arc, mem_ofPred_eq, rep_coe]
  by_cases hm : Int.fract (-(ν:ℝ)*x) ∈ M1 L A0 Y
  · have : x ∈ M1nu L A0 Y ν := ⟨hx.1,hx.2,hm⟩
    simp only [ite_eq_left hm, indicator_of_mem this, fourier_real]
  · have : x ∉ M1nu L A0 Y ν := fun h => hm h.2.2
    simp only [ite_eq_right hm, indicator_of_notMem this]

lemma bridge_one (L A0 Y : ℝ) (n : ℤ) (hM : MeasurableSet (M1 L A0 Y)) :
    cmpM1 L A0 Y n = ∫ x : T, (arc L A0 Y).indicator (fourier n) x := by
  rw [cmpM1, integral_subinterval (M1 L A0 Y) hM (fun _ h => ⟨h.1,h.2.1⟩),
    ← integral_circle]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hr : (AddCircle.equivIco (1:ℝ) 0 (x : T) : ℝ) = x := by
    rw [AddCircle.equivIco_coe_eq (by simpa using hx)]
  have hm : (x : T) ∈ arc L A0 Y ↔ x ∈ M1 L A0 Y := by
    simp only [arc, mem_ofPred_eq, hr]
  by_cases h : x ∈ M1 L A0 Y
  · simp only [indicator_of_mem h, indicator_of_mem (hm.mpr h), fourier_real]
  · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hm.mp h'))]

lemma integral_zsmul (n : ℤ) (hn : n ≠ 0) (f : T → ℂ) (hf : Measurable f) :
    (∫ x, f (n • x)) = ∫ x, f x := by
  have hp := MeasureTheory.Measure.measurePreserving_zsmul (volume : Measure T) hn
  have h := MeasureTheory.integral_map (μ := volume) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

lemma cmpNu_mul (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0)
    (hM : MeasurableSet (M1 L A0 Y)) (hNu : MeasurableSet (M1nu L A0 Y ν)) :
    cmpNu L A0 Y ν (-ν*n) = cmpM1 L A0 Y n := by
  rw [bridge_nu _ _ _ _ _ hNu, bridge_one _ _ _ _ hM]
  have heq : (fun x : T => if (-ν) • x ∈ arc L A0 Y then fourier (-ν*n) x else 0) =
      fun x : T => (arc L A0 Y).indicator (fourier n) ((-ν) • x) := by
    funext x
    have hf : fourier (-ν*n) x = fourier n ((-ν) • x) := by
      simp only [fourier_apply, ← mul_smul]
      rw [mul_comm]
    simp only [indicator, hf]
  rw [heq]
  exact integral_zsmul (-ν) (neg_ne_zero.mpr hν) _
    ((fourier n).continuous.measurable.indicator (measurable_arc hM))

lemma fourier_add_arg (n : ℤ) (x y : T) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma shift_killed (ν : ℤ) (hν : ν ≠ 0) : (-ν) • ((1/(ν:ℝ) : ℝ) : T) = 0 := by
  rw [← AddCircle.coe_zsmul]
  have h : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  simp only [zsmul_eq_mul, Int.cast_neg]
  rw [neg_mul, mul_one_div_cancel h]
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨-1, by simp⟩

lemma fourier_shift_ne (ν n : ℤ) (hν : ν ≠ 0) (hn : ¬ ν ∣ n) :
    fourier n ((1/(ν:ℝ) : ℝ) : T) ≠ 1 := by
  intro he
  have hzero : n • ((1/(ν:ℝ) : ℝ) : T) = 0 := by
    apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
    apply Subtype.ext
    simpa only [fourier_apply, AddCircle.toCircle_zero, Circle.coe_one] using he
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k,hk⟩ := hzero
  have hνr : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have hreal : (n:ℝ) = (ν:ℝ)*k := by
    simp only [zsmul_eq_mul, mul_one, mul_one_div] at hk
    have := (div_eq_iff hνr).mp hk.symm
    nlinarith
  apply hn
  exact ⟨k, by exact_mod_cast hreal⟩

lemma cmpNu_zero (L A0 Y : ℝ) (ν n : ℤ) (hν : ν ≠ 0) (hn : ¬ ν ∣ n)
    (hNu : MeasurableSet (M1nu L A0 Y ν)) : cmpNu L A0 Y ν n = 0 := by
  rw [bridge_nu _ _ _ _ _ hNu]
  let f : T → ℂ := fun x => if (-ν) • x ∈ arc L A0 Y then fourier n x else 0
  let t : T := ((1/(ν:ℝ) : ℝ) : T)
  have hshift (x : T) : f (x+t) = fourier n t * f x := by
    dsimp only [f]
    rw [zsmul_add, shift_killed ν hν, add_zero, fourier_add_arg]
    split_ifs <;> ring
  have hi := integral_add_right_eq_self (μ := volume) f t
  simp_rw [hshift, integral_const_mul] at hi
  have hz : (fourier n t - 1) * (∫ x, f x) = 0 := by
    rw [sub_mul, one_mul, hi, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fourier_shift_ne ν n hν hn))

end AE519Fourier
end


-- 原模块 AE519Kernel
section
open Count Dirty Engine
open scoped Classical

namespace AE519Kernel

lemma det_gE (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) :
    det (gE ν u c v d z) (gE ν u c v d z') = -ν * det z z' := by
  calc
    _ = -ν * (u*d-c*v) * det z z' := by dsimp [det, gE]; ring
    _ = _ := by rw [hg, mul_one]

lemma guard_iff (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) (D : ℕ)
    (hc : Int.gcd D ν = 1) :
    (D:ℤ) ∣ det (gE ν u c v d z) (gE ν u c v d z') ↔ (D:ℤ) ∣ det z z' := by
  rw [det_gE _ _ _ _ _ hg, neg_mul, Int.dvd_neg]
  constructor
  · exact fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h hc
  · exact fun h => dvd_mul_of_dvd_right h ν

lemma quotient (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) (D : ℕ)
    (hD : (D:ℤ) ∣ det z z') :
    det (gE ν u c v d z) (gE ν u c v d z') / D = -ν * (det z z' / D) := by
  rw [det_gE _ _ _ _ _ hg]
  exact Int.mul_ediv_assoc _ hD

lemma env_eq (k : Kern) (ν u c v d : ℤ) (hν : ν ≠ 0) (hg : u*d-c*v=1)
    (z z' : Vec) (D a b : ℕ) (hc : Int.gcd D ν = 1) :
    envNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b = env k z z' D a b := by
  have hguard := guard_iff ν u c v d hg z z' D hc
  by_cases hD : (D:ℤ) ∣ det z z'
  · simp only [envNu, env, ite_eq_left hD, ite_eq_left (hguard.mpr hD), quotient ν u c v d hg z z' D hD]
    have hνr : (ν:ℝ) ≠ 0 := by exact_mod_cast hν
    have harg : -(((↑(-ν * (det z z' / D)) : ℝ) / k.Y) / (ν:ℝ)) =
        (↑(det z z' / D) : ℝ) / k.Y := by
      push_cast
      calc
        _ = ((ν:ℝ)/(ν:ℝ))*((↑(det z z' / D):ℝ)/k.Y) := by ring
        _ = _ := by rw [div_self hνr, one_mul]
    rw [harg]
  · simp only [envNu, env, ite_eq_right hD, ite_eq_right (fun h => hD (hguard.mp h))]

lemma vanish (L A0 : ℝ) (k : Kern) (ν : ℤ) (hν : ν ≠ 0)
    (hM : MeasurableSet (M1nu L A0 k.Y ν)) (Q Q' : Vec) (D a b : ℕ)
    (hn : ¬ ν ∣ det Q Q') :
    PsiRawNu k ν Q Q' D a b = 0 ∧ PsiCompNu k L A0 ν Q Q' D a b = 0 ∧
      PsiNu k L A0 ν Q Q' D a b = 0 := by
  by_cases hD : (D:ℤ) ∣ det Q Q'
  · have hqt : ¬ ν ∣ det Q Q' / D := by
      intro h
      apply hn
      rw [← Int.ediv_mul_cancel hD]
      exact dvd_mul_of_dvd_left h _
    have hr : det Q Q' / D ≠ ν * ((a:ℤ)-b) := by
      intro h
      apply hqt
      exact ⟨(a:ℤ)-b,h⟩
    have hf : ¬ ν ∣ det Q Q' / D - ν*((a:ℤ)-b) := by
      intro h
      apply hqt
      have hh := dvd_add h (dvd_mul_right ν ((a:ℤ)-b))
      simpa only [sub_add_cancel] using hh
    have hraw : PsiRawNu k ν Q Q' D a b = 0 := by simp [PsiRawNu, hr]
    have hcomp : PsiCompNu k L A0 ν Q Q' D a b = 0 := by
      rw [PsiCompNu, AE519Fourier.cmpNu_zero L A0 k.Y ν _ hν hf hM, mul_zero]
    exact ⟨hraw,hcomp,by rw [PsiNu,hraw,hcomp,sub_self]⟩
  · have he : envNu k ν Q Q' D a b = 0 := by simp only [envNu, ite_eq_right hD]
    simp only [PsiRawNu, PsiCompNu, PsiNu, he, Complex.ofReal_zero, zero_mul, sub_self,
      and_self]

lemma transport (L A0 : ℝ) (k : Kern) (hk : k.cmp = cmpM1 L A0 k.Y)
    (ν u c v d : ℤ) (hν : ν ≠ 0) (hg : u*d-c*v=1)
    (hM : MeasurableSet (M1 L A0 k.Y)) (hNu : MeasurableSet (M1nu L A0 k.Y ν))
    (z z' : Vec) (D a b : ℕ) (hc : Int.gcd D ν = 1) :
    PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b = PsiRaw k z z' D a b ∧
    PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b = PsiComp k z z' D a b ∧
    PsiNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b = Psi k z z' D a b := by
  have he := env_eq k ν u c v d hν hg z z' D a b hc
  by_cases hD : (D:ℤ) ∣ det z z'
  · have hq := quotient ν u c v d hg z z' D hD
    have hind : -ν*(det z z'/D) = ν*((a:ℤ)-b) ↔ det z z'/D = (b:ℤ)-a := by
      constructor
      · intro h
        apply mul_left_cancel₀ hν
        nlinarith [h]
      · intro h
        rw [h]
        ring
    have hraw : PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b =
        PsiRaw k z z' D a b := by
      simp only [PsiRawNu, PsiRaw, he, hq, hind]
    have hf : -ν * (det z z'/D) - ν*((a:ℤ)-b) = -ν*(det z z'/D-b+a) := by ring
    have hcomp : PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b =
        PsiComp k z z' D a b := by
      rw [PsiCompNu, PsiComp, he, hq, hf, AE519Fourier.cmpNu_mul L A0 k.Y ν _ hν hM hNu, hk]
    refine ⟨hraw,hcomp,?_⟩
    rw [PsiNu,hraw,hcomp]
    simp only [PsiRaw,PsiComp,Psi,mul_sub]
  · have he0 : env k z z' D a b = 0 := by simp only [env, ite_eq_right hD]
    simp only [PsiRawNu,PsiRaw,PsiCompNu,PsiComp,PsiNu,Psi,he,he0,
      Complex.ofReal_zero,zero_mul,sub_self,and_self]

end AE519Kernel
end


-- 原模块 AE519Geometry
section
namespace AE519Geometry
open Reg Count Dirty Matrix Engine RootDecomp479
theorem primitive_image_iff (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    Primitive (gE ν u c v d z) ↔ Cnu ν z := by
  have hcop : IsCoprime (gE ν u c v d z).1 (gE ν u c v d z).2 ↔
      IsCoprime z.1 (ν * z.2) := by
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a * u + b * v, -(a * c + b * d), ?_⟩
      dsimp [gE] at hab
      linear_combination hab
    · rintro ⟨a, b, hab⟩
      refine ⟨a * d + b * v, -a * c - b * u, ?_⟩
      dsimp [gE]
      linear_combination (a * z.1 + b * (ν * z.2)) * h + hab
  unfold Primitive Cnu
  rw [← Int.isCoprime_iff_gcd_eq_one, hcop, IsCoprime.mul_right_iff]
  simp only [Int.isCoprime_iff_gcd_eq_one]
  exact and_comm

theorem inverse_first (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    d * (gE ν u c v d z).1 - c * (gE ν u c v d z).2 = z.1 := by
  dsimp [gE]
  linear_combination z.1 * h

theorem inverse_second (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    v * (gE ν u c v d z).1 - u * (gE ν u c v d z).2 = ν * z.2 := by
  dsimp [gE]
  linear_combination ν * z.2 * h

theorem image_injective (ν u c v d : ℤ) (h : u * d - c * v = 1) (hν : ν ≠ 0) :
    Function.Injective (gE ν u c v d) := by
  intro z w heq
  apply Prod.ext
  · calc
      z.1 = d * (gE ν u c v d z).1 - c * (gE ν u c v d z).2 :=
        (inverse_first ν u c v d h z).symm
      _ = d * (gE ν u c v d w).1 - c * (gE ν u c v d w).2 := by rw [heq]
      _ = w.1 := inverse_first ν u c v d h w
  · apply mul_left_cancel₀ hν
    calc
      ν * z.2 = v * (gE ν u c v d z).1 - u * (gE ν u c v d z).2 :=
        (inverse_second ν u c v d h z).symm
      _ = v * (gE ν u c v d w).1 - u * (gE ν u c v d w).2 := by rw [heq]
      _ = ν * w.2 := inverse_second ν u c v d h w

theorem image_onto (ν u c v d : ℤ) (h : u * d - c * v = 1)
    (Q : Vec) (hQ : Primitive Q) (hdiv : ν ∣ Count.det (u, v) Q) :
    ∃ z : Vec, Cnu ν z ∧ gE ν u c v d z = Q := by
  obtain ⟨t, ht⟩ := hdiv
  let z : Vec := (d * Q.1 - c * Q.2, -t)
  have heq : gE ν u c v d z = Q := by
    dsimp [Count.det] at ht
    apply Prod.ext
    · dsimp [gE, z]
      linear_combination Q.1 * h - c * ht
    · dsimp [gE, z]
      linear_combination Q.2 * h - d * ht
  refine ⟨z, (primitive_image_iff ν u c v d h z).mp ?_, heq⟩
  rwa [heq]

theorem line_eq_iff (p : ℕ) [Fact p.Prime] (x y a b : ZMod p)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    lineZ p x y = lineZ p a b ↔ b * x - a * y = 0 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not_intro hy)
    by_cases hb : b = 0
    · simp [lineZ, hy, hb]
    · simp [lineZ, hy, hb, mul_ne_zero hb hx]
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not_intro hb)
      simp [lineZ, hy, hb, mul_ne_zero ha hy]
    · simp only [lineZ, ite_eq_right hy, ite_eq_right hb, Option.some.injEq]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hy hb]
      constructor <;> intro h <;> linear_combination h

theorem primitive_nonzero (p : ℕ) [Fact p.Prime] (z : Vec) (hz : Primitive z) :
    (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0 := by
  by_contra h
  push_neg at h
  have he := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at he
  have her := congrArg (fun t : ℤ => (t : ZMod p)) he
  push_cast at her
  simp [h.1, h.2] at her

theorem divisibility (ν u c v d : ℤ) (hg : u * d - c * v = 1)
    (p : ℕ) [Fact p.Prime] (hν : ¬ (p : ℤ) ∣ ν) (z : Vec) (hz : Primitive z) :
    (p : ℤ) ∣ (gE ν u c v d z).1 ↔ lineP p z = ellP p ν u c := by
  have hν0 : (ν : ZMod p) ≠ 0 := fun h => hν ((ZMod.intCast_zmod_eq_zero_iff_dvd ν p).1 h)
  have hrow : (ν : ZMod p) * (c : ZMod p) ≠ 0 ∨ (u : ZMod p) ≠ 0 := by
    by_cases hu : (u : ZMod p) = 0
    · left
      apply mul_ne_zero hν0
      intro hc
      have he := congrArg (fun t : ℤ => (t : ZMod p)) hg
      push_cast at he
      simp [hu, hc] at he
    · exact Or.inr hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((u * z.1 - ν * c * z.2 : ℤ) : ZMod p) = 0 ↔
    lineZ p (z.1 : ZMod p) (z.2 : ZMod p) = lineZ p ((ν * c : ℤ) : ZMod p) (u : ZMod p)
  push_cast
  exact (line_eq_iff p _ _ _ _ (primitive_nonzero p z hz) hrow).symm

end AE519Geometry
end


-- 原模块 AE519Base
section
namespace AE519Base
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 AE519Geometry

lemma box_mem (A B : ℝ) (Q : Vec) : Q ∈ boxPts A B ↔
    Primitive Q ∧ InW A B ((Q.1 : ℝ), (Q.2 : ℝ)) := by
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, InW]
  tauto

lemma box_primitive {A B : ℝ} {Q : Vec} (hQ : Q ∈ boxPts A B) : Primitive Q :=
  ((box_mem A B Q).mp hQ).1

lemma box_pos {A B : ℝ} (hA : 0 < A) {Q : Vec} (hQ : Q ∈ boxPts A B) : 0 < Q.1 := by
  have h := ((box_mem A B Q).mp hQ).2.1
  change A ≤ (Q.1 : ℝ) at h
  exact_mod_cast (lt_of_lt_of_le hA h)

/-- Integer companion for the frozen canonical remainder cOf. -/
def dRoot (Q : Vec) : ℤ :=
  Int.gcdA Q.1 Q.2 - Q.2 * ((-Int.gcdB Q.1 Q.2) / Q.1)

lemma canonical (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) :
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ Q.1 * dRoot Q - cOf Q * Q.2 = 1 := by
  have hg := Int.gcd_eq_gcd_ab Q.1 Q.2
  rw [show Int.gcd Q.1 Q.2 = 1 from hQ] at hg
  norm_num only [Nat.cast_one] at hg
  have hd := Int.emod_add_ediv_mul (-Int.gcdB Q.1 Q.2) Q.1
  refine ⟨Int.emod_nonneg _ (ne_of_gt hu), Int.emod_lt_of_pos _ hu, ?_⟩
  dsimp [dRoot, cOf]
  linear_combination -hg - Q.2 * hd

abbrev image (ν : ℤ) (Q : Vec) : Vec → Vec :=
  gE ν Q.1 (cOf Q) Q.2 (dRoot Q)

lemma image_e1 (ν : ℤ) (Q : Vec) : image ν Q e1 = Q := by
  ext <;> simp [image, gE, e1]

lemma image_inj (ν : ℤ) (Q : Vec) (hν : ν ≠ 0) (hQ : Primitive Q) (hu : 0 < Q.1) :
    Function.Injective (image ν Q) :=
  image_injective ν Q.1 (cOf Q) Q.2 (dRoot Q) (canonical Q hQ hu).2.2 hν

lemma image_primitive (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Cnu ν z) : Primitive (image ν Q z) :=
  (primitive_image_iff ν Q.1 (cOf Q) Q.2 (dRoot Q) (canonical Q hQ hu).2.2 z).mpr hz

lemma real_image (ν : ℤ) (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (z : Vec) :
    gEr ν A B ((Q.1 : ℝ)/A) ((Q.2 : ℝ)/B) ((cOf Q : ℝ)/Q.1) z =
      (((image ν Q z).1 : ℝ), ((image ν Q z).2 : ℝ)) := by
  have hur : (Q.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hg := congrArg (fun a : ℤ => (a : ℝ)) (canonical Q hQ hu).2.2
  push_cast at hg
  apply Prod.ext
  · dsimp [gEr, tau, image, gE]
    push_cast
    field_simp
    <;> ring
  · dsimp [gEr, tau, image, gE]
    push_cast
    field_simp
    <;> linear_combination ((ν : ℝ) * (z.2 : ℝ)) * hg

lemma root_ranges (A B : ℝ) (hA : 0 < A) (Q : Vec) (hQ : Q ∈ boxPts A B) :
    1 ≤ (Q.1 : ℝ)/A ∧ (Q.1 : ℝ)/A ≤ 16 ∧
    0 ≤ (cOf Q : ℝ)/Q.1 ∧ (cOf Q : ℝ)/Q.1 < 1 := by
  have hw := ((box_mem A B Q).mp hQ).2
  have hu := box_pos hA hQ
  have hc := canonical Q (box_primitive hQ) hu
  have hur : (0 : ℝ) < Q.1 := by exact_mod_cast hu
  refine ⟨(le_div_iff₀ hA).mpr ?_, (div_le_iff₀ hA).mpr ?_,
    div_nonneg (by exact_mod_cast hc.1) hur.le, (div_lt_one hur).mpr ?_⟩
  · simpa using hw.1
  · simpa [mul_comm] using hw.2.1
  · exact_mod_cast hc.2.1

lemma site_prime {X : Data} (q : Site X) : Nat.Prime (val q) :=
  (Finset.mem_filter.mp q.2.2).2

lemma list_coprime (X : Data) (ν : ℤ)
    (hν : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν) (G H : Finset (Site X)) :
    Int.gcd (DprodG X G H) ν = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  change IsCoprime ((∏ q ∈ G ∩ H, val q : ℕ) : ℤ) ν
  push_cast
  apply IsCoprime.prod_left
  intro q hq
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  exact_mod_cast ((site_prime q).coprime_iff_not_dvd.mpr (by
    intro hd
    apply hν q.1 q.2.1 q.2.2
    exact Int.natCast_dvd.mpr hd)).gcd_eq_one

lemma joined_symm (X : Data) (G H : Finset (Site X)) :
    JoinedG X G H ↔ JoinedG X H G := by
  simp only [JoinedG, Finset.inter_comm]

lemma det_swap (ν : ℤ) (U V : Vec) : ν ∣ det U V ↔ ν ∣ det V U := by
  have h : det V U = -det U V := by dsimp [det]; ring
  rw [h, dvd_neg]

end AE519Base
end


-- 原模块 AE519Good
section
/-! Goodness of a source state at its canonical completion, and the line/divisibility
transfer. `dZ_period`, `tests_period` and `image_line` are copied from the closed
ArithPathProof496 (module APGood496, n133). `goodA_iff` and `bad_iff` are new: they remove
the existential completion of `GoodA` and identify `¬ GoodA` with the frozen `badRoot`. -/

namespace AE519Good
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 AE519Geometry AE519Base

lemma dZ_period (t : ℝ) (m : ℤ) : dZ (t + m) = dZ t := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma tests_period (X : Data) (k : Kern) (G : Finset (Site X)) (t : ℝ) (m : ℤ) :
    (Test1r X k G (t + m) ∧ Test2r X G (t + m)) ↔
      (Test1r X k G t ∧ Test2r X G t) := by
  have hn (a b : ℕ) : dZ ((a : ℝ) * b * (t + m)) = dZ ((a : ℝ) * b * t) := by
    convert dZ_period ((a : ℝ) * b * t) ((a : ℤ) * b * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  have hd (a b c : ℕ) : dZ (((a : ℝ) - b) * c * (t + m)) =
      dZ (((a : ℝ) - b) * c * t) := by
    convert dZ_period (((a : ℝ) - b) * c * t) (((a : ℤ) - b) * c * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  simp only [Test1r, Test2r, Int.cast_natCast, hn, hd]

/-- `GoodA` at a primitive `Q` with `Q.1 > 0` is the pair of tests at the canonical
completion `cOf Q`: any other completion differs by an integer multiple of `Q.1`, which
shifts the test argument by an integer. -/
lemma goodA_iff (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (Q : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1) :
    GoodA X k ν Q G ↔
      (Test1r X k G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1)) ∧
        Test2r X G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1))) := by
  have hc := (canonical Q hQ hu).2.2
  have hur : (Q.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  constructor
  · rintro ⟨cP, dP, hcd, h1, h2⟩
    obtain ⟨α, β, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hQ
    obtain ⟨h, hdiff⟩ : ∃ h : ℤ, cP = cOf Q + Q.1 * h :=
      ⟨α * (cP - cOf Q) + β * (dP - dRoot Q), by
        linear_combination (-(cP - cOf Q)) * hab - β * hcd + β * hc⟩
    have hdr : (cP : ℝ) = (cOf Q : ℝ) + (Q.1 : ℝ) * (h : ℝ) := by exact_mod_cast hdiff
    have heq : -(ν : ℝ) * cP / Q.1 =
        -(ν : ℝ) * ((cOf Q : ℝ) / Q.1) + ((-ν * h : ℤ) : ℝ) := by
      rw [hdr]
      push_cast
      field_simp
      ring
    have ht := (tests_period X k G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1)) (-ν * h)).mp
    rw [← heq] at ht
    exact ht ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨cOf Q, dRoot Q, by linear_combination hc, ?_, ?_⟩
    · rwa [mul_div_assoc]
    · rwa [mul_div_assoc]

/-- A source state fails `GoodA` exactly when its normalized root is bad. -/
lemma bad_iff (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (Q : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1) :
    ¬ GoodA X k ν Q G ↔ badRoot X k ν G ((cOf Q : ℝ) / Q.1) := by
  rw [goodA_iff X k ν G Q hQ hu]
  rfl

lemma image_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (hz : Primitive z) (q : Site X) :
    (val q : ℤ) ∣ (image ν Q z).1 ↔
      ellP (val q) ν Q.1 (cOf Q) = lineP (val q) z := by
  have : Fact (Nat.Prime (val q)) := ⟨site_prime q⟩
  rw [AE519Geometry.divisibility ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (canonical Q hQ hu).2.2 (val q) (hband q.1 q.2.1 q.2.2) z hz]
  exact eq_comm

lemma primitive_e1 : Primitive e1 := by
  simp [Primitive, e1]

/-- The source line condition: `q ∣ Q.1` iff the prescribed line of `Q` is the line of `e1`. -/
lemma src_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (q : Site X) :
    (val q : ℤ) ∣ Q.1 ↔ ellP (val q) ν Q.1 (cOf Q) = lineP (val q) e1 := by
  have h := image_line X ν hband Q e1 hQ hu primitive_e1 q
  rwa [image_e1] at h

end AE519Good
end


-- 原模块 AE519Arith
section
/-! The four modes of `arithK` at a pair of states whose positions are `gE(e1) = Q` and
`gE(z)`: each equals `edgeC * modelK` at `(e1, z)`, with the reversed mode at `(z, e1)` and
`a, b` swapped. Non-joined pairs give zero; a nonzero entry forces `ν ∣ det`. -/

namespace AE519Arith
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good

lemma arithK_not_joined (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp rev : Bool)
    (s t : AState X A B) (hj : ¬ JoinedG X (grpA s) (grpA t)) :
    arithK X k L A0 ν A B comp rev s t = 0 := by
  have hj' : ¬ JoinedG X (grpA t) (grpA s) := fun h => hj ((joined_symm X _ _).mp h)
  cases comp <;> cases rev <;>
    simp only [arithK, kNuRaw, kNuComp, ite_eq_right hj, ite_eq_right hj', Bool.false_eq_true,
      ↓reduceIte]

lemma arithK_eq (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (A B : ℝ) (comp rev : Bool) (s t : AState X A B) (Q z : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1)
    (hs : posA s = Q) (ht : posA t = image ν Q z) (hj : JoinedG X (grpA s) (grpA t)) :
    arithK X k L A0 ν A B comp rev s t =
      (edgeC X : ℂ) * modelK k comp rev e1 z (DprodG X (grpA s) (grpA t))
        (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) := by
  have hg := (canonical Q hQ hu).2.2
  have hM := AE519Measure.measurableSet_M1 L A0 k.Y
  have hNu := AE519Measure.measurableSet_M1nu L A0 k.Y ν
  have hs' : posA s = image ν Q e1 := by rw [hs, image_e1]
  have hj' : JoinedG X (grpA t) (grpA s) := (joined_symm X _ _).mp hj
  have hD : DprodG X (grpA t) (grpA s) = DprodG X (grpA s) (grpA t) := by
    simp only [DprodG, Finset.inter_comm]
  have ha : aprodG X (grpA t) (grpA s) = bprodG X (grpA s) (grpA t) := rfl
  have hb : bprodG X (grpA t) (grpA s) = aprodG X (grpA s) (grpA t) := rfl
  have hc := list_coprime X ν hband (grpA s) (grpA t)
  cases comp <;> cases rev
  · simp only [arithK, modelK, kNuRaw, ite_eq_left hj, Bool.false_eq_true, ↓reduceIte]
    rw [hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν hg hM hNu
      e1 z _ _ _ hc).1]
  · simp only [arithK, modelK, kNuRaw, ite_eq_left hj', Bool.false_eq_true, ↓reduceIte]
    rw [hD, ha, hb, hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
      hg hM hNu z e1 _ _ _ hc).1]
  · simp only [arithK, modelK, kNuComp, ite_eq_left hj, Bool.false_eq_true, ↓reduceIte]
    rw [hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν hg hM hNu
      e1 z _ _ _ hc).2.1]
  · simp only [arithK, modelK, kNuComp, ite_eq_left hj', Bool.false_eq_true, ↓reduceIte]
    rw [hD, ha, hb, hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
      hg hM hNu z e1 _ _ _ hc).2.1]

lemma norm_arithK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (A B : ℝ) (comp rev : Bool) (s t : AState X A B) (Q z : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1)
    (hs : posA s = Q) (ht : posA t = image ν Q z) (hj : JoinedG X (grpA s) (grpA t)) :
    ‖arithK X k L A0 ν A B comp rev s t‖ = weight X k comp rev (z, grpA s, grpA t) := by
  rw [arithK_eq X k L A0 ν hν hk hband A B comp rev s t Q z hQ hu hs ht hj]
  rfl

lemma arithK_ne_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) (A B : ℝ)
    (comp rev : Bool) (s t : AState X A B) (h : arithK X k L A0 ν A B comp rev s t ≠ 0) :
    JoinedG X (grpA s) (grpA t) ∧ ν ∣ Count.det (posA s) (posA t) := by
  have hj : JoinedG X (grpA s) (grpA t) := by
    by_contra hn
    exact h (arithK_not_joined X k L A0 ν A B comp rev s t hn)
  refine ⟨hj, ?_⟩
  by_contra hd
  have hd' : ¬ ν ∣ Count.det (posA t) (posA s) := fun h' => hd ((det_swap ν _ _).mp h')
  have hM := AE519Measure.measurableSet_M1nu L A0 k.Y ν
  have hj' : JoinedG X (grpA t) (grpA s) := (joined_symm X _ _).mp hj
  apply h
  cases comp <;> cases rev
  · simp only [arithK, kNuRaw, ite_eq_left hj, Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd).1, mul_zero]
  · simp only [arithK, kNuRaw, ite_eq_left hj', Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd').1, mul_zero]
  · simp only [arithK, kNuComp, ite_eq_left hj, Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd).2.1, mul_zero]
  · simp only [arithK, kNuComp, ite_eq_left hj', Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd').2.1, mul_zero]

/-- A nonzero model kernel at `(e1, z)` has a nonzero envelope in one orientation, with
one choice of the step data (`a, b` in the forward mode, `b, a` in the reversed mode). -/
lemma env_of_modelK (k : Kern) (comp rev : Bool) (z : Vec) (D a b : ℕ)
    (h : modelK k comp rev e1 z D a b ≠ 0) :
    ∃ a' b' : ℕ, env k e1 z D a' b' ≠ 0 ∨ env k z e1 D a' b' ≠ 0 := by
  cases comp <;> cases rev
  · refine ⟨a, b, Or.inl ?_⟩
    intro he
    apply h
    simp only [modelK, PsiRaw, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨b, a, Or.inr ?_⟩
    intro he
    apply h
    simp only [modelK, PsiRaw, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨a, b, Or.inl ?_⟩
    intro he
    apply h
    simp only [modelK, PsiComp, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨b, a, Or.inr ?_⟩
    intro he
    apply h
    simp only [modelK, PsiComp, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]

end AE519Arith
end


-- 原模块 AE519Pairs
section
/-! Pairs `(p, Q)` with `p = (z, G, H) ∈ keys` and `Q` counted by `count p`, and the map to
the arithmetic pair `((Q, G), (gE(z), H))`. It is injective and preserves the summand. -/

namespace AE519Pairs
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good AE519Arith

set_option backward.isDefEq.respectTransparency false

lemma keys_mem (X : Data) (ν : ℤ) (T : ℝ) (p : Key X) :
    p ∈ keys X ν T ↔
      ((p.1 ∈ boxT T ∧ Cnu ν p.1) ∧ IsG (setup X) p.2.1 ∧ IsG (setup X) p.2.2) ∧
        JoinedG X p.2.1 p.2.2 ∧ ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1 := by
  simp only [keys, lists, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

noncomputable def pairSet (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) : Finset (Key X × Vec) :=
  ((keys X ν T) ×ˢ boxPts A B).filter (fun v =>
    ((v.2.1 : ℝ) / A, (v.2.2 : ℝ) / B, (cOf v.2 : ℝ) / v.2.1) ∈ region X k ν A B v.1 ∧
      linesAt X ν v.1 v.2)

abbrev Pair (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) := ↥(pairSet X k ν A B T)

lemma pair_mem (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (v : Key X × Vec) :
    v ∈ pairSet X k ν A B T ↔
      v.1 ∈ keys X ν T ∧ v.2 ∈ boxPts A B ∧
        (((v.2.1 : ℝ) / A, (v.2.2 : ℝ) / B, (cOf v.2 : ℝ) / v.2.1) ∈ rootBox ∧
          InW A B (gEr ν A B ((v.2.1 : ℝ) / A) ((v.2.2 : ℝ) / B) ((cOf v.2 : ℝ) / v.2.1)
            v.1.1) ∧
          badRoot X k ν v.1.2.1 ((cOf v.2 : ℝ) / v.2.1)) ∧
        linesAt X ν v.1 v.2 := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

variable (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
  (hA : 0 < A) (hB : 0 < B)
  (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)

include hA hB in
lemma pair_image_box (v : Pair X k ν A B T) : image ν v.1.2 v.1.1.1 ∈ boxPts A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  have hu := box_pos hA hv.2.1
  apply (box_mem A B _).mpr
  refine ⟨image_primitive ν v.1.2 _ (box_primitive hv.2.1) hu hk.1.1.2, ?_⟩
  have hi := hv.2.2.1.2.1
  rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) v.1.2 (box_primitive hv.2.1) hu] at hi
  exact hi

/-- The source state `(Q, G)`. -/
noncomputable def srcState (v : Pair X k ν A B T) : AState X A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  refine ⟨(⟨v.1.2, hv.2.1⟩, v.1.1.2.1), hk.1.2.1, ?_⟩
  intro q hq
  exact (src_line X ν hband v.1.2 (box_primitive hv.2.1) (box_pos hA hv.2.1) q).mpr
    (hv.2.2.2.1 q hq)

/-- The target state `(gE(z), H)`. -/
noncomputable def tgtState (v : Pair X k ν A B T) : AState X A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  refine ⟨(⟨image ν v.1.2 v.1.1.1, pair_image_box X k ν A B T hA hB v⟩, v.1.1.2.2),
    hk.1.2.2, ?_⟩
  intro q hq
  exact (image_line X ν hband v.1.2 v.1.1.1 (box_primitive hv.2.1) (box_pos hA hv.2.1)
    hk.1.1.2.1 q).mpr (hv.2.2.2.2 q hq)

noncomputable def pairMap (v : Pair X k ν A B T) : AState X A B × AState X A B :=
  (srcState X k ν A B T hA hband v, tgtState X k ν A B T hA hB hband v)

lemma src_pos (v : Pair X k ν A B T) : posA (srcState X k ν A B T hA hband v) = v.1.2 := rfl

lemma src_grp (v : Pair X k ν A B T) :
    grpA (srcState X k ν A B T hA hband v) = v.1.1.2.1 := rfl

lemma tgt_pos (v : Pair X k ν A B T) :
    posA (tgtState X k ν A B T hA hB hband v) = image ν v.1.2 v.1.1.1 := rfl

lemma tgt_grp (v : Pair X k ν A B T) :
    grpA (tgtState X k ν A B T hA hB hband v) = v.1.1.2.2 := rfl

lemma pair_inj (hν : ν ≠ 0) : Function.Injective (pairMap X k ν A B T hA hB hband) := by
  intro v w he
  have h1 : v.1.2 = w.1.2 :=
    congrArg (fun x : AState X A B × AState X A B => posA x.1) he
  have h2 : v.1.1.2.1 = w.1.1.2.1 :=
    congrArg (fun x : AState X A B × AState X A B => grpA x.1) he
  have h3 : image ν v.1.2 v.1.1.1 = image ν w.1.2 w.1.1.1 :=
    congrArg (fun x : AState X A B × AState X A B => posA x.2) he
  have h4 : v.1.1.2.2 = w.1.1.2.2 :=
    congrArg (fun x : AState X A B × AState X A B => grpA x.2) he
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  rw [← h1] at h3
  have hz := image_inj ν v.1.2 hν (box_primitive hv.2.1) (box_pos hA hv.2.1) h3
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext hz (Prod.ext h2 h4)
  · exact h1

/-- The arithmetic summand at the image of a pair is the weight of its key. -/
lemma pair_weight (L A0 : ℝ) (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (comp rev : Bool)
    (v : Pair X k ν A B T) :
    weight X k comp rev v.1.1 =
      ‖arithK X k L A0 ν A B comp rev (pairMap X k ν A B T hA hB hband v).1
          (pairMap X k ν A B T hA hB hband v).2‖ *
        (if GoodA X k ν (posA (pairMap X k ν A B T hA hB hband v).1)
            (grpA (pairMap X k ν A B T hA hB hband v).1) then (0 : ℝ) else 1) := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hkey := (keys_mem X ν T _).mp hv.1
  have hQ := box_primitive hv.2.1
  have hu := box_pos hA hv.2.1
  have hbad : ¬ GoodA X k ν v.1.2 v.1.1.2.1 := (bad_iff X k ν _ v.1.2 hQ hu).mpr hv.2.2.1.2.2
  change weight X k comp rev v.1.1 =
    ‖arithK X k L A0 ν A B comp rev (srcState X k ν A B T hA hband v)
        (tgtState X k ν A B T hA hB hband v)‖ *
      (if GoodA X k ν v.1.2 v.1.1.2.1 then (0 : ℝ) else 1)
  rw [ite_eq_right hbad, mul_one,
    norm_arithK X k L A0 ν hν hk hband A B comp rev (srcState X k ν A B T hA hband v)
      (tgtState X k ν A B T hA hB hband v) v.1.2 v.1.1.1 hQ hu rfl rfl hkey.2.1]
  rfl

end AE519Pairs
end


-- 原模块 AE519Main
section
/-! The frozen `RootEdge487.ArithmeticExpansion` (n109). A nonzero bad arithmetic summand
lifts to a counted pair: `ν ∣ det` gives `z` with `gE(z) = posA t`, and `PathBoundAt` at
`R = 1`, used once at `n = 1`, puts `z` in `boxT T`. `Finset.sum_bij_ne_zero` reindexes, and
the fibres over a key give `weight * count`. -/

namespace AE519Main
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good AE519Arith AE519Pairs

set_option backward.isDefEq.respectTransparency false

lemma boxT_of_abs (T : ℝ) (z : Vec) (hz : |(z.1 : ℝ)| ≤ T ∧ |(z.2 : ℝ)| ≤ T) :
    z ∈ boxT T := by
  have h1 : z.1 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.1)
  have h2 : -z.1 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.1)
  have h3 : z.2 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.2)
  have h4 : -z.2 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.2)
  simp only [boxT, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The single use of `PathBoundAt`: the one-step sequence `e1, z` at the root of `Q`. -/
lemma one_step_bound (ν : ℤ) (k : Kern) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hbound : PathBoundAt ν k A B T 1) (Q z : Vec) (hQb : Q ∈ boxPts A B)
    (hzb : image ν Q z ∈ boxPts A B) (D a' b' : ℕ)
    (henv : env k e1 z D a' b' ≠ 0 ∨ env k z e1 D a' b' ≠ 0) :
    z ∈ boxT T := by
  have hQ := box_primitive hQb
  have hu := box_pos hA hQb
  have hr := root_ranges A B hA Q hQb
  have hfirst : ∀ j ≤ 1,
      A ≤ (gEr ν A B ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1)
        (if j = 0 then e1 else z)).1 ∧
      (gEr ν A B ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1)
        (if j = 0 then e1 else z)).1 ≤ 16 * A := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [↓reduceIte]
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) Q hQ hu e1, image_e1]
      have hw := ((box_mem A B Q).mp hQb).2
      exact ⟨hw.1, hw.2.1⟩
    · simp only [one_ne_zero, ↓reduceIte]
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) Q hQ hu z]
      have hw := ((box_mem A B _).mp hzb).2
      exact ⟨hw.1, hw.2.1⟩
  have hsteps : ∀ j < 1,
      env k (if j = 0 then e1 else z) (if j + 1 = 0 then e1 else z)
          ((fun _ : ℕ => D) j) ((fun _ : ℕ => a') j) ((fun _ : ℕ => b') j) ≠ 0 ∨
        env k (if j + 1 = 0 then e1 else z) (if j = 0 then e1 else z)
          ((fun _ : ℕ => D) j) ((fun _ : ℕ => a') j) ((fun _ : ℕ => b') j) ≠ 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa only [↓reduceIte, zero_add, one_ne_zero] using henv
  have hb := hbound ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1) 1
    (fun j => if j = 0 then e1 else z) (fun _ => D) (fun _ => a') (fun _ => b')
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 le_rfl (by norm_num) (by simp only [↓reduceIte])
    hfirst hsteps 1 le_rfl
  simp only [one_ne_zero, ↓reduceIte] at hb
  exact boxT_of_abs T z hb

variable (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ)

/-- Every nonzero bad arithmetic summand is the image of a counted pair. -/
lemma covers (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (hbound : PathBoundAt ν k A B T 1) (comp rev : Bool)
    (x : AState X A B × AState X A B)
    (hx : ‖arithK X k L A0 ν A B comp rev x.1 x.2‖ *
        (if GoodA X k ν (posA x.1) (grpA x.1) then (0 : ℝ) else 1) ≠ 0) :
    ∃ v : Pair X k ν A B T, pairMap X k ν A B T hA hB hband v = x := by
  obtain ⟨s, t⟩ := x
  have hbad : ¬ GoodA X k ν (posA s) (grpA s) := by
    intro hg
    apply hx
    simp only [ite_eq_left hg, mul_zero]
  have hne : arithK X k L A0 ν A B comp rev s t ≠ 0 := by
    intro h0
    apply hx
    simp only [h0, norm_zero, zero_mul]
  obtain ⟨hj, hdiv⟩ := arithK_ne_zero X k L A0 ν hν A B comp rev s t hne
  have hQb : posA s ∈ boxPts A B := s.1.1.2
  have hQ := box_primitive hQb
  have hu := box_pos hA hQb
  have htb : posA t ∈ boxPts A B := t.1.1.2
  obtain ⟨z, hz, hzQ⟩ := image_onto ν (posA s).1 (cOf (posA s)) (posA s).2 (dRoot (posA s))
    (canonical (posA s) hQ hu).2.2 (posA t) (box_primitive htb) hdiv
  have hzQ' : posA t = image ν (posA s) z := hzQ.symm
  have hK := arithK_eq X k L A0 ν hν hk hband A B comp rev s t (posA s) z hQ hu rfl hzQ' hj
  have hmod : modelK k comp rev e1 z (DprodG X (grpA s) (grpA t))
      (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) ≠ 0 := by
    intro h0
    apply hne
    rw [hK, h0, mul_zero]
  obtain ⟨a', b', henv⟩ := env_of_modelK k comp rev z _ _ _ hmod
  have hzb : image ν (posA s) z ∈ boxPts A B := by rw [← hzQ']; exact htb
  have hzT := one_step_bound ν k A B T hA hB hbound (posA s) z hQb hzb _ a' b' henv
  have hlineS : ∀ q ∈ grpA s, ellP (val q) ν (posA s).1 (cOf (posA s)) = lineP (val q) e1 :=
    fun q hq => (src_line X ν hband (posA s) hQ hu q).mp (s.2.2 q hq)
  have hlineT : ∀ q ∈ grpA t, ellP (val q) ν (posA s).1 (cOf (posA s)) = lineP (val q) z := by
    intro q hq
    apply (image_line X ν hband (posA s) z hQ hu hz.1 q).mp
    rw [← hzQ']
    exact t.2.2 q hq
  have hkey : ((z, grpA s, grpA t) : Key X) ∈ keys X ν T := by
    apply (keys_mem X ν T _).mpr
    refine ⟨⟨⟨hzT, hz⟩, s.2.1, t.2.1⟩, hj, ?_⟩
    intro q hq
    rw [Finset.mem_inter] at hq
    exact (hlineS q hq.1).symm.trans (hlineT q hq.2)
  have hr := root_ranges A B hA (posA s) hQb
  have hw := ((box_mem A B _).mp hQb).2
  have hmem : (((z, grpA s, grpA t) : Key X), posA s) ∈ pairSet X k ν A B T := by
    apply (pair_mem X k ν A B T _).mpr
    refine ⟨hkey, hQb, ⟨?_, ?_, (bad_iff X k ν _ (posA s) hQ hu).mp hbad⟩, hlineS, hlineT⟩
    · refine ⟨⟨hr.1, hr.2.1⟩, ⟨?_, ?_⟩, hr.2.2.1, hr.2.2.2⟩
      · exact (le_div_iff₀ hB).mpr (by simpa using hw.2.2.1)
      · exact (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hw.2.2.2)
    · change InW A B (gEr ν A B (((posA s).1 : ℝ) / A) (((posA s).2 : ℝ) / B)
        ((cOf (posA s) : ℝ) / (posA s).1) z)
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) (posA s) hQ hu z]
      exact ((box_mem A B _).mp hzb).2
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact hzQ
    · rfl

lemma pair_sum_eq (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (hbound : PathBoundAt ν k A B T 1) (comp rev : Bool) :
    (∑ v : Pair X k ν A B T, weight X k comp rev v.1.1) =
      ∑ x : AState X A B × AState X A B, ‖arithK X k L A0 ν A B comp rev x.1 x.2‖ *
        (if GoodA X k ν (posA x.1) (grpA x.1) then (0 : ℝ) else 1) := by
  apply Finset.sum_bij_ne_zero (fun v _ _ => pairMap X k ν A B T hA hB hband v)
  · intro v _ _
    exact Finset.mem_univ _
  · intro v _ _ w _ _ he
    exact pair_inj X k ν A B T hA hB hband hν he
  · intro x _ hx
    obtain ⟨v, hv⟩ := covers X k L A0 ν A B T hν hk hA hB hband hbound comp rev x hx
    refine ⟨v, Finset.mem_univ _, ?_, hv⟩
    rw [pair_weight X k ν A B T hA hB hband L A0 hν hk comp rev v, hv]
    exact hx
  · intro v _ _
    exact pair_weight X k ν A B T hA hB hband L A0 hν hk comp rev v

lemma pair_sum_counts (comp rev : Bool) :
    (∑ v : Pair X k ν A B T, weight X k comp rev v.1.1) =
      ∑ p ∈ keys X ν T, weight X k comp rev p * (count X k ν A B p : ℝ) := by
  change (∑ v : ↥(pairSet X k ν A B T),
    (fun t : Key X × Vec => weight X k comp rev t.1) (v : Key X × Vec)) = _
  rw [Finset.sum_coe_sort (pairSet X k ν A B T)
    (fun t : Key X × Vec => weight X k comp rev t.1)]
  unfold pairSet
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ Q ∈ boxPts A B, if
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ region X k ν A B p ∧ linesAt X ν p Q
    then weight X k comp rev p else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [count, mul_comm]

/-- `RootEdge487.ArithmeticExpansion` (n109), with no assumed node. -/
theorem arithmeticExpansion : RootEdge487.ArithmeticExpansion := by
  intro X k L A0 ν A B T hν hA hB _hT _hBand hband hk hbound comp rev
  unfold oneMass
  congr 1
  rw [← pair_sum_counts X k ν A B T comp rev,
    pair_sum_eq X k L A0 ν A B T hν hk hA hB hband hbound comp rev]
  exact (Fintype.sum_prod_type' (fun s t : AState X A B =>
    ‖arithK X k L A0 ν A B comp rev s t‖ *
      (if GoodA X k ν (posA s) (grpA s) then (0 : ℝ) else 1))).symm

end AE519Main
end


-- 原模块 RootEdgeBadBoundary487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadBoundary : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (c : ℝ) (G : Finset (Site X)),
    ν ≠ 0 → 1 ≤ k.Y → IsG (setup X) G →
    (∀ i : Fin X.K, 0 ≤ c * X.w i) →
    (∀ i : Fin X.K, ∀ p ∈ P X i, (p : ℝ) ≤ Real.exp (c * X.w i)) →
    ∃ cuts : Finset ℝ, (cuts.card : ℝ) ≤ rootBound X k ν c ∧ BadCuts X k ν G cuts

end RootEdge487
end


-- 原模块 BoundaryScalar524
section
set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem real_natAbs (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  simpa only [Int.cast_natCast,Int.cast_abs] using h

theorem distance_lipschitz : LipschitzWith 1 dZ := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h (u v : ℝ) : dZ u ≤ |u-v| + dZ v := by
    calc dZ u ≤ |u - (round v : ℤ)| := round_le u (round v)
      _ = |(u-v) + (v-(round v : ℤ))| := by congr 1; ring
      _ ≤ |u-v| + dZ v := abs_add_le _ _
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have hxy := h x y
  have hyx := h y x
  rw [abs_sub_comm y x] at hyx
  constructor <;> linarith

noncomputable def signedCuts (n : ℤ) (δ σ : ℝ) : Finset ℝ :=
  let L : ℤ := ⌊min 0 (n:ℝ) - σ*δ⌋
  (Finset.Icc L (L + n.natAbs)).image (fun j : ℤ => ((j:ℝ)+σ*δ)/(n:ℝ))

noncomputable def scalarCuts (n : ℤ) (δ : ℝ) : Finset ℝ :=
  if n = 0 then ∅ else signedCuts n δ 1 ∪ signedCuts n δ (-1)

theorem signed_card (n : ℤ) (δ σ : ℝ) :
    (signedCuts n δ σ).card ≤ n.natAbs + 1 := by
  unfold signedCuts
  apply (card_image_le).trans
  rw [Int.card_Icc]
  omega

theorem scalar_card (n : ℤ) (δ : ℝ) :
    ((scalarCuts n δ).card : ℝ) ≤ 2 * (|(n:ℝ)| + 1) := by
  unfold scalarCuts
  split_ifs
  · simp only [card_empty,Nat.cast_zero]
    positivity
  · have hc := (card_union_le (signedCuts n δ 1) (signedCuts n δ (-1))).trans
      (Nat.add_le_add (signed_card n δ 1) (signed_card n δ (-1)))
    have hc' : ((signedCuts n δ 1 ∪ signedCuts n δ (-1)).card : ℝ) ≤
        (n.natAbs:ℝ)+1+((n.natAbs:ℝ)+1) := by exact_mod_cast hc
    calc ((signedCuts n δ 1 ∪ signedCuts n δ (-1)).card:ℝ)
        ≤ (n.natAbs:ℝ)+1+((n.natAbs:ℝ)+1) := hc'
      _ = 2*(|(n:ℝ)|+1) := by rw [real_natAbs]; ring

theorem signed_cover (n : ℤ) (hn : n ≠ 0) (δ σ r : ℝ) (hr : r ∈ Set.Ico 0 1)
    (j : ℤ) (hj : (n:ℝ)*r-σ*δ=j) : r ∈ signedCuts n δ σ := by
  let l : ℝ := min 0 (n:ℝ)-σ*δ
  have hnr : min 0 (n:ℝ) ≤ (n:ℝ)*r ∧
      (n:ℝ)*r ≤ min 0 (n:ℝ)+|(n:ℝ)| := by
    by_cases h : 0 ≤ (n:ℝ)
    · rw [min_eq_left h, abs_of_nonneg h]
      exact ⟨mul_nonneg h hr.1, by nlinarith [hr.2]⟩
    · have h' := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonpos h']
      exact ⟨by nlinarith [hr.2], by nlinarith [mul_nonpos_of_nonpos_of_nonneg h' hr.1]⟩
  have hlow : (⌊l⌋ : ℤ) ≤ j := by
    apply Int.cast_le.mp (show (⌊l⌋ : ℝ) ≤ (j:ℝ) from
      (Int.floor_le l).trans (by dsimp [l]; linarith [hnr.1]))
  have hupp : j ≤ ⌊l⌋ + n.natAbs := by
    have hx := Int.lt_floor_add_one l
    have hh : (j:ℝ) < (⌊l⌋:ℝ) + (n.natAbs:ℝ)+1 := by
      rw [real_natAbs]
      dsimp [l] at hx
      linarith [hnr.2]
    have hhI : (j:ℝ) < ((⌊l⌋+(n.natAbs:ℤ)+1:ℤ):ℝ) := by
      push_cast
      simpa only [real_natAbs] using hh
    have : j < ⌊l⌋+(n.natAbs:ℤ)+1 := Int.cast_lt.mp hhI
    omega
  unfold signedCuts
  apply mem_image.mpr
  refine ⟨j,mem_Icc.mpr ⟨hlow,hupp⟩,?_⟩
  apply (div_eq_iff (Int.cast_ne_zero.mpr hn)).mpr
  linarith

theorem equality_covered (n : ℤ) (hn : n ≠ 0) (δ r : ℝ) (hr : r ∈ Set.Ico 0 1)
    (he : dZ ((n:ℝ)*r) = δ) : r ∈ scalarCuts n δ := by
  have hδ : 0 ≤ δ := he ▸ abs_nonneg _
  have he' := (abs_eq hδ).mp he
  rw [scalarCuts, ite_eq_right hn, mem_union]
  rcases he' with he' | he'
  · left
    apply signed_cover n hn δ 1 r hr (round ((n:ℝ)*r))
    linarith
  · right
    apply signed_cover n hn δ (-1) r hr (round ((n:ℝ)*r))
    linarith

def Avoid (cuts : Finset ℝ) (r r' : ℝ) : Prop :=
  ∀ b ∈ cuts, b < min r r' ∨ max r r' < b

theorem scalar_const (n : ℤ) (δ r r' : ℝ) (hr : r ∈ Set.Ico 0 1)
    (hr' : r' ∈ Set.Ico 0 1) (hav : Avoid (scalarCuts n δ) r r') :
    (δ < dZ ((n:ℝ)*r) ↔ δ < dZ ((n:ℝ)*r')) ∧
    (δ ≤ dZ ((n:ℝ)*r) ↔ δ ≤ dZ ((n:ℝ)*r')) := by
  by_cases hn : n = 0
  · simp [hn]
  have hordered (a b : ℝ) (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1)
      (hab : a ≤ b) (hv : Avoid (scalarCuts n δ) a b) :
      (δ < dZ ((n:ℝ)*a) ↔ δ < dZ ((n:ℝ)*b)) ∧
      (δ ≤ dZ ((n:ℝ)*a) ↔ δ ≤ dZ ((n:ℝ)*b)) := by
    have hno (t : ℝ) (ht : t ∈ Set.Icc a b) : dZ ((n:ℝ)*t) ≠ δ := by
      intro he
      have hmem := equality_covered n hn δ t ⟨ha.1.trans ht.1,ht.2.trans_lt hb.2⟩ he
      have havoid := hv t hmem
      rw [min_eq_left hab,max_eq_right hab] at havoid
      rcases havoid with h | h <;> linarith [ht.1,ht.2]
    have hc : ContinuousOn (fun t : ℝ => dZ ((n:ℝ)*t)) (Set.Icc a b) :=
      (distance_lipschitz.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,⟨fun h => ?_,fun h => ?_⟩⟩
    · by_contra hf
      have hf' := le_of_not_gt hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc ⟨hf',h.le⟩
      exact hno t ht he
    · by_contra hf
      have hf' := le_of_not_gt hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨hf',h.le⟩
      exact hno t ht he
    · by_contra hf
      have hf' := lt_of_not_ge hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc ⟨hf'.le,h⟩
      exact hno t ht he
    · by_contra hf
      have hf' := lt_of_not_ge hf
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc ⟨hf'.le,h⟩
      exact hno t ht he
  rcases le_total r r' with h | h
  · exact hordered r r' hr hr' h hav
  · have hav' : Avoid (scalarCuts n δ) r' r := by
      simpa only [Avoid,min_comm,max_comm] using hav
    have hh := hordered r' r hr' hr h hav'
    exact ⟨hh.1.symm,hh.2.symm⟩

noncomputable def allCuts {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ) : Finset ℝ :=
  I.biUnion (fun a => scalarCuts (freq a) (threshold a))

theorem all_card {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ)
    (M N : ℝ) (hM : (I.card:ℝ) ≤ M) (hN : ∀ a ∈ I, |(freq a:ℝ)| ≤ N)
    (hN0 : 0 ≤ N) :
    ((allCuts I freq threshold).card:ℝ) ≤ 2*M*(N+1) := by
  have hu : ((allCuts I freq threshold).card:ℝ) ≤
      ∑ a ∈ I, ((scalarCuts (freq a) (threshold a)).card:ℝ) := by
    exact_mod_cast (card_biUnion_le : (allCuts I freq threshold).card ≤ _)
  calc ((allCuts I freq threshold).card:ℝ)
      ≤ ∑ a ∈ I, 2*(|(freq a:ℝ)|+1) :=
        hu.trans (sum_le_sum fun a _ => scalar_card (freq a) (threshold a))
    _ ≤ ∑ a ∈ I, 2*(N+1) := by gcongr with a ha; exact hN a ha
    _ = (I.card:ℝ)*(2*(N+1)) := by simp
    _ ≤ M*(2*(N+1)) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by ring

theorem all_avoid {α : Type*} (I : Finset α) (freq : α → ℤ) (threshold : α → ℝ)
    (r r' : ℝ) (h : Avoid (allCuts I freq threshold) r r') (a : α) (ha : a ∈ I) :
    Avoid (scalarCuts (freq a) (threshold a)) r r' := by
  intro b hb
  exact h b (mem_biUnion.mpr ⟨a,ha,hb⟩)

end BoundaryProof524
end


-- 原模块 BoundaryCount524
section
set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

abbrev Selector (X : Data) := Fin X.K → Site X
abbrev Tuple (X : Data) := Fin X.K → ℕ
abbrev Subsets (X : Data) := {I : Finset (Fin X.K) // I.Nonempty}

noncomputable def O (X : Data) (G : Finset (Site X)) : Finset (Selector X) :=
  Fintype.piFinset (fun i => G.filter (fun q => q.1=i))

noncomputable def D (X : Data) (G : Finset (Site X)) (o : Selector X) : ℕ :=
  ∏ i : Fin X.K, ∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), Dirty.val q

theorem O_card (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (O X G).card = (X.J+1)^X.K := by
  unfold O
  rw [Fintype.card_piFinset]
  simp only [show ∀ i : Fin X.K, (G.filter (fun q => q.1=i)).card = X.J+1 from hG]
  simp

theorem omission_represented (X : Data) (G : Finset (Site X)) (d : ℕ)
    (hd : IsOmission X G d) : ∃ o ∈ O X G, d = D X G o := by
  obtain ⟨o,ho,rfl⟩ := hd
  have hom : o ∈ O X G := Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr (ho i))
  refine ⟨o,hom,?_⟩
  rw [← prod_fiberwise (G \ univ.image o) (fun q : Site X => q.1) Dirty.val]
  apply prod_congr rfl
  intro i _
  congr 1
  ext q
  constructor
  · intro h
    have hq := mem_filter.mp h
    have hn : q ≠ o i := by
      intro he
      exact (mem_sdiff.mp hq.1).2 (mem_image.mpr ⟨i,mem_univ i,he.symm⟩)
    exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨(mem_sdiff.mp hq.1).1,hq.2⟩⟩
  · intro h
    obtain ⟨hn,hq⟩ := mem_erase.mp h
    obtain ⟨hqG,hqi⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨hqG,?_⟩,hqi⟩
    intro hmem
    obtain ⟨j,_,hj⟩ := mem_image.mp hmem
    have : j=i := by rw [← (ho j).2,hj,hqi]
    subst j
    exact hn hj.symm

theorem D_bound (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (o : Selector X) (ho : o ∈ O X G) :
    (D X G o:ℝ) ≤ Real.exp ((X.J:ℝ)*H X c) := by
  have hm := Fintype.mem_piFinset.mp ho
  unfold D
  push_cast
  calc (∏ i : Fin X.K, ∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), (Dirty.val q:ℝ))
      ≤ ∏ i : Fin X.K, Real.exp (c*X.w i)^X.J := by
        apply prod_le_prod₀
        · intro i _
          exact prod_nonneg fun _ _ => Nat.cast_nonneg _
        · intro i _
          have hcard : ((G.filter (fun q => q.1=i)).erase (o i)).card = X.J := by
            rw [card_erase_of_mem (hm i)]
            have h := hG i
            change (G.filter (fun q => q.1=i)).card = X.J+1 at h
            omega
          calc (∏ q ∈ (G.filter (fun q => q.1=i)).erase (o i), (Dirty.val q:ℝ))
              ≤ ∏ _q ∈ (G.filter (fun q => q.1=i)).erase (o i), Real.exp (c*X.w i) := by
                apply prod_le_prod₀
                · intro q _; exact Nat.cast_nonneg _
                · intro q hq
                  have hqi := (mem_filter.mp (mem_of_mem_erase hq)).2
                  have hh := hP q.1 (Dirty.val q) q.2.property
                  simpa only [hqi] using hh
            _ = _ := by rw [prod_const,hcard]
    _ = _ := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      exact (mul_sum univ _ _).symm

theorem P_card_bound (X : Data) (c : ℝ)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) (i : Fin X.K) :
    ((P X i).card:ℝ) ≤ Real.exp (c*X.w i) := by
  have hsub : P X i ⊆ Icc 1 ⌊Real.exp (c*X.w i)⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le,(Nat.le_floor_iff (Real.exp_pos _).le).mpr (hP i p hp)⟩
  have hc : (P X i).card ≤ ⌊Real.exp (c*X.w i)⌋₊ := by
    simpa using card_le_card hsub
  exact (show ((P X i).card:ℝ) ≤ (⌊Real.exp (c*X.w i)⌋₊:ℝ) by exact_mod_cast hc).trans
    (Nat.floor_le (Real.exp_pos _).le)

theorem tuple_card_bound (X : Data) (c : ℝ)
    (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (I : Finset (Fin X.K)) (s : Fin X.K) :
    ((TfTuples X I).card:ℝ) * ((ZTuples X I s).card:ℝ)^2 ≤ Real.exp (2*H X c) := by
  have hT : (TfTuples X I).card = ∏ i : Fin X.K, if i∈I then 1 else (P X i).card := by
    unfold TfTuples
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  have hZ : (ZTuples X I s).card = ∏ i : Fin X.K,
      if i∈I ∧ i≠s then (P X i).card else 1 := by
    unfold ZTuples
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hT,hZ]
  push_cast
  rw [← prod_pow, ← prod_mul_distrib]
  calc (∏ i : Fin X.K, (if i∈I then (1:ℝ) else ((P X i).card:ℝ)) *
      (if i∈I ∧ i≠s then ((P X i).card:ℝ) else 1)^2)
      ≤ ∏ i : Fin X.K, Real.exp (c*X.w i)^2 := by
        apply prod_le_prod₀
        · intro i _; positivity
        · intro i _
          have h1 : 1 ≤ Real.exp (c*X.w i) := Real.one_le_exp_iff.mpr (hc i)
          have hcard := P_card_bound X c hP i
          by_cases hi : i∈I
          · simp only [hi,ite_eq_left,true_and,one_mul]
            split_ifs
            · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
            · nlinarith
          · simp [hi]
            nlinarith
    _ = _ := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      exact (mul_sum univ _ _).symm

theorem tuple_product_bound (X : Data) (c : ℝ)
    (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (I : Finset (Fin X.K)) (s : Fin X.K) (x y : Tuple X)
    (hx : x ∈ TfTuples X I) (hy : y ∈ ZTuples X I s) :
    ((∏ i, y i : ℕ):ℝ) * ((∏ i, x i : ℕ):ℝ) ≤ Real.exp (H X c) := by
  push_cast
  rw [← prod_mul_distrib]
  calc
    (∏ i : Fin X.K, (y i:ℝ)*(x i:ℝ)) ≤ (∏ i : Fin X.K, Real.exp (c*X.w i)) := by
      apply prod_le_prod₀
      · intro i _; positivity
      · intro i _
        have hxi := Fintype.mem_piFinset.mp hx i
        have hyi := Fintype.mem_piFinset.mp hy i
        have h1 : 1 ≤ Real.exp (c*X.w i) := Real.one_le_exp_iff.mpr (hc i)
        by_cases hi : i∈I
        · simp [hi] at hxi
          rw [hxi,Nat.cast_one,mul_one]
          by_cases hs : i≠s
          · simp [hi,hs] at hyi
            exact hP i _ hyi
          · simp [hi,hs] at hyi
            simpa only [hyi,Nat.cast_one] using h1
        · simp [hi] at hxi
          simp [hi] at hyi
          rw [hyi,Nat.cast_one,one_mul]
          exact hP i _ hxi
    _ = _ := (Real.exp_sum _ _).symm

end BoundaryProof524
end


-- 原模块 BoundaryIndices524
section
set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

abbrev Index1 (X : Data) := Selector X × ℕ
abbrev Choices2 (X : Data) := Selector X × Selector X × Tuple X × Tuple X × Tuple X
abbrev Index2 (X : Data) := Sigma (fun _ : Subsets X => Choices2 X)

noncomputable def indices1 (X : Data) (G : Finset (Site X)) (k : Kern) : Finset (Index1 X) :=
  O X G ×ˢ Icc 1 ⌊k.Y^(1/5:ℝ)⌋₊

noncomputable def choices2 (X : Data) (G : Finset (Site X)) (I : Subsets X) : Finset (Choices2 X) :=
  O X G ×ˢ O X G ×ˢ TfTuples X I.val ×ˢ
    ZTuples X I.val (I.val.max' I.property) ×ˢ ZTuples X I.val (I.val.max' I.property)

noncomputable def indices2 (X : Data) (G : Finset (Site X)) : Finset (Index2 X) :=
  univ.sigma (choices2 X G)

noncomputable def freq1 (X : Data) (G : Finset (Site X)) (ν : ℤ) (p : Index1 X) : ℤ :=
  -ν * (p.2:ℤ) * (D X G p.1:ℤ)

def rawfreq2 {X : Data} (ν : ℤ) (d d' : ℕ) (x y y' : Fin X.K → ℕ) : ℤ :=
  -ν * (((d * ∏ i, y i : ℕ):ℤ) - ((d' * ∏ i, y' i : ℕ):ℤ)) * ((∏ i, x i:ℕ):ℤ)

noncomputable def freq2 (X : Data) (G : Finset (Site X)) (ν : ℤ) (p : Index2 X) : ℤ :=
  rawfreq2 ν (D X G p.2.1) (D X G p.2.2.1) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

noncomputable def threshold2 (X : Data) (p : Index2 X) : ℝ :=
  100 * Real.exp (-(X.w (p.1.val.max' p.1.property)))

theorem card_indices1 (X : Data) (G : Finset (Site X)) (k : Kern)
    (hG : IsG (setup X) G) (hY : 0 ≤ k.Y) :
    ((indices1 X G k).card:ℝ) ≤ ((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ) := by
  unfold indices1
  rw [card_product,O_card X G hG]
  have hI : (Icc 1 ⌊k.Y^(1/5:ℝ)⌋₊).card = ⌊k.Y^(1/5:ℝ)⌋₊ := by simp
  rw [hI]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hY _)) (by positivity)

theorem subsets_card (X : Data) : Fintype.card (Subsets X) ≤ 2^X.K := by
  have h := Fintype.card_le_of_injective (Subtype.val : Subsets X → Finset (Fin X.K))
    Subtype.val_injective
  simpa using h

theorem choices2_card_bound (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) (I : Subsets X) :
    ((choices2 X G I).card:ℝ) ≤ ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) := by
  have he : ((choices2 X G I).card:ℝ) = ((X.J:ℝ)+1)^(2*X.K) *
      (((TfTuples X I.val).card:ℝ) * ((ZTuples X I.val (I.val.max' I.property)).card:ℝ)^2) := by
    unfold choices2
    simp only [card_product,O_card X G hG,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [show 2*X.K = X.K+X.K by omega, pow_add]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (tuple_card_bound X c hc hP I.val (I.val.max' I.property)) (by positivity)

theorem card_indices2 (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) :
    ((indices2 X G).card:ℝ) ≤ 2^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) := by
  unfold indices2
  rw [card_sigma]
  push_cast
  calc (∑ I : Subsets X, ((choices2 X G I).card:ℝ))
      ≤ ∑ _I : Subsets X, ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) :=
        sum_le_sum (fun I _ => choices2_card_bound X G c hG hc hP I)
    _ = (Fintype.card (Subsets X):ℝ) * (((X.J:ℝ)+1)^(2*X.K)*Real.exp (2*H X c)) := by simp
    _ ≤ (2:ℝ)^X.K * (((X.J:ℝ)+1)^(2*X.K)*Real.exp (2*H X c)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast subsets_card X) (by positivity)
    _ = _ := by ring

theorem freq1_bound (X : Data) (G : Finset (Site X)) (k : Kern) (ν : ℤ) (c : ℝ)
    (hG : IsG (setup X) G) (hY : 0 ≤ k.Y)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (p : Index1 X) (hp : p ∈ indices1 X G k) :
    |(freq1 X G ν p:ℝ)| ≤ |(ν:ℝ)| * Real.exp ((X.J:ℝ)*H X c)*k.Y^(1/5:ℝ) := by
  have hs := mem_product.mp hp
  have hell : (p.2:ℝ) ≤ k.Y^(1/5:ℝ) :=
    (show (p.2:ℝ) ≤ (⌊k.Y^(1/5:ℝ)⌋₊:ℝ) by exact_mod_cast (mem_Icc.mp hs.2).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY _))
  have hD := D_bound X G c hG hP p.1 hs.1
  have he : |(freq1 X G ν p:ℝ)| = |(ν:ℝ)| * (D X G p.1:ℝ)*(p.2:ℝ) := by
    unfold freq1
    push_cast
    have hella : |(p.2:ℝ)| = (p.2:ℝ) := abs_of_nonneg (Nat.cast_nonneg p.2)
    have hda : |(D X G p.1:ℝ)| = (D X G p.1:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul,abs_mul,abs_neg,hella,hda]
    ring
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hell
    (Nat.cast_nonneg _) (by positivity)

theorem freq2_bound (X : Data) (G : Finset (Site X)) (ν : ℤ) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (p : Index2 X) (hp : p ∈ indices2 X G) :
    |(freq2 X G ν p:ℝ)| ≤ |(ν:ℝ)| * Real.exp (((X.J:ℝ)+1)*H X c) := by
  rcases p with ⟨I,o,o',x,y,y'⟩
  have hm := (mem_sigma.mp hp).2
  rcases mem_product.mp hm with ⟨ho,hm⟩
  rcases mem_product.mp hm with ⟨ho',hm⟩
  rcases mem_product.mp hm with ⟨hx,hm⟩
  rcases mem_product.mp hm with ⟨hy,hy'⟩
  have cap (o : Selector X) (ho : o ∈ O X G) (y : Tuple X)
      (hy : y ∈ ZTuples X I.val (I.val.max' I.property)) :
      (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) ≤
        Real.exp (((X.J:ℝ)+1)*H X c) := by
    calc (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)
        = (D X G o:ℝ)*(((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)) := by ring
      _ ≤ Real.exp ((X.J:ℝ)*H X c)*Real.exp (H X c) :=
        mul_le_mul (D_bound X G c hG hP o ho)
          (tuple_product_bound X c hc hP I.val (I.val.max' I.property) x y hx hy)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ha := cap o ho y hy
  have hb := cap o' ho' y' hy'
  have hab : |(D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) -
      (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)| ≤
      Real.exp (((X.J:ℝ)+1)*H X c) := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [show 0 ≤ (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) by positivity,
      show 0 ≤ (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) by positivity]
  have he : (freq2 X G ν ⟨I,o,o',x,y,y'⟩:ℝ) = -(ν:ℝ)*
      ((D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) -
       (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)) := by
    unfold freq2 rawfreq2
    push_cast
    ring
  rw [he,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

end BoundaryProof524
end


-- 原模块 BadBoundaryProof524
section
set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

theorem badBoundary : RootEdge487.BadBoundary := by
  intro X k ν c G _hν hY hG hc hP
  let c1 := allCuts (indices1 X G k) (freq1 X G ν) (fun _ => k.Y^(-0.7:ℝ))
  let c2 := allCuts (indices2 X G) (freq2 X G ν) (threshold2 X)
  have hY0 : 0 ≤ k.Y := by linarith
  have hcard1 : (c1.card:ℝ) ≤
      2 * (((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ)) *
        (|(ν:ℝ)| * Real.exp ((X.J:ℝ)*H X c)*k.Y^(1/5:ℝ)+1) :=
    all_card _ _ _ _ _ (card_indices1 X G k hG hY0)
      (freq1_bound X G k ν c hG hY0 hP) (by positivity)
  have hcard2 : (c2.card:ℝ) ≤
      2 * (2^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c)) *
        (|(ν:ℝ)| * Real.exp (((X.J:ℝ)+1)*H X c)+1) :=
    all_card _ _ _ _ _ (card_indices2 X G c hG hc hP)
      (freq2_bound X G ν c hG hc hP) (by positivity)
  refine ⟨c1 ∪ c2, ?_, ?_⟩
  · have hu : ((c1 ∪ c2).card:ℝ) ≤ (c1.card:ℝ)+(c2.card:ℝ) :=
      by exact_mod_cast card_union_le c1 c2
    unfold rootBound
    linarith
  · intro r r' hr hr' hav
    have hav1 : Avoid c1 r r' := fun b hb => hav b (mem_union_left c2 hb)
    have hav2 : Avoid c2 r r' := fun b hb => hav b (mem_union_right c1 hb)
    have atom1 (p : Index1 X) (hp : p ∈ indices1 X G k) :
        (k.Y^(-0.7:ℝ) < dZ ((freq1 X G ν p:ℝ)*r) ↔
          k.Y^(-0.7:ℝ) < dZ ((freq1 X G ν p:ℝ)*r')) :=
      (scalar_const _ _ _ _ hr hr' (all_avoid _ _ _ r r' hav1 p hp)).1
    have atom2 (p : Index2 X) (hp : p ∈ indices2 X G) :
        (threshold2 X p ≤ dZ ((freq2 X G ν p:ℝ)*r) ↔
          threshold2 X p ≤ dZ ((freq2 X G ν p:ℝ)*r')) :=
      (scalar_const _ _ _ _ hr hr' (all_avoid _ _ _ r r' hav2 p hp)).2
    have hT1 : Test1r X k G (-(ν:ℝ)*r) ↔ Test1r X k G (-(ν:ℝ)*r') := by
      unfold Test1r
      refine forall_congr' fun d => forall_congr' fun hd => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun ell => forall_congr' fun hel =>
          forall_congr' fun heub => ?_
      obtain ⟨o,ho,hod⟩ := omission_represented X G d hd
      have ht : (ell:ℝ) ≤ k.Y^(1/5:ℝ) := by
        rw [show (1/5:ℝ)=(0.2:ℝ) by norm_num]
        exact heub
      have hp : (o,ell) ∈ indices1 X G k :=
        mem_product.mpr ⟨ho,mem_Icc.mpr ⟨hel,(Nat.le_floor_iff (Real.rpow_nonneg hY0 _)).mpr ht⟩⟩
      have he (t : ℝ) : (ell:ℝ)*d*(-(ν:ℝ)*t) = (freq1 X G ν (o,ell):ℝ)*t := by
        rw [hod]
        unfold freq1
        push_cast
        ring
      rw [he r,he r']
      exact atom1 (o,ell) hp
    have hT2 : Test2r X G (-(ν:ℝ)*r) ↔ Test2r X G (-(ν:ℝ)*r') := by
      unfold Test2r
      refine forall_congr' fun I => forall_congr' fun hI => exists_congr fun E =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
          forall_congr' fun hx => forall_congr' fun _ => forall_congr' fun d =>
            forall_congr' fun d' => forall_congr' fun hd => forall_congr' fun hd' =>
              forall_congr' fun y => forall_congr' fun hy => forall_congr' fun y' =>
                forall_congr' fun hy' => forall_congr' fun _ => ?_
      obtain ⟨o,ho,hod⟩ := omission_represented X G d hd
      obtain ⟨o',ho',hod'⟩ := omission_represented X G d' hd'
      let p : Index2 X := ⟨⟨I,hI⟩,o,o',x,y,y'⟩
      have hp : p ∈ indices2 X G :=
        mem_sigma.mpr ⟨mem_univ _,mem_product.mpr ⟨ho,mem_product.mpr ⟨ho',
          mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hy'⟩⟩⟩⟩⟩
      have he (t : ℝ) :
          ((((d*∏ i,y i:ℕ):ℤ)-((d'*∏ i,y' i:ℕ):ℤ):ℤ):ℝ)*
            (∏ i,x i:ℕ)*(-(ν:ℝ)*t) = (freq2 X G ν p:ℝ)*t := by
        rw [hod,hod']
        dsimp [freq2,rawfreq2,p]
        push_cast
        ring
      simp only [Int.cast_sub] at he
      rw [he r,he r']
      exact atom2 p hp
    exact not_congr (and_congr hT1 hT2)

end BoundaryProof524
end


-- 原模块 RootEdgeRegionGrid487
section
namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def RegionGrid : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T δ : ℝ) (p : Key X) (cuts : Finset ℝ),
    ν ≠ 0 → 2 ≤ A → 2 ≤ B → 1 ≤ T → 0 < δ → δ ≤ 1 / 4 →
    |(ν : ℝ)| * T ≤ A * B / 2 → p ∈ keys X ν T → BadCuts X k ν p.2.1 cuts →
    ∃ cells inside outside : Finset Cell,
      (cells.card : ℝ) ≤ 64 * δ ^ (-(3 : ℤ)) ∧ inside ⊆ outside ∧ outside ⊆ cells ∧
      (∀ Q ∈ cells, Q.valid) ∧
      (∀ Q ∈ cells, ∀ Q' ∈ cells, Q ≠ Q' → Disjoint Q.set Q'.set) ∧
      cellUnion inside ⊆ region X k ν A B p ∧ region X k ν A B p ⊆ cellUnion outside ∧
      (∑ Q ∈ outside, Q.vol) - (∑ Q ∈ inside, Q.vol) ≤
        δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ))

end RootEdge487
end


-- 原模块 RG534Gen
section
/-! unit, module 1 of 4: generic real/finite lemmas for the RegionGrid proof.
No frozen definition is restated; this file only adds new lemmas. -/

namespace RG534

open Finset

/-- The naturals below `N` lying in the real window `[lo, hi]` number at most `hi - lo + 1`. -/
theorem card_window (N : ℕ) (lo hi : ℝ) (h : lo ≤ hi + 1) :
    ((((Finset.range N).filter (fun k : ℕ => lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi)).card : ℕ) : ℝ)
      ≤ hi - lo + 1 := by
  classical
  set S := (Finset.range N).filter (fun k : ℕ => lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) with hS
  have hsub : S.map (Nat.castEmbedding (R := ℤ)) ⊆ Finset.Icc ⌈lo⌉ ⌊hi⌋ := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [hS, Finset.mem_filter] at hk
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [Int.ceil_le]
      simpa using hk.2.1
    · rw [Int.le_floor]
      simpa using hk.2.2
  have hc : S.card ≤ (⌊hi⌋ + 1 - ⌈lo⌉).toNat := by
    rw [← Int.card_Icc, ← Finset.card_map (Nat.castEmbedding (R := ℤ))]
    exact Finset.card_le_card hsub
  have hreal : ((S.card : ℕ) : ℝ) ≤ (((⌊hi⌋ + 1 - ⌈lo⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast hc
  rcases le_or_gt 0 (⌊hi⌋ + 1 - ⌈lo⌉) with h0 | h0
  · have e : (((⌊hi⌋ + 1 - ⌈lo⌉).toNat : ℕ) : ℝ) = ((⌊hi⌋ + 1 - ⌈lo⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [e] at hreal
    push_cast at hreal
    have h1 := Int.floor_le hi
    have h2 := Int.le_ceil lo
    linarith
  · have e : (⌊hi⌋ + 1 - ⌈lo⌉).toNat = 0 := Int.toNat_eq_zero.mpr h0.le
    rw [e] at hreal
    simp only [Nat.cast_zero] at hreal
    linarith

/-- Index of `x` in the partition of `[lo, lo + M/n]` into `M` pieces of length `1/n`;
points at or beyond the top go to the last piece. -/
noncomputable def gidx (lo n : ℝ) (M : ℕ) (x : ℝ) : ℕ := min ⌊(x - lo) * n⌋₊ (M - 1)

/-- Piece `j` of the partition of the interval `S` (between `[lo, hi)` and `[lo, hi]`). -/
def gset (S : Set ℝ) (lo n : ℝ) (M : ℕ) (j : ℕ) : Set ℝ := {x | x ∈ S ∧ gidx lo n M x = j}

section part
variable {S : Set ℝ} {lo n : ℝ} {M : ℕ}

theorem gset_Ioo (hn : 0 < n) (hS : Set.Ico lo (lo + (M : ℝ) / n) ⊆ S) {j : ℕ} (hj : j < M) :
    Set.Ioo (lo + (j : ℝ) / n) (lo + ((j : ℝ) + 1) / n) ⊆ gset S lo n M j := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hjM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨hS ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (j : ℝ) / n := div_nonneg hj0 hn.le
    linarith
  · have : ((j : ℝ) + 1) / n ≤ (M : ℝ) / n := by gcongr
    linarith
  · have e1 : (j : ℝ) < (x - lo) * n := (div_lt_iff₀ hn).mp (by linarith)
    have e2 : (x - lo) * n < (j : ℝ) + 1 := (lt_div_iff₀ hn).mp (by linarith)
    have hfl : ⌊(x - lo) * n⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨e1.le, e2⟩
    show min ⌊(x - lo) * n⌋₊ (M - 1) = j
    rw [hfl]
    omega

theorem gset_Icc (hn : 0 < n) (hM : 1 ≤ M) (hS : S ⊆ Set.Icc lo (lo + (M : ℝ) / n)) {j : ℕ}
    {x : ℝ} (hx : x ∈ gset S lo n M j) :
    x ∈ Set.Icc (lo + (j : ℝ) / n) (lo + ((j : ℝ) + 1) / n) := by
  obtain ⟨hxS, hidx⟩ := hx
  have hidx' : min ⌊(x - lo) * n⌋₊ (M - 1) = j := hidx
  obtain ⟨h1, h2⟩ := hS hxS
  have hpos : 0 ≤ (x - lo) * n := mul_nonneg (by linarith) hn.le
  have hjf : j ≤ ⌊(x - lo) * n⌋₊ := by omega
  have hfle : ((⌊(x - lo) * n⌋₊ : ℕ) : ℝ) ≤ (x - lo) * n := Nat.floor_le hpos
  have hflt : (x - lo) * n < ((⌊(x - lo) * n⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have h3 : (j : ℝ) ≤ (x - lo) * n := le_trans (by exact_mod_cast hjf) hfle
    have : (j : ℝ) / n ≤ x - lo := by rw [div_le_iff₀ hn]; exact h3
    linarith
  · by_cases hc : ⌊(x - lo) * n⌋₊ ≤ M - 1
    · have hjeq : ⌊(x - lo) * n⌋₊ = j := by omega
      have h4 : (x - lo) * n < (j : ℝ) + 1 := by rw [← hjeq]; exact hflt
      have : x - lo ≤ ((j : ℝ) + 1) / n := by rw [le_div_iff₀ hn]; exact h4.le
      linarith
    · have hjeq : j + 1 = M := by omega
      have : (j : ℝ) + 1 = M := by exact_mod_cast hjeq
      rw [this]
      exact h2

theorem gset_disjoint {j j' : ℕ} (h : j ≠ j') :
    Disjoint (gset S lo n M j) (gset S lo n M j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h (hx.2.symm.trans hx'.2)

theorem gset_sub {j : ℕ} : gset S lo n M j ⊆ S := fun _ hx => hx.1

theorem gset_mem_idx (hM : 1 ≤ M) {x : ℝ} (hx : x ∈ S) :
    x ∈ gset S lo n M (gidx lo n M x) ∧ gidx lo n M x < M := by
  refine ⟨⟨hx, rfl⟩, ?_⟩
  show min ⌊(x - lo) * n⌋₊ (M - 1) < M
  omega

theorem gset_corner (hn : 0 < n) (hS : Set.Ico lo (lo + (M : ℝ) / n) ⊆ S) {j : ℕ} (hj : j < M) :
    lo + (j : ℝ) / n ∈ gset S lo n M j := by
  refine ⟨hS ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg j) hn.le
    linarith
  · have h1 : (j : ℝ) < M := by exact_mod_cast hj
    have : (j : ℝ) / n < (M : ℝ) / n := by gcongr
    linarith
  · show min ⌊(lo + (j : ℝ) / n - lo) * n⌋₊ (M - 1) = j
    have e : (lo + (j : ℝ) / n - lo) * n = (j : ℝ) := by
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hn.ne']
    rw [e, Nat.floor_natCast]
    omega

end part

/-- A set between `Ioo a b` and `Icc a b` is measurable. -/
theorem measurable_between {a b : ℝ} {I : Set ℝ} (h1 : Set.Ioo a b ⊆ I)
    (h2 : I ⊆ Set.Icc a b) : MeasurableSet I := by
  have e : I = Set.Ioo a b ∪ (I ∩ {a, b}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxa, hxb⟩ := h2 hx
      rcases eq_or_lt_of_le hxa with h | h
      · right
        refine ⟨hx, ?_⟩
        rw [Set.mem_insert_iff]
        left
        exact h.symm
      · rcases eq_or_lt_of_le hxb with h' | h'
        · right
          refine ⟨hx, ?_⟩
          rw [Set.mem_insert_iff, Set.mem_singleton_iff]
          right
          exact h'
        · left
          exact ⟨h, h'⟩
    · rintro (hx | hx)
      · exact h1 hx
      · exact hx.1
  rw [e]
  exact measurableSet_Ioo.union
    ((((Set.finite_singleton b).insert a).subset Set.inter_subset_right).measurableSet)

/-- Counting a predicate on a triple product of ranges by its fibres in the last coordinate. -/
theorem card_filter_prod3 (M1 M2 M3 c : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ i < M1, ∀ j < M2, ((Finset.range M3).filter (fun k => P (i, j, k))).card ≤ c) :
    ((Finset.range M1 ×ˢ (Finset.range M2 ×ˢ Finset.range M3)).filter P).card
      ≤ M1 * M2 * c := by
  rw [Finset.card_filter, Finset.sum_product]
  calc ∑ i ∈ Finset.range M1, ∑ y ∈ Finset.range M2 ×ˢ Finset.range M3,
          (if P (i, y) then 1 else 0)
      = ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2,
          ((Finset.range M3).filter (fun k => P (i, j, k))).card := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.card_filter]
    _ ≤ ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2, c := by
        refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
        exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    _ = M1 * M2 * c := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- If `m r ≤ g` and `¬ m r' ≤ g'` with `r, r'` in the closed slab `[k/n, (k+1)/n]` and
`g, g'` within `L/n` of `g0`, then `k` lies in a window of length `2L + 1` around `n g0/m`. -/
theorem amb_window {m g0 L n r r' g g' : ℝ} {k : ℕ} (hm : 1 ≤ |m|) (hn : 0 < n)
    (hr : r ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n))
    (hr' : r' ∈ Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n))
    (hg : |g - g0| ≤ L / n) (hg' : |g' - g0| ≤ L / n)
    (h1 : m * r ≤ g) (h2 : ¬ (m * r' ≤ g')) :
    n * (g0 / m) - L - 1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ n * (g0 / m) + L := by
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, abs_zero] at hm
    linarith
  have hdiv : ∀ u : ℝ, |u - g0| ≤ L / n → |u / m - g0 / m| ≤ L / n := by
    intro u hu
    rw [← sub_div, abs_div]
    exact le_trans (div_le_self (abs_nonneg _) hm) hu
  have hA := hdiv g hg
  have hB := hdiv g' hg'
  rw [abs_sub_le_iff] at hA hB
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hr1', hr2'⟩ := hr'
  have h2' : g' < m * r' := lt_of_not_ge h2
  have key : (k : ℝ) / n ≤ g0 / m + L / n ∧ g0 / m - L / n ≤ ((k : ℝ) + 1) / n := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have e1 : g / m ≤ r := by
        rw [div_le_iff_of_neg hneg]
        linarith [mul_comm r m]
      have e2 : r' < g' / m := by
        rw [lt_div_iff_of_neg hneg]
        linarith [mul_comm r' m]
      constructor <;> linarith
    · have e1 : r ≤ g / m := by
        rw [le_div_iff₀ hpos]
        linarith [mul_comm r m]
      have e2 : g' / m < r' := by
        rw [div_lt_iff₀ hpos]
        linarith [mul_comm r' m]
      constructor <;> linarith
  obtain ⟨k1, k2⟩ := key
  have hn0 : n ≠ 0 := hn.ne'
  constructor
  · have h3 : n * (g0 / m - L / n) ≤ n * (((k : ℝ) + 1) / n) :=
      mul_le_mul_of_nonneg_left k2 hn.le
    have e3 : n * (g0 / m - L / n) = n * (g0 / m) - L := by
      rw [mul_sub, mul_div_cancel₀ _ hn0]
    have e4 : n * (((k : ℝ) + 1) / n) = (k : ℝ) + 1 := mul_div_cancel₀ _ hn0
    linarith
  · have h3 : n * ((k : ℝ) / n) ≤ n * (g0 / m + L / n) := mul_le_mul_of_nonneg_left k1 hn.le
    have e3 : n * (g0 / m + L / n) = n * (g0 / m) + L := by
      rw [mul_add, mul_div_cancel₀ _ hn0]
    have e4 : n * ((k : ℝ) / n) = (k : ℝ) := mul_div_cancel₀ _ hn0
    linarith

/-- `|1/x - 1/y| ≤ |x - y|` for `x, y ≥ 1`. -/
theorem abs_inv_sub_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |1 / x - 1 / y| ≤ |x - y| := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_sub_div _ _ hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0)]
  have hxy : 1 ≤ x * y := by nlinarith
  calc |1 * y - x * 1| / (x * y) ≤ |1 * y - x * 1| := div_le_self (abs_nonneg _) hxy
    _ = |x - y| := by
        simp only [one_mul, mul_one]
        exact abs_sub_comm y x

end RG534
end


-- 原模块 RG534Grid
section
/-! unit, module 2 of 4: the uniform endpoint-aware grid of `rootBox`.
Mesh `1/N`: `15N` pieces in `s ∈ [1,16]`, `N` in `t ∈ [1,2]`, `N` in `r ∈ [0,1)`.
The last `s` and `t` pieces are closed at the top (they contain `16`, resp. `2`);
every `r` piece is half-open, so `r = 1` is never covered, as in `rootBox`. -/

namespace RG534

open RootEdge487 EngineRoot

/-- The cell with index triple `(i, j, k)`. -/
noncomputable def mkCell (N i j k : ℕ) : Cell where
  a1 := 1 + (i : ℝ) / (N : ℝ)
  b1 := 1 + ((i : ℝ) + 1) / (N : ℝ)
  a2 := 1 + (j : ℝ) / (N : ℝ)
  b2 := 1 + ((j : ℝ) + 1) / (N : ℝ)
  a3 := (k : ℝ) / (N : ℝ)
  b3 := ((k : ℝ) + 1) / (N : ℝ)
  I1 := gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i
  I2 := gset (Set.Icc 1 2) 1 (N : ℝ) N j
  I3 := gset (Set.Ico 0 1) 0 (N : ℝ) N k

/-- Index triples. -/
def dom (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (15 * N) ×ˢ (Finset.range N ×ˢ Finset.range N)

open Classical in
/-- The grid. -/
noncomputable def cellsOf (N : ℕ) : Finset Cell :=
  (dom N).image (fun x => mkCell N x.1 x.2.1 x.2.2)

section grid
variable {N : ℕ}

theorem top_s (hN : 1 ≤ N) : (1 : ℝ) + ((15 * N : ℕ) : ℝ) / (N : ℝ) = 16 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [mul_div_assoc, div_self h0]
  norm_num

theorem top_t (hN : 1 ≤ N) : (1 : ℝ) + (N : ℝ) / (N : ℝ) = 2 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self h0]
  norm_num

theorem top_r (hN : 1 ≤ N) : (0 : ℝ) + (N : ℝ) / (N : ℝ) = 1 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self h0]
  norm_num

theorem npos (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

theorem hS1a (hN : 1 ≤ N) :
    Set.Ico (1 : ℝ) (1 + ((15 * N : ℕ) : ℝ) / (N : ℝ)) ⊆ Set.Icc 1 16 := by
  rw [top_s hN]
  exact Set.Ico_subset_Icc_self

theorem hS1b (hN : 1 ≤ N) :
    Set.Icc (1 : ℝ) 16 ⊆ Set.Icc 1 (1 + ((15 * N : ℕ) : ℝ) / (N : ℝ)) := by
  rw [top_s hN]

theorem hS2a (hN : 1 ≤ N) : Set.Ico (1 : ℝ) (1 + (N : ℝ) / (N : ℝ)) ⊆ Set.Icc 1 2 := by
  rw [top_t hN]
  exact Set.Ico_subset_Icc_self

theorem hS2b (hN : 1 ≤ N) : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc 1 (1 + (N : ℝ) / (N : ℝ)) := by
  rw [top_t hN]

theorem hS3a (hN : 1 ≤ N) : Set.Ico (0 : ℝ) (0 + (N : ℝ) / (N : ℝ)) ⊆ Set.Ico 0 1 := by
  rw [top_r hN]

theorem hS3b (hN : 1 ≤ N) : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc 0 (0 + (N : ℝ) / (N : ℝ)) := by
  rw [top_r hN]
  exact Set.Ico_subset_Icc_self

theorem mem_mkCell {i j k : ℕ} {q : ℝ × ℝ × ℝ} :
    q ∈ (mkCell N i j k).set ↔ q.1 ∈ gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i ∧
      q.2.1 ∈ gset (Set.Icc 1 2) 1 (N : ℝ) N j ∧ q.2.2 ∈ gset (Set.Ico 0 1) 0 (N : ℝ) N k := by
  simp only [Cell.set, mkCell, Set.mem_prod]

theorem mkCell_sub_rootBox {i j k : ℕ} : (mkCell N i j k).set ⊆ rootBox := by
  intro q hq
  rw [mem_mkCell] at hq
  exact ⟨gset_sub hq.1, gset_sub hq.2.1, gset_sub hq.2.2⟩

/-- Coordinates of a point of a cell lie in the closed hull of the cell. -/
theorem mkCell_bounds (hN : 1 ≤ N) {i j k : ℕ} {q : ℝ × ℝ × ℝ} (hq : q ∈ (mkCell N i j k).set) :
    q.1 ∈ Set.Icc (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) ∧
    q.2.1 ∈ Set.Icc (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) ∧
    q.2.2 ∈ Set.Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  rw [mem_mkCell] at hq
  have hn := npos hN
  have hM15 : 1 ≤ 15 * N := by omega
  refine ⟨gset_Icc hn hM15 (hS1b hN) hq.1, gset_Icc hn hN (hS2b hN) hq.2.1, ?_⟩
  have h3 := gset_Icc hn hN (hS3b hN) hq.2.2
  simpa only [zero_add] using h3

theorem mkCell_corner (hN : 1 ≤ N) {i j k : ℕ} (hi : i < 15 * N) (hj : j < N) (hk : k < N) :
    ((1 + (i : ℝ) / N, 1 + (j : ℝ) / N, (k : ℝ) / N) : ℝ × ℝ × ℝ) ∈ (mkCell N i j k).set := by
  rw [mem_mkCell]
  have hn := npos hN
  refine ⟨gset_corner hn (hS1a hN) hi, gset_corner hn (hS2a hN) hj, ?_⟩
  have h3 := gset_corner hn (hS3a hN) hk
  simpa only [zero_add] using h3

theorem mkCell_vol {i j k : ℕ} :
    (mkCell N i j k).vol = (1 / (N : ℝ)) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by
  simp only [Cell.vol, mkCell]
  ring

theorem mkCell_valid (hN : 1 ≤ N) {i j k : ℕ} (hi : i < 15 * N) (hj : j < N) (hk : k < N) :
    (mkCell N i j k).valid := by
  have hn := npos hN
  have hM15 : 1 ≤ 15 * N := by omega
  have hi' : (i : ℝ) + 1 ≤ 15 * (N : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  have hk' : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hii : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := by gcongr; linarith
  have hjj : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := by gcongr; linarith
  have hkk : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N := by gcongr; linarith
  have hi15 : ((i : ℝ) + 1) / N ≤ 15 := by rw [div_le_iff₀ hn]; linarith
  have hj1 : ((j : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have hk1 : ((k : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have o1 : Set.Ioo (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) ⊆
      gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i := gset_Ioo hn (hS1a hN) hi
  have c1 : gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i ⊆
      Set.Icc (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) :=
    fun _ hx => gset_Icc hn hM15 (hS1b hN) hx
  have o2 : Set.Ioo (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) ⊆
      gset (Set.Icc 1 2) 1 (N : ℝ) N j := gset_Ioo hn (hS2a hN) hj
  have c2 : gset (Set.Icc 1 2) 1 (N : ℝ) N j ⊆
      Set.Icc (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) :=
    fun _ hx => gset_Icc hn hN (hS2b hN) hx
  have o3 : Set.Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N) ⊆ gset (Set.Ico 0 1) 0 (N : ℝ) N k := by
    have h := gset_Ioo hn (hS3a hN) hk
    simpa only [zero_add] using h
  have c3 : gset (Set.Ico 0 1) 0 (N : ℝ) N k ⊆ Set.Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
    intro x hx
    have h := gset_Icc hn hN (hS3b hN) hx
    simpa only [zero_add] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o1, c1, o2, c2, o3, c3, gset_sub,
    measurable_between o1 c1, measurable_between o2 c2, measurable_between o3 c3⟩
  · show (1 : ℝ) ≤ 1 + (i : ℝ) / N
    linarith
  · show 1 + (i : ℝ) / N ≤ 1 + ((i : ℝ) + 1) / N
    linarith
  · show 1 + ((i : ℝ) + 1) / N ≤ 16
    linarith
  · show (1 : ℝ) ≤ 1 + (j : ℝ) / N
    linarith
  · show 1 + (j : ℝ) / N ≤ 1 + ((j : ℝ) + 1) / N
    linarith
  · show 1 + ((j : ℝ) + 1) / N ≤ 2
    linarith
  · show (0 : ℝ) ≤ (k : ℝ) / N
    exact hk0
  · show (k : ℝ) / N ≤ ((k : ℝ) + 1) / N
    exact hkk
  · show ((k : ℝ) + 1) / N ≤ 1
    exact hk1

/-- Every point of `rootBox` lies in the cell of its index triple. -/
theorem mem_cover (hN : 1 ≤ N) {q : ℝ × ℝ × ℝ} (hq : q ∈ rootBox) :
    ∃ x ∈ dom N, q ∈ (mkCell N x.1 x.2.1 x.2.2).set := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hM15 : 1 ≤ 15 * N := by omega
  obtain ⟨m1, l1⟩ := gset_mem_idx (lo := 1) (n := (N : ℝ)) hM15 h1
  obtain ⟨m2, l2⟩ := gset_mem_idx (lo := 1) (n := (N : ℝ)) hN h2
  obtain ⟨m3, l3⟩ := gset_mem_idx (lo := 0) (n := (N : ℝ)) hN h3
  refine ⟨(gidx 1 (N : ℝ) (15 * N) q.1, gidx 1 (N : ℝ) N q.2.1, gidx 0 (N : ℝ) N q.2.2), ?_, ?_⟩
  · simp only [dom, Finset.mem_product, Finset.mem_range]
    exact ⟨l1, l2, l3⟩
  · rw [mem_mkCell]
    exact ⟨m1, m2, m3⟩

theorem mkCell_disjoint {x y : ℕ × ℕ × ℕ} (hxy : x ≠ y) :
    Disjoint (mkCell N x.1 x.2.1 x.2.2).set (mkCell N y.1 y.2.1 y.2.2).set := by
  simp only [Cell.set, mkCell]
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  by_cases e1 : x1 = y1
  · by_cases e2 : x2 = y2
    · have e3 : x3 ≠ y3 := by
        intro e3
        exact hxy (by rw [e1, e2, e3])
      exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inr (gset_disjoint e3))))
    · exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inl (gset_disjoint e2))))
  · exact Set.disjoint_prod.mpr (Or.inl (gset_disjoint e1))

theorem cellsOf_card : (cellsOf N).card ≤ 15 * N * N * N := by
  classical
  unfold cellsOf
  calc ((dom N).image (fun x => mkCell N x.1 x.2.1 x.2.2)).card ≤ (dom N).card :=
        Finset.card_image_le
    _ = 15 * N * N * N := by
        simp only [dom, Finset.card_product, Finset.card_range]
        ring

theorem mem_cellsOf {Q : Cell} :
    Q ∈ cellsOf N ↔ ∃ x ∈ dom N, mkCell N x.1 x.2.1 x.2.2 = Q := by
  classical
  unfold cellsOf
  rw [Finset.mem_image]

theorem mem_dom {x : ℕ × ℕ × ℕ} : x ∈ dom N ↔ x.1 < 15 * N ∧ x.2.1 < N ∧ x.2.2 < N := by
  simp only [dom, Finset.mem_product, Finset.mem_range]

end grid

end RG534
end
